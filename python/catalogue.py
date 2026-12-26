"""Exact output-list method from the paper (Python >= 3.10, no dependencies).

Large exponential sizes even when the answer is small. The selected bill
counts descriptions and all Cartesian words, including repeated entries.
The final decoder skips unusable words before expanding them.
For the first height alone use minimax.py, which does not need this list.
"""
from argparse import ArgumentParser
from fractions import Fraction
from itertools import product,combinations
from math import isqrt,prod,lcm
from collections import Counter
import json
from rule import factorization

def menu(k):
    for M in range(2,k+3):
        for K in range(1,k+2):
            if k<=(M-1)**2 and k<=K**2:
                yield M,K

def periods(k):
    """Here there is no p^(a+1) test. Include even the period 1."""
    if k==0:return
    primes=[p for p in range(2,k+1) if all(p%i for i in range(2,isqrt(p)+1))]
    def extend(i,spent,divs):
        yield tuple(sorted(divs))
        for j in range(i,len(primes)):
            p=primes[j]
            if spent+p-1>=k:break
            old=divs
            for a in range(1,(k-1-spent)//(p-1)+1):
                old=old+tuple(d*p**a for d in divs)
                yield from extend(j+1,spent+a*(p-1),old)
    yield from extend(0,0,(1,))

def large(d,M):
    return frozenset((p,j) for p,e in factorization(d) if p>=M for j in range(e))

def allowances(k,M,K,rounds,tail):
    B=k//(M-1)
    C=isqrt(k)+2
    slots=[]
    for group in rounds:
        if group is None:continue
        earlier=frozenset()
        weight=0
        for item in group:
            if item is None:continue
            v,n=item
            if len(slots)+n>=k:return None
            if n and weight>len(slots)+B*C:return None
            if v not in earlier:weight+=v[0]
            earlier=earlier|{v}
            slots.extend([earlier]*n)
        if len(slots)>=k or weight>len(slots)+B*C:return None
        slots.append(earlier)
    R=len(slots)
    if R<k and sum(p for p,_ in tail)>R+B*(C+K)+B*B:return None
    return tuple(slots)+(tail,)*(k-R)

def descriptions(k,M,K,divs):
    V=tuple(sorted(large(divs[-1],M)))
    B=k//(M-1)
    S=k//K
    entries=[None,*product(V,range(k+1))]
    if S:
        groups=[None,*product(entries,repeat=B)]
        width=len(groups)
    else:
        groups=[None]
        width=1
    assert len(V)<=B
    raw=(1<<len(V))*width**S
    digits={d:large(d,M) for d in divs}
    pools={}
    def allowed(W):
        if W not in pools:
            pools[W]=tuple(d for d in divs if digits[d]<=W)
        return pools[W]
    def checked():
        for j in range(len(V)+1):
            for tail in combinations(V,j):
                for rounds in product(groups,repeat=S):
                    a=allowances(k,M,K,rounds,frozenset(tail))
                    if a is not None:
                        yield tuple(allowed(W) for W in a)
    return raw,checked()

def price(k,M,K):
    raw=words=0
    for divs in periods(k):
        n,configs=descriptions(k,M,K,divs)
        raw+=n
        for lists in configs:
            words+=prod(map(len,lists))
    return max(raw,words),raw,words

def choose(k):
    return min((price(k,M,K)[0],M,K) for M,K in menu(k))

def decode(lists):
    """Equal pools give interchangeable slots. Use increasing labels there."""
    pools=sorted(Counter(lists).items(),key=lambda z:(len(z[0]),z[0]))
    def visit(i,used):
        if i==len(pools):
            yield tuple(sorted(used))
            return
        pool,n=pools[i]
        for c in combinations((d for d in pool if d>1 and d not in used),n):
            yield from visit(i+1,used.union(c))
    yield from visit(0,frozenset())

def candidates(k,M,K):
    seen=set()
    for divs in periods(k):
        if len(divs)<=k:continue
        _,configs=descriptions(k,M,K,divs)
        # Each irreducible family has a word at its own period.
        for lists in configs:
            if lists in seen:continue
            seen.add(lists)
            for A in decode(lists):
                if lcm(*A)==divs[-1]:
                    yield A

def pivot(A):
    """A full output is required. Any proper output rejects the candidate."""
    if len(A)!=len(set(A)) or any(d<=1 for d in A):return None
    W=(1<<lcm(*A))-1
    ink={d:W//((1<<d)-1) for d in A}
    witness=None
    def search(D,holes,path):
        nonlocal witness
        if not holes:
            if D:return False
            if witness is None:
                tab=dict(path)
                witness=tuple(tab[d] for d in A)
            return True
        z=(holes&-holes).bit_length()-1
        for i,d in enumerate(D):
            a=z%d
            if not search(D[:i]+D[i+1:],holes&~(ink[d]<<a),path+((d,a),)):
                return False
        return True
    if search(tuple(A),W,()):return witness
    return None

def listing(k):
    if k<0:raise ValueError("the degree must be nonnegative")
    volume,M,K=choose(k)
    inputs=sorted(set(candidates(k,M,K)))
    answers=[(A,w) for A in inputs if (w:=pivot(A)) is not None]
    heights=sorted({A[-1] for A,_ in answers})
    mass=max((sum(Fraction(1,d) for d in A) for A,_ in answers),default=Fraction())
    return dict(k=k,volume=volume,M_cut=M,K=K,candidates_tested=len(inputs),
                count=len(answers),spectrum=heights,reciprocal=str(mass),catalogue=answers)

if __name__=="__main__":
    p=ArgumentParser(description=__doc__)
    p.add_argument("k",type=int)
    args=p.parse_args()
    print(json.dumps(listing(args.k),indent=2))
