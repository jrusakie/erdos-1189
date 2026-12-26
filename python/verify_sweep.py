"""Stand-alone reader of one modular vector for an entire cutoff.

Python 3.10+. No access to elimination, search or proposed ranks is needed.
The coefficient check expands only nonzero columns. See Sweep.single.
"""
from collections import defaultdict
from itertools import combinations
from math import gcd,isqrt,lcm
from pathlib import Path
import json
import sys


def require(condition,message):
    if not condition:
        raise ValueError(message)


def natural(x):
    return type(x) is int and x>=0


def is_prime(p):
    return p>=2 and all(p%d for d in range(2,isqrt(p)+1))


def available(d,x,k):
    # Check every prime power, by trial division on the label.
    for p in range(2,min(k,d)+1):
        if d%p:
            continue
        v=1
        while d%p==0:
            d//=p
            v*=p
        if p*v>x:
            return False
    return d==1


def positive(A,w):
    require(len(w)==len(A) and all(natural(z) and z<n for n,z in zip(A,w)),
            "invalid marks")
    # A nonempty intersection exists precisely under the pairwise gcd
    # conditions. Count points in a period by inclusion and exclusion.
    slots=tuple(zip(A,w))
    L=lcm(*A)
    mass=0
    for s in range(1,len(A)+1):
        for T in combinations(slots,s):
            if all((a-b)%gcd(m,n)==0 for (m,a),(n,b) in combinations(T,2)):
                mass+=(-1)**(s-1)*(L//lcm(*(m for m,_ in T)))
    require(mass==L,"false placement")


def verify(c,*,minimum=True):
    k,x,r,p=(c[s] for s in ("k","height","depth","prime"))
    require(all(map(natural,(k,x,r,p))) and k>=5 and r<=k+1,"bad parameters")
    require(k<p<=2*k and is_prime(p) and not any(map(is_prime,range(k+1,p))),
            "wrong checking field")
    D=tuple(d for d in range(2,x+1) if available(d,x,k))
    U=frozenset(D)
    P=[]
    for A,w in c["positive"]:
        require(all(map(natural,A)) and 0<len(A)<=k and tuple(A)==tuple(sorted(set(A)))
                and set(A)<=U,"invalid support")
        S=frozenset(A)
        require(not any(T<=S or S<=T for T in P),"not an antichain")
        positive(A,w)
        P.append(S)
    tops=sorted(max(A) for A in P if len(A)==k)
    if minimum:
        require(tops and tops[0]==x,"unattained threshold or smaller emission")
    L=lcm(*D)
    n=len(D)
    loc={d:j for j,d in enumerate(D)}
    charges=tuple(L//d for d in D)
    blocked=[sum(1<<loc[d] for d in A) for A in P]
    # Group square-free increments by charge. Each generated column
    # b has at most one entry in any given row e.
    vertices=defaultdict(list)
    for count in range(min(n,k)+1):
        for J in combinations(range(n),count):
            mask=sum(1<<i for i in J)
            if any(mask&B==B for B in blocked):
                continue
            vertices[sum(charges[i] for i in J)%L].append((mask,J))
    sums=defaultdict(int)
    used=set()
    entries=0
    for a,B in c["weights"]:
        require(natural(a) and 1<=a<p and len(B)<=k,"invalid coefficient")
        b=[0]*n
        for d,t in B:
            require(natural(d) and d in U and natural(t) and 1<=t<=r and b[loc[d]]==0,
                    "invalid exponent")
            b[loc[d]]=t
        require(tuple(b) not in used,"duplicate column")
        used.add(tuple(b))
        support=sum(1<<i for i,t in enumerate(b) if t)
        charge=sum(v*t for v,t in zip(charges,b))
        for mask,J in vertices[(-charge)%L]:
            T=support|mask
            if T.bit_count()>k or any(T&B==B for B in blocked):
                continue
            e=b.copy()
            for i in J:
                e[i]+=1
            sums[tuple(e)]+=a
            entries+=1
    got={e:s%p for e,s in sums.items() if s%p}
    require(got=={(0,)*n:1},"incorrect origin vector")
    return {"size":k,"cutoff":x,"positive":len(P),"largest":tops,
            "nonzero coefficients":len(used),"checked entries":entries}


if __name__=="__main__":
    result=verify(json.loads(Path(sys.argv[1]).read_text()))
    print("PASS one vector for the entire cutoff.",result)

