"""Dyadic product of families of marked congruences, standard Python 3.10+.

This is the arithmetic variant proved in Algebraic.lean. It is intended
for understanding and checking the construction on small divisor ideals.
There is no array of points and no loop through possible residue vectors.
The work list merges duplicate *states*, never conflicting labels.
"""
from collections import Counter
from itertools import combinations
from math import gcd,lcm

def prime_steps(d):
    t,p=d,2
    while t>1:
        if p*p>t:
            if d!=t:
                yield d//t
            break
        if t%p==0:
            while t%p==0:
                t//=p
            yield d//p
        p+=1

def common(a,b):
    d,r=a
    e,s=b
    g=gcd(d,e,r-s)
    return g,r%g

def below(A,B):
    return all(any(d%e==0 and r%e==s for e,s in B) for d,r in A)

def tidy(A):
    # Equivalent under weak subsumption. In particular no pair of equal
    # moduli with distinct marks can be collapsed by this simplification.
    return frozenset((d,r) for d,r in A
        if not any(d!=e and d%e==0 and r%e==s for e,s in A))

def prune(F):
    # Only the order matters. Experienced users may implement inclusion
    # of the finite down-sets by bit sets instead.
    keep=set()
    for A in F:
        if any(below(B,A) for B in keep):
            continue
        keep={B for B in keep if not below(A,B)}
        keep.add(A)
    return keep

def seed(U,j):
    if not j:
        return set()
    return {frozenset(((d,0),)) for d in U if not any(e>d and e%d==0 for e in U)}

def translate(F,n):
    return {frozenset((d,(r+n)%d) for d,r in B) for B in F}

def combine(F,G,j,stats,limit=None):
    seen=set()
    todo=[]
    out=set()
    def push(B):
        A=tidy(B)
        if A not in seen:
            if limit is not None and len(seen)>=limit:
                raise RuntimeError("local test limit, no conclusion")
            seen.add(A)
            todo.append(A)
    for A in F:
        for B in G:
            push(A|B)
    stats["unions"]+=len(F)*len(G)
    while todo:
        A=todo.pop()
        by={}
        for d,r in sorted(A):
            if d in by:
                # Any one conflict suffices. One of these two must
                # descend by a prime in every legal target.
                for e in prime_steps(d):
                    for a in (by[d],r):
                        push((A-{(d,a)})|{(e,a%e)})
                        stats["descents"]+=1
                break
            by[d]=r
        else:
            if len(A)<=j:
                out.add(A)
                continue
            for a,b in combinations(A,2):
                c=common(a,b)
                if c[0]>1:
                    push((A-{a,b})|{c})
                    stats["joins"]+=1
    stats["visited"]+=len(seen)
    stats["peak"] = max(stats["peak"],len(seen))
    return prune(out)

def layers(U,j,limit=None):
    U=tuple(U)
    if min(U,default=2)<2 or j<0 or any(e not in U for d in U for e in prime_steps(d)):
        raise ValueError("use a divisor ideal of integers >1, with nonnegative budget")
    F=seed(U,j)
    stats=Counter()
    n=1
    yield n,F,dict(stats)
    for _ in range(lcm(*U).bit_length()):
        F=combine(F,translate(F,n),j,stats,limit)
        n*=2
        yield n,F,dict(stats)

def carriers(U,k):
    result={}
    for j in range(1,k+1):
        for n,F,stats in layers(U,j):
            pass
        for A in F:
            labels,residues=zip(*sorted(A))
            result.setdefault(labels,residues)
    return result

if __name__=="__main__":
    from argparse import ArgumentParser
    parser=ArgumentParser(description=__doc__)
    parser.add_argument("period",type=int)
    parser.add_argument("budget",type=int)
    args=parser.parse_args()
    U=tuple(i for i in range(2,args.period+1) if args.period%i==0)
    for n,F,s in layers(U,args.budget):
        print(f"length {n} | {len(F)} representatives | cumulative {s}")
    if F:
        print("One cover",sorted(next(iter(F))))
    else:
        print("No cover up to this budget in this pool.")
