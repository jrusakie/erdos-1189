"""Independent check of two modular exclusion vectors (Python 3.10+).

No call to the producer, matching algorithm, search over marks, or
enumeration of families of size k. In place of label type counts, this
reader tracks a small transversal matroid for each supplied short cover.
"""
from collections import defaultdict
from math import isqrt,lcm
from pathlib import Path
import json
import sys


def require(q,why):
    if not q:
        raise ValueError(why)


def nat(x):
    return type(x) is int and x>=0


def prime(n):
    return n>1 and all(n%d for d in range(2,isqrt(n)+1))


def ground(k,x):
    # Independent implementation. For each prime power, remove every
    # multiple if there are too few of them. Repeat until stable.
    S=set(range(2,x+1))
    while True:
        before=len(S)
        for p in range(2,x+1):
            if prime(p):
                Q=p
                while Q<=x:
                    T={d for d in S if d%Q==0}
                    if p>k or len(T)<p:
                        S-=T
                    Q*=p
        if before==len(S):
            return tuple(sorted(S))


def covered(A,a):
    require(all(nat(x) and x>=2 for x in A) and tuple(sorted(set(A)))==tuple(A),
            "invalid positive support")
    require(len(A)==len(a) and all(nat(y) and y<x for x,y in zip(A,a)),"invalid mark")
    # Positive checks here use one period. The program verifier below
    # in verify_tape.py uses a different, period-free representation.
    require(all(any(z%x==y for x,y in zip(A,a)) for z in range(lcm(*A))),
            "false placement")


def add_basis(space,v,p):
    # Leftmost pivot, arbitrary linear combinations of suffix vectors.
    for i,x in enumerate(v):
        if not x:
            continue
        if i not in space:
            inv=pow(x,-1,p)
            space[i]=tuple(a*inv%p for a in v)
            return
        v=tuple((a-x*b)%p for a,b in zip(v,space[i]))


def append_label(state,blocks,d):
    updated=[]
    for old,G in zip(state,blocks):
        new=set(old)
        for i,g in enumerate(G):
            if g%d==0:
                new.update(T|(1<<i) for T in old)
        if (1<<len(G))-1 in new:
            return None
        updated.append(frozenset(new))
    return tuple(updated)


def check(U,k,p,r,w,blocks,part):
    require(w,"missing "+part)
    labels=set(U)
    L=lcm(*U)
    bases={}
    for c,key in w:
        require(nat(c) and 0<c<p,"bad price")
        b={}
        for d,j in key:
            require(nat(d) and d in labels and nat(j) and 0<j<=r and d not in b,
                    "bad index")
            b[d]=j
        z=tuple(b.get(i,0) for i in U)
        require(z not in bases and len(b)<=k,"repeated or oversized price")
        bases[z]=c
    empty=tuple(frozenset({0}) for G in blocks)
    data={(0,0,empty):{0:tuple([p-1]+list(bases.values()))}}
    maxrank=0
    for i,d in enumerate(U):
        step=L//d
        layer=defaultdict(dict)
        for (total,charge,state),V in data.items():
            for a in range(r+2):
                count=total+int(a>0)
                if count>k:
                    continue
                new=append_label(state,blocks,d) if a else state
                if new is None:
                    continue
                s=(count,(charge+a*step)%L,new)
                mask=[int(a==0)]+[int(t[i]<=a<=t[i]+1) for t in bases]
                for v in V.values():
                    y=tuple(m*z for m,z in zip(mask,v))
                    if any(y):
                        add_basis(layer[s],y,p)
                        maxrank=max(maxrank,len(layer[s]))
        data=layer
    require(all(sum(v)%p==0 for (s,y,h),V in data.items() if not y for v in V.values()),
            part+" equations fail")
    return {"labels":U,"prices":len(w),"maximum dimension":maxrank}


def verify_pair(c):
    k,t,A=c["k"],c["m"],c["support"]
    p,r=c["prime"],c["depth"]
    require(nat(k) and k>=5 and nat(t) and t>=k+1 and nat(r) and r<=k+1,
            "invalid parameters")
    require(nat(p) and k<p<=2*k and prime(p) and not any(prime(i) for i in range(k+1,p)),
            "wrong checking field")
    covered(A,c["marks"])
    require(len(A)==k and max(A)==t,"wrong size or height")
    require(all(i in ground(k,t) for i in A),"invalid candidate")
    blocks=[]
    for G,a in c["short"]:
        require(len(G)<k,"not a short witness")
        covered(G,a)
        blocks.append(G)
    return {"k":k,"m":t,
            "deletions":check(tuple(A),k-1,p,r,c["deletions"],(),"deletion"),
            "lower":check(ground(k,t-1),k,p,r,c["lower"],blocks,"lower")}


if __name__=="__main__":
    print("PASS independent matching check.",verify_pair(json.loads(Path(sys.argv[1]).read_text())))
