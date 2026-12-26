"""Stand-alone reader for signed certificates of m(k), Python 3.10+.

This file imports no helper from the search. It uses exact densities,
trial division, Hall inequalities and equality of rational histograms.
It ignores all reported search statistics.
"""
from collections import defaultdict
from fractions import Fraction
from itertools import combinations
from math import gcd,lcm,isqrt
import json
import sys


def require(test,reason):
    if not test:
        raise ValueError(reason)


def parts(U,k):
    for j in range(1,min(k,len(U))+1):
        yield from combinations(U,j)


def covering(U,marks):
    require(all(type(d) is int and d>1 for d in U),"invalid modulus")
    require(tuple(sorted(set(U)))==tuple(U),"labels must be distinct and increasing")
    require(len(U)==len(marks) and all(type(z) is int and 0<=z<d
                                      for z,d in zip(marks,U)),"invalid mark")
    m=dict(zip(U,marks))
    density=Fraction(0)
    for T in parts(U,len(U)):
        if all((m[a]-m[b])%gcd(a,b)==0 for a,b in combinations(T,2)):
            density+=Fraction((-1)**(len(T)+1),lcm(*T))
    require(density==1,"positive witness does not cover")


def labels(x):
    def ok(d):
        for p in range(2,isqrt(x)+1):
            while d%p==0:
                d//=p
        return d==1
    return tuple(d for d in range(2,x+1) if ok(d))


def reaches(G,T):
    return len(G)<=len(T) and all(
        sum(any(g%d==0 for g in A) for d in T)>=len(A)
        for A in parts(G,len(G))
    )


def compare(U,k,blocks,records):
    require(records,"missing signed obstruction")
    live=[T for T in parts(U,k) if not any(reaches(G,T) for G in blocks)]
    residual=defaultdict(Fraction)
    mass=Fraction(0)
    for coeff,values in records:
        require(type(coeff) is str,"exact rational required")
        c=Fraction(coeff)
        require(len(values)==len(U) and all(type(x) is int and x>0 for x in values),
                "positive weights required")
        mass+=c
        w=dict(zip(U,values))
        for T in live:
            if sum(Fraction(w[d],d) for d in T).denominator==1:
                residual[tuple((d,w[d]) for d in T)]+=c
    require(mass==1,"incorrect total mass")
    require(not any(residual.values()),"uncancelled weighted pattern")
    return len(residual)


def verify(c):
    k,t,A=c["k"],c["m"],c["support"]
    require(type(k) is int and type(t) is int and k>=5 and t>1,"bad size or height")
    require(len(A)==k and max(A)==t,"wrong size or height")
    covering(A,c["marks"])
    short=[]
    for G,w in c["short"]:
        require(len(G)<k,"obstruction not short")
        covering(G,w)
        short.append(tuple(G))
    d=compare(A,k-1,(),c["deletions"])
    l=compare(labels(t-1),k,short,c["lower"])
    return d,l


if __name__=="__main__":
    with open(sys.argv[1]) as f:
        c=json.load(f)
    d,l=verify(c)
    print(f"PASS m({c['k']}) = {c['m']}. Patterns cancelled: {d} for deletions and {l} below.")

