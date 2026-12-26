"""Signed arithmetic certificates of the exact minimum. Python 3.10+.

The input for the certificate builder consists only of positive witnesses:
a proposed minimizer and some shorter covers. No conclusion of the
proposal routine is trusted. Use check_patterns.py to replay the result.
A bounded trial may be inconclusive. The two complete depths are k and k+1.
"""
from argparse import ArgumentParser
from fractions import Fraction as Q
from itertools import combinations, product
from math import lcm
import json
from adaptive import pool
from direct import dispatch, evaluate


def alphabet(U, k, allowed, r):
    # SparseAlphabet.same_span: change weights only on allowed faces.
    for j in range(min(k,len(U))+1):
        for D in combinations(U,j):
            if allowed(D):
                for f in product(range(2,r+2), repeat=j):
                    a=dict(zip(D,f))
                    yield tuple(a.get(d,1) for d in U)


def patterns(U, k, allowed, a):
    """Meet two half-sums modulo L. Never generate a period of points."""
    L=lcm(*U)
    def partial(start, end):
        C=[(0,())]
        for j in range(start,end):
            v=a[j]*(L//U[j])
            C.extend([((s+v)%L,T+((U[j],a[j]),)) for s,T in C if len(T)<k])
        return C
    left={}
    for s,T in partial(0,len(U)//2):
        left.setdefault(s,[]).append(T)
    for t,V in partial(len(U)//2,len(U)):
        for T in left.get((-t)%L,()):
            if (T or V) and len(T)+len(V)<=k and allowed(tuple(d for d,_ in T+V)):
                yield T+V


def subtract(x, y, scale):
    for i,c in y.items():
        z=x.get(i,0)-scale*c
        if z:
            x[i]=z
        else:
            x.pop(i,None)


def order(b):
    return (len(b),b)


def eliminate(U,k,allowed,r):
    """Return one signed obstruction or the dual prices at this depth."""
    pivots={}
    one=Q(1)
    count=0
    for a in alphabet(U,k,allowed,r):
        count+=1
        b={t:-one for t in patterns(U,k,allowed,a)}
        b[()]=one
        history={a:one}
        while b:
            p=max(b,key=order)
            if p==():
                gamma=[(str(c/b[()]),v) for v,c in sorted(history.items())]
                return gamma,None,dict(depth=r,visited=count,rank=len(pivots)+1)
            if p not in pivots:
                pivots[p]=(b,history)
                break
            col,h=pivots[p]
            scale=b[p]/col[p]
            subtract(b,col,scale)
            subtract(history,h,scale)
    prices={():one}
    for p in sorted(pivots,key=order):
        col,_=pivots[p]
        prices[p]=-sum((c*prices.get(t,0) for t,c in col.items() if t!=p),Q(0))/col[p]
    del prices[()]
    return None,prices,dict(depth=r,visited=count,rank=len(pivots))


class Free:
    def __init__(self,blocks=()):
        self.blocks=blocks
        self.saved={}
    def __call__(self,T):
        if T not in self.saved:
            self.saved[T]=all(dispatch(G,T)[0] is None for G in self.blocks if len(G)<=len(T))
        return self.saved[T]


def certify(row,limit=None):
    if row is None or row.get("m") is None:
        raise ValueError("the proposal must include a covering set")
    k,t=row["k"],row["m"]
    cert={s:row[s] for s in ("k","m","support","marks","short")}
    cert["stats"]={}
    for key,U,j,blocks in (("deletions",tuple(row["support"]),k-1,()),
                           ("lower",pool(t-1),k,tuple(tuple(c) for c,_ in row["short"]))):
        allow=Free(blocks)
        rmax=j+1 if limit is None else min(limit,j+1)
        if rmax<0:
            raise ValueError("negative depth")
        for r in range(rmax+1):
            signs,_,stats=eliminate(U,j,allow,r)
            if signs:
                break
        cert[key]=signs
        cert["stats"][key]=stats|{"labels":U,"inconclusive":signs is None}
    return cert


if __name__=="__main__":
    cli=ArgumentParser(description=__doc__)
    cli.add_argument("k",type=int)
    cli.add_argument("--depth",type=int,help="stop at the specified depth, even if inconclusive")
    args=cli.parse_args()
    res=certify(evaluate(args.k),args.depth)
    print(json.dumps(res,indent=2))
    if not res["deletions"] or not res["lower"]:
        raise SystemExit("Inconclusive trial. No minimum certified.")

