"""Divisor matching formula for Erdos 1189 (Python 3.10+, standard library).

Obtain one basis at a height. The component calculation below the basis
only uses divisibility and cardinalities. Optional spectra and maximizing
rational sums for every degree in the box. Exact integer arithmetic.
"""
from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction
from itertools import combinations
from math import lcm
import json
from positive import regions,maxima
from scalar import Numeric,shortest,sieve
from slide import boxes,matching,initial

def divisors(G,U):
    return tuple(d for d in U if any(g%d==0 for g in G))

def greedy(G,D):
    """Minimum sorted image, with an injection. No residues are tested."""
    A=D
    route=matching(G,D)
    if route is None:
        return None
    for d in reversed(D):
        if d not in route.values():
            A=tuple(t for t in A if t!=d)
            continue
        B=tuple(t for t in A if t!=d)
        candidate=matching(G,B)
        if candidate is not None:
            A,route=B,candidate
    if len(A)!=len(G) or set(A)!=set(route.values()):
        raise ArithmeticError("non-minimal matching")
    return A,tuple(route[g] for g in G)

def bottleneck(G,D):
    """Direct order-statistic version for small independent checks."""
    score=0
    tight=None
    for j in range(1,len(G)+1):
        for T in combinations(G,j):
            J=divisors(T,D)
            if len(J)<j:
                return None
            if J[j-1]>score:
                score,tight=J[j-1],T
    return score,tight

def mass(A):
    return sum((Fraction(1,d) for d in A),Fraction())

def project(G,marks,route):
    if len(set(route))!=len(G) or not all(g%d==0 for g,d in zip(G,route)):
        raise ArithmeticError("bad divisor route")
    rows=sorted((d,a%d) for d,a in zip(route,marks))
    return tuple(a for d,a in rows)

def components(F,x,j,trim=False):
    """Work inside the possible targets of G. They include every image.
    A smaller generator which cannot reach this pool can be skipped.
    """
    P=tuple(C for C in F if len(C)<j)
    for G in sorted(C for C in F if len(C)==j):
        U=divisors(G,range(2,x+1))
        short=[C for C in P if matching(C,U) is not None]
        sets=(maxima if trim else regions)(U,short,j)
        for D in sorted(sets):
            result=greedy(G,D)
            if result is None:continue
            A,route=result
            yield G,D,A,route

def describe(F,x,j,detail=False):
    seen=set()
    best=None
    rich=None
    count=0
    cells=[]
    for G,D,A,route in components(F,x,j):
        count+=1
        data=dict(generator=G,region=D,minimum=A,marks=project(G,F[G],route),route=route)
        score=A[-1]
        seen.update(d for d in D if d>=score)
        if best is None or score<best['minimum'][-1]:best=data
        if rich is None or mass(A)>mass(rich['minimum']):rich=data
        if detail:cells.append(data)
    if not count:return None
    result=dict(degree=j,components=count,heights=sorted(seen),first=min(seen),
                last=max(seen),least=best,richest=rich,reciprocal=str(mass(rich['minimum'])))
    if detail:result['images']=cells
    return result

class Oracle(Numeric):
    """Restriction to the maximal eligible windows is safe even on lifts."""
    def __init__(self,k,x,windows):
        super().__init__(k,x)
        self.windows=windows
        self.memo={}
        self.dry=set()

    def one(self,D):
        key=sieve(D,self.k)
        if key not in self.memo:
            if len(key)<5 or any(set(key)<=set(E) for E in self.dry):return None
            self.memo[key]=shortest(self.k,key,self.stats)
            if self.memo[key] is None:self.dry.add(key)
            else:
                A,w=self.memo[key]
                self.known[A]=w
        return self.memo[key]

    def marks(self,A):
        if A not in self.known:
            self.stats["placement checks"]+=1
            self.known[A]=None
            for W in self.windows:
                D=tuple(d for d in A if d in W)
                z=self.one(D)
                if z is None:continue
                B,w=z
                table=dict(zip(B,w))
                self.known[A]=tuple(table.get(d,0) for d in A)
                break
        return self.known[A]

def learn(k,x,stats,whole=False):
    windows=tuple(boxes(k,x,whole))
    oracle=Oracle(k,x,windows)
    P={}
    # A window which has been exhausted stays exhausted under adding
    # positive certificates. Any remaining basis element is itself in
    # a window, is free there, and leads to a maximal free region.
    for U in windows:
        while True:
            eligible=maxima(U,(C for C in P if matching(C,U) is not None),5)
            stats["eligible regions"]+=len(eligible)
            for D in eligible:
                z=oracle.one(D)
                if z is None:continue
                A,w=z
                C=oracle.promote(A)
                if C in P or len(A)!=len(C) or matching(C,D) is None:
                    raise ArithmeticError("failed promotion")
                P[C]=oracle.marks(C)
                stats["generators"]+=1
                break
            else:
                break
    stats["windows"]+=len(windows)
    stats.update(oracle.stats)
    return P

def box(k,x,method='learn',detail=False,whole=False):
    if k<0 or x<0:raise ValueError("use natural numbers")
    stats=Counter()
    if method not in ('learn','pivot'):raise ValueError("unknown construction")
    F=(learn if method=='learn' else initial)(k,x,stats,whole)
    result={j:describe(F,x,j,detail) for j in sorted({len(G) for G in F})}
    if not all(result.values()):raise ArithmeticError("empty represented degree")
    return dict(cap=k,height=x,basis=sorted(F.items()),slices=result,stats=dict(stats))

def minimax(k,method='learn',detail=False,whole=False):
    if k<0:raise ValueError("use a natural number")
    if k<5:return None
    x=k+1
    for _ in range(k+1):
        res=box(k,x,method,detail,whole)
        if k in res['slices']:
            return res|{'m':res['slices'][k]['first']}
        x*=2
    raise ArithmeticError("broken bound")

if __name__=="__main__":
    p=ArgumentParser(description=__doc__)
    p.add_argument('k',type=int)
    p.add_argument('--height',type=int,help='one box, including all smaller degrees')
    p.add_argument('--method',choices=('learn','pivot'),default='learn')
    p.add_argument('--detail',action='store_true')
    p.add_argument('--whole',action='store_true',help='use the full pool, usually slower')
    a=p.parse_args()
    args=(a.method,a.detail,a.whole)
    data=minimax(a.k,*args) if a.height is None else box(a.k,a.height,*args)
    print(json.dumps(data,indent=2))
