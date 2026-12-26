"""Evaluate the minimum via one free optimum per round (Python 3.10+).

Use scalar.py for transfers. On a conflict branch only on the image of
one injection. This evaluator needs neither the degree-k generators nor
the whole set of endpoints. The choice of tied optima is immaterial.
"""
from argparse import ArgumentParser
from collections import Counter
import json
from adaptive import pool,without
from scalar import Numeric,shortest

def dispatch(G,D):
    """Return (injection,None) or (None,deficient subset), as in Augment.lean."""
    f={}
    for a in sorted(G,reverse=True):
        alt={a:f}
        free=sorted(set(D)-set(f.values()))
        while True:
            out=next(((u,d) for u in sorted(alt) for d in free if u%d==0),None)
            if out is not None:
                u,d=out
                f=alt[u]|{u:d}
                break
            old=sorted(set(f)-set(alt))
            via=next(((u,b) for u in sorted(alt) for b in old if u%f[b]==0),None)
            if via is None:
                return None,tuple(sorted(alt))
            u,b=via
            g=alt[u]|{u:f[b]}
            del g[b]
            alt[b]=g
    return f,None

def priority(r):
    A,_=r
    return (A[-1],len(A),A)

class Tables:
    def __init__(self,k):
        self.k=k
        self.stats=Counter()
        self.batch={}
        self.offered={}
    def first(self,D):
        if D not in self.batch:
            self.stats["degree requests"]+=1
            self.batch[D]=shortest(self.k,D,self.stats)
        return self.batch[D]
    def optimum(self,D):
        # The first nonempty prefix suffices. Smaller ones cannot cover.
        if D not in self.offered:
            self.stats["new pools"]+=1
            v=None
            for n in range(5,len(D)+1):
                v=self.first(D[:n])
                if v is not None:
                    break
            self.offered[D]=v
        return self.offered[D]

    def survey(self,U,P):
        P=sorted(P,key=lambda C:(len(C),C))
        done={}
        todo=[(U,None)]
        while todo:
            D,children=todo.pop()
            if D in done:
                continue
            if children is not None:
                done[D]=min((done[c] for c in children if done[c] is not None),
                            default=None,key=priority)
                continue
            self.stats["cut nodes"]+=1
            v=self.optimum(D)
            if v is None:
                done[D]=None
                continue
            A,_=v
            for C in P:
                self.stats["routing tests"]+=1
                f,_=dispatch(C,A)
                if f is not None:
                    self.stats["branched nodes"]+=1
                    L=tuple(without(D,d) for d in sorted(f.values()))
                    todo.append((D,L))
                    todo.extend((c,None) for c in reversed(L))
                    break
            else:
                done[D]=v
        return done[U]

def assess(k,x):
    if k<0 or x<0:
        raise ValueError("use natural numbers")
    U=pool(x)
    tab=Tables(k)
    P={}
    checks=Numeric(k,x)
    log=[]
    while True:
        r=tab.survey(U,P)
        if r is None:
            out={"m":None}
            break
        A,w=r
        if len(A)==k:
            out={"m":max(A),"support":A,"marks":w}
            break
        checks.known[A]=w
        C=checks.promote(A)
        if C in P or len(A)!=len(C) or dispatch(C,A)[0] is None:
            raise ArithmeticError("invalid short obstruction")
        P[C]=checks.marks(C)
        log.append({"least":A,"marks":w,"learned":C})
    tab.stats.update(checks.stats)
    return {"k":k,"box":x,**out,"short":list(P.items()),"rounds":len(P)+1,
            "trace":log,"stats":dict(tab.stats)}

def evaluate(k):
    if k<0:
        raise ValueError("use a natural number")
    if k<5:
        return None
    x=k+1
    trace=[]
    for _ in range(k+1):
        r=assess(k,x)
        trace.append((x,r["m"],r["rounds"]))
        if r["m"] is not None:
            return r|{"boxes":trace}
        x*=2
    raise ArithmeticError("proved maximum exceeded")

if __name__=="__main__":
    cli=ArgumentParser(description=__doc__)
    cli.add_argument("k",type=int)
    cli.add_argument("x",type=int,nargs="?",help="optional height ceiling")
    cli.add_argument("--json",action="store_true")
    args=cli.parse_args()
    o=evaluate(args.k) if args.x is None else assess(args.k,args.x)
    if args.json:
        print(json.dumps(o,indent=2))
    elif o is None or args.k<5:
        print("No irreducible covering set of that size.")
    else:
        if o["m"] is None:
            print("No solution up to",args.x)
        else:
            print(f"m({args.k}) = {o['m']}")
            print("Irreducible witness",o["support"],o["marks"])
        print("Short certificates",o["short"])
        print("Rounds in the last box",o["rounds"])
        print("Statistics in the last box",o["stats"])
