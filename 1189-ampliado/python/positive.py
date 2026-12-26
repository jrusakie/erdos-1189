"""Short positive certificates for a single threshold. Python 3.10+.

This independent implementation of the rule in Erdos1189.Transport.report
uses inclusion pruning, Hall pruning at the end of each pass, and
memoization of failed transfers. Rebuild the regions from the learned
certificates after each success. No negative family is required as input.
"""
from argparse import ArgumentParser
from collections import Counter
from itertools import combinations
import json
from adaptive import pool
from slide import matching
from scalar import Numeric,shortest

def children(C,D):
    # If C cannot match now, it cannot match into any subset either.
    if matching(C,D) is None:
        yield D
        return
    for m in range(1,len(C)+1):
        for T in combinations(C,m):
            J=tuple(d for d in D if any(t%d==0 for t in T))
            if len(J)<m:
                raise ArithmeticError("failed Hall test after a successful matching")
            R=tuple(d for d in D if d not in J)
            for E in combinations(J,m-1):
                yield tuple(sorted(R+E))

def regions(U,P,minimum=0):
    tops={U}
    for C in sorted(P,key=lambda s:(len(s),s),reverse=True):
        new={A for D in tops for A in children(C,D) if len(A)>=minimum}
        keep=[]
        for A in sorted(new,key=lambda a:(-len(a),a)):
            if not any(set(A)<=set(B) for B in keep):
                keep.append(A)
        tops=set(keep)
    return tops

def maxima(U,P,minimum=0):
    keep=[]
    for A in sorted(regions(U,P,minimum),key=lambda a:(-len(a),sum(a),a)):
        if not any(matching(A,B) is not None for B in keep):
            keep.append(A)
    return tuple(sorted(keep,key=lambda a:(len(a),a)))

def query(k,x,U=None):
    if k<=0 or x<0:
        raise ValueError("use k>=1, x>=0")
    U=pool(x) if U is None else tuple(sorted(U))
    if len(set(U))!=len(U) or any(not 2<=d<=x for d in U):
        raise ValueError("invalid pool")
    P={}
    failed=set()
    stats=Counter()
    checks=Numeric(k,x)
    log=[]
    while True:
        candidates=maxima(U,P,k)
        stats["passes"]+=1
        stats["eligible regions"]+=len(candidates)
        for D in candidates:
            if D in failed:
                continue
            stats["regions tested"]+=1
            r=shortest(k,D,stats)
            if r is None:
                failed.add(D)
                log.append({"region":D,"outcome":"dry"})
                continue
            B,w=r
            checks.known[B]=w
            C=checks.promote(B)
            if C in P or len(B)!=len(C):
                raise ArithmeticError("invalid refinement")
            log.append({"region":D,"outcome":"found" if len(C)==k else "short",
                        "first":B,"marks":w,"peak":C,"raised":checks.marks(C)})
            if len(C)==k:
                result={"closed":False,"support":C,"marks":checks.marks(C)}
            else:
                P[C]=checks.marks(C)
            break
        else:
            result={"closed":True}
            break
        if len(C)==k:
            break
    stats.update(checks.stats)
    return {"k":k,"x":x,"pool":U,**result,"positive":list(P.items()),"trace":log,
            "stats":dict(stats)}

def hunt(k):
    if k<0:
        raise ValueError("use a natural number")
    if k<5:
        return None
    tested={}
    def test(x):
        if x not in tested:
            tested[x]=query(k,x)
        return not tested[x]["closed"]
    lo=hi=k+1
    for _ in range(k+1):
        if test(hi):
            break
        hi*=2
    else:
        raise ArithmeticError("proved maximum exceeded")
    while lo<hi:
        m=(lo+hi)//2
        if test(m):
            hi=m
        else:
            lo=m+1
    if not test(lo) or test(lo-1):
        raise ArithmeticError("inconsistent boundary")
    r=tested[lo]
    return {"k":k,"m":lo,"support":r["support"],"marks":r["marks"],
            "short":tested[lo-1]["positive"],"queries":{x:v["stats"] for x,v in tested.items()}}

def prove(k,x):
    if k<5:
        raise ValueError("use an admissible size, k>=5")
    if x<k+1:
        return None
    r=query(k,x)
    if r["closed"]:
        return None
    t=query(k,x-1)
    if not t["closed"]:
        return None
    return {"k":k,"m":x,"support":r["support"],"marks":r["marks"],"short":t["positive"]}

if __name__=="__main__":
    cli=ArgumentParser(description=__doc__)
    cli.add_argument("k",type=int)
    cli.add_argument("x",type=int,nargs="?",help="omit to compute the minimum")
    cli.add_argument("--pair",action="store_true",help="test the two consecutive heights")
    cli.add_argument("--json",action="store_true")
    args=cli.parse_args()
    if args.pair and args.x is None:
        cli.error("--pair needs x")
    o=hunt(args.k) if args.x is None else prove(args.k,args.x) if args.pair else query(args.k,args.x)
    if args.json:
        print(json.dumps(o,indent=2))
    elif args.x is None:
        if o is None:
            print("No irreducible covering set of that size.")
        else:
            print(f"m({args.k}) = {o['m']}")
            print("Irreducible witness",o["support"],o["marks"])
            print("Short certificates",o["short"])
            print("Thresholds queried",*o["queries"])
    elif args.pair:
        print(f"m({args.k}) {'=' if o else '!='} {args.x}")
        if o:
            print("Irreducible witness",o["support"],o["marks"])
            print("Short certificates",o["short"])
    else:
        print(f"m({args.k}) {'>' if o['closed'] else '<='} {args.x}")
        print(o["stats"])
        print("Short certificates",o["positive"])
        if not o["closed"]:
            print("Irreducible witness",o["support"],o["marks"])
