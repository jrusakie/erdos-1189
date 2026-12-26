"""Extremal-region queries for threshold k at height x.

No list of the irreducible supports and no negative or positive catalogue
is input. An independent checker for the supplied examples is in check_wide.py.
"""
from argparse import ArgumentParser
from collections import Counter
import json
from math import lcm
from adaptive import Witnesses,pool,relevant,shrink
from binary import probe as binary_probe
from slide import matching
from rule import Transfer,parameters

def region(U,P,A):
    D=A
    for d in U:   # sorted, so this is the least admissible insertion
        if d in D:
            continue
        E=tuple(sorted(D+(d,)))
        if not any(matching(C,E) is not None for C in P):
            D=E
        # A refused insertion stays blocked at every superset.
    return D

def shortest(k,D,stats):
    B=shrink(D)
    if len(B)<5:
        return None
    t=Transfer(lcm(*B),B,k)
    stats["capped transfers"]+=1
    marks=t.generate(*parameters(k))
    if not marks:
        return None
    s=min(marks,key=lambda b:(b.bit_count(),t.labels(b)))
    return t.labels(s),t.decode(s,marks[s])

def solve(k,x,method="auto",U=None):
    if k<1 or x<0 or method not in ("auto","digits","rank"):
        raise ValueError("use k>=1, x>=0 and auto, rank or digits")
    U=pool(x) if U is None else tuple(sorted(U))
    if len(U)!=len(set(U)) or any(not 2<=a<=x for a in U):
        raise ValueError("input is not a pool of distinct admissible labels")
    P,N={},[]
    checks=Witnesses(k,x)
    log=[]
    stats=Counter()
    while True:
        stats["rounds"]+=1
        b=sum(map(len,P))+sum(len(set(U)-set(D)) for D in N)
        compact=b+(1<<(len(P)+len(N)))<=len(U)
        digits=method=="digits" or (method=="auto" and compact)
        find=binary_probe if digits else relevant
        A=find(U,k,P,N,stats)
        if A is None:
            result={"closed":True}
            break
        D=region(U,P,A)
        choice=shortest(k,D,stats)
        record={"method":"digits" if digits else "rank","start":A,"region":D}
        if choice is None:
            if D in N:
                raise ArithmeticError("repeated dry region")
            N.append(D)
            log.append(record|{"outcome":"dry"})
            continue
        B,w=choice
        checks.known[B]=w
        C=checks.promote(B)
        if len(B)!=len(C):
            raise ArithmeticError("a shorter cover escaped the capped transfer")
        record.update(first=B,marks=w,peak=C,raised=checks.marks(C))
        if len(C)==k:
            log.append(record|{"outcome":"witness"})
            result={"closed":False,"support":C,"marks":checks.marks(C)}
            break
        if C in P:
            raise ArithmeticError("repeated short generator")
        P[C]=checks.marks(C)
        log.append(record|{"outcome":"short"})
    stats.update(checks.stats)
    return {"k":k,"x":x,"pool":U,**result,"positive":list(P.items()),"dry":N,
            "rounds":log,"stats":dict(stats)}

if __name__=="__main__":
    cli=ArgumentParser(description=__doc__)
    cli.add_argument("k",type=int)
    cli.add_argument("x",type=int)
    cli.add_argument("--method",choices=("auto","rank","digits"),default="auto")
    cli.add_argument("--json",action="store_true")
    args=cli.parse_args()
    o=solve(args.k,args.x,args.method)
    if args.json:
        print(json.dumps(o,indent=2))
    else:
        print(f"m({args.k}) {'>' if o['closed'] else '<='} {args.x}")
        if not o["closed"]:
            print("Moduli",*o["support"])
            print("Marks ",*o["marks"])
        print(len(o["positive"]),"short generators and",len(o["dry"]),"dry regions.")
        print(o["stats"])
        print("Use --json for matching data and the individual queries.")
