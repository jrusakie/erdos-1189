"""Cross-check the arithmetic and the placement parts independently.
The direct comparison on every subset is for this small test only.
"""
from collections import Counter
from itertools import combinations
from functools import cache
from pathlib import Path
from math import lcm
import json
from independent import direct,holes,require
from check_slide import ranks
from binary import probe,feasible
from wide import solve,shortest

def subsets(U):
    for j in range(len(U)+1):
        yield from combinations(U,j)

def conclusion(r,k,cores):
    rows=r["rounds"]
    require(type(r["closed"]) is bool,"non-Boolean verdict")
    require(all(t["outcome"] in ("dry","short","witness") for t in rows),
            "unknown decision")
    end=[i for i,t in enumerate(rows) if t["outcome"]=="witness"]
    if r["closed"]:
        require(not end and "support" not in r and "marks" not in r,"witness on failure")
    else:
        require(bool(rows) and end==[len(rows)-1],"missing or misplaced witness")
        A=r["support"]
        require(A==rows[-1]["peak"] and A in cores and len(A)==k,"not a k-core")
        require(not holes(A,r["marks"]),"false final marks")

def trial(k,x):
    r=solve(k,x)
    U=r["pool"]
    expected=(2,3,4,6,8,9,12,16,18)+((24,) if x==24 else ())
    require((r["k"],r["x"],U)==(k,x,expected),"wrong question or pool")
    B=list(combinations(U,k))
    test=direct(lcm(*U))
    winning={S for S in subsets(U) if test(S) is not None}
    cores={S for S in winning if not any(S[:i]+S[i+1:] in winning for i in range(len(S)))}
    conclusion(r,k,cores)
    if x==24:
        empty={"pool":U,"k":k,"x":x,"rounds":[],"positive":[],"dry":[],"closed":False}
        try:
            conclusion(empty,k,cores)
        except AssertionError as e:
            require(str(e)=="missing or misplaced witness","wrong failure for empty success")
            print("DETECTED empty success without a final witness.")
        else:
            raise AssertionError("accepted empty success")
    less=cache(ranks)
    short=[]
    dry=[]
    def undecided():
        return [A for A in B if not any(less(C,A) for C in short)
                and not any(less(A,E) for E in dry)]
    for s in r["rounds"]:
        A=s["start"]
        D=s["region"]
        choices=undecided()
        require(A in choices,"starting set classified")
        if s["method"]=="digits":
            require(A==min(choices,key=lambda a:a[::-1]),"colex order")
        else:
            require(sum(A)==min(map(sum,choices)),"sum order")
        require(set(A)<=set(D)<=set(U),"bad growth")
        require(not any(less(C,D) for C in short),"blocked region")
        for E in subsets(U):
            if E!=D and len(E)>=len(D) and less(D,E):
                require(any(less(C,E) for C in short),"region not maximal")
        cheapest=min((len(S) for S in winning if set(S)<=set(D)),default=len(U)+1)
        if s["outcome"]=="dry":
            require(cheapest>k and D not in dry,"false dry region")
            dry.append(D)
        else:
            G,C=s["first"],s["peak"]
            require(len(G)==cheapest and set(G)<=set(D) and not holes(G,s["marks"]),
                    "wrong first support")
            require(less(C,G) and C in cores and not holes(C,s["raised"]),"false promotion")
            require(all(S==C or not less(S,C) for S in cores),"not a generator")
            if s["outcome"]=="short":
                require(C not in short and len(C)<k,"short size or repetition")
                short.append(C)
            else:
                require(C==r["support"] and len(C)==k and not holes(C,r["marks"]),
                        "bad answer")
    require(short==[C for C,_ in r["positive"]] and dry==r["dry"],"bad summary")
    require(all(not holes(C,w) for C,w in r["positive"]),"bad positive marks")
    require(r["closed"]==(not undecided())==(not any(len(S)==k for S in cores))==(x==23),
            "wrong verdict")
    require(probe(U,k,short,dry,Counter())==min(undecided(),key=lambda a:a[::-1],default=None),
            "final binary screen")
    less.cache_clear()
    test.release()
    print(f"PASS k={k} x={x}, {len(r['rounds'])} regions vs {len(B)} k-sets, "
          f"{1<<len(U)} independent signs. {r['stats']}")
    return r

def verify(save=None):
    results=[trial(6,x) for x in (23,24)]
    C=(2,3,4,6,12)
    require(shortest(4,C,Counter()) is None and shortest(5,C,Counter()) is not None
            and direct(12)(C) is not None,"failed distinction dry/losing")
    print("DETECTED treating a dry region at 4 as still dry at 5 or absolutely losing.")
    for U,P,N,k in [
            ((2,3,4,12),[C],[],4),
            ((2,3,4,6,8,12,16,24),[(2,3,6,12,18)],[(2,3,4,6,9,16,18)],5),
            ((2,3,4,6,8,9,12,16,24),[(2,4,8,16),(2,3,4,6,12)],[(2,3,4,5,6,8,9,12,24)],6)]:
        W=[S for S in combinations(U,k) if not any(ranks(A,S) for A in P)
           and not any(ranks(S,B) for B in N)]
        require(probe(U,k,P,N,Counter())==min(W,key=lambda a:a[::-1],default=None),
                "external-label screen")
    U=tuple(range(2,14))
    for k in (5,7):
        for req in (4,5,6):
            needs=[(True,frozenset(U[:7]),req),(False,frozenset(U[2:]),5),
                   (True,frozenset(U[1::2]),3)]
            truth=any(all(len(L.intersection(A) if red else L.difference(A))>=q
                          for red,L,q in needs) for A in combinations(U,k))
            require(truth==feasible(U,k,needs,Counter()),"digit carry or rounding")
    print("PASS external labels, odd capacities, two colours, binary carries and rounding.")
    if save:
        Path(save).write_text(json.dumps(results,indent=2)+"\n")

if __name__=="__main__":
    import sys
    verify(sys.argv[1] if len(sys.argv)>1 else None)
