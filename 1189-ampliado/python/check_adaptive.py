"""Independent check of all *steps* of the two-sided example.
In this test only, compare each arithmetic probe to all 6-subsets by Hall.
"""
from collections import Counter
from itertools import combinations
from math import lcm
import json
from pathlib import Path
from adaptive import certificates, relevant
from check_slide import ranks
from independent import classify, direct, holes, require


def check_run(k,x):
    r=certificates(k,x)
    U=r["pool"]
    B=tuple(combinations(U,k))
    test=direct(lcm(*U))
    short=set()
    negative=set()
    unanswered=list(B)
    for probe in r["rounds"]:
        A,how=probe[:2]
        require(A in unanswered,"queried a known set")
        require(sum(A)==min(map(sum,unanswered)),"query not extreme")
        if how=="wall":
            require(test(A) is None,"false loss")
            for E in B:
                if E!=A and ranks(A,E):
                    require(test(E) is not None,"negative not maximal")
            require(A not in negative,"wall repeated")
            negative.add(A)
            unanswered=[S for S in unanswered if not ranks(S,A)]
        else:
            C=probe[2]
            require(ranks(C,A),"failed promotion")
            require(classify(C,test) is not None,"failed positive")
            if how=="short":
                require(C not in short and len(C)<k,"short repeated or too large")
                require(not holes(C,dict(r["positive"])[C]),"bad short marks")
                short.add(C)
                unanswered=[S for S in unanswered if not ranks(C,S)]
            else:
                require(C==r["support"] and len(C)==k and not holes(C,r["marks"]),
                        "bad answer")
    require(short==set(dict(r["positive"])) and negative==set(r["negative"]),"wrong summary")
    require(r["closed"]==(not unanswered),"false stopping condition")
    require(r["closed"]==(x<24),"wrong side of bracket")
    test.release()
    print(f"PASS two-sided threshold k={k} x={x}, {len(r['rounds'])} extreme queries "
          f"against {len(B)} possible supports. {r['stats']['transfers']} mark transfers.")
    return r


def verify(save=None):
    k=6
    neg=check_run(k,23)
    pos=check_run(k,24)
    U=neg["pool"]
    # One short covering set and one noncovering set resolve the entire pool.
    C=(2,3,4,6,12)
    D=tuple(d for d in U if d!=12)
    test=direct(lcm(*U))
    require(test(C) is not None and test(D) is None,"wrong signs on compressed pair")
    require(all(ranks(C,S) or ranks(S,D) for S in combinations(U,k)),"failed compressed pair")
    stats=Counter()
    require(relevant(U,k,[C],[D],stats) is None,"rank diagram did not close")
    for P,N,name in (([],[D],"positive"),([C],[],"negative")):
        A=relevant(U,k,P,N,Counter())
        require(A is not None and not any(ranks(B,A) for B in P)
                and not any(ranks(A,E) for E in N),"wrong incomplete certificate")
        print(f"DETECTED missing {name} cone at {A}")
    test.release()
    print("PASS one short cover + one noncover suffice at 23. Stats",dict(stats))
    if save:
        Path(save).write_text(json.dumps({"negative":neg,"positive":pos,
            "compressed":{"P":[C],"N":[D]}},indent=2)+"\n")

if __name__=="__main__":
    import sys
    verify(sys.argv[1] if len(sys.argv)>1 else None)

