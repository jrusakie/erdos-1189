"""An all-subsets test for small positive certificates and the pruning bug.

The pair JSON is read as data. The check of irreducibility uses an
independent search over a period, and all Hall inequalities are tested
directly. This is intentionally a small cross-check, not the general solver.
"""
from functools import cache
from itertools import combinations
import json
from pathlib import Path
from math import lcm
from independent import classify,direct,holes,require
from check_slide import ranks
from positive import maxima,prove,regions

def subsets(U):
    for j in range(len(U)+1):
        yield from combinations(U,j)

def check_tops(U,P):
    rel=cache(ranks)
    free={A for A in subsets(U) if all(not rel(C,A) for C in P)}
    # Inclusion tops can be checked by one insertion.
    top={A for A in free if all(tuple(sorted(A+(d,))) not in free for d in U if d not in A)}
    expect={A for A in top if not any(A!=B and rel(A,B) for B in top)}
    require(regions(U,P)==top,"cofinality for inclusion")
    require(set(maxima(U,P))==expect,"divisibility maxima")
    rel.cache_clear()
    return expect

def validate(r):
    k,x=r["k"],r["m"]
    require((k,x)==(6,24),"this independent example is for the 6,24 bracket")
    U=(2,3,4,6,8,9,12,16,18)
    A=tuple(r["support"])
    require(len(A)==k and max(A)==x and not holes(A,r["marks"]),"bad first side")
    top=direct(lcm(*A))
    require(classify(A,top) is not None,"failed independent fresh deletions")
    top.release()
    P=[]
    for T,a in r["short"]:
        C=tuple(T)
        require(len(C)<k and not holes(C,a),"false short evidence")
        P.append(C)
    N=direct(lcm(*U))
    for D in check_tops(U,P):
        if len(D)<k:
            continue
        require(not any(N(B) is not None for j in range(1,k+1) for B in combinations(D,j)),
                "one final region is not dry")
    N.release()

def verify(save=None):
    r=json.loads(json.dumps(prove(6,24)))
    validate(r)
    print("PASS independent pair",r)
    for fake,message in ((r|{"short":[]},"one final region is not dry"),
                         (r|{"marks":[0]*6},"bad first side")):
        try:
            validate(fake)
        except AssertionError as e:
            require(str(e)==message,"unrelated failure")
            print("DETECTED",message)
        else:
            raise AssertionError("incorrect pair accepted")
    U=(2,3,4,6,8,9,12,18,24,36)
    T=(2,3,4,6,12)
    C=(2,4,6,8,12,24)
    test=direct(72)
    require(classify(T,test) and classify(C,test),"bad positive certificates")
    after5,=check_tops(U,[T])
    after6,=check_tops(after5,[C])
    good=check_tops(U,[T,C])
    require(len(good)==2 and after6 in good,"missing region")
    W=(2,3,4,8,9,18,24,36)
    require(classify(W,test) and W in set(subsets(after5)) and
            not any(classify(A,test) for A in combinations(after6,8)),
            "mutation does not separate")
    require(any(classify(A,test) for D in good for A in combinations(D,8)),
            "correct method lost a size")
    test.release()
    print("DETECTED premature pruning. Keeping only",after5,"then",after6,"lost degree 8.")
    print("PASS actual maxima after both conditions",sorted(good))
    if save:
        Path(save).write_text(json.dumps(r,indent=2)+"\n")

if __name__=="__main__":
    import sys
    verify(sys.argv[1] if len(sys.argv)>1 else None)
