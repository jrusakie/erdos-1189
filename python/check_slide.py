"""Independent finite checks of the matching basis and the loss certificates."""
from copy import deepcopy
from itertools import combinations
from math import lcm
import json
from pathlib import Path
from independent import classify, direct, enumerate_small, holes, require
from slide import matching, solve

def ranks(A,B):
    # All Hall inequalities, without the cancellation or augmenting-path code.
    for j in range(len(A),0,-1):
        for T in combinations(A,j):
            if sum(any(a%b==0 for a in T) for b in B)<j:
                return False
    return True

def intrinsic(k,x,individual):
    R={A for j,fam in individual.items() if j<=k for A in fam if max(A)<=x}
    ans=set()
    for A in R:
        dominated=False
        for B in R:
            if len(B)>len(A) or B==A:
                continue
            h=ranks(B,A)
            require(h==(matching(B,A) is not None),"Hall/path disagreement")
            if h:
                dominated=True
        if not dominated:
            ans.add(A)
    return ans

def valid(C,k,x):
    tables={tuple(A):r for A,r in C["basis"]}
    for A,r in tables.items():
        require(len(A)<=k and max(A)<=x and not holes(A,r),"invalid basis witness")
        N=lcm(*A)
        tester=direct(N)
        require(classify(A,tester) is not None,"failed fresh deletion")
        tester.release()
    tips={tuple(tip["terms"]):tip for tip in C["tips"]}
    require(tips and tips.keys()=={A for A in tables if len(A)==k},"missing peak")
    for A,tip in tips.items():
        require(max(A)==x and not holes(A,tip["marks"]),"false endpoint")
        free={i for i in range(2,x) if x%i==0 and i not in A}
        require({w["free"] for w in tip["blocks"]}==free,"unblocked divisor")
        for w in tip["blocks"]:
            d,q=w["free"],w["slot"]
            S=tuple(w["shorter"])
            g=w["route"]
            require(S in tables and len(S)<k and q in S,"bad generator")
            require(len(S)==len(g)==len(set(g)) and g[S.index(q)]==d and
                    set(g)<=(set(A)-{x})|{d} and all(a%b==0 for a,b in zip(S,g)),
                    "bad matching")
            require(not holes(tuple(g),[a%b for a,b in zip(tables[S],g)]),"failed transport")
            R=tuple(sorted((set(A)-{x})|{d}))
            tester=direct(lcm(*R))
            require(tester(R) is not None and classify(R,tester) is None,"missed reducibility")
            tester.release()

def regress(individual,save=None):
    for k in range(5,10):
        C=solve(k)
        x=C["m"]
        valid(C,k,x)
        if k<9:
            require(x==min(map(max,individual[k])),"wrong m")
            require({A for A,r in C["basis"]}==intrinsic(k,x,individual),"noncanonical basis")
        else:
            require(x==30,"failure of the proved drop")
        if k==5:
            require(solve(k,True)["m"]==x,"whole/sieved disagreement")
        if k==8:
            for msg in ("unblocked divisor","bad matching"):
                fake=deepcopy(C)
                t=fake["tips"][0]["blocks"]
                if msg=="bad matching":
                    t[0]["route"]=(2,)*len(t[0]["route"])
                else:
                    t.pop()
                try:
                    valid(fake,k,x)
                except AssertionError as exc:
                    require(str(exc)==msg,"unrelated failure")
                else:
                    raise AssertionError("accepted false local certificate")
                print("DETECTED",msg)
            if save:
                Path(save).write_text(json.dumps(C,indent=2)+"\n")
        print(f"PASS arithmetic endpoint k={k} m={x} at ceiling {C['ceiling']} "
              f"with {len(C['tips'])} peaks out of {len(C['basis'])} basis sets")
    # Same possible targets individually, but no injection to distinct divisors.
    require(matching((6,12),(3,5)) is None and not ranks((6,12),(3,5)),"missed collision")
    require(matching((6,12),(2,3)) is not None,"false collision")
    print("DETECTED Hall deficit. All local divisor checks passed.")

if __name__=="__main__":
    import sys
    regress(enumerate_small(False),sys.argv[1] if len(sys.argv)>1 else None)

