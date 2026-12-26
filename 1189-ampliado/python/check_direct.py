"""Cross-check alternating paths and a pair obtained from a single box.
Test two unsound shortcuts to the separation rule.
"""
from itertools import combinations
from pathlib import Path
import sys,json
from direct import dispatch,evaluate,Tables,without
from independent import classify,direct,holes,require
from check_slide import ranks

def parts(D):
    for k in range(len(D)+1):
        yield from combinations(D,k)

def paths(U):
    for G in parts(U):
        for D in parts(U):
            f,T=dispatch(G,D)
            require((f is not None)==ranks(G,D),"decision disagrees with Hall inequalities")
            if T is None:
                require(set(f)==set(G) and len(set(f.values()))==len(G)
                        and all(b in D and a%b==0 for a,b in f.items()),"bad injection")
            else:
                N={d for d in D if any(t%d==0 for t in T)}
                require(len(N)<len(set(T)) and set(T)<=set(G),"bad deficiency")
    print("PASS matching reports on all pairs of subpools of D12.")

def guard(U):
    V=tuple(sorted(U+(8,24)))
    T=Tables(6)
    require(T.optimum(V)[0]==U,"first offer")
    require(set(dispatch(U,U)[0].values())==set(U),"blocking image")
    require(T.survey(V,[U]) is not None and T.survey(without(V,2),[U]) is None,
            "no separation between one branch and full test")
    brute=direct(24)
    require(brute(without(V,2)) is None and classify(without(V,3),brute),
            "counterexample to one deletion")
    brute.release()
    print("DETECTED deleting just the first label of a blocking image.")
    W=(2,3,4,6,8,9,24)
    A,w=Tables(7).optimum(W)
    b=direct(72)
    require(len(A)==6 and max(A)==24 and not holes(A,w) and
            b(W) and not classify(W,b) and not b(W[:-1]),"bad height tie")
    b.release()
    print("DETECTED dropping the cardinal tie-break.")

def verify(save=None):
    U=(2,3,4,6,12)
    paths(U)
    guard(U)
    require(evaluate(4) is None,"empty class")
    r=evaluate(6)
    require((r["m"],r["box"],r["rounds"])==(24,28,2),"wrong box outcome")
    A=r["support"]
    b=direct(24)
    require(not holes(A,r["marks"]) and len(A)==6 and max(A)==24 and
            classify(A,b),"failed fresh upper certificate")
    b.release()
    P=[]
    for C,w in r["short"]:
        require(len(C)<6 and not holes(C,w),"failed positive certificate")
        P.append(C)
    # Check every smaller irreducible core using the pre-proved smoothness cut.
    # This independent check has no code for the survey or its traversal.
    V=(2,3,4,6,8,9,12,16,18)
    b=direct(144)
    n=0
    for B in parts(V):
        if len(B)<=6 and b(B) is not None:
            n+=1
            require(any(ranks(C,B) for C in P),"unblocked smaller cover")
    b.release()
    require(n>0 and Tables(6).survey(V,P) is None,"empty lower check")
    print("Independent positive hits below 24",n)
    print("PASS direct witness and lower certificate from box 28.")
    if save:
        Path(save).write_text(json.dumps(r,indent=2)+"\n")

if __name__=="__main__":
    verify(sys.argv[1] if len(sys.argv)>1 else None)
