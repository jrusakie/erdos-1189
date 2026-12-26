"""Disjoint intervals, move bans, conflicts and streaming certificates."""
from collections import Counter
from itertools import combinations
from pathlib import Path
from math import lcm
import json,sys
from stream import carve,tiles,local,contest,assess,evaluate
from independent import classify,direct,holes,require
from check_slide import ranks


def partition():
    G=(2,3,4,6,8,24)
    D=(2,3,4,6,8,9,12,24)
    for R in [frozenset(),frozenset({2,3}),frozenset({8,9,12})]:
        for k in range(len(R),len(D)+1):
            for cut in (carve,tiles):
                parts=list(cut(k,G,R,D))
                for S,H in parts:
                    require(R<=S<=set(H)<set(D) and len(S)<=k<=len(H)
                            and not ranks(G,H),"unjustified interval")
                for A in combinations(D,k):
                    count=sum(S<=set(A)<=set(H) for S,H in parts)
                    require(count==int(R<=set(A) and not ranks(G,A)),"gap or overlap")
    print("PASS both partitions against direct Hall inequalities.")


def marks():
    stats=Counter()
    w=local(lambda:(0,1,3),(2,3),2,stats)
    require(w==((3,0),(2,1)),"lost a label needed with a different mark")
    # On a branch after 2@0 failed, banning the label instead of the atom
    # would leave only 3@0, which cannot cover 1.
    require(1%3!=0 and 1%2==1,"wrong mutation witness")
    print("DETECTED forbidding a label when only one atom may be forbidden.")
    paths=[]
    require(local(lambda:(0,2,3,5),(2,3),2,stats,witness=paths.append) is None,
            "spurious local solution")
    require(len(paths)==len(set(map(frozenset,paths))) and ((2,0),(3,0)) in paths,
            "repeated placement or missing branch")
    a,b=lambda:(0,),lambda:(1,)
    require(local(a,(2,),1,stats) and local(b,(2,),1,stats) and
            contest(a,b,(2,),1,2,stats) is None and stats["conflicts"],
            "one label allocated twice")
    print("DETECTED independent local success with a common label.")


def verify(save=None):
    partition()
    marks()
    require(evaluate(4) is None,"empty class")
    r=evaluate(6)
    require([(x,m) for x,m,_ in r["boxes"]]==[(7,None),(14,None),(28,24)],"bad doubling")
    b=direct(24)
    seq=evaluate(7,consecutive=True)
    require(seq["boxes"]==[(24,None,1),(30,None,20),(36,36,20)]
            and seq["total pools"]==41,"unchanged pool revisited or new pool missed")
    A,w=seq["support"],seq["marks"]
    seven=direct(lcm(*A))
    require(len(A)==7 and max(A)==seq["m"]==36 and not holes(A,w)
            and classify(A,seven) is not None,"failed consecutive witness")
    seven.release()
    print("PASS consecutive heights and independent fresh deletions.")
    for flag in [False,True]:
        seen=set()
        def visit(R,D,o):
            require(D not in seen and R<=set(D),"repeated ceiling or invalid interval")
            seen.add(D)
            if o is not None:
                A,w=o
                require(set(A)<=set(D) and not holes(A,w),"bad local optimum")
        v=assess(6,28,visit,flag)
        st=v["stats"]
        require(st["pools"]==len(seen) and st["prefix failures"]>0 and st["conflicts"]>0,
                "incomplete execution")
        A,w=v["support"],v["marks"]
        require(v["m"]==max(A)==24 and len(A)==6 and not holes(A,w)
                and classify(A,b) is not None,"failed independent fresh deletion check")
        print("greedy" if flag else "binary",len(seen),"pools",st["transfers"],"transfers")
    b.release()
    print("PASS streaming certificates from both partitions.")
    if save:
        Path(save).write_text(json.dumps(r|{"consecutive":seq},indent=2)+"\n")

if __name__=="__main__":
    verify(sys.argv[1] if len(sys.argv)>1 else None)
