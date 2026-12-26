"""Cross the degree-only DP and the independent deletion tester.

The small pool has seven labels. This one test includes mandatory split
and oriented cases, conflict branching, and all 128 supports.
"""
from collections import Counter
from itertools import combinations
from independent import direct,holes,require
from scalar import Scalar,shortest
from positive import hunt
from check_positive import validate

def verify():
    stats=Counter()
    # Both local solutions can exist while their union is illegal.
    t=Scalar((2,),2,stats)
    require(t.minimum(1,t.U,1) and t.minimum(2,t.U,1) and
            t.contest(1,2,t.U,1,2) is None,"collision not resolved")
    for H,G in ((1,10),(10,1)):
        t=Scalar((2,3),2,stats)
        p=t.contest(H,G,t.U,1,2)
        require(p is not None and set(dict(p))=={2,3} and len(p)==2,
                "one of the two bans lost a feasible solution")
    print("DETECTED allowing both zones to reuse a modulus. Both one-sided repairs tested.")
    C=(2,3,4,6,12)
    t=Scalar(C,5,stats)
    # Force each arm to be used. At T=1 all the even moduli on one
    # parity would leave one parity for a single residue mod 3.
    cuts=((2,0),(2,1))
    require(any(t.paths(cuts,1)) and any(t.paths(cuts,4)),"missing arm")
    require(not any(t.split(2,0,1)),"spurious split")
    U=(2,3,4,6,8,12,24)
    test=direct(24)
    wins=[A for j in range(7) for A in combinations(U,j) if test(A) is not None]
    for j in range(8):
        for D in combinations(U,j):
            truth=min((len(A) for A in wins if set(A)<=set(D)),default=None)
            raw=Scalar(D,6,stats).solve()
            fast=shortest(6,D,stats)
            for hit in (raw,fast):
                if hit is None:
                    require(truth is None,"false dry region")
                else:
                    A,w=hit
                    require(len(A)==truth and set(A)<=set(D) and not holes(A,w),
                            "not a least witness")
    test.release()
    print("PASS 128 subpools, least degrees and placements with and without sieve.",dict(stats))
    r=hunt(6)
    require(hunt(4) is None,"invented a minimum for an empty class")
    validate(r)
    print("PASS learned value with independent bracket. Thresholds",list(r["queries"]))

if __name__=="__main__":
    verify()
