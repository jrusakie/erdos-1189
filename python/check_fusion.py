"""Independent finite semantics for the arithmetic class product.
This test deliberately enumerates placements, unlike fusion.py.
"""
from itertools import product
from collections import Counter
import fusion
from independent import require

def check():
    U=2,3,4,6,12
    cells={(d,a):frozenset(range(a,12,d)) for d in U for a in range(d)}
    points=frozenset(range(12))
    cases=[]
    for values in product(*(range(-1,d) for d in U)):
        B=frozenset((d,r) for d,r in zip(U,values) if r>=0)
        cover=frozenset().union(*(cells[b] for b in B))
        down=frozenset(a for a,s in cells.items() if any(s<=cells[b] for b in B))
        cases.append((B,cover,down))
    require(len(cases)==5460,"incomplete control")
    print("Independent sample space",len(cases),"legal assignments including omissions")
    for j in (4,5):
        history=[]
        for n,F,stats in fusion.layers(U,j,limit=15000):
            target=points.intersection(range(n))
            for A in F:
                require(len(A)==len({d for d,_ in A})<=j,"illegal output")
                require(target<=frozenset().union(*(cells[a] for a in A)),"unsound dyadic layer")
            good=0
            for B,cover,down in cases:
                if len(B)>j:
                    continue
                actual=target<=cover
                expected=any(A<=down for A in F)
                require(actual==expected,("wrong closure",n,j,B))
                good+=actual
            history.append((n,len(F),good))
        require((j==5)==bool(F),"boundary moved")
        if j==4:
            require(stats["joins"] and stats["descents"],"unused branch")
        print("PASS budget",j,"(length, representatives, placements)",history,stats)
    # Mutations compare relations, not software exceptions.
    A=(4,0)
    B=(6,1)
    g,r=fusion.common(A,B)
    require(g==1 and not (cells[A]|cells[B] <= cells[2,0]),"residue-gap mutation")
    print("DETECTED dropping the residue difference from gcd(4,6,1)")
    pair=frozenset(((4,0),(4,1)))
    legal=frozenset(((2,0),(4,1)))
    fixed=fusion.combine({frozenset(((4,0),))},{frozenset(((4,1),))},2,Counter())
    require(legal in fixed and pair not in fixed,"failed collision correction")
    require(not any(cells[a]>=cells[4,0]|cells[4,1] for a in cells),"unexpected common class")
    print("DETECTED forcing two distinct marks on 4 to coalesce")
    # Weak subsumption can collapse two rows. Therefore a test on the
    # final target needs the criticality and equal-budget argument.
    compact=frozenset(((2,0),))
    req=frozenset(((4,0),(6,0)))
    require(fusion.below(req,compact) and len(req)>len(compact),"weak vs injective")
    print("DETECTED using weak subsumption as an injection without the size argument")
if __name__=="__main__":
    check()
