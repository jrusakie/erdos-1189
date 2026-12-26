"""Cross-check short signed certificates, pricing and defective witnesses."""
from copy import deepcopy
from fractions import Fraction
from itertools import product
from pathlib import Path
import json
import sys
import patterns as p
from verify_signed import require,parts,compare,verify


def rejects(row, failure):
    try:
        verify(row)
    except ValueError as exc:
        require(str(exc)==failure,"wrong failure")
    else:
        raise ArithmeticError("mutant passed")
    print("DETECTED",failure)


def test_prices(U,k,r,allow):
    gammas,w,stats=p.eliminate(U,k,allow,r)
    require(gammas is None,"expected a dual price system")
    for a in product(range(1,r+2),repeat=len(U)):
        g=dict(zip(U,a))
        amount=sum(w.get(tuple((d,g[d]) for d in T),0)
                   for T in parts(U,k) if allow(T)
                   and sum(Fraction(g[d],d) for d in T).denominator==1)
        require(amount==1,"missing identity away from the sparse alphabet")
    return stats


def checks():
    # A failure at depth zero may be detected by the next degree.
    U=(2,3,6)
    test_prices(U,3,0,p.Free())
    gammas,_,_=p.eliminate(U,3,p.Free(),1)
    compare(U,3,(),gammas)
    D=(2,3,4,6,12)
    G=(2,3,4,6,8,12,24)
    test_prices(G,5,1,p.Free())
    test_prices(G,6,1,p.Free([D]))
    print("PASS dual pricing on all binary choices, including omitted weight vectors.")
    # The three distinct weight vectors in the nine-label counterexample.
    V=(3,4,6,8,9,12,18,24,36)
    compare(V,9,(),[(c,(i,j,1,1,1,1,2,2,3))
                   for c,i,j in [("1",2,2),("1",1,3),("-1",2,3)]])
    print("PASS three views of the nine-label obstruction.")
    row=json.loads(json.dumps(p.certify(p.evaluate(6),1)))
    require(verify(row)==(2,2) and row["m"]==24,"wrong signed witness")
    require(len(row["lower"])==len(row["deletions"])==3,"expected two triples")
    bad=deepcopy(row)
    bad["short"]=[]
    rejects(bad,"uncancelled weighted pattern")
    bad=deepcopy(row)
    bad["lower"][0][0]="2"
    rejects(bad,"incorrect total mass")
    bad=deepcopy(row)
    bad["deletions"][1][1][1]=1
    rejects(bad,"uncancelled weighted pattern")
    bad=deepcopy(row)
    bad["marks"][-1]=0
    rejects(bad,"positive witness does not cover")
    bad=deepcopy(row)
    bad["lower"]=[]
    rejects(bad,"missing signed obstruction")
    bad=deepcopy(row)
    bad["short"].append((bad["support"],bad["marks"]))
    rejects(bad,"obstruction not short")
    return row


if __name__=="__main__":
    row=checks()
    if len(sys.argv)>1:
        with Path(sys.argv[1]).open("x") as f:
            json.dump(row,f,indent=2)
            f.write("\n")
    print("PASS exact minimum via two signed triples.")

