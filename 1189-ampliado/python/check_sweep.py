"""Audit one elimination against a row-by-row control and mutation tests."""
from copy import deepcopy
from itertools import product
from math import lcm
import json
import sys
import sweep
from verify_sweep import require,verify


def reject(c,why):
    try:
        verify(c)
    except ValueError as exc:
        require(str(exc)==why,"negative test failed at the wrong step")
        print("DETECTED",why)
    else:
        raise ArithmeticError("accepted "+why)


def rows(c):
    # Independent, deliberately simple dense index generator at the
    # cutoff 24. No call to the rank routine or coverage routine.
    D=(2,3,4,6,8,12,24)
    L=lcm(*D)
    n=0
    P=[set(S) for S,_ in c["positive"]]
    require(len(P)==5,"wrong catalogue size")
    for S,w in c["positive"]:
        require(all(any(z%d==r for d,r in zip(S,w)) for z in range(L)),
                "missed period point")
    for e in product(range(c["depth"]+2),repeat=len(D)):
        if sum((L//d)*t for d,t in zip(D,e))%L:
            continue
        S={d for d,t in zip(D,e) if t}
        if len(S)>c["k"] or any(T<=S for T in P):
            continue
        total=0
        for a,B in c["weights"]:
            b=dict(B)
            if all(t-b.get(d,0) in (0,1) for d,t in zip(D,e)):
                total+=a
        require(total%c["prime"]==int(not S),"row-side mismatch")
        n+=1
    return n


def checks():
    cert,stats=sweep.solve(6,depth=1,limit=10000)
    result=verify(cert)
    checked=rows(cert)
    require(result["largest"]==[24]*4 and cert["depth"]==1,"wrong threshold")
    require(result["nonzero coefficients"]==18,"unexpected printout")
    require(stats["rank"]==83 and stats["totals"]["consistent"]==4,
            "wrong separation of compatible rows")
    require(stats["trials"]==[{"depth":0,"inconclusive":"unconfirmed emission (2, 3, 6)"}],
            "failure to reject degree zero")
    print("Nonzero coefficients",len(cert["weights"]),"independently checked rows",checked)
    wrong=deepcopy(cert)
    wrong["weights"][0]=(2,())
    reject(wrong,"incorrect origin vector")
    wrong=deepcopy(cert)
    wrong["weights"].append(wrong["weights"][-1])
    reject(wrong,"duplicate column")
    wrong=deepcopy(cert)
    wrong["positive"].pop()
    reject(wrong,"incorrect origin vector")
    wrong=deepcopy(cert)
    wrong["positive"].append(((2,3,4,6,8,12),(1,1,2,2,0,0)))
    reject(wrong,"not an antichain")
    wrong=deepcopy(cert)
    wrong["height"]=25
    reject(wrong,"unattained threshold or smaller emission")
    wrong=deepcopy(cert)
    wrong["positive"][0]=((2,3,4,6,12),(0,0,0,0,0))
    reject(wrong,"false placement")
    wrong=deepcopy(cert)
    wrong["prime"]=3
    reject(wrong,"wrong checking field")
    return cert


if __name__=="__main__":
    data=checks()
    if len(sys.argv)>1:
        with open(sys.argv[1],"x") as f:
            json.dump(data,f,indent=2)
    print("PASS one vector for all heights through 24 and sizes through six.")

