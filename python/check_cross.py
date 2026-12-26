"""Independent checks for the profile algorithm, its vouchers and one catalogue."""
from copy import deepcopy
import json
import sys
import cross
from verify_cross import verify_pair,require,ground
from verify_sweep import verify


def reject(c,why):
    try:
        verify_pair(c)
    except ValueError as exc:
        require(str(exc)==why,"negative test failed at the wrong step: "+str(exc))
        print("DETECTED",why)
    else:
        raise ArithmeticError("accepted "+why)


def checks():
    c,s=cross.solve(6,depth=1,limit=300000)
    require(s["trials"]==[{"depth":0,"inconclusive":"unconfirmed positive"}],
            "shallow false positive survived")
    c=json.loads(json.dumps(c))
    v=verify_pair(c)
    require(c["m"]==24 and c["prime"]==7 and c["depth"]==1,
            "wrong profile result")
    require((v["deletions"]["prices"],v["lower"]["prices"],len(c["short"]))==(6,2,1),
            "incorrect certificate format")
    for x in (23,24,28):
        require(ground(6,x)==cross.core(cross.stock(6,x)),"order-dependent fixed point")
    print("Independent check",v)
    print("Solver",s["totals"])
    print("Decisions",s["rounds"])
    wrong=deepcopy(c)
    wrong["short"]=[]
    reject(wrong,"lower equations fail")
    wrong=deepcopy(c)
    wrong["deletions"].pop()
    reject(wrong,"deletion equations fail")
    wrong=deepcopy(c)
    wrong["lower"][-1][0]=1
    reject(wrong,"lower equations fail")
    wrong=deepcopy(c)
    wrong["lower"].append(wrong["lower"][0])
    reject(wrong,"repeated or oversized price")
    wrong=deepcopy(c)
    wrong["marks"][-1]=1
    reject(wrong,"false placement")
    wrong=deepcopy(c)
    wrong["short"][0][1]=[0]*5
    reject(wrong,"false placement")
    wrong=deepcopy(c)
    wrong["short"][0]=[wrong["support"],wrong["marks"]]
    reject(wrong,"not a short witness")
    wrong=deepcopy(c)
    wrong["support"][-1]=8
    reject(wrong,"invalid positive support")
    wrong=deepcopy(c)
    wrong["deletions"][1][1][0][1]=2
    reject(wrong,"bad index")
    wrong=deepcopy(c)
    wrong["m"]=25
    reject(wrong,"wrong size or height")
    o=cross.Oracle(6,1,300000)
    a=o.catalogue(24)
    report=verify(a,minimum=False)
    require(report["positive"]==5 and report["largest"]==[24]*4,
            "catalogue mode failed")
    print("Read all degrees too",report)
    return c


if __name__=="__main__":
    data=checks()
    if len(sys.argv)>1:
        with open(sys.argv[1],"x") as f:
            json.dump(data,f,indent=2)
    print("PASS matching profiles and two exclusion vectors.")
