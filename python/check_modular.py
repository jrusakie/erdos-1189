"""Audit modular elimination, early recovery and the two independent obstructions."""
from itertools import product
from math import lcm
from unittest.mock import patch
import json
import sys
import direct
import field_read as f
import modular
import patterns
import scalar
from verify_signed import verify,require


def covers(A,x):
    return all(any(z%d==r for d,r in zip(A,x)) for z in range(lcm(*A)))


def normalized(A,x,h,j):
    # The two anchors prescribe the shift modulo 8 and 9 respectively.
    q,=[z for z in range(72) if not (x[A.index(h)]+z)%8 and not (x[A.index(j)]+z)%9]
    return tuple((t+q)%n for t,n in zip(x,A))


def forbidden(*args,**kwargs):
    raise ArithmeticError("alternative search called")


def checks():
    # The only direct enumeration here is a separate 144-word D12 control.
    A=(2,3,4,6,12)
    truth={s+(0,) for s in product(*map(range,A[:-1])) if covers(A,s+(0,))}
    R={}
    got=f.read(A,1,R,15000)
    require(got==sorted(truth) and len(got)==2,"D12 orbit mismatch")
    W=(2,3,4,8,9,18,24,36)
    S={}
    classes=f.read(W,1,S,15000)
    require(S["prime ranks"]==[(2,5,5),(3,4,4)],"W8 rank loss")
    require(len(classes)==len(set(classes))==S["dimension"]==4,"W8 dimension")
    require(normalized(W,(0,1,3,5,0,15,17,21),24,36) in classes,"lost reference orbit")
    for x in classes:
        require(x==normalized(W,x,24,36) and covers(W,x),"misread W8 orbit")
    print("Nontrivial CRT",classes)
    # A true cover at a degree that does not separate the prime directions.
    G=(2,3,4,6,8,24)
    incomplete={}
    try:
        f.read(G,0,incomplete,15000)
    except f.Incomplete as e:
        require("no spanning shifts" in str(e),"unexpected failure")
        print("DETECTED missing prime directions.")
    else:
        raise ArithmeticError("insufficient ranks accepted")
    # Conversely a nonzero quotient may yield a candidate even for a noncover.
    trial={}
    require(f.read((2,3,6),0,trial,15000)==[] and trial["parts"]==1,
            "spurious shallow branch")
    print("DETECTED noncover among degree-zero candidates.")
    # The difference 2/4 - 1/2 is balanced. A unit coefficient
    # is needed to read the relative bit.
    f.residue_identity((2,4),4,1,0,2,((-1,2),),(1,))
    try:
        f.residue_identity((2,4),4,1,0,2,((-1,2),),(0,))
    except ArithmeticError as e:
        require(str(e)=="incorrect residue identity","unexpected recipe error")
        print("DETECTED wrong power in a decoding recipe.")
    else:
        raise ArithmeticError("missed zeroed recipe")
    with patch.object(direct,"evaluate",forbidden),patch.object(patterns,"evaluate",forbidden),\
            patch.object(scalar,"shortest",forbidden),patch.object(direct,"shortest",forbidden),\
            patch.object(direct,"Numeric",forbidden):
        result=modular.certified(6,depth=1,limit=15000)
    verify(json.loads(json.dumps(result)))
    require(tuple(result["support"])==G and result["m"]==24,"wrong minimum")
    require(len(result["deletions"])==len(result["lower"])==3,"expected two triples")
    result["controls"]={"D12":R,"W8":S,"classes_W8":classes,
                        "deficient":incomplete,"spurious":trial}
    return result


if __name__=="__main__":
    result=checks()
    if len(sys.argv)>1:
        with open(sys.argv[1],"x") as stream:
            json.dump(result,stream,indent=2)
    print("PASS modular recovery and signed minimum at six.")

