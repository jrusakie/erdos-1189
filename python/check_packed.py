"""Small end-to-end proofs and deliberate false claims for the orbit algorithm."""
import json
from pathlib import Path
import sys
import packed
from flags import optimum
from verify_packed import Program,require,verify,exact,witness
from fractions import Fraction


def compare_flags(t):
    # Reuse the already certified placement machine before any existential step.
    U,k=t["labels"],t["k"]
    p=t["passes"]
    idx=next(j for j,(n,_) in enumerate(p) if n=="miss")
    C=p[idx-1][1]
    T,report=optimum(packed.Bits(*C),U,k)
    abc=[2]*len(U)
    A=Program(dict(p)["size"],abc)
    B=Program(T.dump(),abc)
    V=Program(C,[d+1 for d in U])
    exact(B,B,A,abc,lambda x,y:x,"all flag decisions")
    m,_=witness(report["minimum"],k,U,V,A)
    _,r=witness(report["reciprocal"],k,U,V,A)
    require((m,r,report["count"])==(24,Fraction(17,12),4),"incorrect flag summary")
    print(report)
    print("PASS nested spaces on every mask.")



def reject(t,k,x,msg):
    try:
        verify(t,k,x)
    except ValueError as err:
        if str(err)!=msg:
            raise
        print("DETECTED",msg)
    else:
        raise ValueError("missed "+msg)


def check(path):
    require(packed.solve(4) is None,"inadmissible")
    empty=packed.compute(5,6,True)
    require(verify(empty,5,6)["m"] is None,"false cover")
    first=packed.solve(5,True)
    a=verify(first,5,12)
    require((a["m"],a["R"])==(12,"4/3"),"first box")
    print(a)
    first["minimum"][0]=first["minimum"][1]
    reject(first,5,12,"repeated label")
    first["k"]=5.0
    reject(first,5,12,"wrong task")
    proof=packed.compute(6,24,True)
    path.write_text(json.dumps(proof,separators=(",",":"))+"\n")
    t=json.loads(path.read_bytes())
    a=verify(t,6,24)
    require((a["m"],a["R"])==(24,"17/12"),"second box")
    print(a)
    compare_flags(t)
    # D12 with an extra row 8 is winning. Deleting 8 leaves a winner.
    word=[int(d!=24) for d in t["labels"]]
    circuit=dict(t["passes"])
    i=t["labels"].index(8)
    old,new="essential/"+str(i-1),"essential/"+str(i)
    for name,value in [("coverable",1),(old,1),(new,0),("size",0)]:
        require(Program(circuit[name],[2]*len(word)).value(word)==value,name)
    t["passes"]=[[n,circuit[old] if n==new else d] for n,d in t["passes"]]
    reject(t,6,24,"failed identity "+new)
    print("PASS binary orbits, threshold and two-sided optimum.")


if __name__=="__main__":
    check(Path(sys.argv[1]))
