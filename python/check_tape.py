"""Cross-check a small tensor directly and mutate a multi-support program."""
from copy import deepcopy
from itertools import product
import json
import sys
import tape
from verify_tape import require,verify


def reject(c,why):
    try:
        verify(c)
    except ValueError as exc:
        require(str(exc)==why,"negative test failed at the wrong step: "+str(exc))
        print("DETECTED",why)
    else:
        raise ArithmeticError("accepted "+why)


def value(M,word):
    v=dict(M["left"])
    for a,B in zip(word,M["arcs"],strict=True):
        u={}
        for i,*h,j,w in B:
            if tuple(h)==a:
                u[j]=(u.get(j,0)+w*v.get(i,0))%7
        v=u
    return sum(c*v.get(i,0) for i,c in M["right"])%7


def direct(c):
    # Independent reading of the printed arcs. At this ceiling the
    # program uses only the single permitted marking shown here.
    D=(2,3,4,6,12)
    mark=(1,1,2,2,0)
    W,Q,R=(c[k] for k in ("W","Q","R"))
    for d,a,B in zip(D,mark,R["arcs"],strict=True):
        require(all(m==a+1 and 1<=e<=2 and 0<=z<d for _,e,m,z,_,_ in B),
                "unexplained token")
    sparse={}
    for b in product((0,1),repeat=len(D)):
        w=value(W,[(a,) for a in b])
        if w:
            sparse[b]=w
    require(len(sparse)==2,"wrong number of prices")
    shown=0
    for e in product(range(3),repeat=len(D)):
        q=value(Q,[(a,) for a in e])
        n=sum((12//d)*v for d,v in zip(D,e))
        g=int(n%4!=0)+int(n%3!=0)
        due=sum(v for b,v in sparse.items() if all(y-x in (0,1) for x,y in zip(b,e)))
        f=(int(not any(e))-due-g*q)%7
        require(not f or not g,"unexpected residual outside the ledger")
        if not all(e):
            require(not f,"target used on a proper support")
            continue
        if f:
            shown+=1
        for z in product(*(range(d) for d in D)):
            y=0
            for d,t in reversed(list(zip(D,z))):
                y=t+d*y
            hits=sum(y%d==a for d,a in zip(D,mark))
            rho=value(R,[(j,v+1,t) for j,v,t in zip(e,mark,z)])
            require(hits*rho%7==f,"wrong direct response")
    require(shown>0,"empty direct response")
    print("Nonzero rows in the direct control",shown)


def checks():
    b=tape.make(5,12,1,100000)
    require(verify(b)["m"]==12,"wrong initial height")
    direct(b)
    c=json.loads(json.dumps(tape.make(6,24,1,300000)))
    v=verify(c)
    print("Three weighted programs",v)
    require(v["m"]==24 and v["entry"] and v["layers"]==7,"wrong minimum")
    for name in "WQR":
        d=deepcopy(c)
        edge=d[name]["arcs"][0][0]
        edge[-1]=edge[-1]%(c["prime"]-1)+1
        reject(d,"digit identity fails" if name=="R" else "balance identity fails")
    d=deepcopy(c)
    d["R"]["left"]=[]
    reject(d,"balance identity fails")
    d=deepcopy(c)
    d["word"]=[0]*7
    reject(d,"zero response")
    d=deepcopy(c)
    d["support"][-1]=12
    d["word"]=[1]*6+[0]
    reject(d,"balance identity fails")
    d=deepcopy(c)
    d["word"][5]=1
    reject(d,"invalid word")
    d=deepcopy(c)
    d["R"]["arcs"][0][0][2]=3
    reject(d,"bad token or digit")
    d=deepcopy(c)
    d["Q"]["arcs"][0].append(d["Q"]["arcs"][0][0])
    reject(d,"duplicate transition")
    return c


if __name__=="__main__":
    data=checks()
    if len(sys.argv)>1:
        with open(sys.argv[1],"x") as f:
            json.dump(data,f,separators=(',',':'))
    print("PASS both program identities and a nonzero entry.")
