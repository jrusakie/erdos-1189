"""Independent reader for the complete height-35 folded identity.

The arithmetic reduction and all origins are fixed here. Product identities
are certified by one joint column-space calculation for every coefficient.
Only the witness itself is tested point by point, in its own period.
"""
import json
from math import lcm
from pathlib import Path
import sys
from verify_packed import (Program,exact,ground,independent,literal,nat,pack,
                           parity,require)

LOW=[2,3,4,6]
ABC=[d+1 for d in LOW]


def product(A,B,C,h):
    """C = A times the h-shift of B in F2[t]/t^4, on every marked word."""
    def tails(F):
        return tuple(f.tail for f in F)
    def step(F,s,i,a):
        return tuple(f.back(i,a,v) for f,v in zip(F,s))
    def join(F,s,i):
        acc=0
        for f,v in zip(F,s):
            acc=(acc<<f.w[i])+v
        return acc
    def coeff(F,s):
        return [parity(f.left,v) for f,v in zip(F,s)]
    live=[(tails(A),tails(B),tails(C))]
    for i in reversed(range(len(LOW))):
        basis={}
        nxt=[]
        m=sum(f.w[i] for f in A)
        n=sum(f.w[i] for f in B)
        for a in range(ABC[i]):
            b=1+(a-1+h)%LOW[i] if a else 0
            for u,v,w in live:
                p,q,r=step(A,u,i,a),step(B,v,i,b),step(C,w,i,a)
                row=pack(join(A,p,i),join(B,q,i),join(C,r,i),m,n)
                if independent(basis,row):
                    nxt.append((p,q,r))
        live=nxt
    for u,v,w in live:
        p,q,r=coeff(A,u),coeff(B,v),coeff(C,w)
        for j,y in enumerate(r):
            require(sum(p[i]*q[j-i] for i in range(j+1))%2==y,"bad product %s/%s"%(h,j))


def pattern(r=None):
    """Read 2, then the three ordinary tags, then optionally three copies.

    State records the number of ordinary tags, whether 4 was used, and
    the current copy count. No word lists are formed.
    """
    states=[(0,False,r or 0)]
    arcs=[]
    widths=[1]
    n=7 if r is None else 4
    for i in range(n):
        pos={}
        layer=[[],[]]
        for j,b,q in states:
            for a in range(2):
                new=(j+int(1<=i<=3)*a,b or (i==2 and bool(a)),q+int(i>=4)*a)
                layer[a].append(0 if i==0 and a==0 else 1<<pos.setdefault(new,len(pos)))
        states=list(pos)
        arcs.append(layer)
        widths.append(len(pos))
    tail=sum(1<<l for l,(j,b,q) in enumerate(states)
             if (j,q) in ((3,1),(2,2)) or (j,q)==(1,3) and b)
    return Program([widths,1,arcs,tail],[2]*n)


def verify(t):
    require(set(t)=={"passes","all_masks","rows"},"wrong task")
    pool=ground(35,35)
    slots=[[2],[3],[4],[6],[12],[8,24],[5,10,15,20,30]]
    require(sorted(sum(slots,[]))==pool and lcm(*pool)==120,"bad pool")
    for p,q,block in [(2,8,slots[5]),(5,5,slots[6])]:
        require([d for d in pool if d%q==0]==block and len(block)==p
                and lcm(*block)//p==12,"bad contraction")
    it=iter(t["passes"])
    widths=[]
    def take(name,abc=ABC):
        tag,data=next(it,(None,None))
        require(name==tag,"missing step "+name)
        P=Program(data,abc)
        widths.append(max(P.w))
        return P
    blank=literal(ABC,lambda j,a:a!=1)
    zero=literal(ABC,lambda j,a:False)
    good=Program([[2]*5,1,[[[2,2] if a==1 else [1,2] for a in range(h)]
                            for h in ABC],2],ABC)
    unit=[good,blank,zero,zero]
    F=unit
    for h in [1,2,3,6]:
        G=[take("coeff/%d/%d"%(h,j)) for j in range(4)]
        product(F,unit if h==2 else F,G,h)
        F=G
    prev=zero
    for r,f in enumerate(F):
        abc=ABC[:]
        T=take("atmost/%d"%r)
        exact(prev,f,T,abc,lambda a,b:a^b,"atmost/%d"%r)
        prev=T
        A=take("fail/%d"%r)
        exact(T,zero,A,abc,lambda a,b:1-a,"fail/%d"%r)
        for i in [3,2,1,0]:
            j=0
            while 2**j<LOW[i]:
                tag="all/%d/%d/%d"%(r,i,j)
                B=take(tag,abc)
                exact(A,A,B,abc,lambda a,b:a*b,tag,
                      lambda l,a:1+(a-1+2**j)%LOW[i] if l==i and a else a)
                A=B
                j+=1
            abc[i]=2
            tag="forget/%d/%d"%(r,i)
            B=take(tag,abc)
            exact(A,A,B,abc,lambda a,b:a,tag)
            A=B
        N=take("win/%d"%r,abc)
        exact(A,A,N,abc,lambda a,b:1-a,"win/%d"%r)
        A=N
        if r:
            A=take("needed/%d"%r,abc)
            exact(N,last,A,abc,lambda a,b:a*(1-b),"needed/%d"%r)
        last=N
        for i in range(4):
            tag="delete/%d/%d"%(r,i)
            B=take(tag,abc)
            exact(A,N,B,abc,lambda a,b:a*(1-b),tag,
                  lambda l,a:a if i!=l else (0 if a else None))
            A=B
        exact(A,A,pattern(r),abc,lambda a,b:a,"low pattern/%d"%r)
    require(next(it,None) is None and len(widths)==len(t["passes"]),"trailing steps")
    P=Program(t["all_masks"],[2]*7)
    exact(P,P,pattern(),[2]*7,lambda a,b:a,"complete pattern")
    # Any size-nine word must use the final block in its entirety.
    rows=t["rows"]
    require(type(rows) is list and len(rows)==9 and
            all(type(row) is list and len(row)==2 and all(map(nat,row))
                and row[0] in pool and row[1]<row[0] for row in rows),"bad witness")
    labels=set(dict(rows))
    require(len(labels)==9 and all(not labels.intersection(u) or set(u)<=labels
                                    for u in slots),"incomplete block")
    require(P.value([int(u[0] in labels) for u in slots])==1,"not critical")
    require(len(pool)-len(slots[-1])<9 and max(labels)==max(slots[-1]),"not least")
    L=lcm(*labels)
    require(all(any(z%d==a for d,a in rows) for z in range(L)),"missed point")
    return dict(m9=max(labels),marks=rows,passes=len(widths),width=max(*widths,*P.w))


if __name__=="__main__":
    print(verify(json.loads(Path(sys.argv[1]).read_bytes())))
