"""Optimize via two nested spaces. Only the marked placement machine is needed.

An absent site has letter 0. If admitted, ALL letters including 0 are
permitted in the large space. The second space includes only subwords
which have already omitted at least one of the admitted sites.
"""
from argparse import ArgumentParser
import json
from math import lcm
from packed import Bits,Limit,bounds,core,cosets,dot,first,grade,stock


def span(rows):
    # Canonical reduced echelon form, with the highest bit of a row leading.
    piv={}
    for v in rows:
        while v:
            i=v.bit_length()-1
            if i not in piv:
                piv[i]=v
                break
            v^=piv[i]
        if len(piv)>3200:
            raise Limit("space exceeds demonstration cap")
    indices=sorted(piv)
    for i in indices:
        for j in indices:
            if j>i and (piv[j]>>i)&1:
                piv[j]^=piv[i]
    return tuple(piv[i] for i in indices)


def advance(layer,V,D,admit):
    def send(arcs,space):
        for A in arcs:
            for v in space:
                yield sum(dot(row,v)<<i for i,row in enumerate(A))
    if not admit:
        return span(send(layer[:1],V)),span(send(layer[:1],D))
    from itertools import chain
    large=span(send(layer,V))
    small=span(chain(send(layer,D),send(layer[:1],V)))
    return large,small


def reduce_masks(placement,k):
    """Return a binary machine on masks, a count over the integers and widths.

    Its transitions run from the right and are transposed for output.
    Prefixes with impossible sizes and equal spaces are removed immediately.
    """
    live={(0,span([placement.r]),()):0}
    count=[1]
    widths=[1]
    arcs=[]
    for i in reversed(range(len(placement.t))):
        nxt={}
        ways=[]
        layer=[[],[]]
        for (size,V,D),index in live.items():
            for a in range(2):
                out=0
                if size+a<=k<=size+a+i:
                    P,Q=advance(placement.t[i],V,D,a)
                    if P!=Q:
                        key=(size+a,P,Q)
                        if key not in nxt:
                            if len(nxt)>=2000:
                                raise Limit("flag graph exceeds demonstration cap")
                            nxt[key]=len(nxt)
                            ways.append(0)
                        ways[nxt[key]]+=count[index]
                        out=1<<nxt[key]
                layer[a].append(out)
        arcs.append(layer)
        count=ways
        live=nxt
        widths.append(len(live))
        if not live:
            from packed import constant
            return constant([2]*len(placement.t),0),0,widths[::-1]
    def covered(V):
        return any(dot(placement.l,v) for v in V)
    good=[j for (size,V,D),j in live.items() if size==k and covered(V) and not covered(D)]
    out=Bits(widths,1,arcs,sum(1<<j for j in good)).flip()
    return out,sum(count[j] for j in good),widths[::-1]


def optimum(C,U,k):
    P,total,widths=reduce_masks(C,k)
    def recover(cost):
        z=P.best([range(2)]*len(U),cost)
        if z is None:
            return None
        a=C.best([range(1,d+1) if b else [0] for d,b in zip(U,z)],lambda j,x:0)
        if a is None:
            raise ValueError("no covering assignment")
        return [[d,b-1] for d,b in zip(U,a) if b]
    L=lcm(*U)
    report=dict(count=total,minimum=recover(lambda j,t:(1<<U[j])*t),
                reciprocal=recover(lambda j,t:-(L//U[j])*t),states=widths)
    return P,report


def compute(k,x):
    if k<5 or x<0:
        raise ValueError("domain")
    U=core(stock(k,x))
    abc=[d+1 for d in U]
    w=max(1,min(k,len(U))+1)
    bounds([w]*(len(U)+1),abc)
    C=first(abc).invert().times(grade(abc,k,False)).thin()
    peak=max(C.w)
    for h in cosets(lcm(*U)):
        C=C.times(C.shift(h)).thin()
        peak=max(peak,*C.w)
    _,r=optimum(C,U,k)
    return dict(r,k=k,x=x,labels=list(U),marked_width=max(C.w),max_reduced=peak)


if __name__=="__main__":
    p=ArgumentParser(description=__doc__)
    p.add_argument("k",type=int)
    p.add_argument("--box",type=int)
    args=p.parse_args()
    k=args.k
    x=args.box
    if k<5:
        print("null")
    elif x is not None:
        print(json.dumps(compute(k,x)))
    else:
        x=k+1
        for _ in range(k+1):
            t=compute(k,x)
            if t["minimum"]:
                print(json.dumps(t))
                break
            x*=2
        else:
            raise ArithmeticError("cutoff violated")

