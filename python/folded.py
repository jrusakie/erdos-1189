"""Eliminate all copies of a common tag before any of their marks is chosen.

Projecting gaps, truncated products of monomials, and eliminating all the
OTHER marks give the exact coefficients for the distinct copy slots. The
instance below uses the two contractible blocks at height 35. No grade
filter is applied before the complete mask identity.
"""
import json
from math import lcm
import sys
from packed import Bits,constant,first,bounds

LOW=(2,3,4,6)
BLOCKS=((12,),(8,24),(5,10,15,20,30))


def xor(A,B):
    if A.abc!=B.abc:
        raise ValueError("alphabet")
    w=[x+y for x,y in zip(A.w,B.w)]
    bounds(w,A.abc)
    return Bits(w,A.l+(B.l<<A.w[0]),
                [[X+[v<<p for v in Y] for X,Y in zip(R,S)]
                 for R,S,p in zip(A.t,B.t,A.w[1:])],
                A.r+(B.r<<A.w[-1])).thin()


def layers(U,d,c):
    """For each r <= c, mark, mask and criticality machines for r copies."""
    if d<1 or c<1 or any(v<1 for v in U):
        raise ValueError("domain")
    abc=[v+1 for v in U]
    tr=[]
    def save(name,A):
        B=A.thin()
        tr.append([name,B.dump()])
        return B
    # Bit Y asserts there is no hole in the distinguished fibre.
    L=lcm(d,*U)
    Y=first(abc).invert()
    h=d
    while h<L:
        Y=save("full/%d"%h,Y.times(Y.shift(h)))
        h*=2
    unit=[Y,Y.invert()]+[constant(abc,0)]*(c-1)
    def concatenate(n,A,B):
        out=[]
        for j in range(c+1):
            t=A[0].times(B[j].shift(n)).thin()
            for i in range(1,j+1):
                t=xor(t,A[i].times(B[j-i].shift(n)).thin())
            out.append(save("coeff/%d/%d"%(n,j),t))
        return out
    n=1
    F=unit
    for bit in bin(d)[3:]:
        F=concatenate(n,F,F)
        n*=2
        if bit=="1":
            F=concatenate(n,F,unit)
            n+=1
    # F_r is one-hot up to the cap, and all zero above it.
    P=[]
    masks=[]
    crit=[]
    T=constant(abc,0)
    for r,f in enumerate(F):
        T=save("atmost/%d"%r,xor(T,f))
        P.append(T)
        A=save("fail/%d"%r,T.invert())
        for i in reversed(range(len(U))):
            for j in range((U[i]-1).bit_length()):
                A=save("all/%d/%d/%d"%(r,i,j),A.times(A.shift(1<<j,i)))
            A=save("forget/%d/%d"%(r,i),
                   A.map([range(2 if j==i else h) for j,h in enumerate(A.abc)]))
        N=save("win/%d"%r,A.invert())
        A=N if r==0 else save("needed/%d"%r,N.times(masks[-1].invert()))
        masks.append(N)
        for i in range(len(U)):
            A=save("delete/%d/%d"%(r,i),A.times(N.subtract(i)))
        crit.append(A)
    return P,masks,crit,tr


def counts(weights,k):
    """Binary machine for the chosen total weight."""
    t=[[[1<<i for i in range(k+1)],
        [1<<(i+w) if i+w<=k else 0 for i in range(k+1)]] for w in weights]
    return Bits([k+1]*(len(t)+1),1,t,1<<k)


def tensor_end(A,B):
    # Concatenation accepts the product of the values on the two subwords.
    mid=[[(B.l if (v&A.r).bit_count()%2 else 0) for v in M] for M in A.t[-1]]
    return Bits(A.w[:-1]+B.w,A.l,A.t[:-1]+[mid]+B.t,B.r)


def example():
    place,_,crit,trace=layers(LOW,12,len(BLOCKS))
    # r is the number of virtual sites. k is measured on the original labels.
    P=constant([2]*(len(LOW)+len(BLOCKS)),0)
    for r,A in enumerate(crit):
        P=xor(P,tensor_end(A,counts([1]*len(BLOCKS),r)))
    slots=tuple((d,) for d in LOW)+BLOCKS
    k=9
    target=P.times(counts([len(u) for u in slots],k))
    z=target.best([range(2)]*len(slots),lambda j,a:a*sum(1<<d for d in slots[j]))
    if z is None:
        raise ValueError("no winner")
    lo=z[:len(LOW)]
    R=[u for b,u in zip(z[len(LOW):],BLOCKS) if b]
    a=place[len(R)].best([range(1,d+1) if b else [0] for d,b in zip(LOW,lo)],lambda i,j:0)
    if a is None:
        raise ValueError("no low placement")
    rows=[[d,v-1] for d,v in zip(LOW,a) if v]
    # Only for the selected witness, read the actual gaps in twelve places.
    G=[x for x in range(12) if all(x%d!=r for d,r in rows)]
    for u,x in zip(R,G,strict=True):
        if len(u)==1:
            rows.append([12,x])
        else:
            p=len(u)
            for color,d in enumerate(u):
                mark=next(y for y in range(d) if (y-x)%(d//p)==0
                          and (y//(4 if p==2 else 1))%p==color)
                rows.append([d,mark])
    return dict(passes=trace,rows=sorted(rows),all_masks=P.dump())


if __name__=="__main__":
    json.dump(example(),sys.stdout,separators=(",",":"))
    print()
