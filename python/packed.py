"""Binary evaluation of the orbit rule with two-sided rank compression.

One integer is a bit vector, not a set of marks or labels. Each matrix
is a list of bit rows. No tables over the period, masks or placements.
The explicit limits below are resource stops, never negative answers.
"""
from argparse import ArgumentParser
import json
from math import lcm
from cross import core,stock


class Limit(RuntimeError):
    pass


def positions(v):
    while v:
        t=v&-v
        yield t.bit_length()-1
        v-=t


def row_times(v,mat):
    out=0
    for i in positions(v):
        out^=mat[i]
    return out


def dot(x,y):
    return (x & y).bit_count() & 1


def kron(u,v,w):
    return sum(v << (w*i) for i in positions(u))


def push(basis,v):
    """Eliminate by highest set bit. Return coordinates in the extended basis."""
    c=0
    while v:
        j=v.bit_length()-1
        if j not in basis:
            basis[j]=(len(basis),v)
            return c^(1<<(len(basis)-1))
        s,u=basis[j]
        v^=u
        c^=1<<s
    return c


def bounds(w,letters):
    if max(w)>3200 or any(a*b*d>10_000_000 for a,b,d in zip(w,w[1:],letters)):
        raise Limit(f"raw transition too wide for demonstration {w} {letters}")


class Bits:
    def __init__(self,widths,left,layers,right):
        self.w=widths
        self.l=left
        self.t=layers
        self.r=right
        self.abc=[len(A) for A in layers]

    def dump(self):
        return [self.w,self.l,self.t,self.r]

    def flip(self):
        T=[]
        for layer,w in zip(reversed(self.t),reversed(self.w)):
            B=[]
            for M in layer:
                N=[0]*w
                for i,row in enumerate(M):
                    for j in positions(row):
                        N[j]|=1<<i
                B.append(N)
            T.append(B)
        return Bits(self.w[::-1],self.r,T,self.l)

    def left(self):
        if not self.l or not self.r:
            return constant(self.abc,0)
        live=[self.l]
        rows=[1]
        T=[]
        for layer in self.t:
            basis={}
            B=[[push(basis,row_times(v,M)) for v in live] for M in layer]
            if not basis:
                return constant(self.abc,0)
            live=[v for _,v in basis.values()]
            T.append(B)
            rows.append(len(live))
        right=sum(dot(v,self.r)<<i for i,v in enumerate(live))
        return Bits(rows,1,T,right) if right else constant(self.abc,0)

    def thin(self):
        return self.left().flip().left().flip()

    def map(self,lists):
        return Bits(self.w,self.l,[[layer[s] for s in a]
                    for layer,a in zip(self.t,lists,strict=True)],self.r)

    def shift(self,r,site=None):
        # Letter zero is inactive. Letter 1+a uses residue a.
        return self.map([[0]+[1+(a+r)%(h-1) for a in range(h-1)]
                         if site is None or j==site else range(h)
                         for j,h in enumerate(self.abc)])

    def invert(self):
        # Direct sum with the constant one.
        return Bits([w+1 for w in self.w],self.l | 1<<self.w[0],
                    [[M+[1<<w] for M in layer] for layer,w in zip(self.t,self.w[1:])],
                    self.r | 1<<self.w[-1])

    def times(self,B):
        """Forward pass on a tensor product, without forming the transition.

        Each representative is the pair of actual prefix vectors in the
        factors. Store echelon pivots with their coordinates in this basis.
        Save only rows obtainable by appending one letter to a live pair.
        """
        if self.abc!=B.abc:
            raise ValueError("alphabet")
        if not (self.l and self.r and B.l and B.r):
            return constant(self.abc,0)
        live=[(self.l,B.l)]
        T=[]
        widths=[1]
        for j,(layer,other) in enumerate(zip(self.t,B.t)):
            basis={}
            reps=[]
            dim=self.w[j+1]*B.w[j+1]
            if dim>100_000:
                raise Limit("product row too long")
            def place(v,w):
                if not v or not w:
                    return 0
                row=kron(v,w,B.w[j+1])
                mask=0
                while row:
                    pivot=row.bit_length()-1
                    if pivot not in basis:
                        n=len(reps)+1
                        if n>3200 or n*(dim+n)>10_000_000 or n*len(live)*len(layer)>10_000_000:
                            raise Limit(f"prefix basis too big {j} {n} {dim}")
                        bit=1<<len(reps)
                        basis[pivot]=(row,mask^bit)
                        reps.append((v,w))
                        return bit
                    z,m=basis[pivot]
                    mask^=m
                    row^=z
                return mask
            X=[[place(row_times(v,A),row_times(w,D)) for v,w in live]
               for A,D in zip(layer,other)]
            if not reps:
                return constant(self.abc,0)
            T.append(X)
            widths.append(len(reps))
            live=reps
        out=sum((dot(v,self.r)&dot(w,B.r))<<i for i,(v,w) in enumerate(live))
        return Bits(widths,1,T,out)

    def subtract(self,i):
        # The factor subtracted from 1 is zero if site i is absent.
        layer=self.t[i]
        t=list(self.t)
        t[i]=[[0]*self.w[i],layer[0]]
        return Bits(self.w,self.l,t,self.r).invert()

    def best(self,allows,cost):
        """Least-cost word with nonzero score. Keep a weighted suffix basis."""
        live=[(0,(),self.r)] if self.r else []
        for j in reversed(range(len(self.t))):
            cand=[]
            for a in allows[j]:
                M=self.t[j][a]
                for c,z,v in live:
                    w=sum(dot(row,v)<<i for i,row in enumerate(M))
                    if w:
                        cand.append((c+cost(j,a),(a,)+z,w))
            live=[]
            basis={}
            for c,z,v in sorted(cand):
                n=len(basis)
                push(basis,v)
                if len(basis)>n:
                    live.append((c,z,v))
        return next((z for _,z,v in live if dot(self.l,v)),None)


def constant(abc,value):
    return Bits([1]*(len(abc)+1),value,[[[1] for _ in range(h)] for h in abc],1)


def grade(abc,k,exact):
    if k>len(abc):
        return constant(abc,int(not exact))
    w=k+1
    I=[1<<i for i in range(w)]
    J=I[1:]+[0]
    return Bits([w]*(len(abc)+1),1,[[I]+[J]*(h-1) for h in abc],
                (1<<k) if exact else ((1<<w)-1))


def first(abc):
    """No active zero residue. Its complement covers the origin."""
    return Bits([1]*(len(abc)+1),1,[[[int(a!=1)] for a in range(h)] for h in abc],1)


def cosets(L):
    """Complete one subgroup at a time, in prime index steps."""
    p=2
    while L>1:
        while L%p:
            p+=1
        L//=p
        for j in range((p-1).bit_length()):
            yield L << j


def compute(k,x,certify=False):
    """Solve a box. A null result covers only this box."""
    if type(k) is not int or type(x) is not int or k<0 or x<0:
        raise ValueError("parameters")
    U=core(stock(k,x))
    L=lcm(*U)
    n=len(U)
    abc=[d+1 for d in U]
    w=max(1,min(k,n)+1)
    bounds([w]*(n+1),abc)
    trace=[]
    peaks=[0,0]
    def save(name,A):
        peaks[0]=max(peaks[0],max(A.w))
        B=A.thin()
        peaks[1]=max(peaks[1],max(B.w))
        trace.append([name,B.dump() if certify else B.w])
        return B
    A=save("origin",first(abc).invert().times(grade(abc,k,False)))
    for h in cosets(L):
        A=save("all/"+str(h),A.times(A.shift(h)))
    placements=A
    # The complement means no covering extension. Successively
    # intersect its translates, collapsing processed alphabets.
    A=save("miss",A.invert())
    for i in reversed(range(n)):
        for j in range((U[i]-1).bit_length()):
            A=save("none/%d/%d"%(i,j),A.times(A.shift(1<<j,i)))
        A=save("drop/"+str(i),A.map([range(2 if h==i else a) for h,a in enumerate(A.abc)]))
    N=save("coverable",A.invert())
    A=N
    for i in range(n):
        A=save("essential/"+str(i),A.times(N.subtract(i)))
    R=save("size",A.times(grade([2]*n,k,True)))
    def optimize(obj):
        z=R.best([range(2)]*n,obj)
        if z is None:
            return None
        a=placements.best([range(1,i+1) if b else [0] for i,b in zip(U,z)],
                          lambda j,t:0)
        if a is None:
            raise ValueError("missing placement")
        return [[i,a[j]-1] for j,i in enumerate(U) if z[j]]
    height=optimize(lambda j,t:(1<<U[j])*t)
    mass=optimize(lambda j,t:-(L//U[j])*t)
    res=dict(k=k,x=x,labels=list(U),minimum=height,reciprocal=mass,width=peaks[1],
             detailed=certify,passes=trace)
    # A reader can measure the widths in the proof but cannot attest
    # to the producer's intermediate dimensions.
    if not certify:
        res["measured_frontier"]=peaks[0]
    return res


def solve(k,certify=False):
    if k<5:
        return None
    x=k+1
    for _ in range(k+1):
        a=compute(k,x,certify)
        if a["minimum"]:
            return a
        x*=2
    raise ArithmeticError("cutoff violated")


if __name__=="__main__":
    p=ArgumentParser(description=__doc__)
    p.add_argument("k",type=int)
    p.add_argument("--box",type=int)
    p.add_argument("--certificate",action="store_true")
    args=p.parse_args()
    res=solve(args.k,args.certificate) if args.box is None else compute(args.k,args.box,args.certificate)
    print(json.dumps(res,separators=(",",":")))
