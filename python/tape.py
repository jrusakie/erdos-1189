"""Synthesize a Tape certificate without forming full tensors.

Starting from a catalogue and one vector, algebra of finite layered
programs constructs W,Q,R, using Fermat inversion and two-sided rank
compression. The dedicated verifier in verify_tape.py is independent.
"""
from argparse import ArgumentParser
from collections import defaultdict
from math import lcm
import json
from cross import Oracle,stock
from field_read import Incomplete,factors


def accumulate(y,i,c,p):
    t=(y.get(i,0)+c)%p
    if t:
        y[i]=t
    else:
        y.pop(i,None)


def out(A,a,i,j,c):
    if c:
        A.setdefault(a,{}).setdefault(i,{})[j]=c


def product_vector(V,W,p):
    return {(i,j):a*b%p for i,a in V.items() for j,b in W.items()}


def union_vector(V,W,p,s):
    return {(i,j):a*sign%p for i,(D,sign) in enumerate(((V,1),(W,s))) for j,a in D.items()}


def expand(V,y,p):
    """Express y in an echelon basis, extending that basis as needed."""
    coeff={}
    while y:
        j=min(y)
        c=y[j]
        if j not in V:
            r=len(V)
            u=pow(c,-1,p)
            V[j]=(r,{i:a*u%p for i,a in y.items()})
            coeff[r]=c
            break
        r,w=V[j]
        coeff[r]=c
        for i,a in w.items():
            accumulate(y,i,-c*a,p)
    return coeff


class Train:
    def __init__(self,L,T,R,p):
        self.L,self.T,self.R,self.p=L,T,R,p

    def turn(self):
        M=[]
        for B in reversed(self.T):
            H={}
            for s,U in B.items():
                for i,row in U.items():
                    for j,c in row.items():
                        out(H,s,j,i,c)
            M.append(H)
        return Train(self.R,M,self.L,self.p)

    def left(self):
        # Restriction to linearly reachable rows. Rectangular states
        # on successive layers are allowed (pad with zeros if needed).
        p=self.p
        live=[(0,self.L)]
        T=[]
        for B in self.T:
            V={}
            C={}
            for s,U in B.items():
                for i,v in live:
                    y={}
                    for d,e in v.items():
                        for j,c in U.get(d,{}).items():
                            accumulate(y,j,e*c,p)
                    for j,w in expand(V,y,p).items():
                        out(C,s,i,j,w)
            T.append(C)
            live=list(V.values())
        R={}
        for i,v in live:
            a=sum(c*self.R.get(j,0) for j,c in v.items())%p
            if a:
                R[i]=a
        return Train({0:1},T,R,p)

    def compress(self):
        return self.left().turn().left().turn()

    def plus(self,B,s=1):
        p=self.p
        H=[]
        for X,Y in zip(self.T,B.T,strict=True):
            Z={}
            for t,C in enumerate((X,Y)):
                for a,D in C.items():
                    for i,row in D.items():
                        for j,c in row.items():
                            out(Z,a,(t,i),(t,j),c)
            H.append(Z)
        return Train(union_vector(self.L,B.L,p,s),H,union_vector(self.R,B.R,p,1),p).compress()

    def times(self,B,token=None):
        p=self.p
        H=[]
        for layer,(X,Y) in enumerate(zip(self.T,B.T,strict=True)):
            Z={}
            for a,D in X.items():
                for b in (Y.keys() if token is not None else (a,)):
                    if b not in Y:
                        continue
                    s=a if token is None else (a,token[layer],b)
                    for i,r in D.items():
                        for j,t in Y[b].items():
                            for u,v in product_vector(r,t,p).items():
                                out(Z,s,(i,j),u,v)
            H.append(Z)
        return Train(product_vector(self.L,B.L,p),H,product_vector(self.R,B.R,p),p).compress()

    def inverse(self):
        # 0 is sent to 0.
        e=self.p-2
        B=self
        Y=None
        while e:
            if e%2:
                Y=B if Y is None else Y.times(B)
            e//=2
            if e:
                B=B.times(B)
        return Y

    def nonzero(self,alphabet):
        """One word with nonzero value, respecting letter restrictions."""
        V=[(self.R,())]
        for C,allows in zip(reversed(self.T),reversed(alphabet),strict=True):
            H={}
            nextV=[]
            for a in allows:
                for v,s in V:
                    y={}
                    for i,t in C.get(a,{}).items():
                        e=sum(w*v.get(j,0) for j,w in t.items())%self.p
                        if e:
                            y[i]=e
                    n=len(H)
                    expand(H,dict(y),self.p)
                    if len(H)>n:
                        nextV.append((y,(a,)+s))
            V=nextV
        for v,s in V:
            if sum(c*v.get(i,0) for i,c in self.L.items())%self.p:
                return s
        return None

    def show(self):
        E=[]
        for B in self.T:
            H=[]
            for s,D in B.items():
                label=s if type(s) is tuple else (s,)
                for i,row in D.items():
                    for j,w in row.items():
                        H.append([i,*label,j,w])
            E.append(sorted(H))
        return {"left":sorted(self.L.items()),"right":sorted(self.R.items()),"arcs":E}


def total(terms):
    it=iter(terms)
    h=next(it)
    for t in it:
        h=h.plus(t)
    return h


def rectangle(options,p):
    return Train({0:1},[{a:{0:{0:1}} for a in O} for O in options],{0:1},p)


def tracker(domains,kernel,accept,p):
    T=[]
    S={0}
    for i,D in enumerate(domains):
        X={}
        H=set()
        for u in S:
            for a in D:
                b=kernel(i,u,a)
                H.add(b)
                out(X,a,u,b,1)
        T.append(X)
        S=H
    return Train({0:1},T,{i:1 for i in S if accept(i)},p).compress()


def fault(U,k,letters,p):
    L=lcm(*U)
    pp={}
    for d in U:
        for t,q in factors(d):
            pp[t]=max(pp.get(t,1),q)
    g=tracker(letters,lambda i,t,z:min(t+int(z>0),k+1),lambda t:t>k,p)
    for m in pp.values():
        u=tracker(letters,lambda i,t,z:(t+z*(L//U[i]))%m,lambda t:t!=0,p)
        g=g.plus(u)
    return g


def hits(U,marks,p):
    domains=[range(d) for d in U]
    w=[1]
    for d in U:
        w.append(w[-1]*d)
    return total(tracker(domains,lambda i,t,z:(t+z*w[i])%d,lambda t:t==r,p)
                 for d,r in marks.items())


def synthesize(c,A):
    k,p,r,x=(c[d] for d in ("k","prime","depth","height"))
    U=stock(k,x)
    letters=[range(r+2) for _ in U]
    zero=rectangle([[0]]*len(U),p)
    one=rectangle(letters,p)
    # W is the sparse vector. Lift a column letter to b or b+1.
    def terms(lift):
        for v,K in c["weights"]:
            prices=dict(K)
            opt=[range(prices.get(d,0),prices.get(d,0)+1+int(lift)) for d in U]
            h=rectangle(opt,p)
            h.L[0]=v
            yield h
    W=total(terms(False)).compress()
    gap=zero.plus(total(terms(True)),-1)
    g=fault(U,k,letters,p)
    Q=gap.times(g.inverse())
    F=gap.plus(g.times(Q),-1)
    e=F.nonzero([I if d in A else [0] for d,I in zip(U,letters)])
    if e is None:
        raise Incomplete("no nonzero entry on the proposed optimum")
    # Assign the value on each word to its first contained positive
    # support, via multiplication by rectangular indicator functions.
    R=None
    unused=F
    for C,a in c["positive"]:
        if not (len(C)==k and x in C or len(C)<k and not set(C)<=set(A)):
            raise ValueError("the proposed winner or the catalogue is inconsistent")
        I=rectangle([range(1,r+2) if d in C else range(r+2) for d in U],p)
        assigned=unused.times(I)
        unused=unused.plus(assigned,-1)
        marks=dict(zip(C,a,strict=True))
        token=tuple(1+marks[d] if d in C else 0 for d in U)
        h=hits(U,marks,p)
        piece=assigned.times(h.inverse(),token)
        R=piece if R is None else R.plus(piece)
    if unused.nonzero(letters) is not None:
        raise Incomplete("unexplained residual")
    return {"k":k,"x":x,"depth":r,"prime":p,"support":A,"word":e,
            "W":W.show(),"Q":Q.show(),"R":R.show()}


def make(k,x,r,limit=None):
    if not (k>=5 and x>=k+1 and 0<=r<=k+1):
        raise ValueError("parameters outside the intended domain")
    c=Oracle(k,r,limit).catalogue(x)
    S=[A for A,_ in c["positive"] if len(A)==k]
    if not S or min(map(max,S))!=x:
        raise ValueError("wrong proposed height")
    return synthesize(c,S[0])


def main():
    parser=ArgumentParser(description=__doc__)
    parser.add_argument("k",type=int)
    parser.add_argument("x",type=int)
    parser.add_argument("depth",type=int)
    parser.add_argument("--limit",type=int,help="work limit for the catalogue builder")
    a=parser.parse_args()
    c=make(a.k,a.x,a.depth,a.limit)
    from verify_tape import verify
    verify(c)
    print(json.dumps(c,indent=2))


if __name__=="__main__":
    main()
