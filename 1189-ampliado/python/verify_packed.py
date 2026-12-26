"""Independent, solver-free reader of the binary orbit transcript.

All identities are checked on all words by spanning suffixes, without
listing the words. The reader imports only the Python standard library.
It processes a transcript in the order dictated by (k,x).
"""
from fractions import Fraction
from math import isqrt, lcm
import json
from pathlib import Path
import sys


def require(q,why):
    if not q:
        raise ValueError(why)


def nat(x):
    return type(x) is int and x>=0


def prime(n):
    return n>=2 and all(n%d for d in range(2,isqrt(n)+1))


def ground(k,x):
    U=set(range(2,x+1))
    primes=[p for p in range(2,x+1) if prime(p)]
    while True:
        n=len(U)
        for p in primes:
            q=p
            while q<=x:
                M={d for d in U if d%q==0}
                if p>k or len(M)<p:
                    U-=M
                q*=p
        if n==len(U):
            return sorted(U)


def parity(a,b):
    return (a&b).bit_count()%2


class Program:
    def __init__(self,data,letters):
        self.w,self.left,self.arcs,self.tail=data
        require(isinstance(self.w,list) and len(self.w)==len(letters)+1 and
                all(nat(i) and 1<=i<=3200 for i in self.w),"bad widths")
        require(nat(self.left) and nat(self.tail) and
                self.left.bit_length()<=self.w[0] and self.tail.bit_length()<=self.w[-1],
                "bad boundary")
        require(len(self.arcs)==len(letters),"bad arity")
        for i,layer in enumerate(self.arcs):
            require(len(layer)==letters[i],"bad alphabet")
            for M in layer:
                require(len(M)==self.w[i] and
                        all(nat(row) and row.bit_length()<=self.w[i+1] for row in M),
                        "malformed matrix")

    def back(self,i,a,v):
        b=0
        for row in reversed(self.arcs[i][a]):
            b=2*b+parity(row,v)
        return b

    def value(self,word):
        require(len(word)==len(self.arcs),"wrong word length")
        v=self.tail
        for i in reversed(range(len(word))):
            v=self.back(i,word[i],v)
        return parity(self.left,v)


def literal(abc,test):
    return Program([[1]*(len(abc)+1),1,
                    [[[int(test(j,a))] for a in range(h)] for j,h in enumerate(abc)],1],abc)


def degree(abc,k,only):
    # Backwards DFA. State j records exactly j occupied sites of a suffix.
    m=min(k,len(abc))
    w=m+1
    head=(1<<k if k<=m else 0) if only else 2**w-1
    T=[[[1<<(j-int(a>0)) if j>=int(a>0) else 0 for j in range(w)]
        for a in range(h)] for h in abc]
    return Program([[w]*(len(abc)+1),head,T,1],abc)


def independent(basis,v):
    """Lowest-bit elimination. Keep the actual input suffix as witness."""
    while v:
        t=v&-v
        if t not in basis:
            basis[t]=v
            return True
        v^=basis[t]
    return False


def pack(a,b,c,widthA,widthB):
    # Direct sum of C with (1+A) tensor (1+B). The augmented coordinates
    # suffice for every Boolean operation used here. The starts and ends
    # are separate, so there is no assumption of uniform widths.
    a|=1<<widthA
    b|=1<<widthB
    z=c
    for _ in range(widthB+1):
        z<<=widthA+1
        if b&1:
            z|=a
        b>>=1
    return z


def exact(A,B,C,abc,fn,tag,read=None):
    """Prove C = fn(A,B), with an optional local transform of B.

    fn has bidegree at most (1,1), and the word maps are linear on
    columns. The product of formal widths is never a transition matrix.
    """
    live=[(A.tail,B.tail,C.tail)]
    for i in reversed(range(len(abc))):
        basis={}
        next_live=[]
        for a in range(abc[i]):
            s=read(i,a) if read else a
            for v,w,r in live:
                p=A.back(i,a,v)
                q=0 if s is None else B.back(i,s,w)
                t=C.back(i,a,r)
                if independent(basis,pack(p,q,t,A.w[i],B.w[i])):
                    next_live.append((p,q,t))
        live=next_live
    for v,w,r in live:
        require(fn(parity(A.left,v),parity(B.left,w))==parity(C.left,r),
                "failed identity "+tag)


def extremes(P,U):
    """A forward sweep optimizing costs with arbitrary linear cancellations."""
    def choose(add,start):
        work=[(start,P.left)]
        for i,d in enumerate(U):
            items=[]
            for c,v in work:
                for a in (0,1):
                    y=0
                    for j,row in enumerate(P.arcs[i][a]):
                        if (v>>j)&1:
                            y^=row
                    if y:
                        items.append((add(c,d) if a else c,y))
            basis={}
            work=[(c,y) for c,y in sorted(items) if independent(basis,y)]
        return min((c for c,y in work if parity(y,P.tail)),default=None)
    h=choose(max,0)
    q=choose(lambda c,d:c-Fraction(1,d),Fraction(0))
    return h,None if q is None else -q


def witness(rows,k,U,C,P):
    require(type(rows) is list and len(rows)==k,"wrong size")
    require(all(type(row) is list and len(row)==2 and all(map(nat,row))
                and row[0] in U and row[1]<row[0] for row in rows),"bad mark")
    m=dict(rows)
    require(len(m)==k,"repeated label")
    require(P.value([int(d in m) for d in U])==1,"reducible or losing")
    require(C.value([m[d]+1 if d in m else 0 for d in U])==1,"false placement")
    return max(m),sum(Fraction(1,d) for d in m)


def verify(t,k,x):
    require(nat(k) and nat(x) and k>=5,"bad parameters")
    require(set(t)=={"k","x","labels","minimum","reciprocal","width","detailed","passes"} and
            t["detailed"] is True and nat(t["k"]) and nat(t["x"]) and
            t["k"]==k and t["x"]==x,"wrong task")
    U=ground(k,x)
    require(t["labels"]==U and all(map(nat,t["labels"])),"wrong or incomplete pool")
    n=len(U)
    L=lcm(*U)
    abc=[1+i for i in U]
    it=iter(t["passes"])
    widths=[]
    def take(name):
        tag,data=next(it,(None,None))
        require(tag==name,"missing pass "+name)
        P=Program(data,abc)
        widths.append(max(P.w))
        return P
    A=take("origin")
    exact(literal(abc,lambda i,a:a!=1),degree(abc,k,False),A,abc,
          lambda a,b:(1-a)*b,"origin")
    period=L
    while period!=1:
        p=next(d for d in range(2,max(U)+1) if period%d==0)
        period//=p
        shift=period
        while shift<period*p:
            tag="all/"+str(shift)
            B=take(tag)
            exact(A,A,B,abc,lambda a,b:a*b,tag,
                  lambda i,a:1+(a-1+shift)%U[i] if a else 0)
            A=B
            shift*=2
    placement=A
    A=take("miss")
    exact(placement,placement,A,abc,lambda a,_:1-a,"miss")
    for j in reversed(range(n)):
        b=0
        while 2**b<U[j]:
            tag="none/%d/%d"%(j,b)
            B=take(tag)
            exact(A,A,B,abc,lambda a,b:a*b,tag,
                  lambda i,a:1+(a-1+2**b)%U[i] if i==j and a else a)
            A=B
            b+=1
        abc[j]=2
        B=take("drop/"+str(j))
        exact(A,A,B,abc,lambda a,_:a,"drop/"+str(j))
        A=B
    coverable=take("coverable")
    exact(A,A,coverable,abc,lambda a,_:1-a,"coverable")
    A=coverable
    for j in range(n):
        tag="essential/"+str(j)
        B=take(tag)
        exact(A,coverable,B,abc,lambda a,b:a*(1-b),tag,
              lambda i,a:a if i!=j else (0 if a else None))
        A=B
    P=take("size")
    exact(A,degree(abc,k,True),P,abc,lambda a,b:a*b,"size")
    require(next(it,False) is False and len(widths)==len(t["passes"]),"trailing step")
    require(nat(t["width"]) and t["width"]==max(widths),"incorrect compressed peak")
    h,q=extremes(P,U)
    if h is None:
        require(q is None and t["minimum"] is None and t["reciprocal"] is None,"false positive")
    else:
        require(witness(t["minimum"],k,U,placement,P)[0]==h,"wrong height")
        require(witness(t["reciprocal"],k,U,placement,P)[1]==q,"wrong optimum")
    return dict(k=k,x=x,m=h,R=None if q is None else str(q),
                width=max(widths),identities=len(widths))


if __name__=="__main__":
    if len(sys.argv)!=4:
        raise SystemExit("usage: verify_packed.py FILE k x")
    print(verify(json.loads(Path(sys.argv[1]).read_bytes()),int(sys.argv[2]),int(sys.argv[3])))
