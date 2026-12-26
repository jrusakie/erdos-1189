"""Implicit modular separation for the least largest modulus (Python 3.10+).

Rows and columns are queried by propagating bases of partial incidence
vectors. Even the local neighbours need not be listed. The algorithms
Global and Profile in the paper have separately proved implementations
in Lean. Tie breaking and caching in this file can differ from Lean.
"""
from argparse import ArgumentParser
from collections import Counter
import json
from math import lcm
from direct import dispatch
from field_read import Incomplete,factors,prime,read
from verify_sweep import verify


def stock(k,x):
    return tuple(d for d in range(2,x+1)
                 if all(p<=k and p*Q<=x for p,Q in factors(d)))


def core(U):
    """Fixed point of the prime-power multiplicity cut."""
    for _ in range(len(U)):
        V=tuple(d for d in U if all(sum(u%Q==0 for u in U)>=p
                                     for p,Q in factors(d)))
        if V==U:
            break
        U=V
    return U


def add(v,a,w,p):
    """In-place v <- v + a w for sparse vectors."""
    a%=p
    if not a:
        return
    for i,c in w.items():
        z=(v.get(i,0)+a*c)%p
        if z:
            v[i]=z
        else:
            v.pop(i,None)


def crosses(e,b):
    return all(x-y in (0,1) for x,y in zip(e,b))


def row(e,B,p):
    return sum(c for b,c in B.items() if crosses(e,b))%p


def column(b,A,p):
    return sum(c for e,c in A.items() if crosses(e,b))%p


def admit(base,mask,p):
    # Every partial signal is a vector of zeroes and ones.
    v={}
    while mask:
        pivot=mask.bit_length()-1
        mask^=1<<pivot
        v[pivot]=1
    while v:
        i=max(v)
        if i not in base:
            y=pow(v[i],-1,p)
            base[i]={j:b*y%p for j,b in v.items()}
            return True
        add(v,-v[i],base[i],p)
    return False


def accepts(S,policy):
    kind,V=policy
    if kind=="literal":
        return all(not set(C)<=set(S) for C in V)
    if kind=="free":
        return all(dispatch(C,S)[0] is None for C in V)
    if kind=="donor":
        return dispatch(S,V)[0] is not None
    raise ValueError("unrecognized policy")


def colours(U,policy):
    # Equal multiplicities suffice, not just equality of sets of types.
    kind,V=policy
    if kind=="literal":
        return [tuple(i for i,C in enumerate(V) if d in C) for d in U]
    if kind=="free":
        G=sorted(set().union(*V))
        return [tuple(g for g in G if g%d==0) for d in U]
    if kind=="donor":
        return [tuple(v for v in V if d%v==0) for d in U]
    raise ValueError("unrecognized policy")


def places(U,policy):
    types=colours(U,policy)
    radix=1
    location={}
    for c,n in Counter(types).items():
        location[c]=radix
        radix*=n+1
    return [location[c] for c in types]


def sparse(U,v):
    return [(v[b],[(i,a) for i,a in zip(U,b) if a]) for b in sorted(v)]


class Oracle:
    def __init__(self,k,r,limit=None):
        self.k,self.r,self.limit=k,r,limit
        self.p=next(q for q in range(k+1,2*k+1) if prime(q))
        self.stats=Counter()
        self.reads=[]
        self.logs=[]

    def guard(self,n):
        if self.limit is not None and n>self.limit:
            raise Incomplete("work limit exceeded")

    def query(self,U,k,policy,w,transposed=False):
        """One word with nonzero error, or None. Letters are processed
        from the right, and only independent representatives survive."""
        self.stats["column queries" if transposed else "row queries"]+=1
        keys=list(w)
        W=len(keys)
        D=W+int(not transposed)
        if D==0:
            return None
        # The extra signal is 1 iff all letters so far are zero.
        live=[((0,0,0),(),(1<<D)-1)]
        if transposed:
            L=1
            inc=[0]*len(U)
            symbols=range(self.r+1)
        else:
            L=lcm(*U)
            inc=places(U,policy)
            symbols=range(self.r+2)
        subperiod=[1]
        if not transposed:
            for d in U:
                subperiod.append(lcm(subperiod[-1],d))
        for i in reversed(range(len(U))):
            step=L//U[i]
            unit=1 if transposed else L//subperiod[i]
            masks=[]
            for a in symbols:
                m=(1<<W) if not transposed and not a else 0
                for j,b in enumerate(keys):
                    delta=b[i]-a if transposed else a-b[i]
                    if delta in (0,1):
                        m|=1<<j
                masks.append(m)
            bases={}
            layer=[]
            for (s,t,u),e,h in live:
                for a,m in enumerate(masks):
                    mask=h&m
                    if not mask or (not transposed and s==k and a):
                        continue
                    g=(0,0,0) if transposed else (
                        s+int(a>0),(t+a*step)%L,u+(inc[i] if a else 0))
                    # Charges still to come are all multiples of unit.
                    # If the cardinality bound is tight they are all zero.
                    if g[1] and (g[0]==k or g[1]%unit):
                        continue
                    self.stats["attempted signals"]+=1
                    self.guard(self.stats["attempted signals"])
                    base=bases.setdefault(g,{})
                    if admit(base,mask,self.p):
                        layer.append((g,(a,)+e,mask))
                        if len(base)>D:
                            raise ArithmeticError("basis width exceeded")
                        self.stats["max rank per state"]=max(
                            self.stats["max rank per state"],len(base))
            self.stats["kept signals"]+=len(layer)
            self.stats["max states in a layer"]=max(
                self.stats["max states in a layer"],len(bases))
            self.stats["max representatives"]=max(self.stats["max representatives"],len(layer))
            live=layer
            if not live:
                return None
        if transposed:
            return next((b for _,b,_ in live if column(b,w,self.p)),None)
        for (s,t,_),e,h in sorted(live):
            if t:
                continue
            if (int(s==0)-row(e,w,self.p))%self.p:
                S=tuple(i for i,a in zip(U,e) if a)
                if accepts(S,policy):
                    return e
        return None

    def fit(self,U,policy,k=None):
        """Return (True, signed row combination) or (False, prices).
        The active frame is a sum of rank-one corrections."""
        if k is None:
            k=self.k
        self.stats["separations"]+=1
        p=self.p
        w={}
        frame=[]
        H=set()
        J=set()
        zero=(0,)*len(U)
        while True:
            e=self.query(U,k,policy,w)
            if e is None:
                return False,w
            if e in H:
                raise ArithmeticError("lost an earlier constraint")
            A={e:1}
            for C,D in frame:
                add(A,-row(e,D,p),C,p)
            b=self.query(U,k,None,A,True)
            if b is None:
                if not A.get(zero,0):
                    raise ArithmeticError("homogeneous relation")
                self.stats["conflicts"]+=1
                return True,A
            if b in J:
                raise ArithmeticError("repeated pivot column")
            B={b:1}
            for C,D in frame:
                add(B,-column(b,C,p),D,p)
            y=column(b,A,p)
            if not y or y!=row(e,B,p):
                raise ArithmeticError("row/column mismatch")
            inv=pow(y,-1,p)
            V={i:v*inv%p for i,v in B.items()}
            add(w,int(e==zero)-row(e,w,p),V,p)
            H.add(e)
            J.add(b)
            if not A.keys()<=H or not V.keys()<=J or not w.keys()<=J:
                raise ArithmeticError("unexpected key")
            frame.append((A,V))
            self.stats["crossings"]+=1
            self.stats["max pivots"]=max(self.stats["max pivots"],len(H))
            self.stats["max prices"]=max(self.stats["max prices"],len(w))

    def marks(self,S):
        """Separate optional decoder. No Cartesian search over marks."""
        self.guard((self.r+2)**len(S))
        report={"labels":S}
        self.reads.append(report)
        words=read(S,self.r,report,self.limit)
        if not words:
            raise Incomplete("unconfirmed positive")
        return words[0]

    def trim(self,U,policy,descending=True):
        """One greedy pass. Drop a label without retesting if an
        incompatible combination survives literally upon its removal."""
        D=U
        clash,v=self.fit(D,policy)
        if not clash:
            return None,v
        for d in sorted(U,reverse=descending):
            T=tuple(i for i in D if i!=d)
            j=D.index(d)
            if all(a[j]==0 for a in v):
                self.stats["omissions without a query"]+=1
                D=T
                v={a[:j]+a[j+1:]:c for a,c in v.items()}
                continue
            clash,fresh=self.fit(T,policy)
            if clash:
                D=T
                v=fresh
        if not 0<len(D)<=self.k or not accepts(D,policy):
            raise Incomplete("an incompatibility is not a permitted witness")
        return D,v

    def catalogue(self,x):
        U=stock(self.k,x)
        W=[]
        while True:
            P=("literal",tuple(S for S,_ in W))
            A,v=self.trim(U,P)
            if A is None:
                break
            W.append((A,self.marks(A)))
        return {"k":self.k,"height":x,"depth":self.r,"prime":self.p,
                "positive":W,"weights":sparse(U,v)}

    def profile(self,x):
        U=core(stock(self.k,x))
        short=[]
        while True:
            P=("free",tuple(G for G,_ in short))
            A,v=self.trim(U,P)
            self.logs.append({"ceiling":x,"choice":A})
            if A is None:
                return None
            if len(A)==self.k:
                marks=self.marks(A)
                break
            G,_=self.trim(U,("donor",A),False)
            if G is None or G in P[1] or len(G)>=self.k:
                raise Incomplete("missing shorter generator")
            self.logs[-1]["source"]=G
            short.append((G,self.marks(G)))
        # Identify two stand-alone exclusion vectors. The first is for
        # every proper subset with arbitrary new marks. The second excludes
        # every k-set in the earlier stock not already blocked.
        V=core(stock(self.k,max(A)-1))
        clash,u=self.fit(A,("literal",()),self.k-1)
        if clash:
            raise Incomplete("cannot exclude a proper subset")
        clash,v=self.fit(V,P)
        if clash:
            raise Incomplete("unresolved earlier height")
        return {"k":self.k,"m":max(A),"depth":self.r,"prime":self.p,
                "support":A,"marks":marks,"short":short,
                "deletions":sparse(A,u),"lower":sparse(V,v)}


def solve(k,depth=None,limit=None):
    if k<5:
        raise ValueError("the domain starts at k = 5")
    high=min(k+1,depth) if depth is not None else k+1
    if high<0:
        raise ValueError("negative depth")
    steps=[]
    for r in range(high+1):
        engine=Oracle(k,r,limit)
        try:
            x=k+1
            while x<=2*(3*2**(k-3)):
                if limit is not None and x>limit:
                    raise Incomplete("height limit exceeded")
                c=engine.profile(x)
                if c:
                    from verify_cross import verify_pair
                    verify_pair(c)
                    return c,dict(depth=r,trials=steps,totals=engine.stats,
                                  rounds=engine.logs,readout=engine.reads)
                x*=2
            raise Incomplete("no success in the height range")
        except Incomplete as exc:
            if r==k+1 and limit is None:
                raise ArithmeticError("failure at the proved depth") from exc
            steps.append({"depth":r,"inconclusive":str(exc)})
    raise Incomplete("no certificate within the trial limits")


def main():
    parser=ArgumentParser(description=__doc__)
    parser.add_argument("k",type=int)
    parser.add_argument("--depth",type=int,help="highest trial depth")
    parser.add_argument("--limit",type=int,help="work limit per trial")
    parser.add_argument("--catalogue",type=int,metavar="X",help="emit all degrees through this ceiling")
    parser.add_argument("--stats",action="store_true")
    args=parser.parse_args()
    if args.catalogue is None:
        c,s=solve(args.k,args.depth,args.limit)
    else:
        if args.k<5 or args.catalogue<1 or args.depth is None or not 0<=args.depth<=args.k+1:
            parser.error("catalogue mode needs k >= 5, X > 0 and a fixed valid depth")
        o=Oracle(args.k,args.depth,args.limit)
        c=o.catalogue(args.catalogue)
        verify(c,minimum=False)
        s=dict(totals=o.stats,readout=o.reads)
    if args.stats:
        import sys
        print(json.dumps(s,indent=2),file=sys.stderr)
    print(json.dumps(c,indent=2))


if __name__=="__main__":
    main()
