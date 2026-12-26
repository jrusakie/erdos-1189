"""Finite two-branch transfer for Erdos 1189. Python 3.10+ and no dependencies.

The labels in a period are chosen inside the transfer. No supplied list of
supports is tested by this program. The path stored with each key is used
only for reconstruction. The matching Lean definitions are Grid.cycles,
Grid.splitPivot, Grid.pivots, Grid.onCycle, Grid.fastLayer and Grid.exactValue.
"""
from argparse import ArgumentParser
from collections import Counter
from itertools import product
from math import isqrt, lcm

def factorization(n):
    p=2
    while p*p<=n:
        if n%p==0:
            e=0
            while n%p==0:
                e+=1
                n//=p
            yield p,e
        p+=1
    if n>1:
        yield n,1

def periods(k,x,min_size=None):
    """Generate the candidates by adjoining one prime power at a time."""
    if min_size is None:
        min_size=k
    primes=[]
    for p in range(2,min(k,isqrt(x))+1):
        if all(p%q for q in primes if q*q<=p):
            primes.append(p)
    def visit(i,n,c,divs):
        if len(divs)-1>=min_size:
            yield n,tuple(sorted(d for d in divs if d>1))
        for j in range(i,len(primes)):
            p=primes[j]
            if c+p-1>=k:
                break
            pp=p
            cost=c+p-1
            added=list(divs)
            while cost<k and pp*p<=x:
                added.extend(a*pp for a in divs if a*pp<=x)
                yield from visit(j+1,n*pp,cost,tuple(added))
                pp*=p
                cost+=p-1
    yield from visit(0,1,0,(1,))

def parameters(k):
    b=max(2,isqrt(isqrt((k+2).bit_length()-1)))
    cuts=tuple((p,r) for p in range(2,b+1) for r in range(p))
    return cuts,1+k//((b+1)**3)

def minimal(solutions):
    out={}
    for s in sorted(solutions,key=int.bit_count):
        if not any(t&s==t for t in out):
            out[s]=solutions[s]
    return out

class Transfer:
    def __init__(self,N,U,k):
        self.N=N
        self.U=U
        self.k=k
        self.all=(1<<N)-1
        self.indices=tuple(range(len(U)))
        self.mask=[[((1<<N)-1)//((1<<d)-1)<<a for a in range(d)] for d in U]
        self.stats=Counter()

    def labels(self,mask):
        return tuple(self.U[i] for i in self.indices if mask>>i&1)

    def decode(self,s,path):
        m=dict(path)
        if len(m)!=len(path) or sum(1<<i for i in m)!=s:
            raise AssertionError("incorrect parent chain")
        return tuple(m[i] for i in self.indices if i in m)

    def exterior(self,indices,cap):
        states={(0,self.all):()}
        for i in indices:
            more={}
            for (s,h),path in states.items():
                if s.bit_count()<cap:
                    for a,z in enumerate(self.mask[i]):
                        more.setdefault((s|1<<i, h&~z),path+((i,a),))
            states.update(more)
        self.stats["exterior"]+=len(states)
        return states

    def first_gap(self,H,indices,cap,charge=None,allow=0):
        """Sparse table. Same state key as Grid.record, complemented on H."""
        if cap<0:
            return {}
        done={}
        layer={(0,H,0):()}
        while layer:
            self.stats["oriented" if charge else "local"]+=len(layer)
            nxt={}
            for (s,h,e),path in layer.items():
                if not h:
                    done.setdefault(s,path)
                    continue
                if s.bit_count()>=cap:
                    continue
                z=(h&-h).bit_length()-1
                for i in indices:
                    if s>>i&1:
                        continue
                    a=z%self.U[i]
                    q=e+(charge[i][a] if charge else 0)
                    if q<=allow:
                        key=s|1<<i,h&~self.mask[i][a],q
                        nxt.setdefault(key,path+((i,a),))
            layer=nxt
        return done

    def split(self,j,cap):
        p,r=j
        other=tuple(i for i,d in enumerate(self.U) if d%p)
        local=tuple(i for i,d in enumerate(self.U) if not d%p)
        zone=sum(1<<z for z in range(r,self.N,p))
        out={}
        for (s,h),path in self.exterior(other,cap).items():
            K=cap-s.bit_count()
            L=self.first_gap(h&zone,local,K)
            R=self.first_gap(h&~zone,local,K)
            self.stats["pairs"]+=len(L)*len(R)
            for a,l in L.items():
                for b,g in R.items():
                    if not a&b and (s|a|b).bit_count()<=self.k:
                        out.setdefault(s|a|b,path+l+g)
        return out

    def generate(self,cuts,T):
        if T<1:
            raise ValueError("use a positive threshold")
        split={}
        for j in cuts:
            split.update(self.split(j,max(0,self.k-T)))
        oriented={}
        for signs in product((False,True),repeat=len(cuts)):
            cost=[tuple(int(any(d%p==0 and (a%p==r)==v
                                    for (p,r),v in zip(cuts,signs))) for a in range(d))
                  for d in self.U]
            oriented.update(self.first_gap(self.all,self.indices,self.k,cost,len(cuts)*(T-1)))
        self.stats["split outputs"]=len(split)
        self.stats["oriented outputs"]=len(oriented)
        return split|oriented

    def run(self,cuts,T):
        return minimal(self.generate(cuts,T))

def layer(k,x,stats=None):
    if k<5:
        return {}
    out={}
    cuts,T=parameters(k)
    for n,U in periods(k,x):
        M=Transfer(lcm(*U),U,k)
        for mask,path in M.run(cuts,T).items():
            if mask.bit_count()!=k:
                continue
            A=M.labels(mask)
            if lcm(*A)==n:
                out[A]=M.decode(mask,path)
        if stats is not None:
            stats["periods"]+=1
            stats.update(M.stats)
    return out

def value(k,stats=None):
    if k<5:
        return None
    x=k+1
    for _ in range(k+1):
        answers=layer(k,x,stats)
        if answers:
            A=min(answers,key=lambda U:(max(U),U))
            return max(A),A,answers[A]
        x*=2
    raise AssertionError("missing a mathematically guaranteed layer")

if __name__=="__main__":
    parser=ArgumentParser(description=__doc__)
    parser.add_argument("k",type=int)
    args=parser.parse_args()
    if args.k<0:
        parser.error("k must be a natural number")
    stats=Counter()
    print(value(args.k,stats))
    print(dict(stats))
