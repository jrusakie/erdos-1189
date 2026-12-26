"""One growing elimination for m(k), with no support or marks as input.

Python 3.10+. At a shallow depth an emission must first pass the
positive reader. Otherwise the trial is inconclusive. The result is
checked independently by verify_sweep.py, including all deletions.
"""
from argparse import ArgumentParser
from collections import Counter,defaultdict
from itertools import product
from math import comb,lcm
import json
from field_read import Incomplete,factors,prime,read
from verify_sweep import verify


def arrivals(k):
    # A label is released only once. The last height is a termination
    # bound. No list of that length or containing its divisors is built.
    pending=defaultdict(list)
    for x in range(2,3*2**(k-3)+1):
        info=list(factors(x))
        if all(q<=k for q,_ in info):
            at=max([x]+[q*Q for q,Q in info])
            pending[at].append(x)
        if x in pending:
            yield x,pending.pop(x)


class Elimination:
    def __init__(self,k,r,limit=None):
        self.k=k
        self.r=r
        self.p=next(p for p in range(k+1,2*k+1) if prime(p))
        self.limit=limit
        self.stats=Counter()
        self.pivots={}
        self.block=[]
        self.positive=[]
        self.reads=[]
        self.names=[]

    def guard(self,n):
        if self.limit is not None and n>self.limit:
            raise Incomplete("trial limit exceeded")

    def live(self,mask):
        return not any(b&mask==b for b in self.block)

    def half(self,L,names,seed,cap):
        # Merge equal *charges* by buckets, retaining every index.
        T=[defaultdict(list) for _ in range(cap+1)]
        for a in seed:
            M=sum(1<<d for d,e in a)
            t=sum((L//d)*e for d,e in a)%L
            T[len(a)][t].append((M,a))
            self.stats["partial"]+=1
        for d in names:
            for j in range(cap,0,-1):
                for charge,earlier in T[j-1].items():
                    for M,a in earlier:
                        N=M|(1<<d)
                        if self.live(N):
                            self.stats["partial"]+=self.r+1
                            self.guard(self.stats["partial"])
                            for t in range(1,self.r+2):
                                T[j][(charge+(L//d)*t)%L].append((N,a+((d,t),)))
        return T

    def feed(self,d,L):
        # d is the last admitted label of this group of rows.
        cut=(len(self.names)+1)//2
        left=self.half(L,self.names[:cut],[()],self.k-1)
        seed=[((d,t),) for t in range(1,self.r+2)]
        right=self.half(L,self.names[cut:],seed,self.k)
        self.names.append(d)
        for size in range(1,self.k+1):
            for i in range(size):
                T=right[size-i]
                for charge,A in left[i].items():
                    B=T.get((-charge)%L,())
                    if not B:
                        continue
                    for u,a in A:
                        for v,b in B:
                            self.stats["joined"]+=1
                            self.guard(self.stats["joined"])
                            if self.live(u|v):
                                self.visit(u|v,tuple(sorted(a+b)))
                            else:
                                self.stats["skipped"]+=1

    def row(self,a):
        # Each row has at most 2^k nonzeros, whatever the depth.
        opts=(range(e-1,min(e,self.r)+1) for _,e in a)
        return {tuple((d,t) for (d,e),t in zip(a,b) if t):1 for b in product(*opts)}

    def visit(self,mask,a):
        v=self.row(a)
        y=int(not a)
        p=self.p
        self.stats["rows"]+=1
        while v:
            i=max(v)
            t=v[i]
            if i not in self.pivots:
                inv=pow(t,-1,p)
                self.stats["stored"]+=len(v)
                self.guard(self.stats["stored"])
                self.pivots[i]={b:(c*inv)%p for b,c in v.items()},(y*inv)%p
                return
            H,z=self.pivots[i]
            y=(y-t*z)%p
            for b,c in H.items():
                w=(v.get(b,0)-t*c)%p
                if w:
                    v[b]=w
                else:
                    v.pop(b,None)
        if not y:
            self.stats["consistent"]+=1
            return
        S=tuple(d for d,_ in a)
        self.guard((self.r+2)**len(S))
        report={"support":S}
        self.reads.append(report)
        words=read(S,self.r,report,self.limit)
        if not words:
            raise Incomplete(f"unconfirmed emission {S}")
        self.block.append(mask)
        self.positive.append((S,words[0]))

    def vector(self):
        # Chosen pivots have value one and all remaining keys are smaller.
        w={}
        for i in sorted(self.pivots):
            H,z=self.pivots[i]
            w[i]=(z-sum(v*w.get(b,0) for b,v in H.items() if b!=i))%self.p
        return [(v,i) for i,v in w.items() if v]

    def run(self):
        self.visit(0,())
        for x,new in arrivals(self.k):
            L=lcm(*self.names,*new)
            for d in new:
                self.feed(d,L)
            if any(len(A)==self.k for A,_ in self.positive):
                n=len(self.names)
                self.guard(sum(comb(n,j) for j in range(min(n,self.k)+1)))
                return {"k":self.k,"height":x,"depth":self.r,"prime":self.p,
                        "positive":self.positive,"weights":self.vector()}
        raise Incomplete("no emission in the available range")


def solve(k,depth=None,limit=None):
    if k<5:
        raise ValueError("the domain starts at k = 5")
    if depth is not None and depth<0:
        raise ValueError("negative depth")
    steps=[]
    last=k+1 if depth is None else min(k+1,depth)
    for r in range(last+1):
        engine=Elimination(k,r,limit)
        try:
            cert=engine.run()
        except Incomplete as e:
            if r==k+1 and limit is None:
                raise ArithmeticError("failure at the proved depth") from e
            steps.append({"depth":r,"inconclusive":str(e)})
            continue
        verify(cert)
        stats={"trials":steps,"depth":r,"rank":len(engine.pivots),
               "totals":engine.stats,"readout":engine.reads}
        return cert,stats
    raise Incomplete("no certificate within the trial limits")


if __name__=="__main__":
    cli=ArgumentParser(description=__doc__)
    cli.add_argument("k",type=int)
    cli.add_argument("--depth",type=int,help="maximum shallow trial depth")
    cli.add_argument("--limit",type=int,help="cap individual index and entry counts")
    cli.add_argument("--stats",action="store_true",help="write measurements to stderr")
    args=cli.parse_args()
    try:
        record,stats=solve(args.k,args.depth,args.limit)
    except Incomplete as error:
        raise SystemExit(f"Inconclusive: {error}") from error
    if args.stats:
        import sys
        print(json.dumps(stats),file=sys.stderr)
    print(json.dumps(record,separators=(",",":")))

