"""One minimum cover, with immediate projection of the selected labels.

A state is (covered points, price), retaining a least degree and one
predecessor chain. No used-set key. Collision resolution forbids a
disputed label in one of the two zones and tries the other ban as well.
"""
from functools import lru_cache
from itertools import product
from math import lcm
from adaptive import Witnesses
from rule import factorization, parameters

def sieve(D,k):
    """Eliminate rows impossible in any irreducible core of size <= k."""
    def cost(n):
        return sum((p-1)*e for p,e in factorization(n))
    while D:
        bad={d for d in D if cost(d)>=k}
        groups={}
        for d in D:
            for p,e in factorization(d):
                for i in range(1,e+1):
                    groups.setdefault((p,i),[]).append(d)
        for (p,i),group in groups.items():
            if len(group)<p or len(group)==p and cost(lcm(*group))>=k:
                bad.update(group)
        if not bad:
            break
        D=tuple(d for d in D if d not in bad)
    return D

def best(candidates):
    return min((v for v in candidates if v is not None),key=len,default=None)

class Scalar:
    def __init__(self,U,k,stats):
        self.U=U
        self.k=k
        self.stats=stats
        self.n=lcm(*U)
        self.all=(1<<self.n)-1
        self.inks={d:tuple(self.all//((1<<d)-1)<<a for a in range(d)) for d in U}

    def table(self,H,U,cap,charge=None,budget=0,partial=False):
        if cap<0:
            return {}
        frontier={(0,0):()}
        if not H:
            return frontier
        maxima=[max((H&m).bit_count() for m in self.inks[d]) for d in U]
        for j,d in enumerate(U):
            options={}
            for a,m in enumerate(self.inks[d]):
                h=m&H
                c=charge[d][a] if charge else 0
                if h and c<=budget:
                    options.setdefault((h,c),a)
            # Optimistic bound on the number of additional points.
            extra=[0]
            for t in sorted(maxima[j+1:],reverse=True)[:cap]:
                extra.append(extra[-1]+t)
            updated={}
            def offer(mask,e,path):
                if not partial and (mask^H).bit_count()>extra[min(len(extra)-1,cap-len(path))]:
                    return
                key=(mask,e)
                if key not in updated or len(path)<len(updated[key]):
                    updated[key]=path
            for (mask,e),path in frontier.items():
                offer(mask,e,path)
                if len(path)==cap or mask==H:
                    continue
                for (h,c),a in options.items():
                    if e+c<=budget and (mask|h)!=mask:
                        self.stats["mask transitions"]+=1
                        offer(mask|h,e+c,path+((d,a),))
            frontier=updated
            self.stats["peak scalar layer"]=max(self.stats["peak scalar layer"],len(frontier))
            if not frontier:
                break
        return frontier

    def minimum(self,H,U,cap,charge=None,budget=0):
        tab=self.table(H,U,cap,charge,budget)
        return best(path for (mask,c),path in tab.items() if mask==H)

    def contest(self,H,G,I,cap,total):
        @lru_cache(maxsize=256)
        def local(H,U):
            return self.minimum(H,U,cap)
        @lru_cache(maxsize=256)
        def solve(U,V):
            self.stats["contest nodes"]+=1
            L=local(H,U)
            if L is None:
                return None
            R=local(G,V)
            if R is None or len(L)+len(R)>total:
                return None
            clash=set(dict(L))&set(dict(R))
            if not clash:
                return L+R
            d=min(clash)
            self.stats["collisions"]+=1
            return best((solve(tuple(i for i in U if i!=d),V),
                         solve(U,tuple(i for i in V if i!=d))))
        try:
            return solve(I,I)
        finally:
            solve.cache_clear()
            local.cache_clear()

    def split(self,p,r,K):
        outer=tuple(d for d in self.U if d%p)
        inner=tuple(d for d in self.U if not d%p)
        zone=sum(1<<z for z in range(r,self.n,p))
        for (m,_),path in self.table(self.all,outer,K,partial=True).items():
            rest=self.all^m
            ans=self.contest(rest&zone,rest&~zone,inner,K-len(path),self.k-len(path))
            if ans is not None:
                yield path+ans

    def paths(self,cuts,T):
        for p,r in cuts:
            # Fewer than 2T eligible rows cannot witness this alternative.
            if sum(d%p==0 for d in self.U)>=2*T:
                yield from self.split(p,r,max(0,self.k-T))
        for signs in product((False,True),repeat=len(cuts)):
            costs={d:tuple(int(any(d%p==0 and (a%p==r)==v
                                    for (p,r),v in zip(cuts,signs))) for a in range(d))
                   for d in self.U}
            yield self.minimum(self.all,self.U,self.k,costs,len(cuts)*(T-1))

    def solve(self):
        path=best(self.paths(*parameters(self.k)))
        if path is None:
            return None
        if len(dict(path))!=len(path):
            raise ArithmeticError("a label used twice")
        rows=sorted(path)
        return tuple(d for d,_ in rows),tuple(a for _,a in rows)

def shortest(k,D,stats):
    B=sieve(D,k)
    if len(B)<5 or k<5:
        return None
    n=lcm(*B)
    if sum(n//d for d in B[:k])<n:
        return None
    stats["scalar transfers"]+=1
    return Scalar(B,k,stats).solve()

class Numeric(Witnesses):
    def marks(self,A):
        if A not in self.known:
            self.stats["placement checks"]+=1
            hit=shortest(self.k,A,self.stats)
            if hit is None:
                self.known[A]=None
            else:
                C,w=hit
                t=dict(zip(C,w))
                self.known[A]=tuple(t.get(d,0) for d in A)
        return self.known[A]
