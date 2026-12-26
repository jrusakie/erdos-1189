"""Two-sided certificates for a single height, Erdos 1189. Python 3.10+.

This is an alternative to constructing the full basis with slide.py.
It builds both sides by queries at extreme, still unexplained points.
The number of rounds is bounded without counting guessed residue words.
The individual covering queries and the matching diagram are exponential.
"""
from argparse import ArgumentParser
from collections import Counter
import json
from math import lcm
from rule import Transfer, parameters, factorization


def pool(x):
    return tuple(d for d in range(2,x+1) if all(p*p<=x for p,_ in factorization(d)))


def without(A,d):
    return tuple(a for a in A if a!=d)


def shrink(A):
    """Every covering support has an irreducible core. No core below
    the current support can contain a user of a deficient prime power.
    """
    while A:
        counts=Counter((p,j) for a in A for p,e in factorization(a) for j in range(1,e+1))
        bad=tuple(p**j for (p,j),t in counts.items() if t<p)
        if not bad:
            break
        A=tuple(a for a in A if all(a%q for q in bad))
    return A


class Witnesses:
    def __init__(self,k,x):
        self.k,self.x=k,x
        self.primes=tuple(p for p in range(2,x+1) if next(factorization(p))==(p,1))
        self.known={}
        self.stats=Counter()

    def marks(self,A):
        """One covering placement or None, allowing arbitrary marks at each call."""
        if A in self.known:
            return self.known[A]
        self.stats["placement checks"]+=1
        B=shrink(A)
        N=lcm(*B)
        marks=None
        if B!=A:
            w=self.marks(B)
            if w is not None:
                rows=dict(zip(B,w))
                marks=tuple(rows.get(a,0) for a in A)
        elif len(B)>=5 and sum(N//a for a in B)>=N:
            t=Transfer(N,B,self.k)
            self.stats["transfers"]+=1
            r=t.generate(*parameters(self.k))
            if r:
                path=next(iter(r.values()))
                rows=dict(path)
                marks=tuple(rows.get(i,0) for i in t.indices)
        self.known[A]=marks
        return marks

    def improve(self,A):
        for d in A:
            B=without(A,d)
            if self.marks(B) is not None:
                return B
        for d in A:
            for p in self.primes:
                e=p*d
                if e>self.x:
                    break
                if e not in A:
                    B=tuple(sorted(without(A,d)+(e,)))
                    if self.marks(B) is not None:
                        return B
        return A

    def promote(self,A):
        while True:
            B=self.improve(A)
            if B==A:
                return B
            if (len(B),-sum(B))>=(len(A),-sum(A)):
                raise ArithmeticError("non-decreasing local step")
            A=B


class Side:
    """One block of a matching signature. Bit T corresponds to the
    subset with index mask T. On the right keep just the subsets of
    size equal to the current degree, which generate the up-set.
    """
    def __init__(self,U,A,positive):
        self.positive=positive
        m=len(A)
        self.full=1<<((1<<m)-1)
        fullbits=2*self.full-1
        # Positions for subsets not containing slot i.
        lines=[(1<<i,fullbits//((1<<(1<<i))+1)) for i in range(m)]
        self.possible={
            d:tuple(lines[i] for i,a in enumerate(A)
                    if (a%d==0 if positive else d%a==0))
            for d in U
        }

    def extend(self,b,d):
        v=b if self.positive else 0
        for move,mask in self.possible[d]:
            v|=(b&mask)<<move
        return v


def relevant(U,k,P,N,stats):
    """Return one minimum-sum unanswered set or None.
    Store the path only to recover one representative per state.
    """
    sides=[Side(U,A,True) for A in P]+[Side(U,A,False) for A in N]
    start=(1,)*len(sides)
    rows=[{} for _ in range(k+1)]
    rows[0][start]=(0,())
    for i,d in enumerate(U):
        lo=max(0,k-len(U)+i+1)
        for t in range(min(i+1,k),max(lo,1)-1,-1):
            offers=rows[t]
            for sig,(c,path) in rows[t-1].items():
                stats["rank transitions"]+=1
                nxt=tuple(r.extend(v,d) for r,v in zip(sides,sig))
                if any(f&r.full for f,r in zip(nxt,sides[:len(P)])):
                    continue
                if t==k and any(nxt[len(P):]):
                    continue
                if nxt not in offers or c+d<offers[nxt][0]:
                    offers[nxt]=(c+d,path+(d,))
            # Retain no more matching possibilities on either side at
            # no greater price. For negative sides cardinality is fixed.
            kept={}
            for key in sorted(offers,key=lambda s:offers[s][0]):
                if not any(all(v&w==v for v,w in zip(smaller,key)) for smaller in kept):
                    kept[key]=offers[key]
            rows[t]=kept
        if lo:
            rows[lo-1]={}
        stats["peak signatures"]=max(stats["peak signatures"],sum(map(len,rows)))
    return min(rows[k].values(),default=(0,None))[1]


def certificates(k,x,universe=None):
    """When universe is supplied, a closed reply is relative to that pool.
    The witness of a found reply is always valid at height at most x.
    """
    if k<1 or x<0:
        raise ValueError("use positive k and nonnegative x")
    U=pool(x) if universe is None else tuple(sorted(universe))
    if len(set(U))!=len(U) or any(d<2 or d>x for d in U):
        raise ValueError("invalid test universe")
    P,N={},[]
    check=Witnesses(k,x)
    log=[]
    while True:
        check.stats["probes"]+=1
        A=relevant(U,k,P,N,check.stats)
        if A is None:
            result={"closed":True}
            break
        if check.marks(A) is None:
            if A in N:
                raise ArithmeticError("repeated negative")
            N.append(A)
            log.append((A,"wall"))
            continue
        B=check.promote(A)
        if len(B)==k:
            log.append((A,"witness",B))
            result={"closed":False,"support":B,"marks":check.marks(B)}
            break
        if B in P:
            raise ArithmeticError("repeated positive")
        P[B]=check.marks(B)
        log.append((A,"short",B))
    return {"k":k,"x":x,"pool":U,**result,"positive":list(P.items()),"negative":N,
            "rounds":log,"stats":dict(check.stats)}


if __name__=="__main__":
    cli=ArgumentParser(description=__doc__)
    cli.add_argument("k",type=int)
    cli.add_argument("x",type=int)
    cli.add_argument("--json",action="store_true")
    args=cli.parse_args()
    o=certificates(args.k,args.x)
    if args.json:
        print(json.dumps(o,indent=2))
    else:
        print(f"m({args.k}) {'>' if o['closed'] else '<='} {args.x}")
        if not o["closed"]:
            print("Moduli",*o["support"])
            print("Marks ",*o["marks"])
        print(len(o["positive"]),"short generators and",len(o["negative"]),"maximal losing sets.")
        print(o["stats"])
        print("Use --json for matching data and the individual queries.")

