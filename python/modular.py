"""An exact alternative evaluator for the minimum. Python 3.10+.

It finds the labels by a filtered modular rank test and the marks by
finite-field linear equations. It then builds rational certificates
checked by verify_signed.py. No congruence placements or proposed
supports are inputs. Counts and memory can still grow exponentially.
--depth bounds a trial. Inconclusive is never a certificate.
"""
from argparse import ArgumentParser
from itertools import combinations,product
from math import comb,isqrt,lcm
from collections import Counter
import json
from adaptive import pool
from direct import dispatch
from field_read import Incomplete,prime,read,reduce_column
from patterns import certify
from verify_signed import verify


def check(ok,message):
    if not ok:
        raise ArithmeticError(message)


def first_prime(x):
    y=isqrt(x)
    return next(p for p in range(y+1,2*max(y,1)+1) if prime(p))


def faces(n,k,r):
    yield (),0
    if r:
        for j in range(1,min(n,k)+1):
            for S in combinations(range(n),j):
                yield S,sum(1<<i for i in S)


def size(n,k,r):
    return sum(comb(n,j)*r**j for j in range(1+min(n,k)))


class Box:
    def __init__(self,k,x,r,limit,stats):
        self.U=U=pool(x)
        n=len(U)
        self.p=p=first_prime(x)
        self.stats=stats
        self.all=(1<<n)-1
        L=lcm(*U)
        check(L%p,"prime dividing the period")
        b=size(n,k,1)
        m=size(n,k,r)
        if limit is not None and max(m,b)>limit:
            raise Incomplete(f"raw columns {m} and vertex masks {b} exceed trial limit")
        jumps=[L//d for d in U]
        code=[(r+2)**i for i in range(n)]
        vertices={}
        for A,mask in faces(n,k,1):
            s=sum(jumps[i] for i in A)%L
            a=sum(code[i] for i in A)
            vertices.setdefault(s,[]).append((a,mask))
        # Integer radix r+2 ensures carry-free addition of a 0/1 vertex.
        raw=[]
        for S,mask in faces(n,k,r):
            for w in product(range(1,r+1),repeat=len(S)):
                s=(-sum(t*jumps[i] for i,t in zip(S,w)))%L
                a=sum(t*code[i] for i,t in zip(S,w))
                v=tuple((a+j,mask|B) for j,B in vertices.get(s,()) if (mask|B).bit_count()<=k)
                if v:
                    raw.append((mask,v))
        self.raw=raw
        stats["raw columns"]+=m
        stats["stored columns"]+=len(raw)
        stats["stored entries"]+=sum(len(v) for _,v in raw)

    def labels(self,M):
        return tuple(v for i,v in enumerate(self.U) if M>>i&1)

    def trim(self,allowed,reverse):
        # Allowed supports form a down-set. Disallowed base indices
        # can therefore be discarded as well.
        live={}
        def ok(mask):
            if mask not in live:
                live[mask]=allowed(self.labels(mask))
            return live[mask]
        if not ok(0):
            return None

        def test(M):
            self.stats["rank tests"]+=1
            base={}
            for S,v in self.raw:
                if S&M==S and ok(S):
                    col={i:1 for i,T in v if T&M==T and ok(T)}
                    if col and reduce_column(self.p,base,col)==0:
                        self.stats["exclusions"]+=1
                        return False
            return True

        A=self.all
        if not test(A):
            return None
        for i in sorted(range(len(self.U)),reverse=reverse):
            B=A^(1<<i)
            if test(B):
                A=B
        if not ok(A):
            raise Incomplete("the least surviving set is outside the allowed family")
        return self.labels(A)


def stage(k,x,r,box,short,limit,stats):
    free=lambda T:all(dispatch(C,T)[0] is None for C,_ in short if len(C)<=len(T))
    A=box.trim(free,True)
    if A is None:
        return None
    if len(A)>k:
        raise Incomplete("more than k labels survive")
    if len(A)<k:
        G=box.trim(lambda T:len(T)<=len(A) and dispatch(T,A)[0] is not None,False)
        if G is None:
            raise Incomplete("no confirmed predecessor")
    else:
        G=A
    if not G:
        raise Incomplete("empty support")
    if limit is not None and (r+2)**len(G)>limit:
        raise Incomplete("readout exceeds trial limit")
    report={"x":x,"cut":A,"support":G,"depth":r}
    stats["reads"].append(report)
    W=read(G,r,report,limit)
    if not W:
        raise Incomplete("no verified placement in this readout")
    check(free(G) and len(A)==len(G),"inconsistent transfer")
    return G,W[0]


def solve(k,depth=None,limit=None):
    if k<5:
        raise ValueError("the domain starts at k = 5")
    if depth is not None and depth<0:
        raise ValueError("negative depth")
    short=[]
    cost=Counter()
    stats={"reads":[],"trials":[],"totals":cost}
    x=k+1
    rmax=k+1 if depth is None else min(depth,k+1)
    for _ in range(k+1):
        pool_at_x=pool(x)
        if len(pool_at_x)<k:
            stats["trials"].append({"x":x,"status":"too few labels"})
            x*=2
            continue
        r=0
        box=None
        while True:
            if box is None:
                box=Box(k,x,r,limit,cost)
            record={"x":x,"depth":r,"p":box.p}
            stats["trials"].append(record)
            try:
                out=stage(k,x,r,box,short,limit,stats)
            except Incomplete as failure:
                record["inconclusive"]=str(failure)
                if r>=rmax:
                    if r==k+1 and limit is None:
                        raise ArithmeticError("failure at the proved depth") from failure
                    raise
                r+=1
                box=None
                continue
            if out is None:
                record["status"]="excluded"
                break
            G,w=out
            if len(G)<k:
                record["learned"]=G
                short.append((G,w))
            else:
                record["winner"]=G
                return dict(k=k,m=G[-1],support=G,marks=w,short=short,search=stats)
        x*=2
    raise ArithmeticError("no winner by the proved height")


def certified(k,depth=None,limit=None):
    row=solve(k,depth,limit)
    answer=certify(row,depth)
    if not answer["deletions"] or not answer["lower"]:
        raise Incomplete("no rational certificate at the requested depth")
    answer["search"]=row["search"]
    verify(answer)
    return answer


if __name__=="__main__":
    cli=ArgumentParser(description=__doc__)
    cli.add_argument("k",type=int)
    cli.add_argument("--depth",type=int,help="stop if this shallow trial fails")
    cli.add_argument("--limit",type=int,help="cap raw column and vertex counts, readout grid size and shift pair count (not total storage)")
    args=cli.parse_args()
    try:
        answer=certified(args.k,args.depth,args.limit)
    except Incomplete as error:
        raise SystemExit(f"Inconclusive: {error}") from error
    print(json.dumps(answer,indent=2))

