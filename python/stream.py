"""Polynomial-space version of the pointwise rule for Erdos 1189 (Python 3.10+).

The proof-level functions are in Transport.Tiling, Transport.Split
and Grid.Stream. The consecutive variant follows Shell.run.
This implementation keeps the successful paths, tries a first successful
prefix, and prunes impossible full-period queries by the proved filters
in scalar.sieve. No mask the size of the period is stored. Tie choices
may differ from those in the formal functions.
"""
from argparse import ArgumentParser
from collections import Counter
from itertools import product
from math import lcm
import json
from adaptive import pool
from rule import parameters, factorization
from scalar import sieve
from direct import dispatch


def add_edge(G, matching, d):
    """Match one extra label d to a multiple in G, or report failure.

    The stored matching maps a multiple to the single label using it.
    Reached labels keep the previous edge by which they were reached.
    """
    via = {d: None}
    todo = [d]
    while todo:
        t = todo.pop()
        for g in G:
            if g % t:
                continue
            if g not in matching:
                new = matching.copy()
                while t != d:
                    new[g] = t
                    g,t = via[t]
                new[g] = d
                return new
            b = matching[g]
            if b not in via:
                via[b] = (g,t)
                todo.append(b)
    return None


def tiles(k, G, R, D):
    """Stream disjoint children of [R,D]. Include only intervals meeting
    rank k. An element rejected at its turn remains optional in the tile.
    """
    pending = [(0,{},R,D)]
    while pending:
        i,f,F,H = pending.pop()
        if len(f) == len(G) or len(F)>k or len(H)<k:
            continue
        if i == len(D):
            yield F,H
            continue
        d = D[i]
        h = add_edge(G,f,d)
        if h is None:
            pending.append((i+1,f,F,H))
        else:
            if d not in F:
                pending.append((i+1,f,F,tuple(a for a in H if a!=d)))
            if len(h)<len(G):
                pending.append((i+1,h,F|{d},H))


def carve(k, G, R, D):
    """Split on a free image label only as long as the status differs
    between endpoints. A successful injection at the lower end kills
    the current interval. A failure at the top passes the whole interval.
    """
    pending = [(R,D)]
    while pending:
        S,A = pending.pop()
        if len(S)>k or len(A)<k:
            continue
        f,_ = dispatch(G,A)
        if f is None:
            yield S,A
        elif dispatch(G,S)[0] is None:
            d = min(set(f.values())-S)
            pending.append((S,tuple(t for t in A if t!=d)))
            pending.append((S|{d},A))


def misses(z,path):
    return all(z%d!=r for d,r in path)


def children(path,banned,actions):
    """Take the first action used by an extension. A ban concerns that atom
    alone. A label may still be needed later with a different mark.
    """
    excluded = set(banned)
    for a in sorted(actions):
        if a not in excluded:
            yield path+(a,),frozenset(excluded)
            excluded.add(a)


def walk(branch, stats, kind, witness=None):
    """Iterative depth-first traversal. An empty tuple is a valid result.
    branch returns (success, actions) with None on failure.
    """
    todo = [iter([((),frozenset())])]
    while todo:
        item = next(todo[-1],None)
        if item is None:
            todo.pop()
            continue
        path,banned = item
        stats[kind]+=1
        stats["mark depth"] = max(stats["mark depth"],len(path))
        if witness is not None:
            witness(path)
        outcome,actions = branch(path)
        if outcome is not None:
            return outcome
        todo.append(children(path,banned,actions))
    return None


def local(points, U, cap, stats, price=None, credit=0, witness=None):
    """points() is a fresh iterator over the target for each invocation."""
    def branch(path):
        z = next((z for z in points() if misses(z,path)),None)
        if z is None:
            return path,()
        if len(path)==cap:
            return None,()
        used = dict(path)
        left = credit - sum(price[a] for a in path) if price is not None else 0
        return None,[(d,z%d) for d in U if d not in used
                      and (price is None or price[d,z%d]<=left)]
    return walk(branch,stats,"local nodes",witness)


def contest(left,right,I,cap,total,stats):
    """Try local budgets. Forbidding a clashing label on one of the
    two sides is exhaustive over possible resolutions of that conflict.
    """
    for a in range(min(total,cap)+1):
        b = min(cap,total-a)
        todo = [(I,I)]
        while todo:
            U,V = todo.pop()
            stats["contest nodes"]+=1
            L = local(left,U,a,stats)
            if L is None:
                continue
            R = local(right,V,b,stats)
            if R is None:
                continue
            clash = set(dict(L)) & set(dict(R))
            if not clash:
                return L+R
            d = min(clash)
            stats["conflicts"]+=1
            todo.append((tuple(u for u in U if u!=d),V))
            todo.append((U,tuple(v for v in V if v!=d)))
    return None


def separated(n, U, i, T, p, r, stats):
    """Use a shared exterior. The first failing prefix forces at least
    one additional exterior atom. A search on lengths suffices.
    """
    E = tuple(d for d in U if d%p)
    I = tuple(d for d in U if not d%p)
    K = max(i-T,0)

    def branch(path):
        def join(end):
            def zone(v):
                return lambda: (z for z in range(end)
                                if (z%p==r)==v and misses(z,path))
            return contest(zone(True),zone(False),I,K-len(path),i-len(path),stats)

        extra = join(n)
        if extra is not None:
            return path+extra,()
        if len(path)==K or len(path)==len(E):
            return None,()
        lo,hi = 0,n
        while hi-lo>1:
            mid = (lo+hi)//2
            if join(mid) is None:
                hi = mid
            else:
                lo = mid
        stats["prefix failures"]+=1
        used = dict(path)
        choices = {(d,z%d) for z in range(hi) if misses(z,path)
                   for d in E if d not in used}
        return None,choices
    return walk(branch,stats,"exterior nodes")


def transfer(U,n,i,k,stats):
    cuts,T = parameters(k)
    for signs in product((False,True),repeat=len(cuts)):
        price = {(d,a): int(any(d%p==0 and (a%p==r)==v
                                 for (p,r),v in zip(cuts,signs)))
                 for d in U for a in range(d)}
        out = local(lambda: range(n),U,i,stats,price,len(cuts)*(T-1))
        if out is not None:
            return out
    for p,r in cuts:
        if sum(d%p==0 for d in U)<2*T or i<2*T:
            continue
        out = separated(n,U,i,T,p,r,stats)
        if out is not None:
            return out
    return None


def offer(k,D,stats):
    for u in range(5,len(D)+1):
        for i in range(5,min(k,u)+1):
            U = sieve(D[:u],i)
            if len(U)<5 or len(U)<i or D[u-1] not in U:
                continue
            n = lcm(*U)
            if sum(n//d for d in U[:i])<n:
                continue
            stats["transfers"]+=1
            path = transfer(U,n,i,k,stats)
            if path is not None:
                A,w = zip(*sorted(path))
                if len(A)!=i or A[-1]!=D[u-1] or len(dict(path))!=i:
                    raise ArithmeticError("invalid first success")
                return A,w
    return None


def price(d):
    """Least height of an irreducible family containing d, with size free."""
    return max([12,d]+[p**e*(p+1) for p,e in factorization(d)])


def possible_labels(x):
    return tuple(d for d in range(2,x+1) if price(d)<=x)


def assess(k,x,observe=None,greedy=False,sharp=False):
    if k<0 or x<0:
        raise ValueError("use natural numbers")
    U = possible_labels(x) if sharp else pool(x)
    stats = Counter()
    best = None
    frames = [iter([(frozenset(),U)])] if len(U)>=k else []
    while frames:
        item = next(frames[-1],None)
        if item is None:
            frames.pop()
            continue
        R,D = item
        stats["pools"]+=1
        stats["pool depth"] = max(stats["pool depth"],len(frames))
        result = offer(k,D,stats)
        if observe is not None:
            observe(R,D,result)
        if result is None:
            continue
        G,w = result
        if len(G)==k:
            stats["optimal leaves"]+=1
            if best is None or (max(G),G)<(max(best[0]),best[0]):
                best = (G,w)
            continue
        stats["short nodes"]+=1
        frames.append((tiles if greedy else carve)(k,G,R,D))
    result = {"box":x,"k":k,"m":None,"stats":dict(stats)}
    if best is not None:
        result.update(m=max(best[0]),support=best[0],marks=best[1])
    return result


def evaluate(k,greedy=False,consecutive=False):
    if k<0:
        raise ValueError("use a natural number")
    if k<5:
        return None
    x = k+1
    trace = []
    if consecutive:
        # The previous pool failed. Equality of sizes means equality of
        # pools, by inclusion. The stopping bound is the sharp maximum.
        previous = 0
        for x in range(1,3*2**(k-3)+1):
            n = len(possible_labels(x))
            if n==previous:
                continue
            previous = n
            if n<k:
                continue
            out = assess(k,x,greedy=greedy,sharp=True)
            trace.append((x,out["m"],out["stats"].get("pools",0)))
            if out["m"] is not None:
                return out|{"boxes":trace,"total pools":sum(t[2] for t in trace)}
        raise ArithmeticError("proved maximum exceeded")
    for _ in range(k+1):
        out = assess(k,x,greedy=greedy)
        trace.append((x,out["m"],out["stats"].get("pools",0)))
        if out["m"] is not None:
            return out|{"boxes":trace}
        x *= 2
    raise ArithmeticError("proved maximum exceeded")


if __name__=="__main__":
    p = ArgumentParser(description=__doc__)
    p.add_argument("k",type=int)
    mode = p.add_mutually_exclusive_group()
    mode.add_argument("--box",type=int)
    mode.add_argument("--consecutive",action="store_true",help="visit each distinct pool of individually attainable labels in order")
    p.add_argument("--json",action="store_true")
    p.add_argument("--greedy",action="store_true",help="partition by first independent subset")
    args = p.parse_args()
    res = (evaluate(args.k,args.greedy,args.consecutive) if args.box is None
           else assess(args.k,args.box,greedy=args.greedy))
    print(json.dumps(res,indent=2) if args.json else res)

