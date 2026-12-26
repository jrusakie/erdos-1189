"""Sieved pointwise minimum with fresh witnesses for all reported deletions.

The outer rule follows Erdos1189.Sieved. The optional shortcut applies the
incidence and equal-support lemmas before trying the two-zone scan. It has
a polynomial budget, tested BEFORE constructing products. No external
solver or lower bound from a table is used. With --pruned the first scan
of D also rules out all pivots whose deletion cannot cover. Python 3.10+ standard library.
"""
from argparse import ArgumentParser
from collections import Counter
from itertools import combinations, product
from math import prod
import json

from fixed import node, scan
from peel import digits
from stream import possible_labels


def kernel(D,stats):
    """Largest stable sublist. Remove every deficient prime-power group."""
    _,S = digits(D)
    stats['kernel calls'] += 1
    while True:
        count = Counter(j for d in D for j in S[d])
        bad = {j for j,n in count.items() if n < j[0]}
        if not bad:
            return D
        stats['peeling rounds'] += 1
        D = tuple(d for d in D if S[d].isdisjoint(bad))


def compress(D,stats):
    """A surviving row is a pair (support, bag of original labels).
    Repeated supports are distinct. Omission of ANY label of a bag
    suppresses the entire bag in the subfamily test.
    """
    F,S = digits(D)
    marks = {d:{} for d in D}
    rows = [(S[d],(d,)) for d in D]
    while True:
        count = Counter(j for s,g in rows for j in s)
        j = min((j for j,n in count.items() if n <= j[0]),default=None)
        if j is None:
            return F,marks,rows
        users = [(s,g) for s,g in rows if j in s]
        rows = [(s,g) for s,g in rows if j not in s]
        if len(users) < j[0]:
            stats['deficient groups'] += 1
            continue
        stats['contractions'] += 1
        for r,(s,g) in enumerate(users):
            for d in g:
                if j in S[d]:
                    marks[d][j] = r
        support = frozenset().union(*(s for s,g in users)) - {j}
        rows.append((support,tuple(d for s,g in users for d in g)))


def lift(F,marks,places):
    """Read the recorded internal digits, copy outside letters, then CRT."""
    added = {d:w for g,w in places.items() for d in g}
    result = {}
    for d,primes in F.items():
        w = added.get(d,{})
        z = 0
        for p,e in primes.items():
            m = p**e
            r = sum(p**i * marks[d].get((p,i),w.get((p,i),0)) for i in range(e))
            t = d//m
            z += r*t*pow(t,-1,m)
        result[d] = z%d
    return result


def short_scan(k,D,stats,limit=None):
    """Return all flags. None as a return value means use the general scan.
    None as a dictionary KEY denotes success with no deletion.
    """
    F,marks,rows = compress(D,stats)
    if not rows:
        return {}
    # Eliminate every copy of a support, choosing a large product first.
    multiplicity = Counter(s for s,g in rows)
    W = max(multiplicity,key=lambda s:prod(p for p,i in s)**multiplicity[s])
    copies = [g for s,g in rows if s==W]
    ordinary = [(s,g) for s,g in rows if s!=W]
    c = len(copies)
    domain = sorted(set().union(*multiplicity))
    use = Counter(j for s,g in ordinary for j in s)
    # Independent alphabet shifts let the first ordinary user read zero.
    size = prod(p for p,i in domain)
    options = prod(j[0]**(n-1) for j,n in use.items())
    if limit is None:
        limit = (k+1)**6
    if size*options > limit:
        return None
    stats['largest reduced period'] = max(stats['largest reduced period'],size)
    stats['eliminated copies'] += c
    pts = product(*(range(p) for p,i in domain))
    points = [dict(zip(domain,a)) for a in pts]
    keys = sorted(W)
    coord = {g:{j:0 for j in s} for s,g in ordinary}
    free,seen = [],set()
    for s,g in ordinary:
        for j in sorted(s):
            if j in seen:
                free.append((g,j))
            seen.add(j)
    live = {d for s,g in rows for d in g}
    dropped = set(D)-live
    witnesses = {}

    def record(wanted,missing,skip=None):
        fresh = [o for o in wanted if o not in witnesses]
        if not fresh or len(missing)>c-int(skip is not None):
            return
        places = coord.copy()
        slots = (g for g in copies if g!=skip)
        for g,word in zip(slots,sorted(missing)):
            places[g] = dict(zip(keys,word))
        w = lift(F,marks,places)
        for o in fresh:
            witnesses[o] = w

    for a in product(*(range(j[0]) for g,j in free)):
        stats['ordinary assignments'] += 1
        for (g,j),r in zip(free,a):
            coord[g][j] = r
        gaps = set()
        private = {g:set() for s,g in ordinary}
        for z in points:
            stats['product points'] += 1
            hit = None
            for g,w in coord.items():
                if all(z[j]==r for j,r in w.items()):
                    if hit is not None:
                        break
                    hit = g
            else:
                code = tuple(z[j] for j in keys)
                if hit is None:
                    gaps.add(code)
                    if len(gaps)>c:
                        break
                else:
                    private[hit].add(code)
        if len(gaps)>c:
            continue
        record([None,*sorted(dropped)],gaps)
        if len(gaps)<c:
            for g in copies:
                record(g,gaps,skip=g)
        for s,g in ordinary:
            record(g,gaps|private[g])
        if len(witnesses)==len(D)+1:
            break
    return witnesses


def probe(k,D,stats,limit=None):
    answers = short_scan(k,D,stats,limit)
    if answers is None:
        stats['fallbacks'] += 1
        return scan(k,D,stats)
    stats['scans'] += 1
    return answers


def starts(k,x,U,stats):
    small = tuple(d for d in U if d<=k.bit_length()-1)
    rest = U[len(small):]
    for i in range(len(small)+1):
        for F in combinations(small,i):
            stats['starts'] += 1
            yield frozenset((x,)+F),F+rest


def pivots(k,G,R,D):
    """Use only parent incidence lists. Always advance the required
    prefix, even when skipping the corresponding deletion.
    """
    extra = len(D)-k
    if extra<=0:
        return
    _,S = digits(D)
    users = {}
    for d in D:
        for j in S[d]:
            users.setdefault(j,set()).add(d)
    tight = {j:H for j,H in users.items() if len(H)==j[0]}
    for d in G:
        if d in R:
            continue
        if len(R)>k:
            break
        if all(j[0]<=extra and R.isdisjoint(tight[j]) for j in S[d] if j in tight):
            yield d,R
        R = R|{d}


def children(k,G,R,D,stats,allowed=None):
    for d,P in pivots(k,G,R,D):
        if allowed is not None and d not in allowed:
            continue
        stats['child attempts'] += 1
        yield P,tuple(t for t in D if t!=d)


def gate(k,D,stats,scanner):
    """Reuse the flags of D. The initial front is compulsory. If it
    wins no free pivot is possible. A wide node makes no scan.
    """
    allowed = None
    def track(k,A,stats):
        nonlocal allowed
        flags = scanner(k,A,stats)
        if A==D:
            allowed = frozenset(i for i in D if i in flags)
        if len(A)>=k and None not in flags:
            stats['failed large scans'] += 1
        return flags
    G,w = node(k,D,stats,track)
    return G,w,allowed


def trial(k,x,U,stats,scanner=probe,observe=None,pruned=False):
    if len(U)<k or x not in U:
        return None
    frames = [starts(k,x,U,stats)]
    best = None
    while frames:
        p = next(frames[-1],None)
        if p is None:
            frames.pop()
            continue
        R,H = p
        D = kernel(H,stats)
        if not (R.issubset(D) and len(R)<=k<=len(D)):
            stats['rejected starts' if len(frames)==1 else 'rejected children'] += 1
            continue
        stats['nodes'] += 1
        G,w,allowed = gate(k,D,stats,scanner)
        if observe:
            observe(x,R,D,G)
        if G is None:
            continue
        if len(G)==k:
            if best is None or (max(G),G)<(max(best[0]),best[0]):
                best = (G,tuple(w[d] for d in G))
        elif len(D)>k:
            frames.append(children(k,G,R,D,stats,allowed if pruned else None))
    return best


def evaluate(k,scanner=probe,observe=None,pruned=False):
    if type(k) is not int or k<0:
        raise ValueError('natural k expected')
    if k<5:
        return None
    stats = Counter()
    for x in range(1,3*2**(k-3)+1):
        stats['heights'] += 1
        answer = trial(k,x,possible_labels(x),stats,scanner,observe,pruned)
        if answer is not None:
            G,w = answer
            if max(G)!=x:
                raise ArithmeticError('missed earlier solution')
            charge = sum(stats[i] for i in ('heights','starts','nodes','scans','rejected children'))
            return dict(k=k,m=x,support=G,marks=w,charge=charge,stats=dict(stats))
    raise ArithmeticError('proved maximum exceeded')


if __name__=='__main__':
    p = ArgumentParser(description=__doc__)
    p.add_argument('k',type=int)
    p.add_argument('--plain',action='store_true',help='use the general scan without the shortcut')
    p.add_argument('--pruned',action='store_true',help='skip pivots forbidden by the parent scan')
    a = p.parse_args()
    print(json.dumps(evaluate(a.k,scan if a.plain else probe,pruned=a.pruned),indent=2))
