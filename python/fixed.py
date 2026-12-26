"""Exact pointwise minimum by fixed lists (standard library, Python >= 3.10).

Implements the matching variant and the two-pass scan in the paper.
A flag is None for the full input, or the single label being ignored.
We keep one witnessing placement per positive flag. Cuts try only marks
pointing to the associated zone, as in the completeness proof. Matching
witnesses are reused. The proof in Lean concerns Fixed.execute and its
mathematical cost measures. This script is a separate implementation.
"""
from argparse import ArgumentParser
from collections import Counter
from itertools import combinations, product
from math import lcm
import json
from direct import dispatch
from rule import parameters
from stream import possible_labels


def partition(k, D):
    cuts, T = parameters(k)
    B = max(p for p,r in cuts)
    earlier = Counter()
    groups = {}
    labels = set(D)
    for d in range(1, max(D, default=0)+1):
        p = next(p for p in range(B,0,-1) if d%p == 0)
        if d in labels:
            groups.setdefault((p, earlier[p]//(64*T)), []).append(d)
        earlier[p] += 1
    return {i:tuple(block) for i,block in groups.items()}, T


def centers(D, blocks, T, stats):
    """Streaming assignment with per-block counters. D is increasing."""
    tag = {d:i for i,I in blocks.items() for d in I}
    for values in product(*(range(p) for p,j in blocks)):
        center = dict(zip(blocks,values))
        left = dict.fromkeys(blocks, 2*(T-1))
        marks = {}
        # The previous mark on a row remains in place until backtracking.
        row = 0
        while row >= 0:
            if row == len(D):
                stats['centers'] += 1
                yield marks.copy()
                row -= 1
                continue
            d = D[row]
            i = tag[d]
            old = marks.pop(d, -1)
            if old >= 0 and old%i[0] != center[i]:
                left[i] += 1
            for a in range(old+1, d):
                cost = int(a%i[0] != center[i])
                if cost > left[i]:
                    continue
                if d%2 == 0 and d>=6 and marks.get(d//2) == a%(d//2):
                    stats['conflicts avoided'] += 1
                    continue
                marks[d] = a
                left[i] -= cost
                row += 1
                break
            else:
                row -= 1


def flags(D, marks, points, full):
    """Use at most two hits per point. No collection of hit sets."""
    private = set() if full else None
    for z in points:
        hit = None
        for d,a in marks.items():
            if z%d != a:
                continue
            if hit is not None:
                hit = False  # more than one
                break
            hit = d
            if not full:
                break
        if hit is None:
            return ()
        if full and hit is not False:
            private.add(hit)
    return (None,)+tuple(d for d in D if d not in private) if full else (None,)


def side(D, period, outside, group, p, r, lower, full, stats):
    """Union for one zone and one common exterior, including absent labels."""
    result = {}
    letters = [tuple(a for a in range(d) if (a%p<r)==lower) for d in group]
    for values in product(*letters):
        stats['local placements'] += 1
        marks = outside | dict(zip(group,values))
        points = (z for z in range(period) if (z%p<r)==lower)
        for o in flags(D,marks,points,full):
            result.setdefault(o,marks)
        if len(result) == (1+len(D) if full else 1):
            break
    return result


def forks(D, period, blocks, T, full, stats):
    for (p,j),I in blocks.items():
        if p<2 or len(I)<2*T:
            continue
        O = tuple(d for d in D if d not in I)
        for r in range(1,p):
            for t in range(T,len(I)-T+1):
                for P in combinations(I,t):
                    Q = tuple(d for d in I if d not in P)
                    for values in product(*map(range,O)):
                        stats['exteriors'] += 1
                        a = dict(zip(O,values))
                        left = side(D,period,a,P,p,r,True,full,stats)
                        if not left:
                            continue
                        right = side(D,period,a,Q,p,r,False,full,stats)
                        for o in left:
                            if o in right:
                                yield o,left[o] | right[o]


def scan(k, D, stats=None):
    """Return {flag: marks on all of D}, reassigning after every deletion."""
    if stats is None:
        stats = Counter()
    if k < 0 or any(d<=1 for d in D) or tuple(sorted(set(D)))!=D:
        raise ValueError('increasing tuple of distinct labels >1 required')
    blocks,T = partition(k,D)
    period = lcm(*D)
    stats['scans'] += 1

    def attempt(full):
        for a in centers(D,blocks,T,stats):
            for o in flags(D,a,range(period),full):
                yield o,a
        yield from forks(D,period,blocks,T,full,stats)

    if next(attempt(False),None) is None:
        return {}
    stats['second passes'] += 1
    result = {}
    for o,a in attempt(True):
        result.setdefault(o,a)
        if len(result)==len(D)+1:
            break
    if None not in result:
        raise ArithmeticError('positive probe lost on second pass')
    return result


def carve(k, G, R, D, stats):
    pending = [(R,D)]
    while pending:
        S,A = pending.pop()
        if len(S)>k or len(A)<k:
            continue
        f,_ = dispatch(G,A)
        stats['matchings'] += 1
        if f is None:
            yield S,A
        elif len(A)>k:
            stats['matchings'] += 1
            if dispatch(G,S)[0] is None:
                d = min(set(f.values())-S)
                pending.append((S,tuple(t for t in A if t!=d)))
                pending.append((S|{d},A))


def node(k,D,stats,probe=scan):
    """None discards. A returned list of size k is a solution.
    Every other list specifies a split by matching.
    """
    top = D
    l = k.bit_length()-1
    if len(D)>k+10*l:
        return D,None
    F = tuple(d for d in D if d<=l)
    if None in probe(k,F,stats):
        return F,None
    while len(D)>=k:
        answers = probe(k,D,stats)
        if None not in answers:
            return None,None
        removable = next((d for d in D if d in answers),None)
        if removable is None:
            if D == top and len(D)>k:
                return None,None
            return D,answers[None]
        D = tuple(t for t in D if t!=removable)
    return D,None


def search(k, U, stats, observe=None, probe=scan):
    """Depth first. Keep one solution while trying all surviving children."""
    levels = [iter([(frozenset(),U)])] if len(U)>=k else []
    best = None
    while levels:
        item = next(levels[-1],None)
        if item is None:
            levels.pop()
            continue
        R,D = item
        stats['nodes'] += 1
        G,a = node(k,D,stats,probe)
        if observe:
            observe(R,D,G)
        if G is None:
            continue
        if len(G)==k:
            if best is None or (max(G),G)<(max(best[0]),best[0]):
                best = (G,tuple(a[d] for d in G))
        else:
            levels.append(carve(k,G,R,D,stats))
    return best


def evaluate(k,observe=None):
    if k<0:
        raise ValueError('natural k expected')
    if k<5:
        return None
    stats = Counter()
    previous = 0
    for x in range(1,3*2**(k-3)+1):
        U = possible_labels(x)
        if len(U)==previous:
            continue
        previous = len(U)
        if len(U)<k:
            continue
        stats['heights'] += 1
        result = search(k,U,stats,observe)
        if result is not None:
            D,w = result
            if max(D)!=x:
                raise ArithmeticError('earlier solution missed')
            return {'k':k,'m':x,'support':D,'marks':w,'stats':dict(stats)}
    raise ArithmeticError('proved maximum exceeded')


if __name__=='__main__':
    p = ArgumentParser(description=__doc__)
    p.add_argument('k',type=int)
    args = p.parse_args()
    print(json.dumps(evaluate(args.k),indent=2))
