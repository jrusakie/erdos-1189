"""Stand-alone reader of the sieved examples through height 36.

No imports from the search. Work in ordinary residue arithmetic.
For a negative claim use the following small certificate. Write z=b+12t.
The rows outside 2,3,4,6,12 fall in three groups, each reading t modulo
one of 2,3,5. If the ordinary rows miss b and no one group fills its
entire fibre, the three independently chosen misses coexist modulo 360.
The tests below check this product, the capacity of every group on pairs
of fibres, and all positive witnesses. They need no placement table.
"""
from functools import lru_cache
from itertools import combinations, product
from math import lcm
import json
from pathlib import Path
import sys


def need(p,message):
    if not p:
        raise ValueError(message)


BASE = (2,3,4,6,12)
BLOCKS = {2:(8,24), 3:(9,18,36), 5:(5,10,15,20,30)}
LABELS = tuple(sorted(BASE+sum(BLOCKS.values(),())))
PRIMES = tuple(p for p in range(2,37) if all(p%d for d in range(2,p)))


def can_fill(A,target):
    """Subset DP on the specified points only, never on a full period."""
    states = {0}
    for d in A:
        masks = {sum(1<<i for i,z in enumerate(target) if z%d==r) for r in range(d)}
        states = {m|s for m in masks for s in states}
    return (1<<len(target))-1 in states


@lru_cache(maxsize=1)
def capacity_check():
    words = {(z%12,z//12%2,z//12%3,z//12%5) for z in range(360)}
    need(words==set(product(range(12),range(2),range(3),range(5))),'incomplete product')
    pairs = singles = 0
    for p,A in BLOCKS.items():
        need(all(12*p%d==0 for d in A),'unexpected dependence')
        fibres = [tuple(range(b,12*p,12)) for b in range(12)]
        for H in fibres:
            for i in range(len(A)):
                need(not can_fill(A[:i]+A[i+1:],H),'incomplete block fills one fibre')
                singles += 1
        for H,K in combinations(fibres,2):
            need(not can_fill(A,H+K),'one block fills two fibres')
            pairs += 1
    return singles,pairs


@lru_cache(maxsize=32)
def ordinary(A):
    return max(sum(any(z%d==r for d,r in zip(A,a)) for z in range(12))
               for a in product(*(range(d) for d in A)))


def excludes(A):
    n = ordinary(tuple(d for d in BASE if d in A))
    return n + sum(set(B).issubset(A) for B in BLOCKS.values()) < 12


def read_flags(probes):
    seen = {}
    negative = set()
    positives = 0
    for cert in probes:
        D = tuple(cert['rows'])
        need(D==tuple(sorted(set(D))) and set(D).issubset(LABELS) and D not in seen,
             'wrong row set')
        pos = set()
        for o,w in cert['witnesses']:
            need((o is None or o in D) and o not in pos and len(w)==len(D),'wrong deletion')
            need(all(type(a) is int and 0<=a<d for d,a in zip(D,w)),'bad mark')
            need(all(any(d!=o and z%d==a for d,a in zip(D,w)) for z in range(360)),
                 'uncovered point')
            pos.add(o)
            positives += 1
        for o in (None,)+D:
            if o not in pos:
                A = tuple(d for d in D if d!=o)
                need(excludes(A),'unproved negative flag')
                negative.add(A)
        seen[D] = pos
    return seen,len(negative),positives


def peel(H):
    """An independent top-power test using the current lcm."""
    while H:
        L = lcm(*H)
        for p in PRIMES:
            if L%p==0:
                J = {d for d in H if (L//p)%d}
                if len(J)<p:
                    H = H-J
                    break
        else:
            break
    return H


def replay(k,cert,lookup,used,pruned=False):
    """Generate all children before the new pivot filter, including
    rejected requests. Check the first successful level and tie break.
    """
    goal = cert['m']
    need(type(k) is int and type(goal) is int and type(cert['charge']) is int and
         all(type(x) is int and x>=0 for x in cert['stats'].values()),'bad count type')
    need(5<=k and 12<=goal<=36,'outside certificate window')
    count,seen,levels = 0,set(),set()
    attempts,failed,starts,scans,denials = 0,0,0,0,0

    def ask(A):
        nonlocal count,scans,denials
        count += 1
        scans += 1
        D = tuple(sorted(A))
        need(D in lookup,'missing scan')
        used.add(D)
        denials += int(len(D)>=k and None not in lookup[D])
        return lookup[D]

    def local(D):
        l = k.bit_length()-1
        F = {d for d in D if d<=l}
        need(len(D)<=k+10*l,'wide node outside this regression')
        if None in ask(F):
            return F
        G = D
        while len(G)>=k:
            wins = ask(G)
            if None not in wins:
                return None
            options = G & wins
            if not options:
                return None if G==D and len(G)>k else G
            G = G-{min(options)}
        return G

    def explore(R,H):
        nonlocal count,attempts,failed
        D = peel(H)
        if not (R<=D and len(R)<=k<=len(D)):
            return
        need(frozenset(D) not in seen,'duplicate admitted upper endpoint')
        seen.add(frozenset(D))
        count += 1
        G = local(D)
        if G is None:
            return
        if len(G)==k:
            levels.add(tuple(sorted(G)))
            return
        if len(D)>k:
            L = lcm(*D)
            tight = []
            for p in PRIMES:
                if L%p==0:
                    E = {j for j in D if (L//p)%j}
                    if len(E)==p:
                        tight.append(E)
            for d in G-R:
                P = R|{e for e in G if e<d}
                ok = len(P)<=k and all(d not in E or (not E&P and len(D)-len(E)>=k)
                                      for E in tight)
                if pruned and d not in lookup[tuple(sorted(D))]:
                    need(excludes(D-{d}),'unproved skipped child')
                    continue
                before = len(seen)
                explore(P,D-{d})
                accepted = len(seen)>before
                need(ok or not accepted,'missed a branch')
                if ok:
                    attempts += 1
                    if not accepted:
                        failed += 1
                        count += 1

    for x in range(1,goal+1):
        count += 1
        if x<12:
            continue
        U = peel(set(range(2,x+1)))
        if x==36:
            need(U==set(LABELS),'wrong global pool')
        if len(U)<k or x not in U:
            continue
        front = sorted(d for d in U if d<=k.bit_length()-1)
        for bits in product((False,True),repeat=len(front)):
            starts += 1
            F = {d for d,b in zip(front,bits) if b}
            count += 1
            explore(F|{x},(U-set(front))|F)
        need(bool(levels)==(x==goal),'incorrect least height')
    G = min(levels,key=lambda A:(max(A),A))
    need(max(G)==goal and list(G)==list(cert['support']),'wrong optimum')
    need(count==cert['charge'] and len(seen)==cert['stats']['nodes'],'wrong charge')
    need(attempts==cert['stats'].get('child attempts',0) and
         failed==cert['stats'].get('rejected children',0),'wrong filter bill')
    need(cert['stats'].get('rejected starts',0)+len(seen)+failed==starts+attempts,
         'wrong rejected starts')
    totals = {'scans':scans,'heights':goal,'starts':starts,'kernel calls':starts+attempts,
              'failed large scans':denials}
    for name,value in totals.items():
        need(type(cert['stats'].get(name)) is int and cert['stats'][name]==value,
             'wrong component '+name)
    w = cert['marks']
    need(len(w)==k and all(type(a) is int and 0<=a<d for d,a in zip(G,w)) and
         all(any(z%d==a for d,a in zip(G,w)) for z in range(360)),
         'wrong final placement')
    need(all(excludes(G[:i]+G[i+1:]) for i in range(k)),'deletion unresolved')
    return len(seen)


def verify(data):
    singles,pairs = capacity_check()
    lookup,negative,positive = read_flags(data['scans'])
    used = set()
    need([row['k'] for row in data['runs']]==[6,8,9],'missing run')
    nodes = sum(replay(row['k'],row,lookup,used) for row in data['runs'])
    need(set(lookup)==used,'unused scan')
    need([row['k'] for row in data['pruned']]==[6,8,9],'missing pruned run')
    for full,row in zip(data['runs'],data['pruned']):
        replay(row['k'],row,lookup,set(),pruned=True)
        need(list(row['support'])==list(full['support']) and row['charge']<=full['charge'],
             'pruning changed selection or increased charge')
    return dict(negative=negative,positive=positive,nodes=nodes,lists=len(used),
                singles=singles,pairs=pairs)


if __name__=='__main__':
    print(json.dumps(verify(json.loads(Path(sys.argv[1]).read_bytes())),sort_keys=True))
