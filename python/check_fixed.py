"""Cross-check the fixed-list scan and the outer recursion separately."""
from collections import Counter
from itertools import combinations, product
from math import lcm
from pathlib import Path
import json
import sys
from fixed import centers, evaluate, flags, partition, scan, search, side
from independent import classify, direct, holes, require


def retained(D,o):
    return tuple(d for d in D if d!=o)


def reference(D,cover):
    out = {}
    for o in (None,)+D:
        rows = retained(D,o)
        w = cover(rows)
        if w is not None:
            out[o] = dict(zip(rows,w))
    return out


def check_scan(k,D):
    stats = Counter()
    ans = scan(k,D,stats)
    cover = direct(lcm(*D))
    require(ans.keys()==reference(D,cover).keys(),'wrong flags after fresh reassignments')
    for o,a in ans.items():
        rows = retained(D,o)
        require(set(a)==set(D) and all(0<=a[d]<d for d in D) and
                not holes(rows,tuple(a[d] for d in rows)),'invalid flag witness')
    require(stats['second passes']==int(bool(ans)),'missing or spurious second pass')
    cover.release()
    return ans,stats


def guards(D):
    # This small comparison enumerates assignments in the test only.
    groups,T = partition(27,D)
    require(T==2 and groups=={(2,0):(2,4,6,12),(1,0):(3,)},'bad tags')
    stats = Counter()
    raw = Counter(tuple(a[d] for d in D) for a in centers(D,groups,T,stats))
    for w in product(*map(range,D)):
        a = dict(zip(D,w))
        multiplicity = sum(sum(a[d]%2!=r for d in (2,4,6,12))<=2 for r in (0,1))
        if a[6]%3==a[3] or a[12]%6==a[6]:
            multiplicity = 0
        require(raw[w]==multiplicity,'counter or doubled-label error')
    # The global rank includes positive labels absent from the scan.
    parts,_ = partition(5,(3,127,128,129,130))
    require(parts=={(1,0):(3,127),(2,0):(128,),(1,1):(129,),(2,1):(130,)},
            'block numbering recomputed on the current list')
    ans,st = check_scan(54,(2,3,4,6,8,12))
    require(8 in ans and st['conflicts avoided'] and not st['exteriors'],'center-only check')
    a = {2:0,3:0,4:1,6:1,8:1,12:11}
    require(8 in flags(tuple(a),a,range(24),True) and a[8]%4==a[4]
            and ans[8][8]%4!=ans[8][4],'failed reassignment of a conflicting pair')
    print('PASS center counters, global ranks, conflicts and a changed deleted mark.')


def incompatible():
    # Synthetic local join. Row 2 belongs to the exterior in this unit test.
    D = (2,4,8)
    def solves(v,low):
        return None in side(D,8,{2:v},(4,) if low else (8,),2,1,low,True,Counter())
    L = {v for v in range(2) if solves(v,True)}
    R = {v for v in range(2) if solves(v,False)}
    require(L=={0} and R=={1} and not L&R,'incompatible exteriors were joined')
    require(not scan(6,D),'a noncover survived')
    print('DETECTED independent exteriors at a cut.')


def branch():
    # Force a short winner and several children. For this part supply
    # fresh deletions by a second, independent algorithm.
    U = (2,3,4,6,8,9,12)
    cover = direct(lcm(*U))
    seen = set()
    def probe(k,D,stats):
        return reference(D,cover)
    def log(R,D,G):
        require(D not in seen and R<=set(D),'reused or inconsistent upper endpoint')
        seen.add(D)
    stats = Counter()
    r = search(6,U,stats,log,probe)
    require(r is None and len(seen)>1 and stats['matchings'] and
            not any(classify(A,cover) for A in combinations(U,6)),'bad split')
    cover.release()
    print('PASS matching subdivision against all children of the test interval.')


def verify(save=None):
    five = (2,3,4,6,12)
    D = (2,3,4,6,8,12,24)
    guards(five)
    incompatible()
    branch()
    ans,stats = check_scan(6,D)
    require(stats['centers'] and stats['exteriors'] and stats['local placements'] and
            set(ans)=={None,3,4,6,8,12,24},'missing branch or flag')
    original = flags(D,ans[None],range(24),True)
    require(3 not in original and 3 in ans,'first placement sufficed unexpectedly')
    cover = direct(24)
    require(cover((2,6,8,12,24)) is None,'two flags combined without reassignment')
    print('DETECTED frozen marks and simultaneous use of separate flags.')
    require(evaluate(4) is None,'nonempty class for k below five')
    for k,x in [(5,12),(6,24)]:
        result = evaluate(k)
        A,w = result['support'],result['marks']
        require(len(A)==k and max(A)==x==result['m'] and not holes(A,w)
                and classify(A,cover) is not None,'incorrect output or reducible support')
    cover.release()
    witnesses = [{'ignore':o,'marks':[a[d] for d in D]} for o,a in ans.items()]
    if save:
        Path(save).write_text(json.dumps({'list':D,'witnesses':witnesses,
                                        'result':result},indent=2)+'\n')
    print('PASS fixed scans, every deletion and the first two minima.')


if __name__=='__main__':
    verify(sys.argv[1] if len(sys.argv)>1 else None)
