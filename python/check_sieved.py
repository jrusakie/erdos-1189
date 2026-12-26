"""Cross-check every flag, all branches and the least heights in the examples."""
from collections import Counter
from copy import deepcopy
from pathlib import Path
import json
import sys

from sieved import evaluate, probe, pivots, kernel
from verify_sieved import need, verify, peel


def altered(data,change,reason):
    bad = deepcopy(data)
    change(bad)
    try:
        verify(bad)
    except ValueError as err:
        need(str(err)==reason,'unexpected reason '+str(err))
        print('DETECTED '+reason+'.')
        return
    raise AssertionError('mutation accepted '+reason)


def check(k,log,pruned=False):
    def checked(k,D,stats):
        flags = probe(k,D,stats)
        row = dict(rows=D,witnesses=[[d,[w[i] for i in D]] for d,w in flags.items()])
        need(log.setdefault(D,row)==row,'inconsistent repeated scan')
        return flags

    def observe(x,R,D,G):
        if not G or len(G)==k or len(D)==k:
            return
        passing = set(pivots(k,G,R,D))
        actual = set()
        for d in set(G)-R:
            P = R|frozenset(i for i in G if i<d)
            H = peel(set(D)-{d})
            if len(P)<=k<=len(H) and P<=H:
                actual.add((d,P))
        need(actual<=passing and len(passing)-len(actual)<=len(D)-k,
             'lost a child or wrong filter budget')

    return evaluate(k,checked,observe,pruned=pruned)


def examples(save=None):
    seen = {}
    need(evaluate(4) is None,'below domain')
    runs = [check(k,seen) for k in (6,8,9)]
    need([(r['m'],r['charge']) for r in runs]==[(24,33),(36,219),(30,95)],
         'wrong least height or counted cost')
    pruned = [check(k,seen,True) for k in (6,8,9)]
    need([(r['charge'],r['stats']['failed large scans']) for r in pruned]==[(33,1),(207,3),(89,2)],
         'wrong pruned result')
    need(all(r['stats'].get('fallbacks',0)==0 for r in runs+pruned),'unexpected fallback')
    D = (2,3,4,6,8,12,24)
    stats = Counter()
    need(kernel(tuple(d for d in D if d!=8),stats)==(2,3,4,6,12),'forced cascade')
    H = (2,3,4,6,8,9,18,72)
    need(kernel(H,stats)==H and list(pivots(6,(8,),frozenset({2}),H))==
         [(8,frozenset({2}))] and len(kernel(tuple(i for i in H if i!=8),stats))<6,
         'failed child not recognized')
    need(set(probe(6,(2,3,4,6,12),stats,0))=={None} and stats['fallbacks']==1,
         'guard failed to pass to the fixed scan')
    data = dict(runs=runs,pruned=pruned,scans=list(seen.values()))
    details = verify(data)
    print(details)
    need(details==dict(lists=77,negative=411,nodes=59,pairs=198,positive=346,singles=120),
         'wrong certificate counts')
    print('PASS all positive witnesses and all 411 distinct negative lists.')

    def missing(obj):
        row = next(v for v in obj['scans'] if tuple(v['rows'])==D)
        row['witnesses'] = [p for p in row['witnesses'] if p[0]!=3]

    def inserted(obj):
        row = next(v for v in obj['scans'] if tuple(v['rows'])==D)
        row['witnesses'].append([2,[0]*len(D)])

    def changed(obj):
        obj['runs'][0]['charge'] += 1

    altered(data,missing,'unproved negative flag')
    altered(data,inserted,'uncovered point')
    altered(data,changed,'wrong charge')
    for component in ('scans','heights','starts','kernel calls'):
        def inflate(obj):
            obj['runs'][1]['stats'][component] += 1
        altered(data,inflate,'wrong component '+component)
    def alter_miss(obj):
        obj['pruned'][1]['stats']['failed large scans'] += 1
    altered(data,alter_miss,'wrong component failed large scans')
    def alter_starts(obj):
        obj['pruned'][1]['stats']['rejected starts'] = 999
    altered(data,alter_starts,'wrong rejected starts')
    def unprune(obj):
        obj['pruned'][2]=obj['runs'][2]
    altered(data,unprune,'wrong charge')
    print('PASS pruned search including large failed scans at 6, 8 and 9.')
    if save:
        Path(save).write_text(json.dumps(data,indent=2)+'\n')
    print('PASS sieved optima, the downward jump and every branch.')


if __name__=='__main__':
    examples(sys.argv[1] if len(sys.argv)>1 else None)
