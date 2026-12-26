"""Polynomial after factorization. Recognize and realize the tight case.
A failed reduction does not by itself reject an input outside that case.
No two rows are identified just because their remaining supports agree.
"""
from math import gcd
from rule import factorization

def digits(A):
    if len(set(A)) != len(A) or any(type(d) is not int or d < 2 for d in A):
        raise ValueError("use distinct integer labels greater than one")
    F = {d: dict(factorization(d)) for d in A}
    S = {d: frozenset((p,j) for p,e in f.items() for j in range(e)) for d,f in F.items()}
    return F, S

def peel(A, pick=min):
    F, S = digits(A)
    U = set().union(*S.values())
    tight = len(A) == 1 + sum(p-1 for p,j in U)
    marks = {d: {} for d in A}
    rows = [(S[d],(d,)) for d in A]
    steps = []
    while U:
        ready = {j for j in U if sum(j in s for s,g in rows)==j[0]}
        if not ready:
            break
        j = pick(ready)
        if j not in ready:
            raise ValueError("selected a noneligible coordinate")
        U.remove(j)
        R = [(s,g) for s,g in rows if j in s]
        rows = [(s,g) for s,g in rows if j not in s]
        steps.append((j,[g for s,g in R]))
        for r,(s,g) in enumerate(R):
            for d in g:
                if j in S[d]:
                    marks[d][j] = r
        rows.append((frozenset().union(*(s for s,g in R))-{j},tuple(d for s,g in R for d in g)))
    ok = not U and len(rows)==1
    data = dict(tight=tight,accepted=ok,steps=steps)
    if not ok:
        return data
    # CRT for the actual integers, with the input order preserved.
    residues = []
    for d in A:
        z = 0
        for p,e in F[d].items():
            m = p**e
            r = sum(p**j * marks[d][p,j] for j in range(e))
            t = d//m
            if gcd(t,m)!=1:
                raise ValueError("incorrect factorization")
            z += r*t*pow(t,-1,m)
        residues.append(z%d)
    data['residues'] = residues
    return data

if __name__=="__main__":
    import argparse,json
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('A',nargs='+',type=int)
    p.add_argument('--last',action='store_true',help='choose the last eligible digit')
    a=p.parse_args()
    print(json.dumps(peel(a.A,max if a.last else min),indent=2))
