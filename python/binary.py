"""Grouped binary quota check for a pair of divisibility screens.

True means there remains a k-set classified by neither side.
These routines check the arithmetic screen only. Signs have to be
verified separately. They do not enumerate k-subsets or place marks.
"""
from collections import Counter
from itertools import product

def cuts(U,A,red):
    # For each possible subset T, obtain its full down-set both in U
    # and in A. Keep exactly distinct quota constraints.
    generators = set(U)-set(A) if red else set(A)
    scope = set(U)|set(A)
    parts={frozenset()}
    for c in sorted(generators):
        J=frozenset(d for d in scope if c%d==0)
        parts.update([H|J for H in parts])
    result=set()
    for H in parts:
        L=H.intersection(U)
        q=len(H.intersection(A))
        lower=1+q if red else max(0,1+len(L)-q)
        if lower<=len(L):
            result.add((red,L,lower))
    # If meeting i implies meeting j, it suffices to keep j in this disjunction.
    return tuple(sorted((i for i in result if not any(j!=i and i[2]>=j[2]+len(i[1]-j[1])
            for j in result)),key=lambda a:(a[2],tuple(sorted(a[1])))))

def feasible(U,k,needs,stats):
    if not 0<=k<=len(U):
        return False
    # Equal incidence profiles become a single type.
    counts=Counter(tuple(d in L for red,L,q in needs) for d in U)
    types=sorted(counts)
    n=tuple(counts[t] for t in types)
    l=tuple(w for _,_,w in needs)
    stats["largest type count"]=max(len(n),stats["largest type count"])
    states={(n,k,l)}
    for _ in range(len(U).bit_length()):
        more=set()
        stats["peak digit states"]=max(len(states),stats["peak digit states"])
        for n,k,l in states:
            # At counts 0, even positive, odd, these are just the
            # bit pairs whose sum has the right parity and is <= n_i.
            pairs=[((0,0),) if not m else ((0,1),(1,0)) if m%2 else ((0,0),(1,1)) for m in n]
            for plan in product(*pairs):
                stats["digit branches"]+=1
                a=sum(x for x,_ in plan)
                if a>k or (k-a)%2:
                    continue
                newN=tuple((m-x-y)//2 for m,(x,y) in zip(n,plan))
                newK=(k-a)//2
                if sum(newN)<newK:
                    continue
                newL=tuple((max(0,q-sum((x if red else y) for t,(x,y) in zip(types,plan)
                                    if t[i]))+1)//2 for i,(q,(red,_,_)) in enumerate(zip(l,needs)))
                more.add((newN,newK,newL))
        states=more
        if not states:
            return False
    return any(not k and not any(l) and not any(n) for n,k,l in states)

def pending(U,k,P,N,stats):
    if not 0<=k<=len(U):
        return False
    sides=[cuts(U,C,False) for C in P]+[cuts(U,D,True) for D in N]
    for needs in product(*sides):
        stats["quota systems"]+=1
        if feasible(U,k,needs,stats):
            return True
    return False

def probe(U,k,P,N,stats):
    if not pending(U,k,P,N,stats):
        return None
    V=tuple(sorted(U))
    for d in reversed(V):
        if len(V)==k:
            break
        W=tuple(e for e in V if d!=e)
        if pending(W,k,P,N,stats):
            V=W
    if len(V)!=k:
        raise ArithmeticError("self-reduction failed")
    return V
