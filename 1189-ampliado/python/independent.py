"""Small independent check of 5 <= k <= 8. Uses only Python's standard library.

The only global filters are Simpson's cost bound and the period bound.
The recursion may cover early. Every new call may replace every mark.
"""
from functools import lru_cache
from fractions import Fraction
from itertools import combinations
from math import lcm

def require(test, message):
    if not test:
        raise AssertionError(message)

def cost(n):
    v = 0
    d = 2
    while n > 1:
        while n % d == 0:
            n //= d
            v += d - 1
        d += 1
    return v

def legal(A):
    return len(A) == len(set(A)) and all(type(d) is int and d > 1 for d in A)

def holes(A, residues):
    require(legal(A) and len(A)==len(residues), "not a set or missing marks")
    return [z for z in range(lcm(*A))
            if all((z-a) % d for d,a in zip(A,residues))]

def direct(N):
    divs = tuple(d for d in range(2, N+1) if N%d == 0)
    full = (1 << N) - 1
    masks = {d: [sum(1<<i for i in range(a,N,d)) for a in range(d)] for d in divs}

    @lru_cache(maxsize=60000)
    def visit(A,H):
        if not H:
            return (0,)*len(A)
        if sum(N//d for d in A) < H.bit_count():
            return None
        x = (H & -H).bit_length() - 1
        for i,d in enumerate(A):
            child = visit(A[:i]+A[i+1:], H & ~masks[d][x%d])
            if child is not None:
                return child[:i]+(x%d,)+child[i:]
        return None

    def cover(A):
        require(legal(A) and all(N%d == 0 for d in A), "invalid candidate")
        if not A:
            return None
        # Translate the first chosen class to zero. This also applies if it was redundant.
        ans = visit(A[1:], full & ~masks[A[0]][0])
        if ans is None:
            return None
        res = (0,)+ans
        require(not holes(A,res),"bad witness")
        return res
    cover.release = visit.cache_clear
    return cover

def erase(A,i):
    return A[:i]+A[i+1:]

def classify(A,cover):
    placement = cover(A)
    if placement is None:
        return None
    if any(cover(erase(A,i)) is not None for i in range(len(A))):
        return None
    return placement

EXPECTED = {5:(1,12,12,Fraction(4,3)), 6:(4,24,24,Fraction(17,12)),
            7:(15,36,48,Fraction(35,24)), 8:(65,36,96,Fraction(14,9))}

def enumerate_small(verbose=True):
    out = {}
    for k,target in EXPECTED.items():
        out[k] = {}
        tested = 0
        # Only period <= 2^(k-1) is needed here, not the sharp maximum.
        for N in range(2, 2**(k-1)+1):
            if cost(N) >= k:
                continue
            U = tuple(d for d in range(2,N+1) if N%d==0)
            if len(U)<k:
                continue
            cover=direct(N)
            for A in combinations(U,k):
                if lcm(*A)!=N:
                    continue
                tested += 1
                w = classify(A,cover)
                if w is not None:
                    require(A not in out[k], "duplicate support")
                    out[k][A] = w
            cover.release()
        fam=out[k]
        observed=(len(fam),min(map(max,fam)),max(map(max,fam)),
                  max(sum(Fraction(1,d) for d in A) for A in fam))
        require(observed==target, f"failed k={k}, found {observed}")
        if verbose:
            print(f"k={k} tested={tested} I={observed[0]} m={observed[1]} M={observed[2]} R={observed[3]}")
            A=min((A for A in fam if max(A)==observed[1]))
            print(f"  minimizing witness {A} with marks {fam[A]}")
    return out

if __name__=="__main__":
    enumerate_small()
