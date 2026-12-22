"""Exact enumeration for Erdős problem 1189. Python 3.11+, standard library.

The default mode checks every deletion, allowing fresh residues. No SAT
solver, floating point tests, tables of previous answers or heuristic cutoffs.
"""
from __future__ import annotations

import argparse
from collections import Counter
from fractions import Fraction
from functools import cache, lru_cache
from itertools import combinations
from math import gcd, lcm
import sys
import time

Moduli = tuple[int, ...]


@cache
def factors(n: int) -> tuple[tuple[int, int], ...]:
    """Prime -> highest power, in increasing order of the prime."""
    ans = []
    p = 2
    while p * p <= n:
        q = 1
        while n % p == 0:
            n //= p
            q *= p
        if q != 1:
            ans.append((p, q))
        p += 1
    if n > 1:
        ans.append((n, n))
    return tuple(ans)


@cache
def budget(n: int) -> int:
    result = 0
    for p, q in factors(n):
        while q > 1:
            q //= p
            result += p - 1
    return result


@cache
def divisors(n: int) -> tuple[int, ...]:
    result = [1]
    for p, q in factors(n):
        powers = [1]
        while powers[-1] < q:
            powers.append(powers[-1] * p)
        result = [x * y for x in result for y in powers]
    return tuple(sorted(result))


def periods(k: int):
    """Generate all positive N with budget(N) < k, without a size cutoff."""
    primes = [p for p in range(2, k + 1) if factors(p) == ((p, p),)]

    def rec(n, start, left):
        yield n
        for j in range(start, len(primes)):
            p = primes[j]
            if p - 1 > left:
                break
            yield from rec(n * p, j, left - (p - 1))

    yield from rec(1, 0, k - 1)


def peel(A: Moduli):
    """One exact reduction, or None. Multiplicities are significant."""
    for p, q in reversed(factors(lcm(*A))):
        b = tuple(m for m in A if m % q == 0)
        if len(b) > p:
            continue
        base = tuple(m for m in A if m % q)
        if len(b) < p:
            return False, base
        extra = lcm(*(m // p for m in b))
        return True, tuple(sorted((*base, extra)))
    return None


@cache
def stripe(n: int, m: int) -> int:
    return ((1 << n) - 1) // ((1 << m) - 1)


def direct(A: Moduli) -> bool:
    """Search all assignments, modulo translations, on a single period."""
    if not A:
        return False
    L = lcm(*A)
    full = (1 << L) - 1
    # In a prefix of period v, two choices mod m which agree mod gcd(v,m)
    # are equivalent by a translation through a multiple of v. The maximum
    # gain from any remaining class also need only use these representatives.
    v, levels = 1, []
    for i, d in enumerate(A):
        levels.append(tuple(tuple(stripe(L, m) << a for a in range(gcd(m, v)))
                            for m in A[i:]))
        v = lcm(v, d)

    @lru_cache(maxsize=16384)
    def search(i, holes):
        if not holes:
            return True
        if i == len(A):
            return False
        classes = levels[i]
        # All surviving sets with the same holes are equivalent.
        need = holes.bit_count()
        choices = {holes & r for r in classes[0]}
        best = max(map(int.bit_count, choices))
        if best == need:
            return True
        if i == len(A) - 1:
            return False
        # The sum of optimum gains is an upper bound independent of other
        # choices. The gain for the current modulus has to cover the deficit.
        for r in classes[1:]:
            need -= max((holes & c).bit_count() for c in r)
            if need <= 0:
                break
        if best < need:
            return False
        for gain in sorted(choices, key=int.bit_count, reverse=True):
            if gain.bit_count() < need:
                break
            if search(i + 1, holes ^ gain):
                return True
        return False

    return search(0, full)


@lru_cache(maxsize=262144)
def covers(A: Moduli) -> bool:
    if not A:
        return False
    if A[0] == 1:
        return True
    N = lcm(*A)
    if sum(N // m for m in A) < N:
        return False
    step = peel(A)
    if step is not None:
        return covers(step[1])
    return direct(A)


@lru_cache(maxsize=262144)
def irreducible(A: Moduli) -> bool:
    """Allows 1 and repeated moduli as intermediate indexed families."""
    if not A or A[0] == 1:
        return A == (1,)
    N = lcm(*A)
    if len(A) <= budget(N) or sum(N // m for m in A) < N:
        return False
    step = peel(A)
    if step is not None:
        ok, B = step
        return ok and irreducible(B)
    # Kullmann's deficiency-one theorem forces a fully singular digit.
    if len(A) == budget(N) + 1:
        return False
    if not covers(A):
        return False
    return all(not covers(A[:i] + A[i + 1:]) for i in range(len(A))
               if i == 0 or A[i] != A[i - 1])


def systems(k: int, cutoff: int | None = None):
    for N in sorted(periods(k)):
        ds = tuple(m for m in divisors(N) if m > 1 and (cutoff is None or m <= cutoff))
        if len(ds) < k or lcm(*ds) != N:
            continue
        top = [(q, p) for p, q in reversed(factors(N))]
        if any(sum(m % q == 0 for m in ds) < p for q, p in top):
            continue
        for A in combinations(ds, k):
            if lcm(*A) == N and irreducible(A):
                yield A


def summary(k: int, cutoff: int | None, output=None):
    counts = Counter()
    moment = Fraction(0)
    lo, hi, best = None, None, None
    for A in systems(k, cutoff):
        N = lcm(*A)
        counts[k - budget(N)] += 1
        value = Fraction(sum(N // m for m in A), N)
        if value > moment:
            best, moment = A, value
        if lo is None or A[-1] < lo[-1]:
            lo = A
        if hi is None or A[-1] > hi[-1]:
            hi = A
        if output is not None:
            print(*A, file=output)
    return counts.total(), lo, hi, moment, best, dict(sorted(counts.items()))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("sizes", type=int, nargs="+")
    parser.add_argument("--cutoff", type=int)
    parser.add_argument("--list", action="store_true", help="print sets, one per line")
    args = parser.parse_args()
    for k in args.sizes:
        if not 1 <= k:
            parser.error("sizes must be positive")
        start = time.monotonic()
        result = summary(k, args.cutoff, sys.stdout if args.list else None)
        print(k, *result, file=sys.stderr, flush=True)
        print(f"elapsed {time.monotonic()-start:.3f}s", file=sys.stderr, flush=True)


if __name__ == "__main__":
    main()
