"""Check the minima for sizes 14 through 27 with the C++ coverability test.

The input files are positive witnesses. Every congruence and every
case left by the filters is checked here. Run with Python 3.11+.
"""
from __future__ import annotations

import argparse
from itertools import combinations
from math import lcm
from pathlib import Path
import subprocess

from enumerate_sets import Moduli, budget, factors

HERE = Path(__file__).resolve().parent


def read_covers(name: str) -> list[Moduli]:
    covers = []
    for row in (HERE / name).read_text(encoding="ascii").splitlines():
        pairs = [tuple(map(int, item.split(":"))) for item in row.split()]
        mods = tuple(d for d, _ in pairs)
        if not (mods == tuple(sorted(set(mods)))
                and all(2 <= d <= 72 and 0 <= a < d for d, a in pairs)):
            raise ValueError(f"Bad data in {row}")
        if not all(any(t % d == a for d, a in pairs) for t in range(lcm(*mods))):
            raise ValueError(f"Not a cover in {row}")
        covers.append(mods)
    return covers


def universe(x: int) -> Moduli:
    """A superset of every irreducible family with maximum strictly below x."""
    ds = tuple(range(2, x))
    while True:
        bad = next((q for p, q in factors(lcm(*ds))
                    if sum(d % q == 0 for d in ds) < p), None)
        if bad is None:
            return ds
        ds = tuple(d for d in ds if d % bad)


def admissible(mods: Moduli) -> bool:
    n = lcm(*mods)
    return budget(n) < len(mods) and all(
        sum(d % q == 0 for d in mods) >= p for p, q in factors(n))


def lower_tests(k: int, x: int, blockers: list[Moduli]):
    """Rule out all families of size k below x, leaving exact negative queries."""
    masks = [frozenset(ds) for ds in blockers if len(ds) < k]
    for a in combinations(universe(x), k):
        if admissible(a) and not any(b.issubset(a) for b in masks):
            yield a


def reject_all(checker: Path, inputs: list[Moduli]) -> int:
    text = "".join(" ".join(map(str, ds)) + "\n" for ds in inputs)
    result = subprocess.run([checker], input=text, capture_output=True,
                            check=True, text=True)
    total = 0
    for ds, row in zip(inputs, result.stdout.splitlines(), strict=True):
        status, nodes = map(int, row.split())
        if status != 0:
            raise ValueError(f"Found a covering subfamily in {ds}")
        total += nodes
    return total


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("checker", type=Path, help="path to compiled critical.cpp")
    parser.add_argument("--through", type=int, default=27, choices=range(14, 28))
    args = parser.parse_args()
    maxima = read_covers("upper.txt")
    if list(map(len, maxima)) != list(range(14, 28)):
        raise ValueError("Expected one family at each size from 14 to 27")
    blockers = read_covers("blockers.txt")
    for a in maxima:
        k, x = len(a), max(a)
        if k > args.through:
            break
        low = list(lower_tests(k, x, blockers))
        # Deletions can use fresh residues at every remaining modulus.
        deletions = [a[:i] + a[i+1:] for i in range(k)]
        visits = reject_all(args.checker.resolve(), low + deletions)
        print(f"m({k}) = {x}   lower queries {len(low):2d}   "
              f"deletions {len(deletions):2d}   nodes {visits}", flush=True)


if __name__ == "__main__":
    main()
