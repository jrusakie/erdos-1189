"""Evaluate the two finite terms of the estimate in Theorem 2.

Item comparisons use integers. The printed logarithms are floating point
illustrations, with no numerical role in any bound or exact verification.
"""
from __future__ import annotations

import argparse
from dataclasses import dataclass
from heapq import heappop, heappush
from itertools import count
from math import isqrt, lgamma, log, log1p


def primes():
    """Only primes near or below the stopping price are generated."""
    yield 2
    for p in count(3, 2):
        if all(p % q for q in range(3, isqrt(p) + 1, 2)):
            yield p


@dataclass(frozen=True)
class Item:
    p: int
    e: int

    @property
    def cost(self):
        return self.p - 1

    @property
    def value(self):
        return log1p(1 / self.e)

    def __lt__(self, other):
        # Heap order puts higher efficiency first. Compare
        # ((e+1)/e)^(p'-1) and ((e'+1)/e')^(p-1).
        left = (self.e + 1) ** other.cost * other.e ** self.cost
        right = self.e ** other.cost * (other.e + 1) ** self.cost
        if left == right:
            return (self.p, self.e) < (other.p, other.e)
        return left > right


def steps(k):
    """Emit the greedy prefix as (item, integer amount of cost used)."""
    if k < 0:
        raise ValueError("the capacity must be nonnegative")
    source = primes()
    heap = [Item(next(source), 1)]
    while k:
        item = heappop(heap)
        amount = min(k, item.cost)
        yield item, amount
        k -= amount
        if item.e == 1:
            heappush(heap, Item(next(source), 1))
        heappush(heap, Item(item.p, item.e + 1))


def terms(k):
    value = area = penalty = 0.0
    for item, amount in steps(k):
        gain = item.value * amount / item.cost
        area += amount * (value + gain / 2)
        value += gain
        if amount == item.cost:
            penalty += (lgamma(item.cost + 1) +
                        item.cost * (log(item.e) + item.value / 2))
    return value, area, penalty


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("capacity", type=int, nargs="+")
    print("k F(k) J(k) penalty J(k)-penalty")
    for n in parser.parse_args().capacity:
        v, j, s = terms(n)
        print(n, *(f"{x:.8f}" for x in (v, j, s, j - s)))
