"""Cross-check small covers with an exhaustive assignment reference."""
from fractions import Fraction
from itertools import combinations, combinations_with_replacement
from math import lcm
import unittest

from enumerate_sets import (budget, covers, direct, irreducible, periods,
                            summary, systems)
from fractional import Item, steps, terms
from minima import lower_tests, read_covers


def reference(ds):
    """No prefix symmetry, cost bound, peeling or minimum-gain pruning."""
    n = lcm(*ds)
    holes = {frozenset(range(n))}
    for d in ds:
        classes = [frozenset(range(a, n, d)) for a in range(d)]
        holes = {s - c for s in holes for c in classes}
    return frozenset() in holes


class ExactCounts(unittest.TestCase):
    def test_fractional(self):
        self.assertEqual(list(steps(3)), [(Item(2, 1), 1), (Item(2, 2), 1),
                                          (Item(3, 1), 1)])
        self.assertAlmostEqual(terms(1)[1], terms(1)[2])
        selected = list(steps(1000))
        self.assertEqual(sum(q for _, q in selected), 1000)
        self.assertEqual([x for x, _ in selected],
                         sorted(x for x, _ in selected))
        self.assertTrue(all(x.cost == q for x, q in selected[:-1]))

    def test_budget(self):
        for k in range(1, 10):
            candidates = list(periods(k))
            self.assertEqual(sorted(candidates),
                             [n for n in range(1, 2 ** (k - 1) + 1) if budget(n) < k])

    def test_multisets(self):
        for k in range(6):
            for a in combinations_with_replacement((1, 2, 3, 4, 6), k):
                ok = reference(a)
                self.assertEqual(covers(a), ok, a)
                self.assertEqual(direct(a), ok, a)
                self.assertEqual(irreducible(a), ok and all(
                    not reference(a[:i] + a[i+1:]) for i in range(k)), a)

    def test_distinct(self):
        ds = (2, 3, 4, 6, 12)
        for k in range(len(ds) + 1):
            for a in combinations(ds, k):
                self.assertEqual(covers(a), reference(a), a)
        self.assertTrue(irreducible(ds))
        self.assertFalse(irreducible((2, 3, 4, 6, 8, 12)))

    def test_cutoffs(self):
        self.assertEqual(list(systems(5, 11)), [])
        self.assertEqual(list(systems(5, 12)), [(2, 3, 4, 6, 12)])
        self.assertEqual(len(list(systems(6, 24))), 4)

    def test_table(self):
        for k, expected in enumerate((0, 0, 0, 0, 1, 4, 15, 65, 318, 2102), 1):
            n, low, high, mass, _, _ = summary(k, None)
            self.assertEqual(n, expected, k)
            if k >= 5:
                self.assertEqual(high[-1], 3 * 2 ** (k-3))
                self.assertEqual(low[-1], (12, 24, 36, 36, 30, 30)[k-5])
        self.assertEqual(mass, Fraction(109, 60))

    def test_positive_witnesses(self):
        upper = read_covers("upper.txt")
        blockers = read_covers("blockers.txt")
        self.assertTrue(blockers)
        for a in upper:
            k = len(a)
            if k in (14, 15, 16, 25, 26, 27):
                self.assertFalse(list(lower_tests(k, max(a), blockers)), k)


if __name__ == "__main__":
    unittest.main()
