"""Independent finite checks for the contrast sweep and observable score cuts."""

import unittest
from fractions import Fraction as F
from itertools import combinations, combinations_with_replacement, product
from random import Random

from tools.research.contrasts import Candidate, contrast, observable_proxy, singleton_panel


def brute_cover(x, y, origins):
    """Small-instance oracle using the row conflict definition, including loops."""
    gaps = [a - b for a, b in zip(x.signal, y.signal)]
    radii = [a + b for a, b in zip(x.error, y.error)]
    edges = [{origins[i], origins[j]} for i, j in combinations(range(len(origins)), 2)
             if abs(gaps[i] - gaps[j]) > radii[i] + radii[j]]
    groups = set(origins)
    return next(n for n in range(len(groups) + 1) for subset in combinations(groups, n)
                if all(edge.intersection(subset) for edge in edges))


class ContrastTests(unittest.TestCase):
    def check_record(self, x, y, origins, f, result):
        w = result.witness
        self.assertIsNotNone(w)
        self.assertEqual(len(w.record), len(origins))
        self.assertEqual(w.x_faults | w.y_faults, set(result.excluded))
        for c, offset, failed in [(x, 0, w.x_faults), (y, w.y_offset, w.y_faults)]:
            self.assertLessEqual(len(failed), f)
            for i, group in enumerate(origins):
                if group not in failed:
                    self.assertLessEqual(abs(w.record[i] - c.signal[i] - offset), c.error[i])

    def test_closed_endpoints_and_unequal_radii(self):
        x = Candidate([0, 1, "1/2"], ["0.2", "1/2", 0])
        y = Candidate([0, 0, 0], ["3/10", 0, 0])
        result = contrast(x, y, "ABC", 0)
        self.assertEqual((result.depth, result.offset), (3, F(1, 2)))
        self.check_record(x, y, "ABC", 0, result)

    def test_inconsistent_origins_are_mandatory_failures(self):
        x, y = Candidate(range(5), [0] * 5), Candidate([0] * 5, [0] * 5)
        result = contrast(x, y, "AABAB", 1)
        self.assertEqual(result.intervals, {"A": None, "B": None})
        self.assertEqual(result.minimum_failures, 2)
        self.check_record(x, y, "AABAB", 1, result)
        self.assertIsNone(contrast(x, y, "AABAB", 0).witness)

    def test_empty_and_constant_shift(self):
        for signal in ([], [2, 4, 8]):
            x = Candidate(signal, [0] * len(signal))
            y = Candidate([a + 7 for a in signal], [0] * len(signal))
            groups = range(len(signal))
            result = contrast(x, y, groups, 0)
            self.assertEqual(result.minimum_failures, 0)
            self.assertEqual(result.offset, -7 if signal else 0)
            self.check_record(x, y, groups, 0, result)

    def test_sweep_matches_enumerated_conflict_covers(self):
        rng = Random(2718)
        for _ in range(200):
            n = rng.randrange(1, 10)
            origins = [rng.randrange(6) for _ in range(n)]
            x, y = [Candidate([rng.randrange(-4, 5) for _ in range(n)],
                              [F(rng.randrange(6), 4) for _ in range(n)]) for _ in range(2)]
            minimum = brute_cover(x, y, origins)
            for f in [0, 1, 2, 3]:
                result = contrast(x, y, origins, f)
                self.assertEqual(result.minimum_failures, minimum)
                self.assertEqual(len(result.excluded), minimum)
                if minimum <= 2 * f:
                    self.check_record(x, y, origins, f, result)
                else:
                    self.assertIsNone(result.witness)

    def test_mechanism_boundaries_and_shared_failures(self):
        for counts, tolerance, expected in [
            ((2, 2, 1), 0, [3, 3, 3]),
            ((2, 2, 1), "249/1000", [3, 3, 3]),
            ((2, 2, 1), "1/4", [2, 1, 1]),
            ((3, 3, 3), "1/4", [3, 3, 3]),
            ((3, 3, 3), "499/1000", [3, 3, 3]),
            ((3, 3, 3), "1/2", [0, 0, 0]),
        ]:
            pairs = combinations(singleton_panel(counts, tolerance), 2)
            self.assertEqual([contrast(x, y, range(sum(counts)), 1).minimum_failures
                              for x, y in pairs], expected)
        x, y, _ = singleton_panel((2, 2, 1), "1/5")
        grouped = contrast(x, y, "AABBC", 1)
        self.assertEqual(grouped.minimum_failures, 2)
        self.check_record(x, y, "AABBC", 1, grouped)

    def test_one_fewer_trial_never_suffices(self):
        # All multisets from the eight menus. Row order has no effect.
        # Check necessary sign counts independently of the interval sweep.
        menus = list(product((0, 1), repeat=3))
        for n in (4, 8):
            for panel in combinations_with_replacement(menus, n):
                for i, j in combinations(range(3), 2):
                    gaps = [m[i] - m[j] for m in panel]
                    if n == 4 and len(gaps) - gaps.count(0) <= 2:
                        break
                    if n == 8 and min(gaps.count(1), gaps.count(-1)) <= 2:
                        break
                else:
                    self.fail(f"Unexpected panel meeting all necessary counts: {panel}")

    def test_bad_inputs(self):
        with self.assertRaises(TypeError):
            Candidate([0.5], [0])
        with self.assertRaises(ValueError):
            Candidate([0], ["-1/3"])
        with self.assertRaises(ValueError):
            Candidate([], [1])
        x = Candidate([0], [0])
        for origins, f in [([], 1), ("A", -1), ("A", 1.0)]:
            with self.assertRaises(ValueError):
                contrast(x, x, origins, f)


class ProxyTests(unittest.TestCase):
    def test_nonadjacent_overlap_and_value_reversal(self):
        choices = [Candidate(v, [0, 0]) for v in [(0, 0), (0, 1), (2, 2), (0, 2), (0, 3)]]

        def overlap(i, j):
            return contrast(choices[i], choices[j], "AB", 0).witness is not None

        self.assertTrue(overlap(0, 2))
        self.assertFalse(any(overlap(i, i + 1) for i in range(4)))
        self.assertEqual(observable_proxy(range(5), [range(5)], overlap).cuts, (2, 3))
        result = observable_proxy(range(5), [range(5), [0, 1, 2, 4, 3]], overlap)
        self.assertEqual(result.cuts, (2,))
        self.assertEqual(result.ranks, (0, 0, 0, 1, 1))

    def test_proxy_matches_literal_cut_definition(self):
        p = [3, 1, 2, 1, 5]
        for v in product(range(3), repeat=len(p)):
            def overlap(i, j):
                return {i, j} == {1, 2}

            cuts = tuple(t for t in sorted(set(p))[:-1]
                         if all(not overlap(i, j) and v[i] <= v[j]
                                for i, j in product(range(len(p)), repeat=2)
                                if p[i] <= t < p[j]))
            result = observable_proxy(p, [v], overlap)
            self.assertEqual(result.cuts, cuts)
            self.assertEqual(result.ranks, tuple(sum(t < s for t in cuts) for s in p))
        with self.assertRaises(ValueError):
            observable_proxy(p, [[0]], overlap)
