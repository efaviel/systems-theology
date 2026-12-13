"""Rational replay and adversarial checks for the unequal four-reader search."""
from copy import deepcopy
from fractions import Fraction as F
from itertools import combinations, product
import json
from random import Random
import unittest
from unittest.mock import patch

from tools.research import four_readers as four, panels, records


def disagreements(w):
    return tuple(sum(mass for mask, mass in enumerate(w) if ((mask >> i) ^ (mask >> j)) & 1)
                 for i, j in four.PAIRS)


def permute(data, order):
    a, d, r = data
    indices = [four.PAIRS.index(tuple(sorted(pair))) for pair in combinations(order, 2)]
    return [a[i] for i in order], [d[i] for i in indices], [r[i] for i in indices]


class FourReadersTests(unittest.TestCase):
    def certified(self, data, expected, **options):
        answer = json.loads(json.dumps(four.solve(*data, **options)))
        self.assertEqual(answer["status"], expected)
        with patch.object(four, "_sqrt", side_effect=AssertionError("Replay used roots")), \
             patch.object(four, "_arm", side_effect=AssertionError("Replay used search parameters")), \
             patch.object(four, "_exclude", side_effect=AssertionError("Replay used search")):
            self.assertTrue(four.verify(*data, answer))
        return answer

    def test_all_normals(self):
        # Independent enumeration of the 12 pair and eight full directions.
        expected = {(1, *rest) for rest in product((-1, 1), repeat=3)}
        for i, j in four.PAIRS:
            for sign in (-1, 1):
                expected.add(tuple(1 if k == i else sign if k == j else 0 for k in range(4)))
        self.assertEqual(set(four.normals()), expected)
        self.assertEqual(len(four.NORMALS), 20)

    def test_enclosures(self):
        for bits in (1, 8, 53, 110):
            for x in (F(0), F(1, 3), F(4, 9), F(13, 11), F(1, 10**100), F(10**100, 7)):
                lo, hi = four.sqrt_bounds(x, bits)
                self.assertGreaterEqual(lo, 0)
                self.assertLessEqual(lo*lo, x)
                self.assertGreaterEqual(hi*hi, x)
                self.assertLessEqual(hi-lo, F(1, 1 << bits))
        self.assertEqual(four.sqrt_bounds("4/9", 2), (F(2, 3),)*2)

    def test_arm_fibers_and_endpoints(self):
        rng = Random(157)
        for _ in range(60):
            counts = [rng.randrange(1, 12) for _ in range(8)]
            p = tuple(F(c, sum(counts)) for c in counts)
            d = disagreements(p)
            self.assertEqual(four.arm_law(d, p[0]), p)
            lo, hi = four.arm_interval(d)
            self.assertLess(lo, p[0])
            self.assertLess(p[0], hi)
            for x in (lo, hi):
                endpoint = four.arm_law(d, x)
                self.assertEqual(min(endpoint), 0)
                self.assertEqual(sum(endpoint), 1)
                self.assertEqual(disagreements(endpoint), d)
                self.assertEqual(tuple(y-z for y, z in zip(endpoint, p)),
                                 tuple(s*(x-p[0]) for s in four.PARITY))
            with self.assertRaises(ValueError):
                four.arm_law(d, hi + F(1, 10**9))

    def test_independent_arm_reconstruction(self):
        for rates in product((F(0), F(1, 2), F(1)), repeat=6):
            self.assertEqual(four._arm(rates), four._replay_arm(rates))
            base, (lo, hi) = four._replay_arm(rates)
            self.assertEqual(sum(base), 1)
            self.assertEqual(disagreements(base), rates)
            if lo <= hi:
                self.assertEqual(min(four.arm_law(rates, lo)), 0)
                self.assertEqual(min(four.arm_law(rates, hi)), 0)

    def test_strict_local_feasibility_and_classical_arms(self):
        # Every error pattern has positive weight in a classical calibration
        # experiment that also gives the prescribed pair means (d+r)/2.
        tables = (
            (four.EXAMPLE, [13, 37, 49, 19, 69, 3, 17, 1, 25, 1, 7, 1, 11, 1, 1, 1]),
            (four.CONFLICT, [37, 45, 33, 5, 37, 17, 1, 1, 13, 49, 13, 1, 1, 1, 1, 1]),
        )
        for (a, d, r), weights in tables:
            self.assertEqual(len(set(a)), 4)
            for arm in (d, r):
                self.assertEqual(len(set(arm)), 6)
                self.assertGreater(min(arm), 0)
                lo, hi = four.arm_interval(arm)
                p = four.arm_law(arm, (lo+hi)/2)
                self.assertGreater(min(p), 0)
                self.assertEqual(disagreements(p), arm)
            w = tuple(F(k, 256) for k in weights)
            self.assertEqual(sum(w), 1)
            self.assertGreater(min(w), 0)
            self.assertEqual(disagreements(w), tuple((x+y)/2 for x, y in zip(d, r)))
            for i in range(4):
                self.assertEqual(sum(t for m, t in enumerate(w) if m >> i & 1), a[i])
            for group in combinations(range(4), 3):
                result = records.triple(*permute((a, d, r), group))
                self.assertTrue(result["feasible"])
                c = list(map(F, result["centers"]))
                s = list(map(F, result["squaredRadii"]))
                self.assertGreater(min(s), 0)
                for i, j in combinations(range(4), 2):
                    gap = (c[i]-c[j])**2 - s[i] - s[j]
                    self.assertTrue(gap < 0 or gap**2 < 4*s[i]*s[j])

    def test_one_direction_obstruction(self):
        proof = self.certified(four.EXAMPLE, "NO", max_boxes=1)
        self.assertEqual(proof["cover"], [
            dict(normal=[1]*4, slopes=["1", "1", "1", "1", "2", "1", "1", "1"])])
        a, d, r = four.EXAMPLE
        caps = []
        for x, y in product(four.arm_interval(d), four.arm_interval(r)):
            p, q = four.arm_law(d, x), four.arm_law(r, y)
            caps.append(sum(w*(k*px + qy/k)/2 for w, k, px, qy in zip(
                (4, 2, 2, 0, 2, 0, 0, 2), (1, 1, 1, 1, 2, 1, 1, 1), p, q)))
        self.assertEqual(sum(1-2*v for v in a) - max(caps), F(1, 16))

    def test_all_directions_pass_separately(self):
        # Each point satisfies exactly 19 strict inequalities. Only the
        # *other* point passes the missing one. No shared point passes all.
        n, m = (0, 1, 1, 0), (1, 1, 1, 1)
        for x, y, fail in ((25, 9, n), (27, 12, m)):
            bounds = four.support_bounds(*four.CONFLICT, F(x, 128), F(y, 128), bits=16)
            self.assertEqual({k for k, (lo, need, hi) in bounds.items() if lo <= need}, {fail})
            self.assertLess(bounds[fail][2], bounds[fail][1])
        answer = self.certified(four.CONFLICT, "NO", max_boxes=63)
        used = {tuple(v["normal"]) for v in answer["cover"] if isinstance(v, dict)}
        self.assertEqual(used, {m, n})
        self.assertIn("p", answer["cover"])
        self.assertIn("q", answer["cover"])

    def test_relabel_and_swap(self):
        for data in (four.EXAMPLE, four.CONFLICT):
            for order in ((3, 2, 1, 0), (1, 2, 3, 0), (2, 0, 3, 1)):
                a, d, r = permute(data, order)
                self.certified((a, d, r), "NO", max_boxes=127)
                self.certified((a, r, d), "NO", max_boxes=127)

    def test_generated_unequal_positive_arms(self):
        rng = Random(502)
        for _ in range(24):
            p, q = [tuple(F(v, sum(row)) for v in row)
                    for row in ([rng.randrange(2, 15) for _ in range(8)] for _ in range(2))]
            u = [min(x, y)*F(rng.randrange(-5, 6), 10) for x, y in zip(p, q)]
            a = [(1-sum(s[i]*v for s, v in zip(four.COLUMNS, u)))/2 for i in range(4)]
            self.certified((a, disagreements(p), disagreements(q)), "YES", max_boxes=31)

    def test_unequal_phase_against_independent_cut_simplex(self):
        rng = Random(50)
        for _ in range(80):
            a = F(rng.randrange(17), 16)
            weights = [rng.randrange(10) for _ in range(8)]
            phase = disagreements([F(w, sum(weights)) for w in weights])
            expected = "mixture" in records.solve(4, a, phase)
            self.certified(([a]*4, [0]*6, phase), "YES" if expected else "NO", max_boxes=3)

    def test_degenerate_support_and_exact_boundaries(self):
        for bits in product((0, 1), repeat=4):
            d = tuple(bits[i] ^ bits[j] for i, j in four.PAIRS)
            self.certified((bits, d, d), "YES")
        self.certified(([F(1, 4)]*4, [F(1, 4)]*6, [F(1, 2)]*6), "YES", max_boxes=1)
        for a in (0, F(1, 8), F(1, 2)):
            for d, r in product((0, F(1, 3), F(2, 3)), repeat=2):
                expected = panels.solve(4, a, d, r)["feasible"]
                self.certified(([a]*4, [d]*6, [r]*6), "YES" if expected else "NO", max_boxes=127)

    def test_invalid_arm_and_invalid_requests(self):
        bad, good = [1, 0, 0, 0, 0, 0], [0]*6
        for name, d, r in (("ordinary", bad, good), ("phase", good, bad)):
            data = ([0]*4, d, r)
            cert = self.certified(data, "NO")
            self.assertEqual(cert["arm"], name)
            cert["bounds"][0] = "0"
            self.assertFalse(four.verify(*data, cert))
        for x in (True, 0.5, "1/0", "2", "-1", "nan"):
            with self.assertRaises((TypeError, ValueError, ZeroDivisionError)):
                four.solve([x]*4, good, good)
        for opts in ({"bits": 0}, {"max_boxes": 0}, {"max_boxes": True}):
            with self.assertRaises(ValueError):
                four.solve(*four.EXAMPLE, **opts)

    def test_budget_exhaustion(self):
        for opts in ({"max_boxes": 1}, {"bits": 1}):
            result = four.solve(*four.CONFLICT, **opts)
            self.assertEqual(result["status"], "UNKNOWN")
            self.assertGreater(result["unresolved"], 0)
            self.assertFalse(four.verify(*four.CONFLICT, result))

    def test_one_rate_change_has_interior_witness(self):
        a, d, r = four.CONFLICT
        near = (a[0], a[1] + F(1, 256), a[2], a[3]), d, r
        # Resolving the nearby positive point needs both subdivision and
        # sufficient precision. Neither failure constitutes a disproof.
        self.assertEqual(four.solve(*near, bits=8, max_boxes=63)["status"], "UNKNOWN")
        self.assertEqual(four.solve(*near, bits=10, max_boxes=1)["status"], "UNKNOWN")
        proof = self.certified(near, "YES", bits=10, max_boxes=63)
        self.assertFalse(four.verify(*four.CONFLICT, proof))
        self.assertFalse(four.verify(*near, four.solve(*four.CONFLICT)))
        for p, q, u in proof["cells"]:
            self.assertTrue(F(p) > 0 and F(q) > 0 and F(u)**2 <= F(p)*F(q))

    def test_reject_corrupt_or_incomplete_certificates(self):
        data = ([F(1, 2)]*4, [F(1, 2)]*6, [F(1, 2)]*6)
        yes = self.certified(data, "YES")
        for value in ("1", "-1", 0.0, True, "NaN", "1/0"):
            bad = deepcopy(yes)
            bad["cells"][0][2] = value
            self.assertFalse(four.verify(*data, bad))
        no = self.certified(four.CONFLICT, "NO")
        cover = no["cover"]
        for corrupt in ([], cover[:-1], cover+cover, [None], ["p"], [cover[-1]]):
            self.assertFalse(four.verify(*four.CONFLICT, dict(status="NO", cover=corrupt)))
        proof = self.certified(four.EXAMPLE, "NO")
        for key, value in (("normal", [0]*4), ("slopes", ["1"]*8), ("slopes", ["-1"]*8)):
            bad = deepcopy(proof)
            bad["cover"][0][key] = value
            self.assertFalse(four.verify(*four.EXAMPLE, bad))
        upper = self.certified(([0]*4, [0]*6, [1, 1, 1, 0, 0, 0]), "NO")
        self.assertIn("upper", upper["cover"][0])
        upper["cover"][0]["upper"][0] = "-1"
        self.assertFalse(four.verify([0]*4, [0]*6, [1, 1, 1, 0, 0, 0], upper))


if __name__ == "__main__":
    unittest.main()
