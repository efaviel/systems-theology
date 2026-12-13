from copy import deepcopy
from decimal import Decimal, localcontext
from fractions import Fraction as F
from itertools import combinations_with_replacement, product
import unittest

from tools.research import panels, records


class SymmetricTests(unittest.TestCase):
    def replay(self, n, a, d, r):
        reply = panels.solve(n, a, d, r)
        self.assertTrue(panels.verify(n, a, d, r, reply), (n, a, d, r, reply))
        return reply

    def test_two_and_three_against_independent_decisions(self):
        grid = [F(i, 12) for i in range(13)]
        for a, d, r in product(grid, repeat=3):
            self.assertEqual(self.replay(2, a, d, r)["feasible"], (1-2*a)**2 <= (1-d)*(1-r))
            self.assertEqual(self.replay(3, a, d, r)["feasible"],
                             records.triple([a]*3, [d]*3, [r]*3)["feasible"])

    def test_unanimity_against_cut_simplex(self):
        for n, a, r in product(range(2, 7), (0, "1/8", "1/2"), ("1/5", "1/3", "7/24", "3/5")):
            cuts = records.solve(n, a, [r]*(n*(n-1)//2))
            self.assertEqual(self.replay(n, a, 0, r)["feasible"], "mixture" in cuts)
            self.assertEqual(self.replay(n, a, r, 0)["feasible"], "mixture" in cuts)

    def test_separation_and_sharp_three_size_support(self):
        cases = ("2/25", "2/17", "25/136")
        self.assertEqual(panels.horizon(*cases), 5)
        self.assertTrue(self.replay(4, *cases)["feasible"])
        answer = self.replay(5, *cases)
        self.assertEqual(answer["regime"], "adjacent")
        self.assertFalse(answer["feasible"])
        self.assertEqual(answer["squaredTerms"], [str(F(42, 68)**2), str(F(15, 68)**2)])
        boundary = self.replay(5, "11/136", *cases[1:])
        self.assertTrue(boundary["feasible"])
        flat = self.replay(4, "1/8", "7/24", "1/12")
        self.assertTrue(flat["feasible"])
        self.assertEqual(flat["regime"], "plateau")
        self.assertEqual([v["ordinary"] for v in flat["support"]], ["15/32", "3/8", "5/32"])
        # Split each class uniformly into individual cuts and check all
        # marginals with the signed-cell checker. Orientations matter.
        cells = {0: ("15/32", "5/6", "5/8")}
        for m in (1, 2, 4, 7):
            cells[m] = ("3/32", "1/24", "-1/16" if m == 7 else "1/16")
        for m in (3, 5, 6):
            cells[m] = ("5/96", 0, 0)
        self.assertTrue(records.verify_cells(["1/8"]*4, ["7/24"]*6, ["1/12"]*6, cells))

    def test_exhaustive_small_distributions(self):
        # Independently generate every pair of distributions on the grid
        # with denominator four. Check achievable bias against the envelope.
        def decimal(x):
            return Decimal(x.numerator)/Decimal(x.denominator)

        regimes = set()
        with localcontext() as ctx:
            ctx.prec = 50
            for n in range(4, 10):
                keys = range(n//2+1)
                distributions = [tuple(F(s.count(k), 4) for k in keys)
                                 for s in combinations_with_replacement(keys, 4)]

                def rate(p):
                    return sum(p[k]*F(2*k*(n-k), n*(n-1)) for k in keys)

                for p, q in combinations_with_replacement(distributions, 2):
                    d, r = rate(p), rate(q)
                    out = self.replay(n, "1/2", d, r)
                    regimes.add(out["regime"])
                    upper = sum(decimal(F(x)).sqrt() for x in out["squaredTerms"])
                    value = sum(decimal(p[k]*q[k]).sqrt()*(n-2*k)/n for k in keys)
                    self.assertLessEqual(value, upper+Decimal("1e-45"))
                    actual = sum(decimal(F(v["ordinary"])*F(v["phase"])).sqrt()
                                 *(n-2*v["minority"])/n for v in out["support"])
                    self.assertLess(abs(actual-upper), Decimal("1e-45"))
        self.assertEqual(regimes, {"adjacent", "plateau", "endpoints"})

    def test_horizon(self):
        for a, d, r in product(("1/2", "1/4", "1/8", 1), ("1/8", "1/2", "3/5", 1), (0, "1/4", "3/8")):
            n = panels.horizon(a, d, r)
            for k in range(2, 22):
                self.assertEqual(self.replay(k, a, d, r)["feasible"], n is None or k < n)
        self.assertIsNone(panels.horizon("1/8", "1/8", "7/32"))
        args = ("1/8", "1/8", "218750000001/1000000000000")
        n = panels.horizon(*args)
        self.assertEqual(n, 218750000002)
        self.assertTrue(self.replay(n-1, *args)["feasible"])
        self.assertFalse(self.replay(n, *args)["feasible"])
        self.assertTrue(self.replay(10**60+1, "1/4", "1/16", "3/8")["feasible"])

    def test_reject_tampering_and_bad_rates(self):
        inputs = (5, "2/25", "2/17", "25/136")
        reply = self.replay(*inputs)
        for key, wrong in (("feasible", True), ("regime", "plateau"), ("regime", "endpoints"),
                           ("squaredTerms", ["1", "0"]), ("squaredBias", "0")):
            self.assertFalse(panels.verify(*inputs, {**reply, key: wrong}))
        for key in ("minority", "ordinary", "phase"):
            bad = deepcopy(reply)
            bad["support"][1][key] = 0
            self.assertFalse(panels.verify(*inputs, bad))
        with self.assertRaises(ValueError):
            panels.solve(1, 0, 0, 0)
        with self.assertRaises(TypeError):
            panels.solve(4, .5, 0, 0)
        with self.assertRaises(ValueError):
            panels.horizon(0, 2, 0)

    def test_bounds_can_miss_both_ends(self):
        lo, hi = ("7/50", 0, "3/10"), ("7/50", "3/10", "3/10")
        self.assertFalse(self.replay(5, *lo)["feasible"])
        self.assertFalse(self.replay(5, *hi)["feasible"])
        out = panels.bounds(5, lo, hi)
        self.assertTrue(out["some"])
        self.assertFalse(out["allSymmetric"])
        self.assertEqual(out["bestRates"], ["7/50", "27/130", "3/10"])
        self.assertTrue(self.replay(5, "7/50", "1/40", "3/10")["feasible"])
        origin = [F(2, 25), F(2, 17), F(25, 136)]
        for k, expected in ((1691, True), (1692, False), (2000, False)):
            answer = panels.bounds(5, [v-F(1,k) for v in origin], [v+F(1,k) for v in origin])
            self.assertEqual(answer["some"], expected)
        with self.assertRaises(ValueError):
            panels.bounds(3, hi, lo)

    def test_interval_extrema_against_grid(self):
        # Compare every output against an independent enumeration of all
        # two- and three-reader grid points inside the box, including flips.
        intervals = [(0, 0), (0, 5), (1, 3), (2, 6), (5, 6), (6, 6)]
        for n in (2, 3, 4, 5, 8, 9):
            samples = {}
            for i, j, k in product(range(7), repeat=3):
                a, d, r = (F(v, 6) for v in (i, j, k))
                if n == 2:
                    decision = (1-2*a)**2 <= (1-d)*(1-r)
                elif n == 3:
                    decision = records.triple([a]*3, [d]*3, [r]*3)["feasible"]
                else:
                    decision = self.replay(n, a, d, r)["feasible"]
                samples[i, j, k] = decision
            for box in product(intervals, repeat=3):
                left, right = zip(*box)
                answer = panels.bounds(n, [F(z, 6) for z in left], [F(z, 6) for z in right])
                values = [samples[entry] for entry in product(*(range(i, j+1) for i, j in box))]
                self.assertEqual(all(values), answer["allSymmetric"], (n, box))
                if any(values):
                    self.assertTrue(answer["some"], (n, box))
                if answer["some"]:
                    self.assertTrue(self.replay(n, *answer["bestRates"])["feasible"])
                if not answer["allSymmetric"]:
                    self.assertFalse(self.replay(n, *answer["infeasibleRates"])["feasible"])

    def test_proof_export(self):
        no = records.lean_triple(["1/8"]*3, ["1/10"]*3, ["7/20"]*3)
        yes = records.lean_triple(["7/16", "5/16", "5/16"], ["1/2", "1/4", "1/4"], ["1/4", "3/4", "1/2"])
        self.assertIn("¬ Realizable", no)
        self.assertIn("(three_iff a d r).mpr", yes)
        with self.assertRaises(ValueError):
            records.lean_triple(["0", "1", "1\naxiom"], [0]*3, [0]*3)


if __name__ == "__main__":
    unittest.main()
