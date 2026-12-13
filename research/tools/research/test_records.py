from fractions import Fraction as F
from itertools import product
import unittest

from tools.research.records import compatible_perimeter, solve, triple, verify, verify_cells


class PanelTests(unittest.TestCase):
    def check_result(self, n, a, r, feasible):
        certificate = solve(n, a, r)
        self.assertTrue(verify(n, a, r, certificate))
        self.assertEqual(feasible, "mixture" in certificate)
        return certificate

    def test_odd_hierarchy(self):
        for k in (1, 2, 3):
            v = F(7, 16)
            r = v * k / (2*k-1)
            n = 2*k + 1
            self.check_result(n-1, "1/8", [r] * ((n-1)*(n-2)//2), True)
            self.check_result(n, "1/8", [r] * (n*(n-1)//2), False)
            self.check_result(n, "1/8", [v*(k+1)/n] * (n*(n-1)//2), True)

    def test_corrupt_witnesses(self):
        yes = self.check_result(4, "1/8", ["7/24"]*6, True)
        yes["mixture"]["0"] = "1/100"
        self.assertFalse(verify(4, "1/8", ["7/24"]*6, yes))
        no = self.check_result(5, "1/8", ["7/24"]*10, False)
        no["separator"][-1] = "0"
        self.assertFalse(verify(5, "1/8", ["7/24"]*10, no))

    def test_degenerate_and_unequal(self):
        self.check_result(3, 0, [0, 0, 0], True)
        self.check_result(3, 1, [0, 0, "1/1000"], False)
        self.check_result(3, "1/2", ["1/4", "1/2", "3/4"], True)
        self.check_result(3, "1/2", ["1/4", "1/2", "4/5"], False)
        with self.assertRaises(TypeError):
            solve(2, 0.5, [0])
        with self.assertRaises(ValueError):
            solve(3, 0, [0])

    def test_face_against_noisy_criterion(self):
        for a in (0, F(1, 8), F(1, 2), F(7, 8)):
            for r in product([F(i, 8) for i in range(5)], repeat=3):
                feasible = triple([a]*3, [0]*3, r)["feasible"]
                self.check_result(3, a, r, feasible)

    def test_stronger_than_perimeter(self):
        a, d, r = F(1, 8), F(1, 10), F(7, 20)
        self.assertGreater((1-d)*(1-r), (1-2*a)**2)
        self.assertTrue(compatible_perimeter(a, [d]*3, [r]*3))
        result = triple([a]*3, [d]*3, [r]*3)
        self.assertFalse(result["feasible"])
        self.assertEqual(result["disjoint"], [0, 1])
        self.assertGreater(F(result["margin"]), 0)
        self.assertFalse(compatible_perimeter(a, ["1/100"]*3, ["2/5"]*3))

    def test_noisy_certificate(self):
        a = ["7/16", "5/16", "5/16"]
        d = ["1/2", "1/4", "1/4"]
        r = ["1/4", "3/4", "1/2"]
        cells = {0: ("1/2", "1/4", "1/4"), 1: ("1/4", "1/4", "1/8"),
                 2: ("1/4", 0, 0), 3: (0, "1/2", 0)}
        self.assertTrue(verify_cells(a, d, r, cells))
        self.assertTrue(triple(a, d, r)["feasible"])
        cells[2] = ("1/4", 0, "1/8")
        self.assertFalse(verify_cells(a, d, r, cells))
        result = triple(a, [0, 0, "1/4"], r)
        self.assertEqual(result["arm"], "ordinary")
        self.assertFalse(result["feasible"])

    def test_all_deterministic_panels(self):
        for i, j in product(range(4), repeat=2):
            a = [(i >> k) & 1 for k in range(3)]
            rates = [a[0] ^ a[1], a[0], a[1]]
            self.assertEqual(triple(a, rates, rates)["feasible"], True)
            self.assertEqual(verify_cells(a, rates, rates, {j: (1, 1, 1)}), i == j)


if __name__ == "__main__":
    unittest.main()
