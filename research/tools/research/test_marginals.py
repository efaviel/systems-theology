"""Independent checks for exact bounds and the reading compiler experiment."""
from fractions import Fraction as F
from itertools import product
import unittest

from tools.research import marginals as m


def projections(table):
    return [[v + table[i ^ bit] for i, v in enumerate(table) if not i & bit]
            for bit in (1 << j for j in range(len(table).bit_length() - 1))]


class Marginals(unittest.TestCase):
    def test_sharp_bounds(self):
        for depth in range(1, 7):
            count = 1 << depth
            for scores in ([int(i.bit_count() <= 1) for i in range(count)],
                           [F((-1)**i * i**3, 17) for i in range(count)]):
                for law in ([F(1, count)] * count,
                            [F(2*(i+1), count*(count+1)) for i in range(count)]):
                    ans = m.bounds(scores, law)
                    for side, end in (("minimumLaw", "lower"), ("maximumLaw", "upper")):
                        q = ans[side]
                        self.assertEqual(sum(q), 1)
                        self.assertEqual(min(q), 0)
                        self.assertEqual(projections(q), projections(law))
                        self.assertEqual(sum(x*y for x, y in zip(q, scores)), ans[end])
                    width = ans["upper"] - ans["lower"]
                    self.assertLessEqual(width, ans["worstWidth"])
                    if law[0] == law[-1]:
                        self.assertEqual(width, ans["worstWidth"])
            star = m.bounds(int(i.bit_count() <= 1) for i in range(count))
            self.assertEqual(star["worstWidth"], F(depth - 1, 2**(depth-1)))

    def test_binary_tables(self):
        for bits in product((0, 1), repeat=4):
            ans = m.bounds(bits)
            self.assertEqual(ans["determinedForEveryLaw"], bits[0]+bits[3] == bits[1]+bits[2])
        fixed = m.bounds([1, 0, 0, 0], ["1", "0", "0", "0"])
        self.assertEqual((fixed["lower"], fixed["upper"]), (1, 1))
        self.assertFalse(fixed["determinedForEveryLaw"])

    def test_switches(self):
        a, b = m.modal().values()
        self.assertEqual((a["lower"], a["upper"]), (F(2, 8), F(3, 8)))
        self.assertEqual((b["lower"], b["upper"]), (F(1, 8), F(1, 8)))

    def test_ill_formed(self):
        for scores, law in (([], None), ([1, 2, 3], None), ([0, 1], [0, 0]),
                            ([0, 1], [2, -1]), ([0, 1], [1, 0, 0, 0])):
            with self.assertRaises(ValueError):
                m.bounds(scores, law)
        with self.assertRaises(TypeError):
            m.bounds([.1, .2])
        for code in ("CAT----A", "----", "X------A"):
            with self.assertRaises(ValueError):
                m.contrast(code)

    def test_reading_profiles(self):
        r = m.readings()
        keys = ("restored", "equalYield", "verdictShift", "strictReversal", "acceptedSinglesInsufficient")
        self.assertEqual(tuple(r["global"][k] for k in keys), (262, 218, 121, 89, 0))
        self.assertEqual(tuple(r["specific"][k] for k in keys), (336, 271, 151, 0, 151))
        self.assertEqual(r["global"]["john"][2], "C------A")
        self.assertTrue(r["specific"]["john"][-1]["acceptedSinglesInsufficient"])
