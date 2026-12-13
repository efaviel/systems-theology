"""Exercise the certificates in both directions, including the equality case."""
import unittest
from fractions import Fraction as F

from tools.research.record_radius import CAPS, NORMAL, RATES, bound, nearby


class TestRadius(unittest.TestCase):
    def test_bounds(self):
        lo, hi, table = bound(4, RATES, NORMAL, CAPS, nearby())
        self.assertLess(F("0.00582705105"), lo)
        self.assertLessEqual(lo, hi)
        self.assertLess(hi, F("0.00582705110"))
        self.assertEqual(bound(4, table, NORMAL, CAPS, nearby())[:2], (0, 0))

    def test_broken_dual(self):
        with self.assertRaisesRegex(ValueError, "Dual"):
            bound(4, RATES, NORMAL, (0, CAPS[1]), nearby())

    def test_broken_primal(self):
        cells = nearby()
        p, q, _ = cells[5]
        cells[5] = (p, q, F(1, 100))
        with self.assertRaises(ValueError):
            bound(4, RATES, NORMAL, CAPS, cells)
        with self.assertRaises(ValueError):
            bound(4, RATES, NORMAL, CAPS, cells[:-1])

    def test_one_reader_and_types(self):
        self.assertEqual(bound(1, [0], [-1], ["1/4", "1/4"], [(1, 1, 1)])[:2], (0, 0))
        with self.assertRaises(TypeError):
            bound(1, [0.1], [-1], ["1/4", "1/4"], [(1, 1, 1)])
        with self.assertRaises(ValueError):
            bound(1, [0], [0], [0, 0], [(1, 1, 1)])
