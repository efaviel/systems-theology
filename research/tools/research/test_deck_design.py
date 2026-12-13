"""Cross-check the six-card experiment using the exploration's original pair."""
from collections import Counter
from fractions import Fraction
from itertools import combinations, permutations, product
from math import comb, prod
from pathlib import Path
import runpy
import unittest

from tools.research import deck_design as design


SOURCE = (Path(__file__).resolve().parents[2] /
          "formal/ddf-explorations/ThreeProblems/Core/FiveDeckAudit.py")


def orbit_counts(matrix, size):
    """Label every new matrix in all size! ways without degree pruning."""
    representatives = {}
    total = Counter()
    for subset in combinations(range(len(matrix)), size):
        restricted = tuple(tuple(matrix[i][j] for j in subset) for i in subset)
        if restricted not in representatives:
            # Canonical is only used for translating a whole orbit into the
            # library's naming convention. Its output must lie in that orbit.
            rows = tuple(sum(b << j for j, b in enumerate(row)) for row in restricted)
            label = design.canonical(rows)
            if label in total:
                raise AssertionError("two different orbits acquired the same name")
            for perm in permutations(range(size)):
                key = tuple(tuple(restricted[i][j] for j in perm) for i in perm)
                representatives[key] = label
            renamed = tuple(tuple((r >> j) & 1 for j in range(size)) for r in label)
            if representatives.get(renamed) != label:
                raise AssertionError("labelling left the orbit")
        total[representatives[restricted]] += 1
    return total


def direct_tv(pairs, draws):
    """Sum over ordered sequences. Include zeros and ambiguous products."""
    gain = sum(max(0, prod(a for a, _ in seq) - prod(b for _, b in seq))
               for seq in product(pairs, repeat=draws))
    return Fraction(gain, sum(a for a, _ in pairs)**draws)


class DeckDesign(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.decks = {}
        for cap, folded in product((False, True), repeat=2):
            cls.decks[cap, folded] = tuple(design.deck(design.witness(5, side, cap), 6, folded)
                                           for side in (False, True))

    def test_original_pair_full_orbits(self):
        original = runpy.run_path(str(SOURCE))["witness"]
        for cap, side in product((False, True), repeat=2):
            matrix = original(int(side), cap)
            for size in (5, 6):
                self.assertEqual(orbit_counts(matrix, size),
                                 design.deck(design.witness(5, side, cap), size))

    def test_parity_saturates_full_distance(self):
        for k, cap in product(range(1, 6), (False, True)):
            orders = [design.witness(k, side, cap) for side in (False, True)]
            self.assertEqual(*[design.deck(order, k) for order in orders])
            a, b = [design.deck(order, k+1) for order in orders]
            number = comb(len(orders[0]), k+1)
            self.assertEqual(design.iid_tv(design.counts(a, b), 1), Fraction(2**(k-1), number))
            even = tuple(sum(freq for c, freq in h.items() if design.edges(c) % 2 == 0)
                         for h in (a, b))
            self.assertEqual(abs(even[0] - even[1]), 2**(k-1))
            if k == 5:
                self.assertEqual(even, (424, 440) if cap else (84, 100))

    def test_lossless_score(self):
        informative = {14: (0, 1), 112: (0, 1), 56: (8, 11), 50: (10, 13),
                       42: (8, 9), 27: (8, 7), 29: (5, 4), 75: (4, 3),
                       33: (3, 2), 83: (3, 2), 153: (1, 0)}
        for cap in (False, True):
            a, b = self.decks[cap, False]
            directed = design.counts(a, b)
            folded = design.counts(*self.decks[cap, True])
            self.assertEqual((len(directed), len(folded)), (81, 47) if cap else (34, 21))
            self.assertEqual(design.likelihood_classes(directed), design.likelihood_classes(folded))
            table = design.score_table(a, b)
            self.assertEqual({k: v for k, v in table.items() if v != (1, 1)}, informative)
            for card in a.keys() | b.keys():
                graph = [u | v for u, v in zip(card, design.reverse(card))]
                walks = sum(1 for i, j, m, n in product(range(6), repeat=4)
                            if graph[i] >> j & graph[j] >> m & graph[m] >> n & 1)
                self.assertEqual(walks - design.edges(card), design.walk_score(card))
                self.assertEqual(design.walk_score(card), design.walk_score(design.reverse(card)))

    def test_three_cards_lose_likelihood(self):
        cycle_edge = (0, 0, 0, 1, 6, 6)
        path = (0, 0, 0, 2, 5, 6)
        for k in range(1, 4):
            self.assertEqual(design.deck(cycle_edge, k), design.deck(path, k))
        for cap in (False, True):
            a, b = self.decks[cap, False]
            self.assertEqual((a[cycle_edge], b[cycle_edge], a[path], b[path]), (5, 4, 16, 14))

    def test_minimum_report_sizes(self):
        for cap in (False, True):
            pairs = design.counts(*self.decks[cap, True])
            levels = design.likelihood_classes(pairs)
            for draws, size in [(1, 2), (2, 7), (3, 10), (100, 10)]:
                bounds, cuts = design.report_certificate(pairs, draws)
                self.assertEqual(len(bounds) - 1, size)
                if draws <= 3:
                    # Inspect every product directly. No report sequence can
                    # demand opposing decisions for different underlying cards.
                    mapping = [i for i, (start, end) in enumerate(zip(bounds, bounds[1:]))
                               for _ in range(start, end)]
                    verdicts = {}
                    for seq in product(range(len(levels)), repeat=draws):
                        a = prod(levels[i][0] for i in seq)
                        b = prod(levels[i][1] for i in seq)
                        if a != b:
                            report = tuple(mapping[i] for i in seq)
                            self.assertEqual(verdicts.setdefault(report, a > b), a > b)
                if draws == 1:
                    continue
                # A common report crossing any certified cut would erase
                # strictly opposite decisions with the same remaining cards.
                for cut, suffix in cuts.items():
                    a = prod(levels[i][0] for i in suffix)
                    b = prod(levels[i][1] for i in suffix)
                    self.assertTrue(all(x*a < y*b for x, y in levels[:cut]))
                    self.assertTrue(all(x*a > y*b for x, y in levels[cut:]))
            self.assertIn((1, 1), list(map(design.odds, levels)))
            for draws in (1, 2, 3):
                self.assertEqual(design.iid_tv(pairs, draws), direct_tv(pairs, draws))

    def test_best_fixed_bit_and_complete_deck_noise(self):
        for cap in (False, True):
            a, b = self.decks[cap, True]
            pairs = design.counts(a, b)
            states = design.attainable_counts(pairs)
            self.assertEqual(len(states), 28137 if cap else 5289)
            best = Fraction(160, 4851) if cap else Fraction(1328, 11025)
            self.assertEqual(design.best_bit(states, 2), (best, (36, 52), 5))
            self.assertEqual(design.best_bit(states, 3)[1], (36, 52) if cap else (28, 43))
            accepted = [card for card in a.keys() | b.keys() if a[card] < b[card]]
            self.assertEqual(len(accepted), 5)
            for draws in (1, 2, 3):
                remove = draws == 3 and not cap
                hits = tuple(sum(h[c] for c in accepted if not remove or design.walk_score(c) != 42)
                             for h in (a, b))
                self.assertEqual(hits, design.best_bit(states, draws)[1])
            left = list((a - b).elements())
            right = list((b - a).elements())
            self.assertEqual((len(left), len(right)), (16, 16))
            midpoint = (a & b) + Counter(left[:8]) + Counter(right[:8])
            for h in (a, b):
                self.assertEqual((h - midpoint).total(), 8)
                self.assertEqual((midpoint - h).total(), 8)


if __name__ == "__main__":
    unittest.main()
