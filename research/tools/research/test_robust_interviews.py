"""Independent checks of the interview witnesses and sharp budget bounds."""

import unittest
from collections import Counter
from itertools import combinations, combinations_with_replacement, product

from tools.research.robust_interviews import (
    adaptive_plan, analyze, common_reply, fixed_plan, persistent, studies, verify_tree,
)


class RobustInterviews(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.chapters = dict(studies())
        cls.reports = {name: analyze(s, True) for name, s in cls.chapters.items()}

    def test_grouped_hybrid_matches_all_possible_records(self):
        origins = dict(zip("abcd", "AABC"))
        rows = [frozenset(t for t, yes in zip(origins, bits) if yes)
                for bits in product(range(2), repeat=4)]
        for a, b in combinations_with_replacement(rows, 2):
            for f in range(3):
                possible = [r for r in rows if all(len({origins[t] for t in x ^ r}) <= f
                                                   for x in (a, b))]
                w = common_reply(a, b, origins, f)
                self.assertEqual(bool(possible), w is not None)
                if w:
                    self.assertIn(set(w["yes"]), possible)
                    for x, key in [(a, "leftFaults"), (b, "rightFaults")]:
                        self.assertLessEqual(len(w[key]), f)
                        self.assertEqual({origins[t] for t in x ^ set(w["yes"])}, set(w[key]))

    def test_component_closure_is_stronger_than_a_single_overlap(self):
        rows = {"a": set(), "b": set("ab"), "c": set("abcd")}
        origins = dict(zip("abcd", "abcd"))
        self.assertIsNone(common_reply(rows["a"], rows["c"], origins))
        self.assertEqual(persistent(rows, {}, origins)["components"], [("a", "b", "c")])

    def test_recorded_depth_certificates(self):
        for name, expected in [("ch4", (14, 7)), ("ch5", (33, 15))]:
            rows = {k: set(p["selected"]) for k, p in self.chapters[name].profiles.items()}
            report = self.reports[name]
            fixed, plan = report["fixed"], report["adaptive"]
            self.assertEqual((len(fixed), plan["depth"]), expected)
            for a, b in combinations(rows.values(), 2):
                self.assertGreaterEqual(sum(t in a ^ b for t in fixed), 3)
            packed = [rows[plan["anchor"]] ^ rows[y] for y in plan["rivals"]]
            self.assertTrue(all(packed))
            self.assertTrue(all(not a & b for a, b in combinations(packed, 2)))
            self.assertEqual(2 * len(packed) + 1, plan["depth"])
            verify_tree(rows, plan["tree"], plan["depth"])

    def test_ch4_fixed_lower_certificate(self):
        # Nine edges with repetitions. No question hits more than two.
        p = self.chapters["ch4"].profiles
        pairs = [("QumranConservative", "QumranReconstructed")] * 2
        pairs += [("Raw", "QumranConservative")] * 2
        pairs += [("Raw", "MTContextual"), ("Intertextual", "HistoricalCritical"),
                  ("Intertextual", "TheophilusIrenaeus"), ("Raw", "HistoricalCritical"),
                  ("MTContextual", "TheophilusIrenaeus")]
        hits = Counter(t for i, j in pairs for t in set(p[i]["selected"]) ^ set(p[j]["selected"]))
        self.assertEqual(max(hits.values()), 2)
        self.assertGreater(len(pairs) * 3, 13 * max(hits.values()))

    def test_ch5_fixed_lower_certificate(self):
        p = self.chapters["ch5"].profiles
        diffs = {frozenset(a["selected"]) ^ frozenset(b["selected"])
                 for a, b in combinations(p.values(), 2)}
        # Disjoint blocks, with every pair of buckets in a block needing three hits.
        singles = ["Law", "Long", "Short", "Struggle", "Voice", "Wax"]
        blocks = [[{t}] for t in singles] + [
            [{"Distinct", "Layers", "Lexical", "Polysemy"}],
            [{"Arc"}, {"Judgment"}, {"Fixed", "Initiation"}],
            [{"Mode"}, {"Patience"}, {"Synergy"}, {"Vessel", "Permission"}],
        ]
        seen = set()
        cost = 0
        for block in blocks:
            for bucket in block:
                self.assertFalse(bucket & seen)
                seen.update(bucket)
            if len(block) == 1:
                self.assertIn(frozenset(block[0]), diffs)
                cost += 3
            else:
                for a, b in combinations(block, 2):
                    self.assertIn(frozenset(a | b), diffs)
                feasible = [sum(v) for v in product(range(4), repeat=len(block))
                            if all(a + b >= 3 for a, b in combinations(v, 2))]
                cost += min(feasible)
        self.assertEqual(cost, 33)

    def test_exact_persistent_claim_counts(self):
        for name, expected in [("ch4", (21, 1, 8, 20, 4)), ("ch5", (18, 35, 5, 1, 0))]:
            report = self.reports[name]
            tag = report["tag"]
            self.assertEqual((report["variable"], tag["edges"], len(tag["components"]),
                              len(tag["recoverable"]), len(report["interventionKind"]["recoverable"])),
                             expected)
            self.assertEqual(report["projectedRecoverable"], [])
        self.assertEqual(self.reports["ch5"]["tag"]["recoverable"], ["intentional_echo"])
        self.assertNotIn("fragment_supply", self.reports["ch4"]["tag"]["recoverable"])

    def test_simple_instances_and_invalid_tree(self):
        rows = {"a": frozenset(), "b": frozenset("x")}
        self.assertEqual(fixed_plan(rows), ("x",) * 3)
        self.assertEqual(adaptive_plan(rows, 3)["depth"], 3)
        with self.assertRaises(ValueError):
            verify_tree(rows, {"profile": "a"}, 3)
        with self.assertRaises(ValueError):
            fixed_plan({"a": frozenset(), "b": frozenset()})
        # Full binary square has only two disjoint rivals per anchor.
        rows.update(c=frozenset("y"), d=frozenset("xy"))
        self.assertEqual(adaptive_plan(rows, 6)["depth"], 5)
