"""Check certificates against local legal profiles without building their product."""

import unittest
from itertools import combinations

from tools.research.interview_transfer import Coverage, compare, legal, legal_design, studies


class InterviewTransfer(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.studies = dict(studies())
        cls.reports = {name: compare(study) for name, study in cls.studies.items()}

    def test_changing_universe(self):
        expected = {
            ("ch4", "classification"): ((9, 21, 20), (21, 22, 21), ["first_hand"]),
            ("ch4", "entailment"): ((9, 20, 19), (21, 22, 21), ["eph_relative", "first_hand"]),
            ("ch5", "classification"): ((18, 18, 1), (35, 18, 0), []),
            ("ch5", "entailment"): ((18, 18, 4), (35, 18, 3), []),
        }
        for (name, mode), (before, after, new) in expected.items():
            r = self.reports[name][mode]
            for stage, target in [("recorded", before), ("fullSupplement", after)]:
                panel = r[stage]
                self.assertEqual((panel["rows"], panel["variable"], len(panel["protected"])), target)
            self.assertEqual(r["newlyVariable"], new)
            self.assertEqual(r["lostProtection"], ["intentional_echo"] if name == "ch5" else [])

    def test_two_equal_sized_supplements_differ(self):
        r = self.reports["ch5"]["entailment"]
        full, binary = r["fullSupplement"], r["binarySupplement"]
        self.assertEqual(full["rows"], binary["rows"])
        self.assertIn("intentional_echo", binary["protected"])
        witness = full["blocked"]["intentional_echo"]
        self.assertEqual(witness["profiles"], ["EarlyAugustineUnderLawLong", "extra#8"])
        self.assertEqual(witness["yes"], ["Echo", "Law", "Long"])
        self.assertEqual(witness["leftFaults"], ["Echo"])
        self.assertEqual(witness["rightFaults"], ["Judgment"])

    def test_exact_costs_and_fault_scaling(self):
        expected = {
            ("ch4", "classification"): (2359296, 47, 78, 108, 29, []),
            ("ch4", "entailment"): (2359296, 47, 72, 72, 27, ["S0", "W1"]),
            ("ch5", "classification"): (17496, 60, 60, 183, 24, []),
            ("ch5", "entailment"): (17496, 60, 51, 84, 21, ["Distinct", "Lexical", "Polysemy"]),
        }
        for (name, mode), target in expected.items():
            d = self.reports[name][mode]["allLegal"]
            self.assertEqual(tuple(d[k] for k in ("legalSelections", "factorEdges", "jointFixed",
                                                  "separateFixed", "connectedMinimum", "omitted")), target)
        c = Coverage(self.studies["ch4"], False)
        self.assertEqual(legal_design(c, 0)["jointFixed"], 26)
        self.assertEqual(legal_design(c, 2)["jointFixed"], 130)
        with self.assertRaises(ValueError):
            legal_design(c, -1)

    def test_all_claim_witnesses_and_sufficiency(self):
        for name, study in self.studies.items():
            for mode, report in self.reports[name].items():
                c = Coverage(study, mode == "entailment")
                design = report["allLegal"]
                self.assertEqual(design["claims"].keys(), study.claims.keys())
                for k, details in design["claims"].items():
                    relevant = set(details["witnesses"])
                    self.assertEqual(details["fixed"], 3 * len(relevant))
                    for tag, w in details["witnesses"].items():
                        a, b = frozenset(w["left"]), frozenset(w["right"])
                        self.assertTrue(legal(study, a) and legal(study, b))
                        self.assertEqual(a ^ b, {tag})
                        self.assertEqual([c.value(k, a), c.value(k, b)], w["labels"])
                        self.assertNotEqual(*w["labels"])
                        for row, field in [(a, "leftFaults"), (b, "rightFaults")]:
                            self.assertEqual(set(w["yes"]) ^ row, set(w[field]))
                            self.assertLessEqual(len(w[field]), 1)
                    if k in c.keys:
                        # Directly check that agreeing on chosen coordinates suffices.
                        values = {}
                        for row in c.options[c.owner[k]]:
                            value = c.value(k, row)
                            self.assertEqual(values.setdefault(row & relevant, value), value)

    def test_connected_audit_minimum(self):
        for name, study in self.studies.items():
            for mode, report in self.reports[name].items():
                c = Coverage(study, mode == "entailment")
                d = report["allLegal"]
                suite = list(map(frozenset, d["audit"]))
                self.assertEqual(suite[0], frozenset())
                self.assertEqual(len(suite), d["connectedMinimum"])
                hits = set()
                for i, row in enumerate(suite[1:], 1):
                    neighbors = [s for s in suite[:i] if len(row ^ s) == 1]
                    self.assertTrue(neighbors)
                    for neighbor in neighbors:
                        tag, = row ^ neighbor
                        hits.update((k, tag) for k in c.keys if c.value(k, row) != c.value(k, neighbor))
                self.assertEqual(hits, {(k, t) for k, details in d["claims"].items()
                                        for t in details["witnesses"]})
                total = 1
                for group, options in zip(c.groups, c.options):
                    target = len({row & group for row in suite})
                    total += target - 1
                    if target == 1:
                        continue
                    # Enumerate subsets one smaller that contain Raw, checking
                    # connectivity only for those that cover every required pair.
                    # Any smaller feasible connected set could grow to that size.
                    needed = {(k, t) for k, t in hits if t in group}
                    pairs = {(a, b): {(k, t) for k, t in needed if t in a ^ b
                                     and c.value(k, a) != c.value(k, b)}
                             for a, b in combinations(options, 2) if len(a ^ b) == 1}
                    for extra in combinations(options[1:], target - 2):
                        subset = {options[0], *extra}
                        edges = [(a, b) for a, b in pairs if a in subset and b in subset]
                        if len(edges) < len(subset) - 1:
                            continue
                        if set().union(*(pairs[e] for e in edges)) == needed:
                            reached = {options[0]}
                            for _ in subset:
                                for a, b in edges:
                                    if a in reached or b in reached:
                                        reached.update([a, b])
                            self.assertNotEqual(reached, subset)
                self.assertEqual(total, len(suite))
