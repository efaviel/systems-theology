"""Replay synchronized decisions from the original dossier routes."""
from collections import Counter
from copy import deepcopy
from itertools import combinations, product
import json
from pathlib import Path
import unittest

from alignment import Alignment
from overlay_replay import Study, powerset


class AlignmentTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        root = Path(__file__).resolve().parents[1]
        cls.data = json.loads((root.parents[2] / "kernel/conclusions.json").read_bytes())
        bridge = cls.data["textlogic_bridge"]
        cls.studies = {s["id"]: Study(s["bundle"], s, bridge["grammarHash"])
                       for s in bridge["corpus"]["dossiers"]}
        cls.plan = Alignment(cls.studies, cls.data)
        cls.full = cls.plan.report(details=True)

    def test_independent_product(self):
        # Enumerate all global legal assignments one dossier at a time,
        # without splitting a dossier into its factors.
        total = 0
        for group, study in self.studies.items():
            outcomes = set()
            keys = [k for k in study.claims if k.startswith("apply")]
            for row in powerset(study.tags):
                if not all(set(study.tags[t]["requires"]) <= row for t in row):
                    continue
                self.assertFalse(any(x <= row for x in study.exclusions))
                total += 1
                outcomes.add(tuple(any(set(r) <= row for r in study.claims[k]["routes"]) for k in keys))
            self.assertEqual(len(outcomes), 2**len(keys), group)
        self.assertEqual(total, 25400)

    def test_raw_and_all_pairs(self):
        report = self.full
        self.assertEqual((report["minimumRounds"], report["previousCapacityBound"]), (13, 462))
        self.assertEqual(report["pairsChecked"], 275653)
        self.assertEqual(report["projections"]["missingJoint"], 1458)
        self.assertEqual(Counter(report["positiveCounts"]), {0: 1, 433: 7, 434: 5})
        # Compare directly to the input tag routes instead of numeric worlds.
        columns = {}
        for axis, occurrences in report["occurrences"].items():
            for occurrence in occurrences:
                group, key = occurrence.split("/")
                routes = self.studies[group].claims[key]["routes"]
                vector = tuple(any(set(r) <= set(row[group]) for r in routes) for row in report["rounds"])
                self.assertEqual(columns.setdefault(axis, vector), vector)
                self.assertFalse(vector[0])
        expected = set(product([False, True], repeat=2))
        for a, b in combinations(columns.values(), 2):
            self.assertEqual(set(zip(a, b, strict=True)), expected)

    def test_shared_ids_and_scope(self):
        self.assertEqual(len(self.full["shared"]), 9)
        self.assertEqual(self.full["boundReadingIds"], 277)
        self.assertEqual((len(self.full["conclusionsByArea"]), sum(self.full["conclusionsByArea"].values())),
                         (12, 187))
        alias = "R.ER.ROM5.UNIVERSAL_SYMMETRY"
        self.assertEqual(set(self.full["shared"][alias]), {"PHIL.FS.005/apply1", "PHIL.SC.006/apply8"})
        self.assertEqual(set(self.full["readingUsers"][alias]), {"K.FIN.011", "K.FIN.012", "K.HNG.049"})
        before = self.plan.report(within=True, row=0)
        self.assertEqual((before["minimumRounds"], before["pairsChecked"]), (7, 1534))
        self.assertTrue(all(not x for x in before["selections"].values()))
        separate = Alignment(self.studies, self.data, separate=True).report()
        self.assertEqual((separate["minimumRounds"], separate["decisions"]), (13, 752))

    def test_reject_tampering(self):
        size, _, assignment = self.plan.assign(False)
        bad = deepcopy(self.full["rounds"])
        bad[0]["PHIL.SC.006"] = ["R2"]
        with self.assertRaises(ValueError):
            self.plan.verify(size, assignment, bad, False)
        with self.assertRaises(ValueError):
            self.plan.report(row=size)
        changed = dict(self.studies)
        altered = deepcopy(changed["PHIL.SC.006"])
        changed["PHIL.SC.006"] = altered
        altered.tags["R3"]["requires"] = ["R2"]
        with self.assertRaises(ValueError):
            Alignment(changed, self.data)


if __name__ == "__main__":
    unittest.main()
