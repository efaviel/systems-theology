"""Check completion certificates without the search's factorization or masks."""
from itertools import combinations
import json
from pathlib import Path
import unittest

from completion import Coverage, dossier_summary, packing, propose
from interview import predict
from overlay_replay import Study, powerset

ROOT = Path(__file__).resolve().parents[1]


def extension(study, selection):
    """Least possible extension of asserted switches, or None if contradictory."""
    closed = set(selection)
    for _ in study.tags:
        earlier = len(closed)
        for t in study.tags.values():
            if t["id"] in closed:
                closed.update(t["requires"])
        if len(closed) == earlier:
            break
    if any(e <= closed for e in study.exclusions):
        return None
    return frozenset(closed)


class CompletionTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        export = json.loads((ROOT.parents[2] / "kernel/conclusions.json").read_text(encoding="utf-8"))
        bridge = export["textlogic_bridge"]
        chapter4 = json.loads((ROOT / "overlays/chapter4_eden_to_emmaus.json").read_text(encoding="utf-8"))
        chapter5 = bridge["corpus"]["agency"]
        cls.ch4 = Study(chapter4, bridge["overlay"], bridge["grammarHash"])
        cls.ch5 = Study(chapter5["bundle"], chapter5, bridge["grammarHash"])
        cls.dossiers = {r["id"]: Study(r["bundle"], r, bridge["grammarHash"])
                        for r in bridge["corpus"]["dossiers"]}

    def verify_pairs(self, study, binary, expected):
        result = Coverage(study, binary).report(details=True)
        stats = result["stats"]
        self.assertEqual((stats["missingPairs"], stats["minimumAdditional"]), expected)
        self.assertEqual(result["equivalentPairs"], [])
        if binary:
            self.assertEqual(len(result["survivingImplications"]), 4 if study is self.ch4 else 7)
        rows = list(map(frozenset, result["additionalSelections"]))
        self.assertTrue(all(extension(study, x) == x for x in rows))
        original = [frozenset(p["selected"]) for p in study.profiles.values()]
        scopes = {k: frozenset(q["tagOrder"]) for k, q in study.results.items() if q["tagOrder"]}
        # Enumerate each pair's visible bits directly. Closing a positive set
        # determines whether this pattern extends without turning on a hidden rival.
        for a, b in combinations(scopes, 2):
            scope = scopes[a] | scopes[b]
            legal = {y for x in powerset(sorted(scope))
                     if (y := extension(study, x)) is not None and y & scope == x}
            for key in (a, b):
                self.assertEqual({x & scopes[key] for x in legal}, {x & scopes[key] for x in original + rows})
            def pairs(samples):
                return {(predict(study, a, x, binary), predict(study, b, x, binary)) for x in samples}
            self.assertEqual(pairs(legal), pairs(original + rows), (a, b))

        def covers(item, x):
            if "pair" in item:
                return all(predict(study, k, x, binary) == value for k, value in item["pair"].items())
            return x & scopes[item["claim"]] == set(item["projection"])

        for item in result["gaps"]:
            self.assertTrue(covers(item, rows[item["witnessIndex"]]))
            self.assertFalse(any(covers(item, x) for x in original))
        self.assertEqual(len(result["lowerBound"]), len(rows))
        # A direct impossibility check for every pair of lower-bound obligations.
        for left, right in combinations(result["lowerBound"], 2):
            keys = set()
            for task in (left, right):
                keys.update(task["pair"] if "pair" in task else [task["claim"]])
            scope = frozenset().union(*(scopes[k] for k in keys))
            for x in powerset(sorted(scope)):
                if covers(left, x) and covers(right, x):
                    y = extension(study, x)
                    self.assertTrue(y is None or y & scope != x, (left, right, x))

    def test_chapter4(self):
        self.verify_pairs(self.ch4, False, (429, 12))
        self.verify_pairs(self.ch4, True, (217, 7))

    def test_chapter5(self):
        self.verify_pairs(self.ch5, False, (374, 17))
        self.verify_pairs(self.ch5, True, (103, 17))

    def test_global_counts_by_direct_recursion(self):
        study = self.ch5
        # Enumerate legal rows without factoring. All chapter 5 tags are
        # prerequisite-free, so inconsistency can be pruned at every prefix.
        self.assertFalse(any(t["requires"] for t in study.tags.values()))
        tags = sorted(study.tags)
        def generate(i, row):
            if i == len(tags):
                yield row
                return
            yield from generate(i + 1, row)
            selected = row | {tags[i]}
            if not any(e <= selected for e in study.exclusions):
                yield from generate(i + 1, selected)

        rows = list(generate(0, frozenset()))
        self.assertEqual(len(rows), 17496)
        for binary, expected in ((False, 7128), (True, 2016)):
            plan = Coverage(study, binary).report()
            vectors = {tuple(predict(study, k, x, binary) for k, r in study.results.items() if r["tagOrder"])
                       for x in rows}
            self.assertEqual(len(vectors), expected)
            self.assertEqual(plan["stats"]["possibleVectors"], len(vectors))
            self.assertEqual(plan["stats"]["legalSelections"], len(rows))

    def test_dossiers(self):
        summary = dossier_summary(self.dossiers, True)
        self.assertEqual(summary["minimumSizeCounts"], {2: 117, 1: 58, 0: 3})
        self.assertEqual(summary["totals"]["minimumAdditional"], 292)
        self.assertEqual(summary["totals"]["missingCoentailments"], 1458)
        self.assertEqual(summary["totals"]["spuriousImplications"], 0)

    def test_reject_damaged_certificates(self):
        coverage = Coverage(self.ch5, True)
        lower = packing(coverage.tasks)
        rows = propose(coverage.options, coverage.tasks, len(lower))
        with self.assertRaisesRegex(ValueError, "old profile"):
            coverage.verify([frozenset()] + rows[1:], lower)
        with self.assertRaisesRegex(ValueError, "overlap"):
            coverage.verify(rows, [lower[0]] + lower[:-1])


if __name__ == "__main__":
    unittest.main()
