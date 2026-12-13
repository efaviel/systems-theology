"""Keep chronology, textual coverage, the graph and case comparisons aligned."""
from collections import Counter
import json
import unittest

from tools.research import chronology as c, library


class TestChronology(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        kernel = json.loads((c.ROOT / "kernel/conclusions.json").read_bytes())
        cls.lib = library.Library()
        cls.atlas = c.add_history(cls.lib, kernel)
        cls.cases = {row["id"]: row for row in cls.atlas["cases"]}
        cls.scripture = {s["id"] for s in kernel["sources"] if s["kind"] == "Scripture"}

    def test_intervals(self):
        self.assertEqual(list(c.spans("Jude 1-6, 8-16")),
                         [("Jude", (1, 1), (1, 6)), ("Jude", (1, 8), (1, 16))])
        self.assertEqual(list(c.spans("John 4:1–20, 25b-42 (compare John 2)")),
                         [("John", (4, 1), (4, 20)), ("John", (4, 25), (4, 42))])
        self.assertEqual(list(c.spans("24:1-25:3", "Psalms")), [("Psalm", (24, 1), (25, 3))])
        self.assertEqual(list(c.spans("1 Kings 8-9")), [("1 Kings", (8, 0), (9, 999))])
        for bad in ("John 0", "Acts 1:5-1", "Mark 2:0", "Jude 16-2", "Galatians", "1:4"):
            with self.assertRaises(ValueError, msg=bad):
                list(c.spans(bad))

    def test_counts_partition(self):
        stats, books = self.atlas["stats"], self.atlas["books"]
        self.assertEqual(Counter(e["kind"] for e in self.cases.values()), stats["kinds"])
        self.assertEqual({e["era"] for e in self.cases.values()}, set(c.ERAS))
        self.assertEqual({e["file"] for e in self.cases.values()}, set(c.FILES))
        self.assertEqual(len(self.cases), stats["records"])
        self.assertEqual(sum(b["references"] for b in books.values()), stats["refs"])
        self.assertEqual(sum(b["contained"] for b in books.values()), stats["contained"])
        self.assertEqual(sum(b["unmatched"] for b in books.values()), stats["unlinked"])
        self.assertEqual(sum(bool(b["records"]) for b in books.values()), 66)
        for name, b in books.items():
            if b["records"]:
                self.assertGreater(b["reached"], 0, name)
            self.assertGreaterEqual(b["references"] - b["unmatched"], b["contained"])
        touched = {i for e in self.cases.values() for ids in e["matches"].values() for i in ids}
        self.assertEqual(self.scripture - touched, set(self.atlas["outside"]))
        self.assertEqual(len(touched), stats["touched"])
        self.assertEqual({i for b in books.values() for i in b["outside"]}, set(self.atlas["outside"]))

    def test_no_inferred_confirmation(self):
        case = self.cases["ot-creation-week"]
        self.assertTrue(case["matches"]["Genesis 1:1-2:3"])
        self.assertFalse(case["contains"]["Genesis 1:1-2:3"])
        self.assertTrue(self.cases["ot-joel"]["contains"]["Joel 2:28-32"])
        self.assertTrue(self.cases["record-maccabees"]["anchors"])
        self.assertFalse(self.cases["record-maccabees"]["matches"]["2 Maccabees 7"])
        self.assertFalse(self.cases["nature-hot-universe"]["matches"])
        for case in self.cases.values():
            self.assertEqual(set(case["refs"]), case["refBooks"].keys())
            for ref, contained in case["contains"].items():
                self.assertTrue(set(contained) <= set(case["matches"][ref]))

    def test_readings_stay_separate_from_bindings(self):
        readings = {r: d for e in self.cases.values() for r, d in e["readings"].items()}
        self.assertEqual(len(readings), self.atlas["stats"]["distinctReadings"])
        self.assertEqual({r for r, d in readings.items() if d["conflicts"]},
                         {"2 Kings 3", "Joshua 24", "2 Corinthians 12:1-10"})
        self.assertEqual(readings["John 5:1-18"]["gaps"], ["5:4"])
        self.assertEqual(sum(len(r["gaps"]) for r in readings.values()), 6)
        self.assertEqual(sum(len(r["stronger"]) for r in readings.values()), 6)
        self.assertFalse(self.cases["record-maccabees"]["readings"].get("2 Maccabees 7"))
        e = self.cases["gospel-transfiguration"]
        self.assertEqual(e["readings"].keys(), e["matches"].keys())
        self.assertFalse(any(e["matches"].values()))
        for r, d in readings.items():
            if d["scope"] == "sections":
                self.assertGreater(d["windows"], 1)
            if d["stronger"]:
                self.assertTrue(d["conflicts"], r)

    def test_history_graph(self):
        paths = library.public_paths(self.lib)
        self.assertIn("explorer/history.html", paths)
        self.assertIn("build/research/history.csv", paths)
        for key, e in self.cases.items():
            self.assertEqual(self.lib.nodes["event:" + key]["path"], "explorer/history.html#" + key)
            if e["kind"] == "puzzle":
                self.assertTrue(e["related"], key)
            for target, why in e["related"]:
                self.assertIn([key, why], self.cases[target]["related"])
            for i in e["methods"] + e["anchors"] + e["dossiers"] + e["results"]:
                self.assertTrue(self.atlas["titles"][i])
        route = self.lib.path("event:church-mountain", "event:gospel-transfiguration", ["compare_case"])
        self.assertEqual(len(route), 1)
        self.assertIsNone(self.lib.path("event:church-mountain", "event:gospel-transfiguration", ["proof"]))
