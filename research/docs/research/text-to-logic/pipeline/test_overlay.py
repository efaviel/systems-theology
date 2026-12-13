"""Public CLI regression tests. Run after lake build TextLogic textlogic."""
from __future__ import annotations

import hashlib
import json
import os
import subprocess
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
EXE = ROOT / "lean/.lake/build/bin" / ("textlogic.exe" if os.name == "nt" else "textlogic")
BOOK = ROOT / "corpus/hbo/01-Gen.tlr"


def read(path):
    return json.loads(path.read_text(encoding="utf-8"))


class OverlayCLI(unittest.TestCase):
    def setUp(self):
        (ROOT / "out").mkdir(exist_ok=True)
        temp = tempfile.TemporaryDirectory(dir=ROOT / "out")
        self.addCleanup(temp.cleanup)
        self.dest = Path(temp.name)
        self.path = self.dest / "case.json"
        self.doc = read(ROOT / "overlays/chapter4_eden_to_emmaus.json")
        self.c = self.doc["catalog"]
        self.p = self.doc["profiles"][1]

    def save(self, refresh=True):
        if refresh:
            wire = json.dumps(self.c, sort_keys=True, ensure_ascii=False, separators=(",", ":"))
            for p in self.doc["profiles"]:
                p["catalogHash"] = hashlib.sha256(wire.encode()).hexdigest()
        self.path.write_text(json.dumps(self.doc, ensure_ascii=False), encoding="utf-8")

    def cli(self, *args, error=None):
        run = subprocess.run([EXE, *args, "--out", self.dest, "--workers", "2"], capture_output=True,
                             encoding="utf-8", check=False, cwd=ROOT)
        if error is None:
            self.assertEqual(run.returncode, 0, run.stderr)
        else:
            self.assertNotEqual(run.returncode, 0)
            self.assertIn(error, run.stderr)

    def reason(self, name, error=None):
        self.cli("reason", BOOK, "GEN 3:1-7", "--overlay", self.path, "--profile", name, error=error)

    def results(self):
        self.save()
        self.cli("overlay", self.path)
        return {q["id"]: q for q in read(self.dest / "overlay_report.json")["claims"]}

    def test_frontiers_controls_and_witnesses(self):
        answers = self.results()
        self.assertEqual(sum(q["profileInvariant"] for q in answers.values()), 12)
        self.assertTrue(answers["adam_christ"]["profileInvariant"])
        q = answers["serpent_question"]
        self.assertEqual(q["minimalSupports"], [["S2"], ["W1", "W2", "S1"]])
        self.assertEqual(q["minimalHittingSets"], [["S1", "S2"], ["W2", "S2"], ["W1", "S2"]])
        self.assertEqual(q["globallyNecessary"], [])
        self.assertEqual(answers["fragment_supply"]["minimalSupports"], [["W1", "W2", "W3"]])
        self.assertEqual(answers["restoration"]["minimalSupports"], [["E", "A", "B"]])
        for key in ["adam_christ", "hagar_control", "elisha_control", "recognition"]:
            control = answers[key]
            self.assertEqual(control["minimalSupports"], [[]])
            self.assertTrue(all(p["classification"] == "rawEntailed" for p in control["profiles"]))
        for claim in answers.values():
            self.assertTrue(claim["complete"])
            for dep in claim["dependencies"]:
                world = set(dep["counterexample"])
                self.assertTrue(set(dep["support"]) - {dep["remove"]} <= world)
                self.assertFalse(any(set(g) <= world for g in claim["minimalSupports"]))

    def test_live_raw_identity_and_curated_changes(self):
        self.save()
        self.cli("reason", BOOK, "GEN 3:1-7")
        baseline = (self.dest / "report.json").read_bytes()
        for p in self.doc["profiles"]:
            self.reason(p["id"])
            pair = read(self.dest / "overlay_comparison.json")
            self.assertEqual((self.dest / "raw_report.json").read_bytes(), baseline)
            self.assertEqual(pair["raw"], json.loads(baseline))
            if p["id"] == "Intertextual":
                self.assertIn("NOT ALL", pair["curated"]["sentences"][0]["text"])
            elif "F2" in p["selected"]:
                self.assertTrue(any("GEN 3:7" in f["label"] for f in pair["curated"]["kept_apart"]))
                self.assertIn("יָדַע", pair["curated"]["sentences"][-1]["text"])
            else:
                self.assertEqual(pair["curated"], pair["raw"])
        self.p["selected"] = ["S0"]
        self.save()
        self.reason(self.p["id"])
        self.assertNotIn("WHETHER", read(self.dest / "report.json")["sentences"][0]["text"])

    def test_conflicts_are_reported_and_never_applied(self):
        for ids in [["S1"], ["S0", "S2"], ["RC", "RK"], ["F1", "F2"]]:
            self.p["selected"] = ids
            results = self.results()
            for claim in results.values():
                row = claim["profiles"][1]
                self.assertEqual(row["classification"], "conflict")
                self.assertEqual(row["supports"], [])
            self.reason(self.p["id"], "TL008")

    def test_stale_inputs_and_missing_evidence(self):
        self.p["catalogHash"] = "0" * 64
        self.save(refresh=False)
        self.cli("overlay", self.path, error="TL017")
        self.c["witnesses"][0]["text"] += "x"
        self.save()
        self.cli("overlay", self.path, error="TL001")

    def test_editorial_supply_cannot_become_raw(self):
        next(q for q in self.c["claims"] if q["id"] == "fragment_supply")["routes"] = [[]]
        self.save()
        self.cli("overlay", self.path, error="TL006")

    def test_invalid_license_and_regression_obligation(self):
        t = next(t for t in self.c["tags"] if t["id"] == "S2")
        a = t["action"]["selectReading"]
        a["option"] = "absent"
        self.save()
        self.cli("overlay", self.path, error="TL005")
        self.c["licenses"][0]["options"].append("absent")
        self.save()
        self.reason(self.p["id"], "TL005")
        a["option"] = "question"
        t["interventionKind"] = "grammarDefect"
        self.save()
        self.cli("overlay", self.path, error="TL019")

    def test_redundant_routes_are_sliced_before_budgeting(self):
        q = next(q for q in self.c["claims"] if q["id"] == "serpent_question")
        large = ["S2", "T", "V1", "V2", "P11", "P12", "D8", "D13", "D16"]
        for routes in [[large, ["S2"]], [["S2"], large]]:
            q["routes"] = routes
            result = self.results()[q["id"]]
            self.assertTrue(result["complete"])
            self.assertEqual(result["minimalSupports"], [["S2"]])
            self.assertIn("S0", result["tagOrder"])
            self.assertNotIn("T", result["tagOrder"])
        q["routes"] = [large]
        result = self.results()[q["id"]]
        self.assertFalse(result["complete"])
        self.assertFalse(result["profileInvariant"])
        self.assertTrue(all(p["classification"] == "unknown" for p in result["profiles"]))

    def test_unknown_and_unregistered(self):
        self.p["selected"] = ["new"]
        self.save()
        self.cli("overlay", self.path, error="TL004")
        self.p["selected"] = []
        self.c["tags"][1]["citation"] = ""
        self.save()
        self.cli("overlay", self.path, error="TL004")


if __name__ == "__main__":
    import argparse
    ap = argparse.ArgumentParser()
    ap.add_argument("--workers", type=int, choices=(1, 2), default=2)
    _, rest = ap.parse_known_args()
    unittest.main(argv=[__file__, *rest])
