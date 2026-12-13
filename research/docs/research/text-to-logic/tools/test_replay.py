"""Exercise the exported data, including controlled corruption of in-memory copies."""
import copy
import json
from pathlib import Path
import subprocess
import sys
import unittest

from interview import design, interview, verify
from overlay_replay import Study

ROOT = Path(__file__).resolve().parents[1]


class ReplayTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.kernel = json.loads((ROOT.parents[2] / "kernel/conclusions.json").read_text(encoding="utf-8"))
        cls.bridge = cls.kernel["textlogic_bridge"]

    def setUp(self):
        self.bundle = json.loads((ROOT / "overlays/chapter4_eden_to_emmaus.json").read_text(encoding="utf-8"))
        self.report = copy.deepcopy(self.bridge["overlay"])

    def study(self):
        return Study(self.bundle, self.report, self.bridge["grammarHash"])

    def test_projection_and_alternative_routes(self):
        study = self.study()
        projection = study.replay("serpent_question")
        self.assertEqual(projection["intersection"], [])
        self.assertEqual(projection["union"], ["S1", "S2", "W1", "W2"])
        self.assertEqual(projection["intersectionLosses"], 9)
        self.assertEqual(study.replay("adam_christ")["intersectionLosses"], 0)

    def test_missing_world_differs_from_all_off(self):
        study = self.study()
        study.results["serpent_question"]["profiles"][0]["counterexample"] = None
        with self.assertRaisesRegex(ValueError, "missing counterexample"):
            study.replay("serpent_question")

    def test_deletion_world_must_retain_other_assumptions(self):
        study = self.study()
        study.results["serpent_question"]["dependencies"][-1]["counterexample"] = []
        with self.assertRaisesRegex(ValueError, "deletion witness"):
            study.replay("serpent_question")

    def test_missing_exclusion(self):
        study = self.study()
        study.results["serpent_question"]["problem"]["exclusions"].pop()
        with self.assertRaisesRegex(ValueError, "exclusions"):
            study.replay("serpent_question")

    def test_bad_catalog_digest(self):
        self.bundle["catalog"]["claims"][0]["label"] += "?"
        with self.assertRaisesRegex(ValueError, "digest"):
            self.study()

    def test_audit_snapshot(self):
        result = subprocess.check_output([sys.executable, "-B", str(ROOT / "tools/trace.py"), "audit"])
        audit = json.loads(result)
        self.assertEqual(audit["replay"]["comparisons"], 22820)
        self.assertEqual(audit["interpretationLinks"], 24)
        self.assertEqual(sum(row["intersectionLosses"] for row in audit["intersectionLosses"]), 22)
        plans = audit["interviews"]
        self.assertEqual((plans["ch4"]["fixedSize"], plans["ch4"]["worstCaseDepth"]), (5, 4))
        self.assertEqual((plans["ch5"]["fixedSize"], plans["ch5"]["worstCaseDepth"]), (12, 7))
        self.assertEqual(plans["ch5"]["optimalChecklists"], 140)
        self.assertEqual(plans["dossiers"]["depthEqualsDecisionCount"], 178)
        self.assertEqual(plans["dossiers"]["adaptiveSavings"], 0)

    def test_trace_refutation(self):
        result = subprocess.check_output([sys.executable, "-B", str(ROOT / "tools/trace.py"),
                                          "trace", "ch5", "assisted_attention",
                                          "--profile", "HistoricalCritical"])
        trace = json.loads(result)
        self.assertEqual(trace["links"][0]["conclusion"], "K.PER.053")
        self.assertEqual(trace["profiles"][0]["counterexample"], ["Lexical"])
        self.assertIsNone(trace["profiles"][0]["confirmingWorld"])

    def test_catalog_agreement_has_a_legal_separator(self):
        report = self.bridge["corpus"]["agency"]
        study = Study(report["bundle"], report, self.bridge["grammarHash"])
        keys = ["opening_arc", "assisted_attention"]
        result = interview(study, keys)
        self.assertEqual(result["fixedSets"], [["Arc", "Lexical"]])
        self.assertEqual(result["separatingSelections"][0]["selected"], ["Arc"])
        self.assertEqual(result["separatingSelections"][0]["predictions"],
                         ["minimalSupport", "underdetermined"])
        self.assertEqual(interview(study, keys, binary=True)["fixedSets"], [["Arc"]])
        limited = interview(study, keys, allow=["Arc"])
        self.assertEqual(limited["indistinguishableProfiles"], ["Raw", "HistoricalCritical"])

    def test_linked_interview_command(self):
        result = subprocess.check_output([sys.executable, "-B", str(ROOT / "tools/trace.py"),
                                          "interview", "ch5", "--linked", "--entailment"])
        plan = json.loads(result)
        self.assertEqual((len(plan["claims"]), plan["fixedSize"], plan["worstCaseDepth"]), (7, 5, 3))

    def test_proxy_questions_only_by_request(self):
        report = self.bridge["corpus"]["agency"]
        study = Study(report["bundle"], report, self.bridge["grammarHash"])
        self.assertEqual(interview(study, ["prior_response"])["worstCaseDepth"], 5)
        self.assertEqual(interview(study, ["prior_response"], catalog=True)["worstCaseDepth"], 4)


class InterviewTest(unittest.TestCase):
    def test_branching_saves_a_question(self):
        selections = dict(a=set(), b={"x"}, c={"y"}, d={"y", "z"})
        plan = design(selections, {p: (p,) for p in selections}, ["x", "y", "z"])
        self.assertEqual(plan["fixedSets"], [["x", "y", "z"]])
        self.assertEqual(plan["tree"]["ask"], "y")
        self.assertEqual(plan["worstCaseDepth"], 2)
        self.assertEqual([c["tags"] for c in plan["cuts"]], [["x"], ["y"], ["z"]])

    def test_raw_observation_needs_no_questions(self):
        plan = design(dict(a=set(), b={"x"}), dict(a=True, b=True), ["x"])
        self.assertEqual(plan["fixedSets"], [[]])
        self.assertEqual(plan["worstCaseDepth"], 0)
        self.assertEqual(plan["tree"], {"outcome": 0})

    def test_nonoptimal_certificates_rejected(self):
        rows = [set(), {"x", "y"}]
        tree = {"ask": "x", "no": {"outcome": 0}, "yes": {"outcome": 1}}
        args = rows, [0, 1], ["x", "y"], [frozenset("xy")]
        with self.assertRaisesRegex(ValueError, "nonoptimal"):
            verify(*args, {frozenset("xy")}, 1, tree)
        fixed = {frozenset("x"), frozenset("y")}
        with self.assertRaisesRegex(ValueError, "shallower"):
            verify(*args, fixed, 2, tree)
        with self.assertRaisesRegex(ValueError, "tree prediction"):
            verify(*args, fixed, 1, {"outcome": 0})


if __name__ == "__main__":
    unittest.main()
