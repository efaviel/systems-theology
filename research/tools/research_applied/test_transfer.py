import unittest
from fractions import Fraction
from itertools import product

from tools.research_applied.transfer import (
    crm_controls, disagreement_test, heart_replay, paired_counts, repair_pairs,
)


class TransferTests(unittest.TestCase):
    def test_synthetic_controls_separate_stability_from_correctness(self):
        crm = crm_controls()
        self.assertEqual(crm["renderings"], 20)
        self.assertEqual(crm["label_oracle"]["both_states_correct"], 1)
        for key in ("affect_cue", "constant"):
            self.assertEqual(crm[key]["item_accuracy"], 0.5)
            self.assertEqual(crm[key]["both_states_correct"], 0)
        self.assertEqual(crm["constant"]["order_changes"], 0)
        self.assertEqual(crm["affect_cue"]["order_changes"], 10)

    def test_consistently_wrong_pairs_are_counted(self):
        self.assertEqual(paired_counts(4, "0.5", "0.25", "0.5"),
                         {"both": 1, "one": 2, "neither": 1})
        for rates in [("1", "0", "1"), ("0.5", "0.5", "0"), ("0.5", "0.2", "0.4")]:
            with self.assertRaises(ValueError):
                paired_counts(4, *rates)

    def test_archive_pairs_by_seed(self):
        study = repair_pairs()
        self.assertEqual(study["pairs_per_run"], 1000)
        self.assertEqual(len(study["methods"]), 5)
        self.assertEqual({s: row["one"] for s, row in study["methods"]["erm"].items()},
                         {"20261010": 11, "20261011": 8, "20261012": 14})
        self.assertTrue(all(row["neither"] == 0 for runs in study["methods"].values()
                            for row in runs.values()))

    def test_retrospective_folds_and_exact_endpoints(self):
        result = heart_replay()
        self.assertEqual(result["pooled_delta"], -15)
        self.assertEqual((result["selected_loss"], result["hindsight_loss"]), (1542, 1419))
        self.assertEqual(result["all_reversed_open_interval"], ["7/2", "101/9"])
        folds = result["folds"]
        self.assertEqual({name: (f["retained_delta"], f["omitted_delta"])
                          for name, f in folds.items()},
                         {"hungarian": (-69, 54), "switzerland": (28, -43),
                          "va_long_beach": (11, -26)})
        groups = {k: (v["extra"], v["positives"]) for k, v in folds.items()}
        for cost in (Fraction(7, 2), Fraction(101, 9)):
            tied = disagreement_test(groups, cost)["folds"]
            self.assertFalse(all(f["reversal"] for f in tied.values()))

    def test_interval_matches_direct_choice_including_zero_counts(self):
        for cells in product([(0, 0), (1, 0), (1, 1), (2, 1)], repeat=3):
            groups = dict(enumerate(cells))
            interval = disagreement_test(groups, 1)["all_reversed_open_interval"]
            for cost in (1, Fraction(3, 2), 2, 3, 10):
                differences = [n - cost * y for n, y in cells]
                opposite = all(d * (sum(differences) - d) < 0 for d in differences)
                inside = (interval is not None and Fraction(interval[0]) < cost
                          and (interval[1] == "infinity" or cost < Fraction(interval[1])))
                self.assertEqual(inside, opposite, (cells, cost))
