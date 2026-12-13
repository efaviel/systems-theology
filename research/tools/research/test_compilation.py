"""Tests of the application-to-compiler boundary and the short conflict map."""
from collections import Counter
from copy import deepcopy
from itertools import combinations
import json
import unittest

from tools.research import compilation as c


class CompilationTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.data = json.loads(c.KERNEL.read_bytes())
        cls.report = json.loads(c.MAP.read_bytes())

    def test_colossians(self):
        a, b = "R.ER.COL1.CREATOR_SUPREMACY", "R.ER.COL1.WISDOM_FIRST_AGENT"
        def case(*ids):
            return c.lookup(self.report, "PHIL.CG.009", ids, "global", self.data)
        result = case(a)
        self.assertFalse(result["direct"])
        self.assertEqual([x["status"] for x in result["accepted"]], ["CreatorFavored", "CommissionedAgentFavored"])
        self.assertEqual(case(a, b), case(b, a))
        self.assertFalse(case(a, b)["canCompile"])
        for ids in ((), (a, a), ("R.PHIL.CG009.R1",), ("R.SYN.MARK.13.32.AGENT",)):
            with self.assertRaises(ValueError):
                case(*ids)

    def test_scope_and_three_outcomes(self):
        ids = ["R.HISX.ALEXAMENOS.AGENT_CULTIC_EXCEPTION",
               "R.HISX.KEFAR.OTHNAY.DEDICATORY_DIVINE_ADDRESS"]
        a, b = [c.lookup(self.report, "PHIL.CG.017", ids, mode, self.data) for mode in c.MODES]
        self.assertFalse(a["canCompile"])
        self.assertEqual({x["status"] for x in b["accepted"]}, set(c.SYMBOLS))
        self.assertEqual(self.report["gains"], {"PHIL.CG.011": 2, "PHIL.CG.017": 72})

    def test_every_selection_from_portable_map(self):
        self.assertEqual(c.fingerprint(), self.report["inputs"])
        for mode in c.MODES:
            counts = Counter()
            for row in self.data["philology"]:
                choices = [v["readingId"] for v in row["readingVerdicts"]
                           if v["readingId"] and v["status"] in c.ELIGIBLE]
                for n in range(1, len(choices)+1):
                    for ids in combinations(choices, n):
                        out = c.lookup(self.report, row["dossierId"], ids, mode, self.data)
                        counts["tested"] += 1
                        if out["direct"]:
                            counts["direct"] += 1
                        elif out["canCompile"]:
                            counts["restored"] += 1
                            statuses = {a["status"] for a in out["accepted"]}
                            self.assertTrue(statuses)
                            counts["opposite"] += {"CreatorFavored", "CommissionedAgentFavored"} <= statuses
                        else:
                            counts["unavailable"] += 1
            self.assertEqual((counts["tested"], counts["direct"]), (3355, 2421))
            self.assertEqual((counts["unavailable"], counts["restored"], counts["opposite"]),
                             (672, 262, 89) if mode == "global" else (598, 336, 125))

    def test_hidden_triple_cannot_pass_pair_check(self):
        good, bad = dict(status="Tied", odds="1"), dict(error="Conflict")
        ids = ["a", "b", "c"]
        probes = [dict(ids=list(s), certified=good, isolated=good) for k in (1, 2, 3)
                  for s in combinations(ids, k)]
        for v in probes:
            if len(v["ids"]) == 2:
                v["reverse"] = dict(certified=good, isolated=good)
        c.check_mode(probes, ids, Counter())
        reverse = deepcopy(probes)
        reverse[3]["reverse"]["certified"] = bad
        with self.assertRaisesRegex(ValueError, "order changed"):
            c.check_mode(reverse, ids, Counter())
        probes[-1].update(certified=bad, isolated=bad, completed=[bad]*8)
        with self.assertRaisesRegex(ValueError, "non-pair"):
            c.check_mode(probes, ids, Counter())


if __name__ == "__main__":
    unittest.main()
