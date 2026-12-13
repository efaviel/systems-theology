"""End-to-end regressions over the freshly produced Bible and portable experiments."""
import argparse
from pathlib import Path
import json
import unittest

ROOT = Path(__file__).resolve().parents[1]


def load(path):
    return json.loads((ROOT/path).read_text(encoding="utf8"))


class Agency(unittest.TestCase):
    def test_scope_and_ellipsis(self):
        refs = ["ROM 9:16", "ROM 9:23", "ROM 8:23", "1CO 15:10", "GAL 5:13",
                "2TI 2:20", "DEU 30:11", "JOS 24:15"]
        matches = {}
        for book in ["06-romans", "07-1corinthians", "09-galatians", "16-2timothy", "05-Deu", "06-Jos"]:
            lang = "hbo" if book.endswith(("Deu", "Jos")) else "grc"
            with (ROOT/"out"/lang/(book+".jsonl")).open(encoding="utf8") as f:
                for line in f:
                    if any(r in line for r in refs):
                        s = json.loads(line)
                        for ref in set(refs).intersection(s["refs"]):
                            self.assertFalse(s["skipped"], ref)
                            self.assertFalse(s["free_vars"], ref)
                            # Multiple sentences may share a verse. Keep them all in stream order.
                            matches.setdefault(ref, []).append(s["text"])
        matches = {ref: "\n".join(rows) for ref, rows in matches.items()}
        self.assertEqual(set(matches), set(refs))
        self.assertEqual(matches["ROM 9:16"], "((NOT εἰμί[pres](p=ὁ/θέλω) AND NOT εἰμί[pres](p=ὁ/τρέχω)) AND εἰμί[pres](p=θεός/ἐλεάω))")
        self.assertIn("IN-ORDER-THAT γνωρίζω", matches["ROM 9:23"])
        self.assertIn("ἐκ/Ἰουδαῖος/+/ἐκ/ἔθνος", matches["ROM 9:23"])
        self.assertNotIn("NOT", matches["ROM 8:23"])
        self.assertNotIn("NOT", matches["2TI 2:20"])
        self.assertIn("NOT attribution[-](s=Παῦλος) AND attribution[-](s=χάρις", matches["1CO 15:10"])
        self.assertIn("MUST(NOT …[-](o=ἐλευθερία, εἰς=ἀφορμή/σάρξ))", matches["GAL 5:13"])
        self.assertIn("p=פָּלָא", matches["DEU 30:11"])
        self.assertEqual(matches["DEU 30:11"].count("NOT"), 2)
        self.assertIn("WHETHER", matches["JOS 24:15"])
        self.assertIn(" OR ", matches["JOS 24:15"])
        self.assertIn("עָבַד[fut](A0=יְהֹושֻׁעַ, A0=בַּיִת/יְהֹושֻׁעַ, A1=יהוה)", matches["JOS 24:15"])

    def test_scope_in_nested_groups(self):
        def locate(name, ref, pred):
            with (ROOT/"out/grc"/(name+".jsonl")).open(encoding="utf8") as f:
                row, = [s for s in map(json.loads, f) if ref in s["refs"] and pred in s["text"]]
            return row

        mercy = locate("11-philippians", "PHP 2:27", "ἐλεάω")["text"]
        self.assertNotIn("NOT ἐλεάω", mercy)
        self.assertEqual(mercy.count("A1=Ἐπαφρόδιτος"), 1)
        self.assertNotIn("A1=@", mercy)
        self.assertIn("IN-ORDER-THAT NOT ἔχω", mercy)
        mind = locate("03-luke", "LUK 24:32", "διανοίγω")
        self.assertIn("R-QUESTION-EXPECTS-YES", mind["rules"])
        self.assertNotIn("NOT καίω", mind["text"])
        self.assertTrue(any(c["kind"] == "question" for c in mind["choices"]))
        subjection = locate("06-romans", "ROM 8:20", "ὑποτάσσω")["text"]
        self.assertIn("adv=ἑκών)", subjection)
        self.assertIn("AND (ὑποτάσσω", subjection)
        relative = locate("07-1corinthians", "1CO 10:13", "πιστός")
        background = " ".join(relative["background_text"])
        self.assertIn("NOT REL:ἐάω[fut](A0=θεός)", background)
        self.assertIn("AND ποιέω[fut](A0=θεός", background)

    def test_overlay(self):
        doc = load("out/overlay/ch5/overlay_report.json")
        claims = {q["id"]: q for q in doc["claims"]}
        self.assertEqual(doc["grammarHash"], load("out/coverage.json")["rules_sha256"])
        self.assertEqual((len(claims), len(doc["profiles"])), (37,18))
        self.assertEqual(len(doc["invariants"]), 19)
        cells = {tuple(p["selected"]): p["id"] for p in doc["profiles"]}
        for speaker in ("Law","Struggle","Voice"):
            for ending in ("Short","Long"):
                name = cells[(speaker,ending)]
                for key in ("willing_gap", "explicit_testimony", "elliptic", "finding"):
                    p, = [a for a in claims[key]["profiles"] if a["profile"] == name]
                    holds = (key == "willing_gap" or key == "explicit_testimony" and
                             speaker != "Voice" and ending == "Long" or
                             key == "elliptic" and ending == "Short" or
                             key == "finding" and ending == "Long")
                    self.assertEqual(p["classification"] in ("rawEntailed","minimalSupport"), holds)
        for q in claims.values():
            self.assertTrue(q["complete"])
            for d in q["dependencies"]:
                survivors = set(d["support"]) - {d["remove"]}
                world = set(d["counterexample"])
                self.assertLessEqual(survivors, world)
                self.assertFalse(any(set(s) <= world for s in q["minimalSupports"]))
        self.assertEqual(claims["assisted_attention"]["minimalHittingSets"], [["Arc"],["Synergy","Initiation"]])
        self.assertEqual(claims["prior_response"]["minimalSupports"], [["Judgment"],["Patience"],["Wax"]])
        self.assertNotIn("opening_arc", doc["invariants"])

    def test_streams(self):
        q = load("overlays/dianoigo_query.json")
        run = load("out/dianoigo.json")
        self.assertEqual(q, run["query"])
        m = run["measurements"]
        self.assertEqual(m["grc"]["matches"]["ordered"], q["expectedNT"])
        self.assertNotIn("MRK 7:35", q["expectedNT"])
        self.assertEqual(m["grc"]["matches"]["contiguous"], ["LUK 24:45", "ACT 16:14"])
        self.assertEqual(m["lxx"]["counts"]["ordered"], 34)
        self.assertEqual(m["lxx"]["counts"]["contiguous"], 6)


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--workers", type=int, choices=(1, 2), default=2)
    _, rest = ap.parse_known_args()
    unittest.main(argv=[__file__, *rest])
