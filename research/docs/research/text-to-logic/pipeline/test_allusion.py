"""Run with python -I pipeline/test_allusion.py after allusion_score.py."""
import json
from pathlib import Path
import runpy
import unittest

ROOT = Path(__file__).resolve().parents[1]
score = runpy.run_path(str(ROOT / "pipeline/allusion_score.py"))


class Concordance(unittest.TestCase):
    def test_order_morphology_and_verse_boundary(self):
        query = dict(slots=[["a"], ["b"], ["c", "d"]], morph=["v", "n", "v"], phrase=["a", "b"])
        a, b, c, d = ("a", "a", "v"), ("b", "b", "n"), ("c", "c", "v"), ("d", "d", "v")
        units = [("1", [a, b]), ("2", [c]), ("3", [b, a, d]), ("4", [a, b, d]),
                 ("5", [("a", "a", "x"), b, c]), ("6", [a, a, b, c, d])]
        result = score["measure"](units, query, ["3", "4"])
        self.assertEqual(result["matches"]["ordered"], ["4", "5", "6"])
        self.assertEqual(result["matches"]["morph_ordered"], ["4", "6"])
        self.assertEqual(result["matches"]["contiguous"], ["1", "4", "5", "6"])
        self.assertEqual(score["greek"]("V-2AAI-3P"), score["greek"]("V.AAI3P"))
        self.assertEqual(score["norm"]("διανοίγω"), score["norm"]("διανοίγω"))
        self.assertNotEqual(score["norm"]("ἀνοίγω"), score["norm"]("διανοίγω"))

    def test_registered_controls(self):
        data = json.loads((ROOT / "out/allusion.json").read_text(encoding="utf8"))
        catalog = json.loads((ROOT / "overlays/chapter4_eden_to_emmaus.json").read_text(encoding="utf8"))
        self.assertLessEqual(set(data["query"]["claims"]), {c["id"] for c in catalog["catalog"]["claims"]})
        m = data["measurements"]
        self.assertEqual(m["lxx"]["matches"]["ordered"], ["Gen 3:5", "Gen 3:7"])
        self.assertEqual(m["lxx"]["matches"]["morph_ordered"], ["Gen 3:7"])
        self.assertEqual(m["grc"]["matches"]["morph_ordered"], ["LUK 24:31"])
        self.assertEqual(m["hbo"]["matches"]["morph_ordered"], ["GEN 3:7"])
        self.assertTrue(m["lxx"]["samples"]["2Kgs 6:17"]["pair"])
        self.assertFalse(m["lxx"]["samples"]["Gen 21:19"]["pair"])
        for lang, count in [("lxx", 30371), ("hbo", 23213), ("grc", 7939)]:
            self.assertEqual(m[lang]["verses"], count)
            for key, citations in m[lang]["matches"].items():
                self.assertEqual(len(set(citations)), m[lang]["counts"][key])


if __name__ == "__main__":
    import argparse
    ap = argparse.ArgumentParser()
    ap.add_argument("--workers", type=int, choices=(1, 2), default=2)
    _, rest = ap.parse_known_args()
    unittest.main(argv=[__file__, *rest])
