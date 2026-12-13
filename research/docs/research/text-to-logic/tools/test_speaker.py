"""Projection positions are counted in real word IDs, never in placeholder rows."""
from collections import Counter
from pathlib import Path
import runpy
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
Q = runpy.run_path(str(ROOT / "pipeline/attach_quotes.py"))


class SpeakerAlignment(unittest.TestCase):
    def alignment(self, folder, keys):
        f = Path(folder) / Q["ALIGN"]
        f.write_text("depth\tid\tclearId\tusfm\ttextContent\n" +
                     "".join(f"2\t{i}\t{k}\tX 1:1!{i}\tword\n" for i, k in enumerate(keys)), encoding="utf8")
        return Q["load_alignment"](f)

    def test_missing_ids_do_not_move_a_later_quotation(self):
        with tempfile.TemporaryDirectory(dir=ROOT) as folder:
            depth, order = self.alignment(folder, ["n1", "n", "nNOCLEARID", "n2", "n3", "n4", "n5", "n",
                                                    "nNOCLEARID", "n6", "n7"])
            self.assertEqual(order, {str(i): i-1 for i in range(1, 8)})
            table = Path(folder) / Q["PROJ"]
            table.write_text("CLEAR START\tCLEAR END\tSPEAKER (FCBH)\n"
                             "n1\tn2\tPeter\nn3\tn5\tGod\nn\tn7\tunplaced\n", encoding="utf8")
            mark, missed, count = Q["load_speakers"](table, order, depth)
            self.assertEqual((missed, count), (1, 2))
            self.assertEqual([mark.get(str(i)) for i in range(1, 8)],
                             [("Peter", 2)] * 2 + [("God", 2)] * 3 + [None] * 2)
            path = Path(folder) / "words.tlr"
            path.write_text("0\ts\n2\tw\tword\tid=3\tqs=Peter\tfig=metaphor\n", encoding="utf8")
            h = Q["annotate"](path, depth, mark, Counter())
            self.assertEqual(h, Q["annotate"](path, depth, mark, Counter()))
            self.assertIn("\tqd=2\tqs=God\tfig=metaphor", path.read_text(encoding="utf8"))

    def test_invalid_or_duplicate_real_id_is_rejected(self):
        with tempfile.TemporaryDirectory(dir=ROOT) as folder:
            for keys in (["n1", "n2", "n1"], ["n1", "nword"]):
                with self.assertRaises(ValueError):
                    self.alignment(folder, keys)
            with self.assertRaisesRegex(ValueError, "bijection"):
                table = Path(folder) / Q["PROJ"]
                table.write_text("CLEAR START\tCLEAR END\tSPEAKER (FCBH)\n", encoding="utf8")
                Q["load_speakers"](table, {"1": 0, "2": 2}, {})
