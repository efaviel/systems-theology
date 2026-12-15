from collections import Counter
from fractions import Fraction
import re
import sqlite3
import unittest

from tools.research import library, proofs, reuse


class LibraryTests(unittest.TestCase):
    def test_import_header(self):
        text = """module
        /- import DDF.Ignored /- inner -/ still ignored -/
        public import DDF.Core -- /-
        meta import TextLogic.«Read»
        #check foo
        import DDF.NotAnImport"""
        self.assertEqual(list(library.imports(text)), ["DDF.Core", "TextLogic.Read"])

    def test_paths_and_invalid_data(self):
        lib = library.Library()
        for key in "abc":
            lib.node(key, "Study", key)
        with self.assertRaisesRegex(ValueError, "Repeated"):
            lib.node("a", "Study", "a")
        lib.link("a", "proof", "b")
        with self.assertRaisesRegex(ValueError, "Isolated"):
            lib.check()
        lib.link("c", "guide", "b")
        self.assertIsNone(lib.path("a", "c"))
        self.assertEqual(lib.path("a", "c", both=True)[-1][2], "in")
        self.assertIsNone(lib.path("a", "c", ["proof"], both=True))
        lib.link("a", "guide", "unknown")
        with self.assertRaisesRegex(ValueError, "Dangling"):
            lib.check()

    def test_leads_ignore_background_and_registered_links(self):
        def row(key, area, refs, existing=()):
            return dict(id=key, domainCode=area, verifiedLeanProofDeps=[],
                        verifiedStructuralDeps=[], conceptualDependsOn=existing,
                        sourceBindings=[dict(sourceId=s, isDirectEvidence=s != "background") for s in refs])
        kernel = {"conclusions": [
            row("a", "TH", ["x", "x", "y", "background"]),
            row("b", "TH", ["x"]),
            row("c", "PH", ["x", "y"], ["b"]),
            row("d", "PH", ["background"])]}
        self.assertEqual(library.opportunities(kernel), [(Fraction(5, 6), "a", "c", ["x", "y"])])

    def test_reader_preserves_links_and_escapes_source(self):
        sample = ("# Test\n[paper](../papers/test.md) [secret](../../secret.md)\n\n"
                  "| ID | Result |\n| :-- | :-- |\n| 1 | <example> |\n\n"
                  "```lean\n#check foo\n```")
        html = library.document("docs/research/index.md", sample, {"docs/papers/test.md"}).decode()
        self.assertIn('href="/docs/papers/test.md"', html)
        self.assertNotIn('href="../../secret.md"', html)
        self.assertIn("<td>&lt;example&gt;</td>", html)
        self.assertIn("<pre>#check foo", html)

    def test_cover_counts_equal_sets_separately(self):
        choices = {"A": 1, "B": 1, "C": 6, "D": 4}
        result = reuse.solve(choices, 3)
        self.assertEqual(result["minimum"], 2)
        self.assertEqual(result["optimalSets"], 2)
        self.assertEqual(result["compulsory"], ["C"])
        self.assertEqual(reuse.counts(choices, 3, 4), [0, 0, 2, 3, 1])
        self.assertIsNone(reuse.solve({"A": 1}, 2))

    def test_panel_service(self):
        status, reply = library.panel_response("n=5&a=2%2F25&d=2%2F17&r=25%2F136")
        self.assertEqual(status, 200)
        self.assertEqual(reply["firstImpossible"], "5")
        self.assertFalse(reply["certificate"]["feasible"])
        status, box = library.panel_response("n=5&a=.14&d=0&r=3/10&A=.14&D=3/10&R=3/10")
        self.assertEqual(status, 200)
        self.assertTrue(box["bounds"]["some"])
        self.assertFalse(box["bounds"]["allSymmetric"])
        for bad in ("", "n=1&a=0&d=0&r=0", "n=3&a=1e99999&d=0&r=0", "n=2&a=2/0&d=0&r=0",
                    "n=3&a=0&d=0&r=0&A=1", "n=4&a=0&d=0&r=.1&r=0", "n=2&a=2&d=0&r=0"):
            self.assertEqual(library.panel_response(bad)[0], 400)

    def test_reference_directions(self):
        with sqlite3.connect(":memory:") as db:
            db.executescript("""
            CREATE TABLE reference(src, dst, context);
            INSERT INTO reference VALUES(1,2,'type'),(2,3,'term'),(3,2,'type');
            """)
            self.assertEqual(proofs.shortest(db, 1, 3), [("start", 1), ("type", 2), ("term", 3)])
            self.assertEqual(proofs.shortest(db, 3, 1), [])
            self.assertEqual(list(proofs.neighbors(db, 2, True)), [(1, "type"), (3, "type")])


class CollectionTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.lib, cls.config = library.collect()
        cls.lib.check()

    def test_unique_subject_pages(self):
        seen = Counter()
        for path, text in library.subject_pages(self.lib, self.config):
            ids = re.findall(r"^\| \[(K\.\w+\.\d+)\]", text, re.M)
            seen.update(ids)
            for key in ids:
                self.assertEqual(self.lib.nodes[key]["areas"], [path.stem])
        expected = Counter(k for k, n in self.lib.nodes.items() if n["kind"] == "Conclusion")
        self.assertEqual(seen, expected)
        self.assertEqual(len(self.lib.areas), 12)

    def test_paper_sources(self):
        graph = self.lib
        papers = {k for k, n in graph.nodes.items() if n["kind"] == "Paper"}
        self.assertEqual(len(papers), 9)
        threshold = "paper:quantum-panel-reconstruction"
        self.assertIn(threshold, papers)
        self.assertEqual(set(graph.nodes[threshold]["areas"]), {"MAT", "PHY"})
        self.assertEqual(
            {dst.rsplit(".", 1)[-1] for src, kind, dst, _ in graph.edges
             if src == threshold and kind == "cites_module"},
            {
                "PanelRows", "PanelRowBound", "SevenRows", "PanelTrade", "PanelInterval",
                "PanelStability", "PanelCertificate", "PanelFrame", "PanelInstability",
                "PanelCounter", "PanelProbe", "PanelCells", "PanelSeparation",
                "PanelOrdinary", "PanelTriple", "PanelRestore", "PanelRate", "PanelBalanced",
                "PanelSparse", "PanelProjection", "PanelMemory", "PanelObservable",
                "PanelReflection", "PanelInversion", "PanelBoundary", "PanelFourBit",
                "PanelDual", "PanelThreeCover", "PanelThreeExact", "PanelCriterion",
            },
        )
        self.assertEqual({src for src, kind, _, _ in graph.edges if kind == "cites_module"}, papers)
        for key in papers:
            path = library.ROOT / graph.nodes[key]["path"]
            self.assertTrue(path.is_file())
            self.assertTrue(path.with_name("paper.pdf").is_file())
        self.assertFalse(any(n["path"].startswith("books/") for n in graph.nodes.values()))

    def test_textual_routes(self):
        links = self.lib.edges
        counts = Counter(kind for _, kind, _, _ in links)
        self.assertEqual(counts["modeled_in"], 910)
        self.assertEqual(counts["sensitive_finding"], 30)
        self.assertEqual(counts["same_verse_label"], 134)
        self.assertEqual(counts["unmatched_reference"], 11)
        self.assertTrue(self.lib.path("tl:ch5:assisted_attention", "block:0253-1",
                                      ["requires_span", "same_verse_label"]))
        self.assertEqual(len([n for n in self.lib.nodes.values() if n["kind"] == "Finding"]), 50)

    def test_catalog_comparisons(self):
        links = {(a, b): (kind, detail) for a, kind, b, detail in self.lib.edges
                 if kind in ("catalog_implication", "recorded_counterexample", "profile_counterexample")}
        self.assertEqual(Counter(v[0] for v in links.values()), {
            "profile_counterexample": 153, "recorded_counterexample": 3672, "catalog_implication": 11})
        a, b = "tl:ch5:opening_arc", "tl:ch5:assisted_attention"
        self.assertEqual(links[b, a][0], "catalog_implication")
        self.assertEqual(links[a, b][0], "profile_counterexample")
        self.assertIn("1,944 selections", links[a, b][1])
        self.assertIn("selects Arc", links[a, b][1])
        self.assertTrue(all(a.rsplit(":", 1)[0] == b.rsplit(":", 1)[0] for a, b in links))

    def test_dossier_reading_routes(self):
        app, alias = "tl:PHIL.FS.005:apply1", "tl:PHIL.SC.006:apply8"
        self.assertEqual(self.lib.by_area[app], {"FIN", "HNG"})
        self.assertEqual(len(self.lib.path(app, alias, ["tests_reading"], both=True)), 2)
        self.assertTrue(self.lib.path(app, "K.FIN.011", ["tests_reading", "uses_reading"], both=True))
        counts = Counter(kind for _, kind, _, _ in self.lib.edges)
        self.assertEqual((counts["tests_reading"], counts["local_decision"]), (665, 87))

    def test_joint_adoption_graph(self):
        counts = Counter(kind for _, kind, _, _ in self.lib.edges)
        self.assertEqual([counts[k] for k in ("joint_profile", "needs_background",
                                               "scope_sensitive_pair", "incompatible_pair")],
                         [614, 66, 8, 69])
        self.assertTrue(self.lib.path("tl:PHIL.CG.009:apply1", "tl:PHIL.CG.009:apply2", ["incompatible_pair"]))

    def test_interfaces(self):
        graph = self.lib
        for start, via, end in [
            ("K.MND.051", "proof", "K.MAT.005"),
            ("K.HIS.044", "shared_theorem", "DDF.Foundations.ModalAndOntology.no_readout_of_fiber_split"),
            ("tl:ch5:assisted_attention", "interpretation", "K.PER.053"),
            ("K.HIS.033", "shared_evidence_candidate", "K.MAT.067"),
            ("study:scope", "deletion", "SRC.CC.ECCL.9.11-12"),
            ("DDF.Audit", "imports", "DDF.Kernel.JointScopeSensitivity"),
        ]:
            self.assertTrue(graph.path(start, end, [via]))
        self.assertIsNone(graph.path("K.HIS.033", "K.MAT.067", ["proof"]))
        self.assertIn("#L", graph.nodes["study:cells"]["path"])
        paths = library.public_paths(graph)
        self.assertIn("explorer/library.js", paths)
        for path in (".git/config", "build/research/proofs.sqlite", "AGENTS.md"):
            self.assertNotIn(path, paths)

    @unittest.skipUnless(proofs.DB.exists(), "Build the optional Lean declaration index first")
    def test_proof_locations(self):
        db = proofs.connect()
        try:
            proofs.check_locations(db)
            a = proofs.resolve(db, "signed_iff")
            b = proofs.resolve(db, "QuantumRecordRegion.Realization.factor")
            self.assertEqual(proofs.shortest(db, a, b), [("start", a), ("term", b)])
            with self.assertRaisesRegex(ValueError, "unique"):
                proofs.resolve(db, "factor")
        finally:
            db.close()


if __name__ == "__main__":
    unittest.main()
