"""Build and query the DDF research library from local authoritative sources.

The generated JSON, SQLite tables and Markdown indexes are projections.
No code here certifies Lean proofs or promotes an interpretation to evidence.
"""
from __future__ import annotations

import argparse
import csv
from collections import Counter, defaultdict, deque
from fractions import Fraction
from functools import lru_cache
from html import escape
from io import BytesIO
from itertools import combinations, product
from math import prod
from http.server import SimpleHTTPRequestHandler, ThreadingHTTPServer
import json
from pathlib import Path
import posixpath
import re
import sqlite3
import sys
from urllib.parse import parse_qsl, unquote, urlsplit

if __package__:
    from .reader import document
    from . import chronology
else:
    from reader import document
    import chronology

ROOT = Path(__file__).resolve().parents[2]
DOC = ROOT / "docs/research"
LEAN = ROOT / "formal/ddf-lean"
TL = DOC / "text-to-logic"
OUT = ROOT / "build/research"
CONFIG = DOC / "collection.json"
KERNEL = "kernel/conclusions.json"


def read(path):
    return json.loads(path.read_text(encoding="utf-8"))


def relative(path):
    return path.relative_to(ROOT).as_posix()


def require(test, message):
    if not test:
        raise ValueError(message)


def path_to_module(path, base):
    return ".".join(path.relative_to(base).with_suffix("").parts)


def imports(text):
    """Read the import header, ignoring line comments and nested block comments."""
    depth = 0
    for line in text.splitlines():
        out = ""
        while line:
            if depth:
                before, sep, after = line.partition("-/")
                left, start, tail = before.partition("/-")
                if start:
                    depth += 1
                    line = line[len(left) + 2:]
                else:
                    depth -= bool(sep)
                    line = after
            else:
                before, start, line = line.partition("/-")
                out += before.split("--", 1)[0]
                if "--" in before:
                    break
                depth += bool(start)
        s = out.strip()
        if not s or s in ("module", "prelude"):
            continue
        match = re.match(r"(?:(?:public|private|meta|all)\s+)*import\s+(?:all\s+)?(\S+)", s)
        if not match:
            break
        yield match[1].replace("«", "").replace("»", "")


class Library:
    def __init__(self):
        self.nodes = {}
        self.edges = {}
        self.areas = {}
        self.by_area = defaultdict(set)

    def node(self, key, kind, title, detail="", path="", areas=()):
        require(key and key not in self.nodes, f"Repeated or empty ID {key}")
        self.nodes[key] = dict(id=key, kind=kind, title=title, detail=detail, path=path)
        self.by_area[key].update(areas)

    def link(self, src, kind, dst, detail=""):
        self.edges[src, kind, dst, detail] = None

    def check(self):
        missing = {i for s, _, t, _ in self.edges for i in (s, t) if i not in self.nodes}
        require(not missing, f"Dangling endpoints {sorted(missing)[:20]}")
        touched = {i for s, _, t, _ in self.edges for i in (s, t)}
        require(touched == self.nodes.keys(), f"Isolated records {sorted(self.nodes.keys() - touched)[:20]}")
        for file in {n["path"].partition("#")[0] for n in self.nodes.values() if n["path"]}:
            path = (ROOT / file).resolve()
            require(path.is_relative_to(ROOT) and path.is_file(), f"Invalid source {file}")
        for key, node in self.nodes.items():
            codes = sorted(self.by_area[key])
            require(set(codes) <= self.areas.keys(), f"Unknown area for {key}")
            if node["kind"] == "Conclusion":
                require(len(codes) == 1, f"Expected a single primary area for {key}")
            node["areas"] = codes

    def export(self):
        return dict(nodes=list(self.nodes.values()), edges=list(self.edges), areas=self.areas)

    def path(self, start, end, relations=None, both=False):
        """Shortest unweighted route with explicit direction on each edge."""
        for key in (start, end):
            require(key in self.nodes, f"Unknown endpoint {key}")
        adj = defaultdict(list)
        for s, kind, t, detail in self.edges:
            if not relations or kind in relations:
                adj[s].append((t, kind, "out", detail))
                if both:
                    adj[t].append((s, kind, "in", detail))
        todo, parent = deque([start]), {start: None}
        while todo:
            key = todo.popleft()
            if key == end:
                steps = []
                while parent[key]:
                    prev, kind, direction, detail = parent[key]
                    steps.append((prev, kind, direction, key, detail))
                    key = prev
                return steps[::-1]
            for other, kind, direction, detail in adj[key]:
                if other not in parent:
                    parent[other] = key, kind, direction, detail
                    todo.append(other)
        return None


def module_graph(lib):
    owned, adj, paths = set(), defaultdict(list), {}
    for base, name in ((LEAN, "DDF"), (TL / "lean", "TextLogic")):
        for file in [base / (name + ".lean"), *sorted((base / name).rglob("*.lean"))]:
            key = path_to_module(file, base)
            paths[key] = file
            if name == "DDF":
                owned.add(key)
            title = re.sub(r"(?<=[a-z])(?=[A-Z])", " ", file.stem)
            lib.node(key, "Module", title, key, relative(file))
            with file.open(encoding="utf-8-sig") as stream:
                header = stream.read(32768)
            for dep in imports(header):
                if dep.partition(".")[0] in ("DDF", "TextLogic"):
                    lib.link(key, "imports", dep)
                    adj[key].append(dep)
    reached, stack = set(), ["DDF.Audit"]
    while stack:
        mod = stack.pop()
        if mod not in reached:
            reached.add(mod)
            stack.extend(adj[mod])
    require(owned <= reached, f"Outside DDF.Audit import closure: {sorted(owned - reached)}")
    return paths


def opportunities(kernel):
    """Rank cross-field pairs sharing direct evidence but lacking a registered direct edge."""
    rows = {c["id"]: c for c in kernel["conclusions"]}
    groups, explicit = defaultdict(set), set()
    for key, row in rows.items():
        for b in row["sourceBindings"]:
            if b["isDirectEvidence"]:
                groups[b["sourceId"]].add(key)
        for field in ("verifiedLeanProofDeps", "verifiedStructuralDeps", "conceptualDependsOn"):
            explicit.update(tuple(sorted((key, other))) for other in row[field])
    pairs = defaultdict(list)
    for src, group in groups.items():
        for a, b in combinations(sorted(group), 2):
            if (a, b) not in explicit and rows[a]["domainCode"] != rows[b]["domainCode"]:
                pairs[a, b].append(src)
    results = [(sum(Fraction(1, len(groups[s])) for s in sources), a, b, sorted(sources))
               for (a, b), sources in pairs.items()]
    return sorted(results, key=lambda row: (-row[0], row[1], row[2]))


# These declarations live in namespaces shared across files. The compiled
# environment is authoritative. proofs.py check tests every source route.
TRANSFER_MODULES = {
    "DDF.Kernel.hinge3_cross_stream_rate_and_nt_five_stream_audit": "DDF.Kernel.LogicEngine",
    "DDF.Kernel.compileProfileFromReadings_ok_consistent": "DDF.Kernel.LogicEngine",
    "DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KSearch.every_maximal_greedy_path_is_global":
        "DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KSearch.Kemeny",
}


@lru_cache(maxsize=512)
def theorem_lines(path):
    names = defaultdict(list)
    for line, text in enumerate((ROOT / path).read_text(encoding="utf-8-sig").splitlines(), 1):
        match = re.search(r"\b(?:theorem|lemma)\s+([\w.']+)", text)
        if match:
            names[match[1].rstrip(".").split(".")[-1]].append(line)
    return names


def locate(lib, module, name):
    path = lib.nodes[module]["path"]
    lines = theorem_lines(path)[name.split(".")[-1]]
    require(len(lines) == 1, f"Ambiguous or missing location for {name} in {path}")
    return f"{path}#L{lines[0]}"


def add_export(lib, kernel):
    for s in kernel["sources"] + kernel["archiveSources"]:
        kind = "Archive" if s["kind"].startswith("Archive") else "Source"
        info = s["payload"]
        brief = next((info.get(k) for k in ("originalText", "statement", "citation", "summary")
                      if isinstance(info.get(k), str)), "")
        lib.node(s["id"], kind, s["title"], s["kind"] + " · " + brief[:950], KERNEL)
        if kind == "Archive":
            category = info["category"]
            key = "collection:" + category
            if key not in lib.nodes:
                lib.node(key, "Collection", category, "Reference archive. Membership alone carries no evidential weight.", KERNEL)
                lib.link("guide:sources", "archive", key)
            lib.link(key, "catalogs", s["id"])
    for r in kernel["readings"]:
        lib.node(r["readingId"], "Reading", r["label"], r["originalBasis"], KERNEL)
        lib.link(r["readingId"], "reads", r["sourceId"])
    for c in kernel["conclusions"]:
        key, area, mod = c["id"], c["domainCode"], c["moduleName"]
        lib.areas[area] = c["domainLabel"]
        detail = "\n\n".join([c["formalStatement"], c["boundaryNote"], c["leanDeclaration"],
                                c["role"] + " · " + c["axiomProfile"]])
        lib.node(key, "Conclusion", c["title"], detail, locate(lib, mod, c["leanDeclaration"]), [area])
        lib.link(key, "declared_in", mod, c["leanDeclaration"])
        for field, label in [("verifiedLeanProofDeps", "proof"), ("verifiedStructuralDeps", "structural"),
                             ("conceptualDependsOn", "conceptual")]:
            for target in c[field]:
                lib.link(key, label, target)
        for b in c["sourceBindings"]:
            lib.link(key, b["kind"], b["sourceId"], b["role"])
            for rid in b["readingIds"]:
                lib.link(key, "uses_reading", rid, b["kind"])
                lib.by_area[rid].add(area)
        for field, kind in (("liveFlips", "live_flip"), ("philologicallyClosedFlips", "closed_flip")):
            for rid in c[field]:
                lib.link(key, kind, rid)
    for p in kernel["philology"]:
        key = p["dossierId"]
        lib.node(key, "Dossier", p["title"], p["originalPhrase"] + "\n" + p["frictionResolutionSummary"],
                 locate(lib, p["witnessModuleName"], p["formalWitnessTheorem"]))
        lib.link(key, "formal_witness", p["witnessModuleName"], p["formalWitnessTheorem"])
        for src in p["sourceIds"]:
            lib.link(key, "examines", src)
        for v in p["readingVerdicts"]:
            if v["readingId"]:
                lib.link(key, "assesses", v["readingId"], v["status"] + ". " + v["grammaticalReason"])
    for t in kernel["oneRealityArchitecture"]["constraintTransfers"]:
        key = t["bridgeId"]
        lib.node(key, "Transfer", t["sourceNodeLabel"] + " → " + t["targetNodeLabel"],
                 "\n".join([t["kindLabel"], t["regime"], t["pricesOrShapes"], t["leavesOpen"]]), KERNEL)
        for field, label in (("sourceLawName", "source_law"), ("targetConsequenceName", "consequence")):
            decl = t[field]
            # The namespace of a declaration need not equal its file name.
            if decl not in lib.nodes:
                mod = decl.rpartition(".")[0]
                while mod and mod not in lib.nodes:
                    mod = mod.rpartition(".")[0]
                mod = TRANSFER_MODULES.get(decl, mod)
                require(mod and lib.nodes[mod]["kind"] == "Module", f"Unknown file for {decl}")
                lib.node(decl, "Declaration", decl.split(".")[-1], decl, locate(lib, mod, decl))
                lib.link(decl, "declared_in", mod, decl)
            lib.link(key, label, decl)
    for c in kernel["conclusions"]:
        if c["leanDeclaration"] in lib.nodes:
            lib.link(c["id"], "same_declaration", c["leanDeclaration"])
    counts = Counter(edge[1] for edge in lib.edges)
    for edge, stat in (("proof", "verifiedLeanProofEdges"), ("structural", "verifiedStructuralEdges"),
                       ("conceptual", "declaredConceptualEdges")):
        require(counts[edge] == kernel["stats"][stat], f"Unexpected {edge} count")
    require(len(kernel["conclusions"]) == kernel["stats"]["totalConclusions"], "Wrong conclusion count")


def block_locations(lib):
    locations = {}
    for path in sorted((LEAN / "DDF/Kernel/TextLogic/Corpus").glob("Part*.lean")):
        module = path_to_module(path, LEAN)
        require(module in lib.nodes, f"Unindexed corpus part {module}")
        prefix = ""
        with path.open(encoding="utf-8-sig") as source:
            for line, text in enumerate(source, 1):
                if text.startswith("namespace B"):
                    prefix = "DDF.Kernel.TextLogicBridge.Corpus." + text.split()[1] + "."
                elif prefix and text.startswith("theorem "):
                    key = prefix + text.split()[1]
                    require(key not in locations, f"Repeated block theorem {key}")
                    locations[key] = module, relative(path) + f"#L{line}"
    return locations


def add_profile_tests(lib, group, file, report, grammar):
    """Test ordered implications within a portable catalog by exact projection."""
    sys.path.insert(0, str(TL / "tools"))
    try:
        from completion import Coverage, legal
        from overlay_replay import Study
    finally:
        sys.path.pop(0)
    study = Study(read(TL / "overlays" / (file + ".json")), report, grammar)
    coverage = Coverage(study, binary=True)
    total = prod(map(len, coverage.options))
    prefix = f"tl:{group}:"
    for a in coverage.keys:
        src = prefix + a
        lib.link("guide:text-to-logic/COMPLETION", "tests_switches", src)
        for b in coverage.keys:
            if a == b:
                continue
            # A component contains every constraint on its switches. A pair
            # touches at most two. Other components admit the empty choice.
            factors = [coverage.options[i] for i in sorted({coverage.owner[a], coverage.owner[b]})]
            failures, antecedents, count = [], 0, 0
            for values in product(*factors):
                subset = frozenset().union(*values)
                count += 1
                if coverage.value(a, subset):
                    antecedents += 1
                    if not coverage.value(b, subset):
                        failures.append(subset)
            multiplier = total // count
            premise = f"A follows in {antecedents*multiplier:,} of {total:,} legal selections."
            seen = [name for name, row in zip(study.profiles, coverage.register, strict=True)
                    if coverage.value(a, row) and not coverage.value(b, row)]
            require((not seen or failures) and total % count == 0, f"Invalid projection {src}, {b}")
            if failures:
                least = min(failures, key=lambda s: (len(s), sorted(s)))
                require(legal(study, least), f"Illegal separating selection for {src}")
                relation = "recorded_counterexample" if seen else "profile_counterexample"
                choice = ", ".join(sorted(least)) or "none"
                observed = ("Recorded counterexample in " + seen[0] + "." if seen else
                            "Every recorded profile passes.")
                info = (f"{observed} {premise} In {len(failures)*multiplier:,} selections A follows "
                        f"and B does not. A smallest example selects {choice} and leaves all other switches off.")
            else:
                relation = "catalog_implication"
                info = f"Whenever A follows, B follows in the same selection. {premise}"
            lib.link(src, relation, prefix + b, f"A = {a}, B = {b}. " + info)


def add_textlogic(lib, b):
    ids = {}
    locations = block_locations(lib)
    verses = defaultdict(set)
    for block in b["corpus"]["blocks"]:
        key = "block:" + block["id"]
        theorem = block["modelTheorem"]
        module, path = locations[theorem]
        sentences = block["raw"]
        for sentence in sentences:
            for ref in sentence["refs"]:
                verses[ref].add(key)
        details = [theorem, f"{len(sentences)} sentence occurrences · {block['skipped']} skips",
                   block["file"], "A satisfying assignment exists for these grounded forms."]
        details.extend(" ".join(row["refs"]) + " · " + row["text"] for row in sentences)
        lib.node(key, "Block", " · ".join(block["ranges"]), "\n".join(details), path)
        lib.link(key, "formal_witness", module, theorem)
        for item in block["forced"]:
            theorem = item["theorem"]
            module, path = locations[theorem]
            result = "finding:" + theorem.split(".Corpus.")[-1]
            info = ["Default passage reading", "Support " + ", ".join(item["support"])]
            for choice in item["choices"]:
                verdict = "Retained" if choice["stands"] else "Lost"
                info.append(f"{verdict} · {choice['sentence']} · {choice['taken']} → {choice['other']}")
            if not item["choices"]:
                info.append("No alternative recorded for this finding.")
            lib.node(result, "Finding", item["statement"], "\n".join(info), path)
            lib.link(result, "formal_witness", module, theorem)
            lib.link(result, "grounded_in", key)
            if any(not choice["stands"] for choice in item["choices"]):
                lib.link("guide:text-to-logic/REUSE", "sensitive_finding", result)
    for source in b["corpus"]["sources"]:
        key = "window:" + source["id"]
        lib.node(key, "Window", source["passage"], source["status"] + " · " + ", ".join(source["blocks"]), KERNEL)
        lib.link(key, "transcribes", source["id"])
        for block in source["blocks"]:
            lib.link(key, "modeled_in", "block:" + block)
        for d in source["dossiers"]:
            lib.link(key, "context", d)
    for group in ("chapter4_eden_to_emmaus", "chapter5_agency_hardening_and_grace"):
        path = TL / "overlays" / (group + ".json")
        catalog = read(path)["catalog"]
        short = "ch4" if group.startswith("chapter4") else "ch5"
        for w in catalog["witnesses"]:
            lib.link("guide:text-to-logic/REUSE", "includes_span", f"span:{short}:{w['id']}")
            a = w["anchor"]
            if not verses[a["passageId"]]:
                lib.link("guide:text-to-logic/REUSE", "unmatched_reference", f"span:{short}:{w['id']}",
                         "No identical label in the modeled sentence references.")
            for block in sorted(verses[a["passageId"]]):
                lib.link(f"span:{short}:{w['id']}", "same_verse_label", block,
                         "Same reference string in a sentence. Compare editions, tokens and numbering separately.")
            lib.node(f"span:{short}:{w['id']}", "Witness", a["passageId"] + " · " + a["witnessId"],
                     w["status"] + "\n" + w["text"] + "\n" + w["editionRef"], relative(path))
        for q in catalog["claims"]:
            key = f"tl:{short}:{q['id']}"
            lib.link("guide:text-to-logic/REUSE", "experiment", key)
            for item in q["evidence"]:
                lib.link(key, "requires_span", f"span:{short}:{item['site']}", item["status"])
    for group, study in [("ch4", b["overlay"]), ("ch5", b["corpus"]["agency"]),
                         *((p["id"], p) for p in b["corpus"]["dossiers"])]:
        labels = {q["id"]: q["label"] for q in study.get("bundle", {}).get("catalog", {}).get("claims", [])}
        file = {"ch4": "chapter4_eden_to_emmaus", "ch5": "chapter5_agency_hardening_and_grace"}.get(
            group, "dossiers/" + group)
        for claim in study["claims"]:
            name = claim["id"]
            key = f"tl:{group}:{name}"
            supports = claim["minimalSupports"]
            visible = sorted({v for route in supports for v in route})
            text = "\n".join(["Minimal supports " + json.dumps(supports, ensure_ascii=False),
                              "Globally necessary " + str(claim["globallyNecessary"]),
                              "Visible for entailment " + str(visible),
                              "Invariant on recorded profiles " + str(claim["profileInvariant"])])
            lib.node(key, "TextLogic", labels.get(name, claim.get("label", name)), text,
                     "docs/research/text-to-logic/overlays/" + file + ".json")
            if group in ("ch4", "ch5"):
                require(name not in ids, f"Ambiguous interpretation link {name}")
                ids[name] = key
            else:
                lib.link(key, "overlay_for", group)
            if set(visible) != set(claim["globallyNecessary"]):
                lib.link("study:visibility", "diagnostic_case", key)
        add_profile_tests(lib, group, file, study, b["grammarHash"])
    for row in b["provenance"]["interpretationLinks"]:
        key = ids[row["claim"]]
        lib.link(key, "interpretation", row["conclusion"], row["interpretation"] + "\n" + row["joint"])
        lib.link(key, "interpretive_dossier", row["dossier"])


def connect_applications(lib, kernel):
    """Keep formal users, documentary decisions and matched IDs distinct."""
    for row in kernel["philology"]:
        group = row["dossierId"]
        lib.link("guide:text-to-logic/ALIGNMENT", "coordinates", group)
        model = read(TL / "overlays/dossiers" / (group + ".json"))["catalog"]
        require(model["binding"]["dossier"] == row, "Dossier binding mismatch for " + group)
        claims = {c["id"]: c for c in model["claims"]}
        for i, verdict in enumerate(row["readingVerdicts"], 1):
            claim = f"apply{i}"
            key = f"tl:{group}:{claim}"
            require(any(v["site"] == f"decision{i}" for v in claims[claim]["evidence"]),
                    "Application binding mismatch for " + key)
            reading = verdict["readingId"]
            if reading:
                lib.link(key, "tests_reading", reading, verdict["status"] + ". " + verdict["readingLabel"])
                lib.by_area[key].update(lib.by_area[reading])
                lib.by_area[group].update(lib.by_area[reading])
            else:
                lib.link("guide:text-to-logic/ALIGNMENT", "local_decision", key, "No shared reading ID.")



def add_compilation(lib, kernel):
    """Display compiler compatibility beside the documentary pair comparison."""
    if __package__:
        from . import compilation
    else:
        import compilation
    report = read(compilation.MAP)
    require(report["inputs"] == compilation.fingerprint(), "Refresh the reading compiler map")
    for d in kernel["philology"]:
        group = d["dossierId"]
        entries = [(f"tl:{group}:apply{i}", v["readingId"])
                   for i, v in enumerate(d["readingVerdicts"], 1)
                   if v["readingId"] and v["status"] in compilation.ELIGIBLE]
        for (left, a), (right, b) in combinations(entries, 2):
            baseline, scoped = [compilation.lookup(report, group, [a, b], m, kernel)
                                for m in compilation.MODES]
            if baseline["direct"]:
                kind = "joint_profile"
                note = "The certified compiler accepts both IDs together under both clause rules."
            elif baseline["canCompile"]:
                kind = "needs_background"
                note = "Neither rule accepts the bare pair. Both admit at least one completed background."
            elif scoped["canCompile"]:
                kind = "scope_sensitive_pair"
                note = "Only passage-specific accounting admits a completion."
            else:
                kind = "incompatible_pair"
                note = "Neither clause rule accepts the pair, including all eight tested backgrounds."
            info = f"{note} {a} + {b}."
            for label, result in (("Global", baseline), ("Passage-specific", scoped)):
                if result.get("accepted"):
                    options = sorted({row["status"] for row in result["accepted"]})
                    info += f" {label} gives " + " or ".join(options) + "."
            lib.link(left, kind, right, info)


def add_shared_theorems(lib):
    """Include one compiled term route per user with the intermediate name."""
    files = {}
    for name, mod, line, users in read(DOC / "library/reuse.json"):
        src = lib.nodes[mod]["path"]
        if src not in files:
            files[src] = (ROOT / src).read_text(encoding="utf-8-sig").splitlines()
        short = name.split(".")[-1]
        require(0 < line <= len(files[src]) and short in files[src][line-1], f"Stale theorem {name}")
        path = f"{src}#L{line}"
        if name not in lib.nodes:
            lib.node(name, "Declaration", short, name, path)
            lib.link(name, "declared_in", mod, name)
        require(path == lib.nodes[name]["path"], f"Conflicting locations for {name}")
        areas = set()
        for key, via in users.items():
            require(lib.nodes[key]["kind"] == "Conclusion", f"Unknown registered user {key}")
            areas.update(lib.by_area[key])
            label = "Through " + via if via else "Direct reference"
            lib.link(key, "shared_theorem", name, label + ". Compiled term trace, before pruning.")
        require(len(areas) >= 2, f"No cross-field use of {name}")
        lib.link("guide:methods/shared-proofs", "catalogs", name)


def collect():
    lib = Library()
    configs = read(CONFIG)
    kernel = read(ROOT / KERNEL)
    modules = module_graph(lib)
    add_export(lib, kernel)
    add_shared_theorems(lib)
    add_textlogic(lib, kernel["textlogic_bridge"])
    connect_applications(lib, kernel)
    add_compilation(lib, kernel)
    for path in sorted((ROOT / "papers").glob("*/metadata.json")):
        paper = read(path)
        key = "paper:" + paper["slug"]
        lib.node(key, "Paper", paper["title"], paper["abstract"], relative(path.with_name("main.tex")))
        for mod in paper["leanModules"]:
            lib.link(key, "cites_module", mod)
    for row in configs["studies"]:
        key, mod, theorem = row["id"], row["module"], row["theorem"]
        src = modules[mod].read_text(encoding="utf-8")
        loc = re.search(r"^theorem " + re.escape(theorem) + r"\b", src, re.M)
        require(loc, f"Cannot locate {theorem} in {mod}")
        path = relative(modules[mod]) + "#L" + str(1 + src.count("\n", 0, loc.start()))
        declaration = row.get("namespace", mod) + "." + theorem
        lib.node(key, "Study", row["title"], row["detail"] + "\n\n" + declaration, path, row["areas"])
        lib.link(key, "declared_in", mod, declaration)
        lib.link(key, "related_paper", "paper:" + row["paper"])
        for other in row["see"]:
            lib.link(key, "research_connection", other)
    for code, field in configs["fields"].items():
        key = "area:" + code
        require(lib.areas.get(code) and lib.by_area[field["focus"]] == {code}, f"Invalid focus for {key}")
        require((field["focus"], "proof", field["requires"], "") in lib.edges, f"Missing proof edge for {key}")
        lib.node(key, "Guide", lib.areas[code], field["question"] + "\n" + field["test"],
                 f"docs/research/library/{code}.md", [code])
        lib.link(key, "focus", field["focus"])
        lib.link(key, "collection", "guide:" + field["guide"])
        for row in configs["studies"]:
            if code in row["areas"]:
                lib.link(key, "study", row["id"])
    require(set(lib.areas) == set(configs["fields"]), "Update the subject guide for new domains")
    add_guides(lib)
    lib.history = chronology.add_history(lib, kernel)
    for score, a, b, sources in opportunities(kernel):
        lib.link(a, "shared_evidence_candidate", b,
                 f"Review only. Shared source IDs {', '.join(sources)}. Inverse frequency sum {score}.")
    # Only transfer direct subject labels. Imports and conceptual links do not inherit fields.
    for s, kind, t, _ in lib.edges:
        if lib.nodes.get(s, {}).get("kind") in ("Conclusion", "Study") and kind not in (
                "proof", "structural", "conceptual", "research_connection", "shared_evidence_candidate"):
            lib.by_area[t].update(lib.by_area[s])
    for s, kind, t, _ in lib.edges:
        if kind == "overlay_for" and re.search(r":apply[0-9]+$", s):
            # Other applications in the dossier can have unrelated users.
            continue
        if kind in ("formal_witness", "cites_module", "interpretation", "transcribes", "overlay_for",
                    "source_law", "consequence", "reads"):
            lib.by_area[s].update(lib.by_area[t])
    for s, kind, t, _ in lib.edges:
        if kind == "modeled_in":
            lib.by_area[t].update(lib.by_area[s])
    for s, kind, t, _ in lib.edges:
        if kind == "grounded_in":
            lib.by_area[s].update(lib.by_area[t])
    return lib, configs


def add_guides(lib):
    for name, title in [("README", "Research library"), ("findings", "Results and limits")]:
        lib.node("guide:" + name, "Guide", title, name, f"docs/research/{name}.md")
        if name != "README":
            lib.link("guide:README", "contains", "guide:" + name)
    for key, n in list(lib.nodes.items()):
        if n["kind"] == "Study":
            lib.link("guide:findings", "study", key)
        if key.startswith("area:"):
            lib.link("guide:README", "subject", key)
    lib.link("guide:findings", "comparison", "guide:methods/shared-proofs")
    for group in ("math", "methods", "theology", "history", "physics", "applied", "review", "sources", "text-to-logic"):
        lib.link("guide:README", "contains", "guide:" + group)
        for f in sorted((DOC / group).glob("*.md")):
            title = f.read_text(encoding="utf-8-sig").splitlines()[0].lstrip("# ")
            key = "guide:" + group
            if f.stem != "README":
                key += "/" + f.stem
                lib.link("guide:" + group, "contains", key)
            lib.node(key, "Guide", title, group, relative(f))
    for number in range(1, 21):
        f = ROOT / f"formal/ddf-explorations/DDF/Explorations/Q{number:02}/Study.lean"
        title = re.search(r"^# (.+)", f.read_text(encoding="utf-8"), re.M)
        lib.link("resource:formal/ddf-explorations/README.md", "explores", f"Q{number:02}")
        lib.node(f"Q{number:02}", "Exploration", title[1] if title else f.stem,
                 "Independent study. Check in the exploration suite.", relative(f))
    for number in (3, 8, 12, 14, 16, 18):
        lib.link("study:relative", "related_exploration", f"Q{number:02}")
    for name, folder in [("cells", "physics"), ("cuts", "physics"), ("phase", "physics"), ("scope", "text-to-logic"),
                         ("visibility", "text-to-logic"), ("triple", "physics"), ("panels", "physics"),
                         ("interviews", "methods"), ("interviews", "text-to-logic"),
                         ("moves", "math"), ("relative", "methods"), ("proxy", "methods"),
                         ("intervention", "methods")]:
        lib.link("study:" + name, "guide", "guide:" + folder)
    for name, guide in [("relative", "methods/contrasts"), ("intervention", "methods/contrasts"),
                        ("proxy", "methods/contrasts"), ("cuts", "physics/joint-records"),
                        ("phase", "physics/joint-records"), ("visibility", "text-to-logic/REUSE"),
                        ("triple", "physics/joint-records"), ("panels", "physics/symmetric-panels"),
                        ("interviews", "methods/robust-interviews"), ("visibility", "text-to-logic/COMPLETION"),
                        ("scope", "findings"), ("moves", "math")]:
        lib.link("study:" + name, "explanation", "guide:" + guide)
    for name, kind in [("CC.ECCL.9.11-12", "deletion"), ("SE3.JOB.42.7-17", "reach_change"),
                       ("NT.JA.JOHN.9.1-7", "reach_change"), ("OT.WP.PS.73.1-28", "additional_witness"),
                       ("SE3.PS.146.3-9", "additional_witness"), ("NT.ROM.8.18-25", "additional_witness"),
                       ("NT.SYN.LUKE.13.1-5", "negative_witness")]:
        lib.link("study:scope", kind, "SRC." + name)
    for folder, name, title in [
        ("methods", "tools/research/README.md", "Graph, exact tools and declaration search"),
        ("history", "explorer/history.html", "Timeline of physical history, testimony and open questions"),
        ("history", "tools/research/chronology.py", "Passage overlaps and history gap register"),
        ("history", "tools/research/history_text.py", "Recover citations and verify TextLogic windows"),
        ("history", "docs/research/history/verses.json", "Verse coverage and edition gaps"),
        ("history", "docs/research/history/replay.json", "TextLogic and solver results by passage"),
        ("text-to-logic", "docs/research/text-to-logic/pipeline/attach_quotes.py", "Align speaker spans to word IDs"),
        ("theology", "explorer/aseity.html", "Test what follows from one source"),
        ("theology", "explorer/metaphysics.html", "From a mark to a reason, eight routes into metaphysics"),
        ("theology", "tools/research/AseityInformation.lean", "Grounding, records, recognition and reasons for action"),
        ("theology", "tools/research/ParticularUnderstanding.lean", "Particular acts, sustaining activity and unused options"),
        ("theology", "tools/research/MeaningAndFreedom.lean", "The two origins, authorship and immediate access to free acts"),
        ("theology", "tools/research/DivineKnowledge.lean", "Divine knowledge through support and direct awareness together"),
        ("theology", "tools/research/AseityIndependence.lean", "Same grounding, different attributes and scales"),
        ("theology", "tools/research/AseityTransport.lean", "When the source remains universal across worlds"),
        ("physics", "tools/research/FourReaderParity.lean", "Four observers and two parity parameters"),
        ("physics", "tools/research/RecordPersistence.lean", "What survives a sequence of probes"),
        ("physics", "tools/research/four_readers.py", "Certificates for four unequal readers"),
        ("physics", "tools/research/record_radius.py", "Exact lower and upper bounds on rate errors"),
        ("math", "tools/research/deck_design.py", "How to report a random six-event card"),
        ("methods", "tools/research/lean_connections.py", "Map Lean references and compare theorem statements"),
        ("history", "tools/research/mystery_audit.py", "Independent historical case calculations"),
        *(("history", "docs/research/history/" + name + ".json", "History records · " + name)
          for name in chronology.FILES),
        ("theology", "tools/research/marginals.py", "What can be recovered from partial observations?"),
        ("methods", "tools/research/proofs.py", "Compiled declaration index"),
        ("methods", "tools/research/reuse.py", "Shared theorem search and minimum cover"),
        ("methods", "formal/ddf-lean/ARCHITECTURE.md", "Lean architecture"),
        ("methods", "papers/README.md", "Working papers"),
        ("physics", "tools/research/records.py", "Cut mixtures, separating certificates and three-reader Lean proofs"),
        ("physics", "tools/research/panels.py", "Exact symmetric panel decision and first impossible size"),
        ("physics", "explorer/panels.html", "Interactive panel calculator with interval decisions"),
        ("text-to-logic", "docs/research/text-to-logic/tools/alignment.py", "Joint design for the 178 dossier experiments"),
        ("math", "tools/research/CoveringProfiles.lean", "Minimum pairwise comparison sizes in Lean"),
        ("text-to-logic", "tools/research/ReadingCompletion.lean", "Opposite certified verdicts with John or Colossians fixed"),
        ("text-to-logic", "tools/research/ReadingTransfer.lean", "Live Lean compiler comparison of dossier selections"),
        ("text-to-logic", "tools/research/compilation.py", "Check simultaneous adoption of registered readings"),
        ("text-to-logic", "docs/research/library/reading-transfer.json", "Portable map of reading conflicts and completions"),
        ("methods", "tools/research/robust_interviews.py", "Fault-tolerant interviews on recorded profiles"),
        ("methods", "tools/research/interview_transfer.py", "Interview costs and reliability on all legal selections"),
        ("text-to-logic", "docs/research/text-to-logic/tools/completion.py", "Minimum supplements for missing comparisons"),
        ("math", "formal/ddf-explorations/ThreeProblems/KSearch/SharpMoves.py", "Kemeny ascent calculator"),
        ("math", "formal/ddf-explorations/ThreeProblems/README.md", "Exploration and promotion catalog"),
        ("math", "formal/ddf-explorations/ThreeProblems/FCProjection/Quarter.lean", "Archived four-set quarter limit"),
        ("math", "formal/ddf-explorations/ThreeProblems/Core/Quarter.tex", "Four-set threshold argument"),
        ("math", "formal/ddf-explorations/ThreeProblems/Core/FiveExact.lean", "Sharp five-card reconstruction thresholds"),
        ("math", "formal/ddf-explorations/ThreeProblems/Core/FiveDeckAudit.py", "Independent five-card census"),
        ("math", "formal/ddf-explorations/ThreeProblems/Core/FiveSpectrum.lean", "All sizes with five-card ambiguity"),
        ("math", "formal/ddf-explorations/ThreeProblems/Core/FiveDeck.tex", "Why five-card data recover directed orders through nine points"),
        ("math", "formal/ddf-explorations/ThreeProblems/Core/DeckPower.lean", "Degree moments from directed cards"),
        ("applied", "tools/crm_validation/README.md", "CRM simulations and validation"),
        ("applied", "tools/research_applied/transfer.py", "Held-out site reversal"),
        ("text-to-logic", "formal/ddf-lean/TEXTLOGIC.md", "Lean corpus replay"),
        ("methods", "formal/ddf-explorations/README.md", "Twenty studies on a shared history"),
        ("methods", "tools/research/contrasts.py", "Rational contrasts and proxy reconstruction"),
        ("text-to-logic", "docs/research/text-to-logic/tools/trace.py", "Trace a verdict or design an interview"),
    ]:
        key = "resource:" + name
        lib.node(key, "Resource", title, name, name)
        lib.link("guide:" + folder, "resource", key)
    for name, file in [("cuts", "records"), ("cells", "records"), ("triple", "records"),
                       ("panels", "panels"), ("interviews", "robust_interviews"),
                       ("interviews", "interview_transfer"), ("proxy", "contrasts"),
                       ("relative", "contrasts"), ("intervention", "contrasts")]:
        lib.link("study:" + name, "calculator", f"resource:tools/research/{file}.py")
    lib.link("guide:text-to-logic/COMPLETION", "calculator",
             "resource:docs/research/text-to-logic/tools/completion.py")
    lib.link("guide:text-to-logic/COMPLETION", "sensitivity", "guide:methods/robust-interviews")
    lib.link("guide:text-to-logic/COMPLETION", "coordinated_tests", "guide:text-to-logic/ALIGNMENT")
    lib.link("guide:text-to-logic/ALIGNMENT", "calculator", "resource:docs/research/text-to-logic/tools/alignment.py")
    lib.link("guide:text-to-logic/ALIGNMENT", "size_proof", "resource:tools/research/CoveringProfiles.lean")
    lib.link("guide:text-to-logic/ALIGNMENT", "sensitivity", "study:interviews")
    guide = "guide:text-to-logic/COMPILATION"
    lib.link("guide:text-to-logic/ALIGNMENT", "joint_adoption", guide)
    for target in ["K.HNG.031", "K.CHR.013", "K.MAT.048", "K.MAT.072"]:
        lib.link(guide, "compares", target)
    for target in ["tools/research/ReadingCompletion.lean", "tools/research/ReadingTransfer.lean",
                   "tools/research/compilation.py", "docs/research/library/reading-transfer.json"]:
        lib.link(guide, "resource", "resource:" + target)
    lib.link("study:panels", "interactive", "resource:explorer/panels.html")
    hub = "guide:theology/divinity"
    meta = "guide:theology/metaphysics"
    study = "guide:theology/divine-knowledge"
    lib.link("guide:README", "subject", meta)
    lib.link(meta, "interactive", "resource:explorer/metaphysics.html")
    lib.link(meta, "study", study)
    lib.link(meta, "prior_art", "guide:review/metaphysical-precedents")
    lib.link("guide:findings", "study", study)
    lib.link(hub, "argument", study)
    lib.link(study, "prior_art", "guide:review/metaphysical-precedents")
    lib.link(study, "interactive", "resource:explorer/metaphysics.html")
    combined = "resource:tools/research/DivineKnowledge.lean"
    lib.link(study, "proof", combined)
    for name in ("AseityInformation", "ParticularUnderstanding", "MeaningAndFreedom"):
        proof = f"resource:tools/research/{name}.lean"
        lib.link(study, "proof", proof)
        lib.link(combined, "imports", proof)
    lib.link(hub, "comparison", meta)
    for other in ("theology/aseity-coverage", "theology/attribute-independence", "theology/fullness-and-gift",
                  "theology/source-discrimination", "history/speakers", "physics/record-dynamics"):
        lib.link(study, "comparison", "guide:" + other)
    for name in ("aseity-transport", "attribute-independence", "aseity-connections", "switch-observations"):
        lib.link(hub, "argument", "guide:theology/" + name)
    for guide, names in [
        ("theology/attribute-independence", ["AseityIndependence.lean"]),
        ("theology/aseity-transport", ["AseityTransport.lean"]),
        ("physics/four-readers", ["FourReaderParity.lean", "four_readers.py", "record_radius.py"]),
        ("physics/record-dynamics", ["RecordPersistence.lean", "record_radius.py"]),
        ("methods/lean-connections", ["lean_connections.py"]),
        ("history/speakers", ["history_text.py"]),
        ("math/deck-design", ["deck_design.py"])]:
        for name in names:
            lib.link("guide:" + guide, "resource", "resource:tools/research/" + name)
    lib.link("guide:theology/attribute-independence", "interactive", "resource:explorer/aseity.html")
    lib.link("guide:theology/attribute-independence", "comparison", "guide:theology/fullness-and-gift")
    lib.link("guide:history/speakers", "pipeline", "resource:docs/research/text-to-logic/pipeline/attach_quotes.py")
    lib.link("guide:history/speakers", "case_study", "guide:history/mountain")
    lib.link("guide:physics/four-readers", "extension", "guide:physics/record-dynamics")
    lib.link("guide:physics/four-readers", "comparison", "guide:theology/joint-evidence")
    lib.link("guide:math/deck-design", "comparison", "guide:theology/joint-evidence")
    lib.link("study:coverage", "extension", "guide:theology/aseity-transport")
    lib.link("study:switches", "explanation", "guide:theology/switch-observations")
    lib.link("study:personal", "comparison", "guide:theology/attribute-independence")
    lib.link("study:triple", "extension", "guide:physics/four-readers")
    lib.link(hub, "prior_art", "guide:review/aseity-and-inverse-problems")
    lib.link(hub, "comparison", "guide:history")
    lib.link("guide:history", "witnesses", "guide:sources/source-chronology")
    lib.link("guide:history/mysteries", "calculator", "resource:tools/research/mystery_audit.py")
    for name, guide in [("coverage", "aseity-coverage"), ("joint", "joint-evidence"),
                        ("switches", "joint-evidence"), ("personal", "source-discrimination"),
                        ("gift", "fullness-and-gift")]:
        study = "study:" + name
        lib.link(study, "explanation", "guide:theology/" + guide)
        lib.link(hub, "study", study)
    for name in ("joint", "switches"):
        lib.link("study:" + name, "calculator", "resource:tools/research/marginals.py")
    lib.link("study:joint", "comparison", "guide:text-to-logic/COMPILATION")
    lib.link("guide:physics/symmetric-panels", "interactive", "resource:explorer/panels.html")
    core = "resource:formal/ddf-explorations/ThreeProblems/Core/"
    for file, edge in [("FiveDeck.tex", "argument"), ("FiveSpectrum.lean", "all_sizes"),
                       ("FiveDeckAudit.py", "census"), ("DeckPower.lean", "degree_moments")]:
        lib.link(core + "FiveExact.lean", edge, core + file)
    lib.link(core + "FiveExact.lean", "related_paper", "paper:causal-set-higher-decks")
    lib.link(core + "FiveExact.lean", "related_conclusion", "K.PHY.045")


def subject_pages(lib, configs):
    index = ["# Research by area", "", "[Research library](../README.md) · [Recent results](../findings.md)", "",
             "Each page starts from one proof dependency between fields. Counts refer to registered conclusions. "
             "Open the linked Lean module and search for the declaration in the kernel export to inspect its hypotheses.", "",
             "The reading column counts distinct dossier reading IDs in source bindings for that area. "
             "Follow it to review the binding roles and the individual applications.", "",
             "| Area | Conclusions | Readings | Question |", "| :-- | --: | --: | :-- |"]
    conclusions = [n for n in lib.nodes.values() if n["kind"] == "Conclusion"]
    incoming, applications, bindings = defaultdict(list), defaultdict(list), defaultdict(list)
    for s, kind, t, detail in lib.edges:
        if kind == "proof":
            incoming[t].append(s)
        elif kind == "tests_reading":
            applications[t].append(s)
        elif kind == "uses_reading":
            bindings[s].append((t, detail))
    for code, field in configs["fields"].items():
        title = lib.areas[code]
        rows = sorted([n for n in conclusions if code in lib.by_area[n["id"]]], key=lambda n: n["id"])
        readings = defaultdict(list)
        for row in rows:
            for reading, role in bindings[row["id"]]:
                if reading in applications:
                    readings[reading, role].append(row["id"])
        width = len({reading for reading, _ in readings})
        index.append(f"| [{title}]({code}.md) | {len(rows)} | [{width}]({code}.md#reading-applications) | {field['question']} |")
        def link(key):
            n = lib.nodes[key]
            return f"[{key}](../../../{n['path']})"
        a, b = field["focus"], field["requires"]
        other = next(iter(lib.by_area[b]))
        lines = ["# " + title, "", "[All areas](README.md) · [Collection](../" + field["guide"] + "/README.md)",
                 "", "## " + field["question"], "",
                 f"{link(a)} uses {link(b)} from [{lib.areas[other]}]({other}.md) in its verified proof dependencies.",
                 "", lib.nodes[b]["title"], "", "**Investigation**", "", field["test"], "",
                 "## Related studies", "", "These connections are editorial. The proof relationship above comes from the kernel export.", ""]
        lines.extend(f"- {link(s['id'])} · {s['title']}" for s in configs["studies"] if code in s["areas"])
        lines.extend(["", f"[Review {width} dossier reading IDs used in this area](#reading-applications).",
                      "", "## Registered conclusions", "",
                      "The ID opens the Lean source. Uses counts direct dependents in the exported proof graph. "
                      "Search the [compiled statements](../../../kernel/conclusions.md) by ID for assumptions and limits.",
                      "", "| ID | Result | Uses |", "| :-- | :-- | --: |"])
        for row in rows:
            label = row["title"].replace("|", "\\|").replace("\n", " ").replace(chr(8212), ", ")
            lines.append(f"| {link(row['id'])} | {label} | {len(incoming[row['id']])} |")
        lines.extend(["", "## Reading applications", "",
                      "Each row matches an explicit reading ID to its source binding. The application opens "
                      "the dossier, and the reading ID opens the local explorer. Inspect the role before "
                      "using this connection as evidence. [Test the decisions together](../text-to-logic/ALIGNMENT.md).",
                      "", "| Reading ID | Application | Binding role | Registered users |", "| :-- | :-- | :-- | :-- |"])
        for (reading, role), users in sorted(readings.items()):
            target = f"[{reading}](http://localhost:8765/explorer/library.html#{reading})"
            labels = [f"[{key[3:]}](../../../{lib.nodes[key]['path']})" for key in sorted(applications[reading])]
            lines.append(f"| {target} | {', '.join(labels)} | {role.replace('_', ' ')} | "
                         f"{', '.join(link(k) for k in users)} |")
        yield DOC / "library" / (code + ".md"), "\n".join(lines) + "\n"
    yield DOC / "library/README.md", "\n".join(index) + "\n"


def write_exports(lib):
    OUT.mkdir(exist_ok=True, parents=True)
    chronology.export(lib.history)
    bundle = json.dumps(lib.export(), ensure_ascii=False, separators=(",", ":"))
    (OUT / "library.json").write_text(bundle, encoding="utf-8")
    with sqlite3.connect(OUT / "library.sqlite") as db:
        db.executescript("""
            PRAGMA foreign_keys=ON;
            BEGIN;
            DROP TABLE IF EXISTS area;
            DROP TABLE IF EXISTS edge;
            DROP TABLE IF EXISTS node;
            CREATE TABLE node(id TEXT PRIMARY KEY, kind TEXT, title TEXT, detail TEXT, path TEXT);
            CREATE TABLE edge(src TEXT REFERENCES node, relation TEXT, dst TEXT REFERENCES node, detail TEXT);
            CREATE TABLE area(id TEXT REFERENCES node, code TEXT, PRIMARY KEY (id,code));
            CREATE INDEX outgoing ON edge(src,relation);
            CREATE INDEX incoming ON edge(dst,relation);
            CREATE INDEX by_subject ON area(code);
        """)
        db.executemany("INSERT INTO node VALUES(:id,:kind,:title,:detail,:path)", lib.nodes.values())
        db.executemany("INSERT INTO edge VALUES(?,?,?,?)", lib.edges)
        db.executemany("INSERT INTO area VALUES(?,?)", ((k,c) for k,n in lib.nodes.items() for c in n["areas"]))
    with (OUT / "edges.csv").open("w", newline="", encoding="utf-8") as out:
        writer = csv.writer(out)
        writer.writerow(["src", "relation", "dst", "detail"])
        writer.writerows(lib.edges)
    print(f"{len(lib.nodes):,} records, {len(lib.edges):,} links. Wrote JSON, SQLite and CSV in build/research.")


def public_paths(lib):
    paths = {n["path"].partition("#")[0] for n in lib.nodes.values() if n["path"]}
    paths.update({"build/research/library.json", "formal/ddf-lean/ARCHITECTURE.md",
                  "kernel/conclusions.md"})
    paths.update("explorer/" + file for file in
                 ["library.html", "library.css", "library.js", "index.html", "app.js", "styles.css",
                  "aseity.html", "aseity.css", "aseity.js",
                  "metaphysics.html", "metaphysics.css", "metaphysics.js",
                  "panels.html", "panels.js", "panels.css", "history.html", "history.js", "history.css"])
    paths.update({"build/research/history.json", "build/research/history.csv",
                  "build/research/lean-files.csv", "build/research/lean-theorems.csv", "build/research/lean-connections.csv",
                  "tools/research/test_chronology.py", "tools/research/test_marginals.py"})
    paths.update({"docs/research/library/README.md", "docs/research/library/reuse.json", "docs/research/collection.json", "kernel/README.md",
                  "formal/ddf-lean/README.md", "explorer/README.md"})
    paths.update(relative(f) for f in (TL / "spec").glob("*.md"))
    for folder, names in [
        ("tools/research", ["test_panels.py", "test_records.py", "test_contrasts.py",
                            "test_deck_design.py", "test_four_readers.py", "test_record_radius.py",
                            "test_robust_interviews.py", "test_interview_transfer.py"]),
        ("tools/research_applied", ["test_transfer.py"]),
        ("docs/research/text-to-logic/tools", ["interview.py", "overlay_replay.py",
                                                "test_alignment.py", "test_completion.py", "test_speaker.py"]),
        ("docs/research/text-to-logic/overlays",
         ["dianoigo_query.json", "example_scope.json", "eyes_opened_query.json"]),
        ("docs/research/text-to-logic", ["pipeline/all_ddf_scripture_sources.tsv", "spec/CHAPTER5-DELTA.json"]),
        ("formal/ddf-explorations/ThreeProblems",
         ["CompactN9.lean", "FCAsym/QuarterLimit.lean", "FCProjection/QuarterBound.lean"]),
    ]:
        paths.update(folder + "/" + name for name in names if (ROOT / folder / name).is_file())
    return paths


def panel_response(query):
    """Translate bounded decimal or fraction inputs into the same exact answers as the CLI."""
    if __package__:
        from . import panels
    else:
        import panels
    try:
        if len(query) > 1024:
            raise ValueError("Input too long")
        items = parse_qsl(query, strict_parsing=True, keep_blank_values=True, max_num_fields=7)
        params = dict(items)
        if len(items) != len(params) or set(params) not in (set("nadr"), set("nadrADR")):
            raise ValueError("Supply n, a, d and r, with all three upper rates or none")
        if not re.fullmatch(r"[0-9]{1,40}", params["n"]) or int(params["n"]) < 2:
            raise ValueError("Enter at least two readers, using up to 40 digits")
        n = int(params.pop("n"))
        for raw in params.values():
            if len(raw) > 64 or not re.fullmatch(r"[0-9]+(?:/[0-9]+|\.[0-9]*)?|\.[0-9]+", raw):
                raise ValueError("Use fractions or decimals of at most 64 characters")
        data = panels.rates(*(params[k] for k in "adr"))
        result = dict(readers=str(n), rates=list(map(str, data)))
        if "A" in params:
            hi = panels.rates(*(params[k] for k in "ADR"))
            result.update(upper=list(map(str, hi)), bounds=panels.bounds(n, data, hi))
        else:
            answer = panels.solve(n, *data)
            require(panels.verify(n, *data, answer), "Panel certificate failed verification")
            first = panels.horizon(*data)
            result.update(certificate=answer, firstImpossible=None if first is None else str(first))
        return 200, result
    except ZeroDivisionError:
        return 400, {"error": "Denominators must be nonzero"}
    except ValueError as exc:
        return 400, {"error": str(exc)}


def serve(port, lib):
    allowed = public_paths(lib)

    class Handler(SimpleHTTPRequestHandler):
        extensions_map = {**SimpleHTTPRequestHandler.extensions_map,
                          **{ext: "text/plain; charset=utf-8" for ext in (".lean", ".tex", ".py", ".md")}}

        def translate_path(self, path):
            path = unquote(urlsplit(path).path).lstrip("/")
            if path in ("", "explorer/"):
                path = "explorer/library.html" if not path else "explorer/index.html"
            if path in allowed:
                target = (ROOT / path).resolve()
                if target.is_relative_to(ROOT) and target.is_file():
                    return str(target)
            return str(ROOT / ".not-served")

        def send_head(self):
            if urlsplit(self.path).path == "/api/panels":
                status, data = panel_response(urlsplit(self.path).query)
                return self.render(json.dumps(data).encode(), "application/json", status)
            target = Path(self.translate_path(self.path))
            if urlsplit(self.path).query == "raw":
                return super().send_head()
            if target.suffix == ".md":
                return self.render(document(relative(target), target.read_text(encoding="utf-8-sig"), allowed))
            if target.suffix != ".lean":
                return super().send_head()
            # Plain-text HTTP responses ignore line anchors. Render escaped
            # source and permanent line links for the browser view.
            source = target.read_text(encoding="utf-8-sig").splitlines()
            html = ["<!doctype html><html lang=en><meta charset=utf-8>",
                    '<meta name="viewport" content="width=device-width,initial-scale=1">',
                    f"<title>{escape(target.name)}</title>",
                    "<style>body{background:#0b121e;color:#dce7ef;margin:1rem}a{color:#82d9dc}"
                    "pre{font:14px/1.6 Consolas,monospace;width:max-content;min-width:100%}"
                    "span{display:block;scroll-margin-top:20vh}span:target{background:#534725;color:white}"
                    "span a{display:inline-block;width:5em;text-align:right;margin-right:1.5em;"
                    "text-decoration:none;color:#91a2bb;user-select:none}</style>",
                    f'<b>{escape(target.name)}</b> · <a href="?raw">Raw Lean</a><pre>']
            html.extend(f'<span id="L{i}"><a href="#L{i}">{i}</a>{escape(line)}</span>'
                        for i, line in enumerate(source, 1))
            return self.render(("".join(html) + "</pre></html>").encode())

        def render(self, data, mime="text/html", status=200):
            self.send_response(status)
            self.send_header("Content-Type", mime + "; charset=utf-8")
            self.send_header("Content-Length", str(len(data)))
            self.end_headers()
            return BytesIO(data)

        def list_directory(self, path):
            self.send_error(404)
    with ThreadingHTTPServer(("127.0.0.1", port), Handler) as server:
        print(f"http://localhost:{port}/explorer/library.html", flush=True)
        server.serve_forever()


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cmd = cli.add_subparsers(dest="command", required=True)
    for name in ("build", "check", "index"):
        cmd.add_parser(name)
    cmd.add_parser("serve").add_argument("--port", type=int, default=8765)
    q = cmd.add_parser("search")
    q.add_argument("terms", nargs="*")
    q.add_argument("--area")
    q.add_argument("--kind")
    q.add_argument("--limit", type=int, default=25)
    leads = cmd.add_parser("leads")
    leads.add_argument("--area")
    leads.add_argument("--limit", type=int, default=15)
    show = cmd.add_parser("show")
    show.add_argument("key")
    path = cmd.add_parser("path")
    path.add_argument("start")
    path.add_argument("end")
    path.add_argument("--via", help="Comma-separated relation names, e.g. proof")
    path.add_argument("--both", action="store_true", help="Also follow incoming links")
    args = cli.parse_args()
    if hasattr(sys.stdout, "reconfigure"):
        sys.stdout.reconfigure(encoding="utf-8")
    lib, config = collect()
    pages = list(subject_pages(lib, config))
    if args.command == "index":
        for f, content in pages:
            f.parent.mkdir(exist_ok=True)
            f.write_text(content, encoding="utf-8", newline="\n")
    lib.check()
    if args.command in ("build", "index", "serve"):
        write_exports(lib)
        if args.command == "serve":
            serve(args.port, lib)
    elif args.command == "check":
        for f, content in pages:
            require(f.read_text(encoding="utf-8") == content, f"Stale index {f}, run library.py index")
        print(f"Validated {len(lib.nodes):,} records, {len(lib.edges):,} links and {len(lib.areas)} subject guides.")
    elif args.command == "search":
        hits = [n for n in lib.nodes.values() if (not args.area or args.area in n["areas"])
                and (not args.kind or args.kind.casefold() == n["kind"].casefold())
                and all(t.casefold() in " ".join([n["id"], n["title"], n["detail"]]).casefold() for t in args.terms)]
        for row in hits[:args.limit]:
            print(row["id"], row["title"])
        print(f"{len(hits)} matches")
    elif args.command == "leads":
        leads = [row for row in opportunities(read(ROOT / KERNEL))
                 if not args.area or args.area in (lib.by_area[row[1]] | lib.by_area[row[2]])]
        for score, a, b, sources in leads[:args.limit]:
            print(a, b, str(score), *sources)
        print(f"{len(leads)} review candidates. No direct relationship inferred.")
    elif args.command == "show":
        require(args.key in lib.nodes, f"Unknown record {args.key}")
        print(json.dumps(dict(record=lib.nodes[args.key], links=[e for e in lib.edges if args.key in (e[0],e[2])]),
                         indent=2, ensure_ascii=False))
    elif args.command == "path":
        result = lib.path(args.start, args.end, args.via.split(",") if args.via else None, args.both)
        require(result is not None, "No route under these filters.")
        print(args.start)
        for _, kind, direction, dst, detail in result:
            print("  ", "→" if direction == "out" else "←", kind, dst, detail)


if __name__ == "__main__":
    try:
        main()
    except (ValueError, OSError) as error:
        raise SystemExit(str(error)) from error
