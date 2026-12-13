"""Rebuild closed Lean syntax and the Explorer payload from the controlled runs."""
import hashlib
import json
from pathlib import Path
import re
import runpy
import sys

DDF = Path(__file__).resolve().parent
TL = DDF.parents[1] / "docs/research/text-to-logic"
OUT = TL / "out"
FULL = OUT / "reason/full"
DST = DDF / "DDF/Kernel/TextLogic/Corpus"
NS = "DDF.Kernel.TextLogicBridge.Corpus"
COUNT = 24
sys.setrecursionlimit(50000)


def read(path):
    return json.loads(path.read_text(encoding="utf8"))


def wire(x):
    return json.dumps(x, sort_keys=True, ensure_ascii=False, separators=(",", ":"))


def sha(b):
    return hashlib.sha256(b).hexdigest()


def require(ok, error):
    if not ok:
        raise ValueError(error)


def emit(name, src, check):
    require(chr(8212) not in src, name)
    target = DST / name
    if name.endswith(".lean"):
        require(not re.search(r"\b(?:axiom|sorry|admit|unsafe|native_decide)\b", src), name)
    if target.exists() and target.read_text(encoding="utf8") == src:
        return
    require(not check, f"Stale corpus artifact {name}")
    target.write_text(src, encoding="utf8", newline="\n")


def tree(text):
    """Parse the reasoner's closed grammar. Never interpolate untrusted code."""
    tokens = iter(re.findall(r"\.[a-z]+|\d+", text))
    def expr():
        tok = next(tokens)
        if tok == ".atom":
            return (tok, int(next(tokens)))
        if tok in (".tt", ".ff"):
            return (tok,)
        if tok == ".neg":
            return (tok, expr())
        require(tok in (".and", ".or", ".imp"), tok)
        return (tok, expr(), expr())
    result = expr()
    require(next(tokens, None) is None, "Trailing data")
    return result


def encode(t):
    if t[0] == ".atom":
        return t[1] << 1
    if t[0] == ".tt":
        return 7
    if t[0] == ".ff":
        return 15
    a = encode(t[1])
    if t[0] == ".neg":
        return ((a + 2) << 3) | 7
    b = encode(t[2])
    w = a.bit_length()
    require(w < 1048576, "Formula length field overflow")
    return (((b << w) | a) << 23) | (w << 3) | {".and": 1, ".or": 3, ".imp": 5}[t[0]]


def literal(n):
    if n.bit_length() < 12000:
        return hex(n)
    w = n.bit_length() // 2
    return f"(joinBits {w} {literal(n >> w)} {literal(n % (1 << w))})"


def number(s):
    # No global change to Python's decimal input limit.
    x = 0
    for i in range(0, len(s), 1000):
        v = s[i:i+1000]
        x = x * (10 ** len(v)) + int(v)
    return x


def unpacked(t):
    if t[0] == ".atom":
        return f"(.atom {t[1]})"
    if len(t) == 1:
        return t[0]
    return "(" + t[0] + " " + " ".join(map(unpacked, t[1:])) + ")"


def forward_proof(terms, goal, prop):
    """Generate only applications of implication and conjunction elimination."""
    known = {}
    def add(t, step):
        if t not in known:
            known[t] = step
            if t[0] == ".and":
                add(t[1], f"(andLeft {step})")
                add(t[2], f"(andRight {step})")
    for i, t in enumerate(terms):
        add(t, f"h{i}")
    while goal not in known:
        n = len(known)
        for t, step in list(known.items()):
            if t[0] == ".imp" and t[1] in known:
                add(t[2], f"(forward {step} {known[t[1]]})")
        require(len(known) > n, "Unproved large entailment")
    lines = ["by", "  apply PForm.entails_complete", "  intro v h"]
    for i, t in enumerate(terms):
        lines.append(f"  have h{i} := h {unpacked(t)} (by simp [{prop}])")
    return "\n".join(lines + ["  exact " + known[goal]])


def block_code(key, model, report, directory, reuse=None):
    ns = "B" + key.replace("-", "_")
    fs = model["premises"]
    require(len(fs) == len(report["premises"]) and report["model_checked"] and report["consistent"], key)
    mask = literal(number(model["mask"]))
    chunks = []
    code = ["namespace " + ns]
    for i in range(0, len(fs), 64):
        name = f"chunk{i//64}"
        chunks.append(name)
        terms = ["packed " + literal(encode(tree(s))) for s in fs[i:i+64]]
        code.append(f"def {name} : List F := [\n  " + ",\n  ".join(terms) + "]")
    code += ["def forms : List F := [" + ", ".join(chunks) + "].flatten",
             "def mask : Nat := " + mask,
             "theorem has_model : ∃ v : Nat → Bool, ∀ f ∈ forms, PForm.eval v f = true := by",
             "  have h : forms.all (PForm.eval mask.testBit) = true := by decide +kernel",
             "  exact ⟨mask.testBit, List.all_eq_true.mp h⟩"]
    if reuse is not None:
        # The reference experiment already proved this exact model.
        # Preserve an individual entry and replay its grounding again.
        code = ["namespace " + ns, f"def forms := {reuse}.grounding",
                "theorem has_model : ∃ v : Nat → Bool, ∀ f ∈ forms, PForm.eval v f = true :=",
                f"  {reuse}.has_model"]
    facts = []
    for i, (item, f) in enumerate(zip(model["forced"], report["derived"], strict=True), 1):
        indices = item["indices"]
        require(indices and all(type(x) is int and 0 <= x < len(fs) for x in indices), key)
        require([report["premises"][x]["label"] for x in indices] == [x["label"] for x in f["support"]], key)
        terms = [tree(fs[x]) for x in indices]
        goal = tree(item["goal"])
        prop = f"support{i}"
        proof = "by decide +kernel" if f["atoms"] <= 10 else forward_proof(terms, goal, prop)
        code += [f"def {prop} : List F := [" + ", ".join(map(unpacked, terms)) + "]",
                 f"def goal{i} : F := {unpacked(goal)}",
                 f"theorem forced_{i} : PForm.entails {prop} goal{i} = true := {proof}",
                 f"theorem forced_{i}_meaning (v : Nat → Bool) (h : ∀ f ∈ {prop}, PForm.eval v f = true) : PForm.eval v goal{i} = true := PForm.entails_sound forced_{i} v h"]
        facts.append(f"⟨{indices}, {prop}, goal{i}, forced_{i}_meaning⟩")
    # Positive discourse steps have their own restricted, renumbered problems.
    raw = (directory / "Certificates.lean").read_text(encoding="utf8")
    steps = []
    for i, s in enumerate(report["steps"], 1):
        if s["finding"]["holds"]:
            match = re.search(rf"theorem step_{i} :\n    PForm\.entails \((\[.*\]) : List \(PForm Nat\)\) (.*) = true := by decide", raw)
            require(match, f"Uncertified step {key} {i}")
            a, b = match.groups()
            require(re.fullmatch(r"(?:[0-9 ()\[\],]|\.(?:atom|tt|ff|neg|and|or|imp))+", a+b), key)
            code.append(f"theorem step_{i} : PForm.entails ({a} : List F) {b} = true := by decide +kernel")
            steps.append(f"{NS}.{ns}.step_{i}")
    code += [f'def entry : Block := ⟨"{key}", forms, ``has_model, has_model, [' + ", ".join(facts) + "]⟩",
             f"end {ns}", ""]
    return ns, "\n".join(code), steps

AGENCY = "chapter5_agency_hardening_and_grace"
KERNEL = DDF.parents[1] / "kernel/conclusions.json"


def agency_evidence():
    runpy.run_path(str(TL / "pipeline/build_agency_overlay.py"))["build"](check=True)
    directory = OUT / "overlay/ch5"
    manifest = read(directory / "overlay_manifest.json")
    bundle = TL / "overlays" / (AGENCY + ".json")
    require(manifest["kernel_checked"] and manifest["catalog_id"] == AGENCY
            and manifest["input_sha256"] == sha(bundle.read_bytes())
            and manifest["exe_sha256"] == sha((TL / "lean/.lake/build/bin/textlogic.exe").read_bytes())
            and manifest["rules_sha256"] == read(OUT / "coverage.json")["rules_sha256"]
            and all(sha((directory / name).read_bytes()) == digest
                    for name, digest in manifest["artifacts"].items()), "Stale agency experiment")
    query = read(OUT / "dianoigo.json")
    require(query["query"] == read(TL / "overlays/dianoigo_query.json"), "Stale lexical control")
    results = query["measurements"]
    require(results["grc"]["matches"]["ordered"] == query["query"]["expectedNT"]
            and results["grc"]["matches"]["contiguous"] == ["LUK 24:45", "ACT 16:14"]
            and results["lxx"]["counts"]["ordered"] == 34, "Lexical control drift")
    doc = read(bundle)
    grid = {(a,b) for a in ("Law","Struggle","Voice") for b in ("Short","Long")}
    require(grid <= {tuple(p["selected"]) for p in doc["profiles"]}, "Incomplete speaker and ending grid")
    return directory, doc, query


def verified_dossiers(check, inventory):
    gen = runpy.run_path(str(TL / "pipeline/build_dossier_overlays.py"))
    manifest = gen["build"](check=True, workers=2, run=False, inventory=inventory)
    declarations = ["import DDF.Kernel.TextLogic.Snapshot", "namespace " + NS, "open TextLogic.Overlay",
                    "set_option maxHeartbeats 8000000", "set_option maxRecDepth 16384",
                    "set_option synthInstance.maxSize 5000"]
    # Share proofs by the complete finite problem, projected profiles AND answers.
    # Names are bound later, separately for every claim, by the Lean checker.
    signatures = {}
    dossiers = []
    location, catalog, query = agency_evidence()
    names = []
    for d in manifest["dossiers"] + [dict(id=AGENCY, unknown=[])]:
        did = d["id"]
        bundle = catalog if did == AGENCY else read(gen["BASE"] / (did + ".json"))
        directory = location if did == AGENCY else gen["OUT"] / did
        r = read(directory / "overlay_report.json")
        require(r["profiles"] == bundle["profiles"] and not d["unknown"], did)
        src = (directory / "OverlayCertificates.lean").read_text(encoding="utf8")
        rows = []
        for i, q in enumerate(r["claims"]):
            part = re.search(rf"^def p{i} : Problem .*?^theorem invariant{i} : .*?$", src, re.S | re.M)
            require(part and q["complete"], did)
            fragment = part.group()
            require(re.fullmatch(r"[\s0-9a-zA-Z.,⟨⟩_=:\[\]()]+", fragment), did)
            require(all(re.fullmatch(r"(?:p\d+|profiles\d+|answer\d+|verified\d+|invariant\d+|def|theorem|decide|by|"
                                     r"ClaimClassification|Overlay|TextLogic|Problem|Bits|Results|List|Option|solve|"
                                     r"profileInvariant|true|false|some|none|rawEntailed|minimalSupport|"
                                     r"refuted|underdetermined|conditionallyEntailed|globallyNecessary)", tok)
                        for tok in re.findall(r"[A-Za-z_]\w*", fragment)), did)
            normalized = re.sub(rf"\b(p|profiles|answer|verified|invariant){i}\b", r"\1", fragment)
            if normalized not in signatures:
                n = len(signatures)
                signatures[normalized] = n
                declarations += [f"namespace T{n}", normalized,
                                 f'def bind (id : String) (tags : List String) : Certified := ⟨id,tags,p,profiles,'
                                 f'answer,{str(q["profileInvariant"]).lower()},verified,invariant⟩', f"end T{n}"]
            k = signatures[normalized]
            if did == AGENCY:
                name = q["id"]
                require(re.fullmatch("[a-z][a-z0-9_]*", name) and
                        all(re.fullmatch("[A-Za-z0-9_]+", t) for t in q["tagOrder"]), name)
                names.append(name)
                declarations.append(f'def {name} := T{k}.bind "{name}" {json.dumps(q["tagOrder"])}')
            fields = ("id", "tagOrder", "problem", "minimalSupports", "minimalHittingSets", "profileInvariant",
                      "globallyNecessary", "dependencies")
            rows.append(dict({field: q[field] for field in fields}, proof=k,
                             profiles=[{a: p[a] for a in ("classification", "profile", "counterexample",
                                       "confirmingWorld", "hittingSets")} for p in q["profiles"]]))
        dossiers.append(dict(id=did, bundle=bundle, runHash=r["runHash"], claims=rows))
    agency = dict(dossiers.pop(), allusion=query)
    declarations += ["def agencyCertified : List Certified := [" + ", ".join(names) + "]"]
    declarations += ["def trials : Array (String → List String → Certified) := #[" +
                     ", ".join(f"T{k}.bind" for k in signatures.values()) + "]", "end " + NS, ""]
    emit("Trials.lean", "\n".join(declarations), check)
    return dossiers, dict(manifest["totals"], sharedProofs=len(signatures)), agency


def sync(check=False, inventory=KERNEL):
    smt = runpy.run_path(str(TL / "pipeline/export_ddf_bridge.py"))["check_smt"]
    missing = runpy.run_path(str(TL / "pipeline/check_smt.py"))["missing_goals"]
    registry_path = TL / "pipeline/all_ddf_scripture_sources.tsv"
    table = [s.split("\t") for s in registry_path.read_text(encoding="utf8").splitlines() if not s.startswith("#")]
    data = read(FULL / "summary.json")
    sources = data["sources"]
    document = read(inventory)
    records = [x for x in document["sources"] if x["kind"] == "Scripture"]
    require(len(sources) == len(records) == len({s["id"] for s in sources}) == 861, "Source count")
    wanted = {}
    for src, reg, rec in zip(sources, table, records, strict=True):
        n, sid, title, spans, omitted, gaps = reg
        require(sid == src["id"] == rec["id"] and title == src["title"] and
                (",".join(src["omitted"]) or "-") == omitted and (",".join(src["gaps"]) or "-") == gaps, sid)
        src.update(sourceTitle=rec["title"], passage=rec["payload"]["passage"],
                   readingIds=[r["readingId"] for r in document["readings"] if r["sourceId"] == sid],
                   dossiers=[p["dossierId"] for p in document["philology"] if sid in p["sourceIds"]],
                   status="variantOmitted" if src["omitted"] else "mapped")
        if src["omitted"]:
            src.update(comparisonEdition="MorphGNT SBLGNT", witnessNotes=rec["payload"]["witnesses"],
                       evidence="Registry comparison. MACULA coverage is reported independently.",
                       distinctions=["K.HIS.030", "K.HIS.046"])
        # The registry's Mark 7 notes discuss separate variants. Do not
        # misapply its P45 observation at 7:8 to the gap at 7:16.
        if "MRK 7:16" in src["omitted"]:
            src["witnessNotes"] = [dict(editionOrManuscript="Sinaiticus (01) and Vaticanus (03)",
                variantNote="Both omit the saying numbered 7:16 in the longer tradition.",
                stability="Compare the separate parallel at 4:9.",
                reference="https://www.bibliaplus.org/en/commentaries/236/cambridge-greek-testament-for-schools-and-colleges-commentary/mark/7/16")]
        for name, part in zip(src["blocks"], spans.split(";"), strict=True):
            file, ranges = part.split("|")
            book, refs = ranges.split(" ")
            require(name not in wanted and re.fullmatch(r"[0-9]{4}-[0-9]+", name), sid)
            wanted[name] = (file, [book + " " + r for r in refs.split(",")])
    require(list(wanted) == [x["name"] for x in data["runs"]], "Block coverage")
    exe = sha((TL / "lean/.lake/build/bin/textlogic.exe").read_bytes())
    grammar = read(OUT / "coverage.json")["rules_sha256"]
    filehash = {}
    blocks = []
    shards = [[] for _ in range(COUNT)]
    # Avoid duplicating a very large model checked by the original bundle.
    reference = OUT / "reason/ddf"
    shared = {r["sha256"]["model.json"]:r for r in read(reference/"summary.json")
              if r["premises"] > 4096}
    for run in data["runs"]:
        key = run["name"]
        d = FULL / key
        k = run["key"]
        require(k["grammar"] == grammar and k["exe"] == exe and run["status"] == "read"
                and (k["file"], k["refs"]) == wanted[key] and read(d/"run.json") == run, key)
        file = k["file"]
        if file not in filehash:
            filehash[file] = sha((TL / "corpus" / file).read_bytes())
        require(k["corpus"] == filehash[file] and all(sha((d/f).read_bytes()) == h
                for f, h in run["hashes"].items()), "Stale " + key)
        r = read(d / "report.json")
        results = smt(d, r, missing(d, read(d/"exports.json"))) if r["derived"] else smt(d, r)
        match = shared.get(run["hashes"]["model.json"])
        reuse = None
        if match:
            require((d/"model.json").read_bytes() == (reference/match["dir"]/"model.json").read_bytes(), key)
            reuse = f"TextLogic.DDFCertificates.P{match['number']:02d}"
        ns, code, steps = block_code(key, read(d / "model.json"), r, d, reuse)
        shards[(int(key.split("-")[0])-1) % COUNT].append((ns, code))
        raw = [{a: x[a] for a in ("refs","text","account","rules","skipped","free_vars")} for x in r["sentences"]]
        facts = []
        for i, f in enumerate(r["derived"], 1):
            facts.append(dict(statement=f["statement"], support=[x["label"] for x in f["support"]],
                              choices=f["choices"], checked=f["choices_checked"], theorem=f"{NS}.{ns}.forced_{i}_meaning"))
        blocks.append(dict(id=key, file=file, ranges=k["refs"], modelTheorem=f"{NS}.{ns}.has_model",
                     corpusHash=k["corpus"], reportHash=run["hashes"]["report.json"], accounts=r["accounts"],
                     raw=raw, forced=facts, steps=steps, z3=results["queries"], skipped=run["skipped"],
                     figuresKeptApart=len(r["kept_apart"])))
    for n, group in enumerate(shards):
        # Four chains also bound the number of shard builds in flight.
        parent = "Schema" if n < 4 else f"Part{n-4:02d}"
        parts = [f"import DDF.Kernel.TextLogic.Corpus.{parent}", "namespace " + NS, "open TextLogic",
                 "set_option maxHeartbeats 20000000", "set_option maxRecDepth 100000",
                 *[c for _, c in group],
                 f"def part{n} : List Block := [" + ", ".join(ns+".entry" for ns,_ in group) + "]",
                 "end " + NS, ""]
        if any("TextLogic.DDFCertificates." in code for _,code in group):
            parts.insert(0,"import DDF.Kernel.TextLogic.Passages")
        emit(f"Part{n:02d}.lean", "\n".join(parts), check)
    ds, totals, agency = verified_dossiers(check, inventory)
    full = dict(grammarHash=grammar, sources=sources, blocks=blocks, agency=agency, dossiers=ds, overlayTotals=totals,
                registrySha256=sha(registry_path.read_text(encoding="utf8").encode()),
                sourceTotals=dict(sources=len(sources), blocks=len(blocks), variantOmitted=sum(bool(s["omitted"]) for s in sources),
                    skipped=sum(x["skipped"] for x in blocks), sentences=sum(len(x["raw"]) for x in blocks),
                    z3=sum(len(x["z3"]) for x in blocks), models=len(blocks), steps=sum(len(x["steps"]) for x in blocks),
                    forced=sum(len(x["forced"]) for x in blocks)))
    text = wire(full) + "\n"
    emit("full.json", text, check)
    lines = [f"import DDF.Kernel.TextLogic.Corpus.Part{n:02d}" for n in range(COUNT-4,COUNT)]
    lines += ["import DDF.Kernel.TextLogic.Corpus.Trials", "namespace " + NS,
              "def blocks : List Block := [" + ", ".join(f"part{n}" for n in range(COUNT)) + "].flatten",
              'def payload := include_str "full.json"', f'def fingerprint := "{sha(text.encode())}"', "end " + NS, ""]
    emit("Index.lean", "\n".join(lines), check)
    print(full["sourceTotals"], totals)


if __name__ == "__main__":
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    parser.add_argument("--workers", type=int, choices=(1, 2), default=2)
    parser.add_argument("--inventory", type=Path, default=KERNEL)
    args = parser.parse_args()
    sync(args.check, args.inventory)
