"""Ask an outside prover (Z3) the questions `textlogic reason --out <dir>` wrote.

The Lean side answers each question by grounding and search, and confirms
small answers with a procedure proved correct. This script puts the same
questions, with their quantifiers intact, to Z3 and compares:

  expect "sat"        the premises can hold together
  expect "unsat"      the conclusion follows (its denial cannot hold with the premises)
  expect "not-unsat"  the Lean side did not find that the conclusion follows

Outcomes per question:

  agree        Z3 gives the same verdict
  open         Z3 answers "unknown" (first-order logic is not decidable, so
               this is allowed and proves nothing either way)
  stronger     the Lean side did not find it, Z3 proves it: the quantifiers
               carry more than the grounding does; the premises used are listed
  DISAGREE     the two verdicts contradict; one side has a defect

Run with the Python of the virtual environment that holds z3-solver:

  .venv\\Scripts\\python.exe -I pipeline\\check_smt.py out\\reason\\1co15
"""

from __future__ import annotations

import argparse
from concurrent.futures import ProcessPoolExecutor
import json
import hashlib
import time
import re
import sys
from pathlib import Path

NAMED = re.compile(r":named ([A-Za-z0-9_]+)\)\)\s*$")


def load(path: Path):
    """Assertions of an SMT-LIB file with their names and notes, in order."""
    names: list[str] = []
    notes: list[str] = []
    last_comment = ""
    for line in path.read_text(encoding="utf-8").splitlines():
        if line.startswith("; "):
            last_comment = line[2:]
        elif line.startswith("(assert"):
            m = NAMED.search(line)
            names.append(m.group(1) if m else f"A{len(names)}")
            notes.append(last_comment)
    return names, notes


def check(path: Path, timeout_ms: int):
    import z3

    names, notes = load(path)
    # With unsat cores switched on, Z3's parser hands back each named assertion
    # as "name implies formula", which any valuation satisfies by making the
    # name false. The option is for the command-line prover; here the names
    # are attached below, so it is taken out before parsing.
    text = path.read_text(encoding="utf-8").replace("(set-option :produce-unsat-cores true)", "")
    assertions = z3.parse_smt2_string(text)
    if len(assertions) != len(names):
        raise SystemExit(f"{path}: {len(assertions)} assertions parsed, {len(names)} named")
    solver = z3.Solver()
    solver.set("timeout", timeout_ms)
    for name, formula in zip(names, assertions):
        solver.assert_and_track(formula, name)
    verdict = str(solver.check())
    core: list[str] = []
    if verdict == "unsat":
        used = {str(c) for c in solver.unsat_core()}
        core = [f"{n}: {t}" for n, t in zip(names, notes) if n in used and n != "GOAL"]
    method = "direct"
    if verdict == "unknown" and "; trusted: *\n" in text and "(declare-fun say (E C) C)" in text:
        # A model of all original assertions plus an identity constraint
        # is also a model of the original problem. Never infer unsat from
        # this restricted search. Preserve the direct solver outcome.
        identity = "(assert (forall ((H E) (C C)) (= (say H C) C)))"
        stronger = z3.parse_smt2_string(text.replace("(check-sat)", identity))
        if len(stronger) == len(assertions) + 1 and all(
                z3.eq(a, b) for a, b in zip(assertions, stronger)):
            retry = z3.Solver()
            retry.set("timeout", timeout_ms)
            retry.add(*stronger)
            if str(retry.check()) == "sat":
                method = "identity-witness"
                verdict = "sat"
    return verdict, core, method


def outcome(expect: str, verdict: str) -> str:
    if verdict == "unknown":
        return "open"
    if expect == "sat":
        return "agree" if verdict == "sat" else "DISAGREE"
    if expect == "unsat":
        return "agree" if verdict == "unsat" else "DISAGREE"
    if expect == "not-unsat":
        return "agree" if verdict == "sat" else "stronger"
    return "DISAGREE"


def missing_goals(d, manifest):
    """Whole temporal links have no FOL predicate with reusable event arguments.
    Check such goals on the exact propositional support, clearly labeled.
    """
    report = json.loads((d / "report.json").read_text(encoding="utf8"))
    existing = {m["file"] for m in manifest}
    extra = []
    for i, finding in enumerate(report["derived"], 1):
        name = f"forced_{i}.smt2"
        if name in existing:
            continue
        if not finding["statement"].removeprefix("NOT ").startswith("["):
            raise ValueError(f"Unexpected missing FOL target {d}/{name}")
        model = json.loads((d / "model.json").read_text(encoding="utf8"))
        query = model["forced"][i-1]
        symbols = set()
        def term(s):
            def atom(m):
                symbols.add("a" + m.group(1))
                return "a" + m.group(1)
            s = re.sub(r"\(\.atom (\d+)\)", atom, s)
            for a,b in [(".tt","true"),(".ff","false"),(".and","and"),(".or","or"),(".neg","not"),(".imp","=>")]:
                s = s.replace(a,b)
            if not re.fullmatch(r"(?:[ ()0-9a]|true|false|and|or|not|=>)+",s):
                raise ValueError("Unexpected PForm")
            return s
        lines = [f"(assert (! {term(model['premises'][j])} :named P{j}))" for j in query["indices"]]
        lines.append(f"(assert (! (not {term(query['goal'])}) :named GOAL))")
        text = "\n".join(["; exact grounded support", *[f"(declare-const {a} Bool)" for a in sorted(symbols)],
                          *lines, "(check-sat)", ""])
        extra.append((dict(file=name, kind="forced", expect="unsat", what=finding["statement"],
                           scope="grounded"), text))
    return extra


def run_one(task):
    sys.stdout.reconfigure(encoding="utf-8")
    import z3
    d, timeout, passage_limit = task
    deadline = time.monotonic() + passage_limit
    worst = 0
    manifest = json.loads((d / "exports.json").read_text(encoding="utf-8"))
    if not manifest:
        raise ValueError(f"Empty SMT test set in {d}")
    for item, text in missing_goals(d, manifest):
        (d / item["file"]).write_text(text, encoding="utf8", newline="\n")
        manifest.append(item)
    results = []
    print(f"{d}  (Z3 {z3.get_version_string()})")
    for item in manifest:
        remaining = int(1000 * (deadline - time.monotonic()))
        if remaining <= 0:
            verdict, core, method = "unknown", [], "passage-timeout"
        else:
            verdict, core, method = check(d / item["file"], min(timeout * 1000, remaining))
        out = outcome(item["expect"], verdict)
        if out != "agree":
            worst = 1
        results.append({**item, "z3": verdict, "outcome": out, "z3_core": core,
                        "z3_version": z3.get_version_string(), "method": method,
                        "direct": verdict if method == "direct" else "unknown",
                        "sha256": hashlib.sha256((d / item["file"]).read_bytes()).hexdigest()})
        print(f"  {out:9} {item['file']:18} expected {item['expect']:9} Z3 {verdict:7} {item['what'][:110]}")
        if method == "identity-witness":
            print("              direct unknown, model with identity speech accounts under universal trust")
        if out == "stronger" or (item["kind"] != "together" and verdict == "unsat"):
            for line in core:
                print(f"              uses {line[:150]}")
    (d / "z3.json").write_text(json.dumps(results, ensure_ascii=False, indent=1) + "\n", encoding="utf-8")
    return worst


def main() -> int:
    sys.stdout.reconfigure(encoding="utf-8")
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("dirs", nargs="+", type=Path, help="directories written by `textlogic reason --out`")
    ap.add_argument("--timeout", type=int, default=20, help="seconds per question (default 20)")
    ap.add_argument("--passage-timeout", type=int, default=180, help="total solver budget per block in seconds")
    ap.add_argument('--workers',type=int,choices=range(1,3),default=2)
    args = ap.parse_args()

    if args.timeout < 1 or args.passage_timeout < 1:
        ap.error("positive timeout required")
    dirs = []
    for path in args.dirs:
        if (path / "summary.json").exists() and not (path / "exports.json").exists():
            summary = json.loads((path / "summary.json").read_text(encoding="utf8"))
            if isinstance(summary,dict):
                dirs.extend(path/x["name"] for x in summary["runs"] if x["status"]=="read")
            else:
                dirs.extend(path/x["dir"] for x in summary if not x.get("error"))
        else:
            dirs.append(path)
    if not dirs or len(set(dirs)) != len(dirs):
        ap.error("expected distinct nonempty solver work list")
    with ProcessPoolExecutor(max_workers=args.workers) as pool:
        return max(pool.map(run_one, ((d, args.timeout, args.passage_timeout) for d in dirs)))



if __name__ == "__main__":
    raise SystemExit(main())
