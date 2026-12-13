"""Run `textlogic reason` over a list of passages and gather what came out.

The list is a tab-separated file: number, an id of the caller's choosing,
corpus file (relative to the corpus directory), verses, label. Lines that
start with `#` are comments. For each passage the program writes its report,
the problems for outside provers and the Lean theorem file to
`<out>/<number>-<verses>/`, and this script writes `<out>/summary.json` and
prints one line per passage. The summary also holds, for each passage, the
seconds it took, how many statements were kept apart as not meant literally,
what was found for each marked step that does not go through, and for each
forced conclusion the figures of speech noted on it and how it fares under
the other answers to the reading choices of its sentences.

  python -I pipeline/run_passages.py --list pipeline/ddf_passages.tsv \
      --corpus corpus --exe lean/.lake/build/bin/textlogic.exe --out out/reason/ddf

Then, to have Z3 answer the same questions and the Lean kernel check the theorems:

  .venv\\Scripts\\python.exe -I pipeline/check_smt.py (Get-ChildItem out/reason/ddf -Directory)
  (in lean/)  lake env lean ../out/reason/ddf/<passage>/Certificates.lean
"""

from __future__ import annotations

import argparse
import os
from concurrent.futures import ThreadPoolExecutor
import json
import hashlib
import re
import subprocess
import sys
import time
from collections import Counter
from pathlib import Path


def digest(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def run_registry(args, rules, exe_hash):
    """Each disconnected block has its own context and solver environment."""
    entries, tasks, hashes = [], [], {}
    for line in args.list.read_text(encoding="utf8").splitlines():
        if not line or line.startswith("#"):
            continue
        n, sid, title, spans, omitted, gaps = line.split("\t")
        blocks = []
        for i, span in enumerate(spans.split(";")):
            file, refs = span.split("|")
            if file not in hashes:
                hashes[file] = digest(args.corpus / file)
            code, ranges = refs.split(" ")
            name = f"{int(n):04d}-{i+1}"
            blocks.append(name)
            tasks.append((name, file, [code+" "+x for x in ranges.split(",")]))
        entries.append(dict(number=int(n), id=sid, title=title, blocks=blocks,
                            omitted=[] if omitted=="-" else omitted.split(","),
                            gaps=[] if gaps=="-" else gaps.split(",")))
    if len({e["id"] for e in entries}) != len(entries) or len(set(t[0] for t in tasks)) != len(tasks):
        raise ValueError("Duplicate source or block ID")

    def run(task):
        name,file,refs = task
        dest = args.out / name
        target = dest / "run.json"
        key = dict(file=file, refs=refs, grammar=rules, exe=exe_hash, corpus=hashes[file])
        if args.resume and target.exists():
            old = json.loads(target.read_text(encoding="utf8"))
            if old["key"] == key and old["status"] == "read" and all(
                    (dest/f).exists() and digest(dest/f)==v for f,v in old["hashes"].items()):
                return old
        dest.mkdir(parents=True,exist_ok=True)
        cmd = [args.exe,"reason",args.corpus/file,*refs,"--out",dest, "--workers", "2"]
        result = dict(key=key, name=name)
        start = time.time_ns()
        try:
            proc = subprocess.run(cmd, capture_output=True, timeout=args.timeout,
                                  env=dict(os.environ, LEAN_NUM_THREADS="1"))
            files = ["report.json","Certificates.lean","model.json","exports.json"]
            if proc.returncode or any(not (dest/f).exists() or (dest/f).stat().st_mtime_ns < start for f in files):
                result.update(status="error",error=proc.stderr.decode("utf8","replace")[:400],code=proc.returncode)
            else:
                doc = json.loads((dest/"report.json").read_text(encoding="utf8"))
                seen = {v for s in doc["sentences"] for v in s["refs"]}
                required = set()
                for ref in refs:
                    ch,vs=ref.split(":")
                    a,_,b=vs.partition("-")
                    required.update(ch+":"+str(i) for i in range(int(a),int(b or a)+1))
                result.update(status="read" if required<=seen else "incomplete",missing=sorted(required-seen),
                              hashes={f:digest(dest/f) for f in files},consistent=doc["consistent"],
                              sentences=len(doc["sentences"]), forced=len(doc["derived"]),
                              skipped=sum(len(s["skipped"]) for s in doc["sentences"]))
        except subprocess.TimeoutExpired:
            result.update(status="budgetExceeded",timeout=args.timeout)
        target.write_text(json.dumps(result,ensure_ascii=False),encoding="utf8")
        print(name,result["status"],result.get("forced"),result.get("consistent"),flush=True)
        return result

    with ThreadPoolExecutor(max_workers=args.workers) as pool:
        runs = list(pool.map(run,tasks))
    (args.out/"summary.json").write_text(json.dumps(dict(sources=entries,runs=runs),ensure_ascii=False),encoding="utf8")
    print(len(entries),Counter(x["status"] for x in runs))
    return int(any(x["status"] not in {"read","budgetExceeded"} for x in runs))


def main() -> int:
    sys.stdout.reconfigure(encoding="utf-8")
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--list", type=Path, required=True)
    ap.add_argument("--corpus", type=Path, required=True)
    ap.add_argument("--exe", type=Path, required=True)
    ap.add_argument("--out", type=Path, required=True)
    ap.add_argument("--trust", action="append", default=[], help="passed on to `textlogic reason`")
    ap.add_argument("--literal", action="store_true", help="passed on to `textlogic reason`")
    ap.add_argument("--workers",type=int,choices=range(1,3),default=2)
    ap.add_argument("--timeout",type=int,default=180)
    ap.add_argument("--resume",action="store_true")
    args = ap.parse_args()
    if args.timeout < 1:
        ap.error("positive timeout required")

    args.out.mkdir(parents=True, exist_ok=True)
    summary = []
    # Use the coverage belonging to this output tree. A custom run can
    # still be explored without it, but cannot be exported as a DDF run.
    coverage = args.out.parent.parent / "coverage.json"
    rules = json.loads(coverage.read_text(encoding="utf-8")).get("rules_sha256") if coverage.exists() else None
    exe_hash = digest(args.exe)
    if args.list.read_text(encoding="utf8").startswith("#number\tid\tpassage\tblocks"):
        if args.trust or args.literal or not rules:
            ap.error("Registry needs stamped default grammar")
        return run_registry(args,rules,exe_hash)
    seen = set()
    source_hashes = {}
    work = []
    for line in args.list.read_text(encoding="utf-8").splitlines():
        if not line.strip() or line.startswith("#"):
            continue
        number, ident, file, verses, label = (line.split("\t") + [""] * 5)[:5]
        name = f"{int(number):02d}-" + re.sub(r"[^A-Za-z0-9]+", "-", verses).strip("-")
        target = args.out / name
        if int(number) in seen:
            raise ValueError(f"Repeated number {number}")
        seen.add(int(number))
        if file not in source_hashes:
            source_hashes[file] = digest(args.corpus / file)
        work.append((number, ident, file, verses, label, name, target))

    def run_legacy(task):
        number, ident, file, verses, label, name, target = task
        started_ns = time.time_ns()
        cmd = [str(args.exe), "reason", str(args.corpus / file), verses, "--out", str(target), "--workers", "2"]
        for t in args.trust:
            cmd += ["--trust", t]
        if args.literal:
            cmd.append("--literal")
        started = time.perf_counter()
        try:
            done = subprocess.run(cmd, capture_output=True, text=True, encoding="utf-8", timeout=args.timeout,
                                  env=dict(os.environ, LEAN_NUM_THREADS="1"))
        except subprocess.TimeoutExpired:
            return dict(number=int(number),id=ident,verses=verses,error="budgetExceeded")
        row = {"number": int(number), "id": ident, "verses": verses, "label": label, "dir": name,
               "seconds": round(time.perf_counter() - started, 1)}
        artifacts = ["report.json", "Certificates.lean", "exports.json", "model.json"]
        if done.returncode != 0 or any(not (target / f).is_file() or
                                       (target / f).stat().st_mtime_ns < started_ns for f in artifacts):
            row["error"] = (done.stderr or done.stdout).strip()[:300] or "Missing or stale result"
            print(f"{number:>3} {verses:16} FAILED  {row['error'][:100]}")
            return row
        report = json.loads((target / "report.json").read_text(encoding="utf-8"))
        cert = (target / "Certificates.lean").read_text(encoding="utf-8")
        steps = report["steps"]
        failed = [s for s in steps if not s["finding"]["holds"]]
        row.update({
            "file": file, "rules_sha256": rules, "exe_sha256": exe_hash,
            "corpus_sha256": source_hashes[file], "trust": args.trust, "literal": args.literal,
            "sha256": {f: digest(target / f) for f in artifacts},
            "kept_apart": len(report.get("kept_apart", [])),
            "step_gaps": [{"step": s["label"], "kinds": [g["kind"] for g in s.get("gaps", [])]} for s in failed],
            "forced_detail": [{
                "statement": f["statement"],
                "figure_notes": f.get("figure_notes", []),
                "other_readings_tried": len(f.get("choices", [])),
                "does_not_stand_under": [c["kind"] + "@" + c["anchor"] + "=" + c["other"]
                                         for c in f.get("choices", []) if not c["stands"]],
            } for f in report["derived"]],
            "sentences": len(report["sentences"]),
            "premises": len(report["premises"]),
            "accounts": report["accounts"],
            "consistent": report["consistent"],
            "model_checked": report["model_checked"],
            "forced": [f["statement"] for f in report["derived"]],
            "steps_marked": len(steps),
            "steps_that_go_through": sum(1 for s in steps if s["finding"]["holds"]),
            "kernel_theorems": len(re.findall(r"^theorem \w+ :$", cert, flags=re.M)),
        })
        print(f"{number:>3} {verses:16} sentences {row['sentences']:3}  accounts {len(row['accounts']):2}  "
              f"{'holds together' if row['consistent'] else 'CONFLICT      '}  forced {len(row['forced']):2}  "
              f"steps {row['steps_that_go_through']}/{row['steps_marked']}  theorems {row['kernel_theorems']:2}  "
              f"apart {row['kept_apart']:2}  {row['seconds']:6.1f}s  {label}")
        return row

    with ThreadPoolExecutor(max_workers=args.workers) as pool:
        summary = list(pool.map(run_legacy, work))
    good = [r for r in summary if "error" not in r]
    gaps = Counter(k for r in good for s in r["step_gaps"] for k in s["kinds"])
    forced = [f for r in good for f in r["forced_detail"]]
    print(f"passages {len(summary)}, failed {len(summary) - len(good)}, "
          f"hold together {sum(1 for r in good if r['consistent'])}, forced {len(forced)}, "
          f"steps {sum(r['steps_that_go_through'] for r in good)}/{sum(r['steps_marked'] for r in good)}, "
          f"statements kept apart {sum(r['kept_apart'] for r in good)}")
    print("what was found for the steps that do not go through: "
          + (", ".join(f"{k} {n}" for k, n in sorted(gaps.items())) or "nothing"))
    print(f"forced conclusions with a figure of speech noted: {sum(1 for f in forced if f['figure_notes'])}; "
          f"that do not stand under some other reading: {sum(1 for f in forced if f['does_not_stand_under'])}; "
          f"other readings tried: {sum(f['other_readings_tried'] for f in forced)}")
    (args.out / "summary.json").write_text(json.dumps(summary, ensure_ascii=False, indent=1) + "\n", encoding="utf-8")
    print(f"written to {args.out / 'summary.json'}")
    return int(not good or len(good) != len(summary))


if __name__ == "__main__":
    raise SystemExit(main())
