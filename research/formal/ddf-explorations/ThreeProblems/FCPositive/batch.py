"""Run the exact Poonen tree prover. All generated files stay under .build."""
from __future__ import annotations

import argparse
from collections import defaultdict
import hashlib
import json
import os
from pathlib import Path
import subprocess

ROOT = Path(__file__).resolve().parent
WORK = ROOT / ".build"
EXE = WORK / os.getenv("FC_PROOF", "proof.exe")


def problem(g, w):
    return " ".join(map(str, (len(w), len(g), *g, *w))) + "\n"


def run(g, w, tree, limit, method, replay=False):
    cmd = [str(EXE), "check" if replay else "search", str(tree)]
    if not replay:
        cmd += [str(limit), str(method)]
    proc = subprocess.run(cmd, input=problem(g, w), capture_output=True, text=True)
    out = (proc.stdout + proc.stderr).strip()
    if out.startswith("PASS ") != (proc.returncode == 0):
        raise RuntimeError(f"bad exit status {proc.returncode} with {out!r}")
    return out


def read_cases(path, n=10):
    if path.suffix == ".json":
        for a, w in json.loads(path.read_text()).items():
            if w is None:
                raise ValueError(f"missing weights for masks {a}")
            yield tuple(map(int, a.split())), tuple(w)
    else:
        for line in path.read_text().splitlines():
            if line.startswith("type "):
                yield tuple(map(int, line[5:].strip(",").split(","))), (1,) * n
            elif path.suffix != ".log" and line.strip():
                m, *g = map(int, line.split())
                if m != len(g):
                    raise ValueError(f"bad mask count in {line}")
                yield tuple(g), (1,) * n


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("cases", type=Path)
    ap.add_argument("--n", type=int, default=10)
    ap.add_argument("--limit", type=int, default=10000)
    ap.add_argument("--mode", type=int, default=0)
    ap.add_argument("--ids", type=str, help="comma-separated, one-based case numbers")
    ap.add_argument("--replay", action="store_true")
    ap.add_argument("--skip", action="store_true", help="skip if tree exists")
    ap.add_argument("--reverse", action="store_true")
    args = ap.parse_args()
    if args.skip and args.replay:
        ap.error("replay must inspect every selected tree")
    ids = set(map(int, args.ids.split(","))) if args.ids else None
    rows = list(enumerate(read_cases(args.cases, args.n), 1))
    if ids is not None and not ids.issubset(range(1, len(rows) + 1)):
        raise ValueError("case number out of range")
    if args.reverse:
        rows.reverse()
    count = defaultdict(int)
    for i, (g, w) in rows:
        if ids and i not in ids:
            continue
        name = hashlib.sha256(problem(g, w).encode()).hexdigest()[:24]
        tree = WORK / (name + ".tree")
        if tree.exists() and args.skip:
            count["HAVE"] += 1
            continue
        result = run(g, w, tree, args.limit, args.mode, args.replay)
        print(i, name, result, flush=True)
        count[result.split()[0]] += 1
    print("SUMMARY", dict(count), flush=True)
    if not count or not set(count).issubset({"PASS", "HAVE"}):
        raise SystemExit(1)


if __name__ == "__main__":
    main()

