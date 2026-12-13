"""Export exact integer path certificates for ordinary four-set weight records.

Each input row has n, generator count, masks of the generators, then n weights.
The collector writes only inside the specified research directory. Lean checks
the mathematical data independently of C++ search or Python generation.
"""

import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import sys
from time import monotonic

HERE = Path(__file__).resolve().parent
BASE = HERE.parent
SHARED = BASE / "FCPositive"
sys.dont_write_bytecode = True
sys.path.insert(0, str(SHARED))
from GeneratePacked import lean_tree, numbers, permutation_code


import gzip
import os

def checkout_guard():
    root = Path(__file__).resolve().parents[4]
    if BASE != root / "formal" / "ddf-explorations" / "ThreeProblems":
        raise RuntimeError("Run from the ThreeProblems source tree.")


def job_rows(selector):
    source = BASE / "FCExact"
    if selector == "supplement":
        return (source / "Weights8.txt").read_text(encoding="utf-8-sig").splitlines()
    if selector != "foundation":
        return Path(selector).read_text(encoding="utf-8-sig").splitlines()
    data = gzip.decompress((source / "LiuV1.json.gz").read_bytes())
    if hashlib.sha256(data).hexdigest() != "0e0132fa24ebfefb660454fa4514c1fa0752bd2df5576a83238483a230c143ed":
        raise ValueError("the frozen Liu archive has a different digest")
    weights = {(r["n"], tuple(r["A"])): r["integer_weights"] for r in json.loads(data)
               if r["status"] == "FC"}
    rows = []
    for n, name, size in [(7,"SevenData.lean",344), (8,"EightData.lean",939)]:
        lean = (source / name).read_text(encoding="utf-8-sig")
        field = "def positive : Array (List Nat) := #"
        if lean.count(field) != 1:
            raise ValueError(f"expected one positive array in {name}")
        families, _ = json.JSONDecoder().raw_decode(lean.split(field,1)[1].lstrip())
        if len(families) != size:
            raise ValueError(f"unexpected number of positive records in {name}")
        for fam in families:
            rows.append(" ".join(map(str,[n,len(fam),*fam,*weights[n,tuple(fam)]])))
    return rows


def get_prover(owner, requested):
    if requested is not None:
        return requested.resolve(strict=True)
    build = owner / ".build" / "prover"
    build.mkdir(parents=True, exist_ok=True)
    cpp, header = (SHARED / "proof.cpp"), (SHARED / "FlowTrace.hpp")
    version = hashlib.sha256(cpp.read_bytes()+header.read_bytes()).hexdigest()[:16]
    exe = build / f"proof-{version}.exe"
    if not exe.is_file():
        partial = build / f"proof-{version}-{os.getpid()}.exe"
        env = dict(os.environ, TEMP=str(build), TMP=str(build))
        subprocess.run(["clang++","-std=c++20","-O3",str(cpp),"-o",str(partial)],
                       check=True, cwd=build, env=env)
        if exe.exists():
            partial.unlink()
        else:
            partial.replace(exe)
    return exe

def checked_row(text):
    fields = [int(item) for item in text.split()]
    n, count = fields[:2]
    masks, weights = fields[2:2 + count], fields[2 + count:]
    if not (1 <= n <= 10 and len(masks) == count and count > 0):
        raise ValueError("invalid generator count or dimension")
    if len(set(masks)) != count or any(
        mask < 0 or mask >= 1 << n or mask.bit_count() != 4 for mask in masks
    ):
        raise ValueError("invalid four-element subset mask")
    if len(weights) != n or any(w < 0 for w in weights) or not any(weights):
        raise ValueError("invalid positive weight witness")
    return n, masks, weights


def generate(exe, owner, basename, text, modes, limit, replay):
    n, masks, weights = checked_row(text)
    scratch = owner / ".build" / basename
    scratch.mkdir(parents=True, exist_ok=True)
    started = monotonic()
    candidates = []
    for mode in modes:
        branch = scratch / f"mode{mode}.tree"
        result = subprocess.run([exe, "search", branch, str(limit), str(mode)], input=text,
                                capture_output=True, text=True)
        (scratch / f"mode{mode}.log").write_text(result.stdout + result.stderr, encoding="utf-8")
        if result.returncode == 0 and result.stdout.startswith("PASS "):
            candidates.append((len(branch.read_bytes().splitlines()), mode, branch))
    if not candidates:
        raise RuntimeError(f"{basename}: all search budgets exhausted or weights failed")
    count, mode, branch = min(candidates)
    raw = scratch / "flow.json"
    subprocess.run([exe, "trace", branch, raw], input=text, text=True, check=True,
                   capture_output=True)
    trace = json.loads(raw.read_bytes())
    if trace["n"] != n or trace["family"] != sorted(masks) or trace["weights"] != weights:
        raise ValueError("trace header mismatch")
    if replay:
        from TraceReplay import check
        check(trace)
    group = [permutation_code(p) for p in trace["permutations"]]
    for _, paths in trace["nodes"]:
        expanded = []
        for amount, *arcs in paths:
            if amount <= 0:
                raise ValueError("augmentation amount must be positive")
            while amount:
                piece = min(255, amount)
                expanded.append([piece, *arcs])
                amount -= piece
        paths[:] = expanded
    path_count = sum(len(paths) for _, paths in trace["nodes"])
    hop_count = sum(len(path) - 1 for _, paths in trace["nodes"] for path in paths)
    header = f"""import FCDual.Certificate
import FCPositive.Packed

namespace {owner.name}.{basename}

open ThreeProblems.FCDual.Residual
open FCPositive

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def generators : List Nat := {numbers(masks)}
def weights : List Nat := {numbers(weights)}
def group : List Nat := {numbers(group)}
"""
    proof = f"""
theorem positive :
    ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension
      (ThreeProblems.FCDual.maskFamily {n} generators) :=
  forces (w := weights) (group := group) (tr := tree) (by decide +kernel)

#print axioms positive

end {owner.name}.{basename}
"""
    source = owner / (basename + ".lean")
    source.write_text(header + "\n" + lean_tree(iter(trace["nodes"]), n) + "\n" + proof,
                      encoding="utf-8")
    return dict(name=basename, mode=mode, nodes=count, paths=path_count, hops=hop_count,
                bytes=source.stat().st_size, seconds=round(monotonic() - started, 3),
                sha256=hashlib.sha256(source.read_bytes()).hexdigest())


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("jobs", help="foundation, supplement, or a weight-record file")
    p.add_argument("--owner", default=HERE.name, help="single directory below ThreeProblems")
    p.add_argument("--exe", type=Path, help="optional precompiled native trace prover")
    p.add_argument("--first", type=int, default=1, help="one-based first input row")
    p.add_argument("--last", type=int, help="one-based last input row (inclusive)")
    p.add_argument("--offset", type=int, default=0, help="offset for globally numbered modules")
    p.add_argument("--prefix", default="WeightCase")
    p.add_argument("--modes", type=int, nargs="+", default=[4])
    p.add_argument("--limit", type=int, default=1000000)
    p.add_argument("--replay", action="store_true", help="check each trace independently in Python")
    args = p.parse_args()
    if not all(s.isascii() and s.isidentifier() for s in (args.owner, args.prefix)):
        p.error("owner and prefix must be ASCII identifiers")
    owner = BASE / args.owner
    if not owner.is_dir() or owner.resolve() != owner:
        p.error("owner directory is missing")
    checkout_guard()
    exe = get_prover(owner, args.exe)
    rows = job_rows(args.jobs)
    last = len(rows) if args.last is None else args.last
    if not 1 <= args.first <= last <= len(rows) or args.offset + args.first < 1:
        p.error("invalid row range")
    for i in range(args.first, last + 1):
        name = f"{args.prefix}{args.offset + i:04d}"
        result = generate(exe, owner, name, rows[i-1], args.modes, args.limit, args.replay)
        print(json.dumps(result), flush=True)


if __name__ == "__main__":
    main()

