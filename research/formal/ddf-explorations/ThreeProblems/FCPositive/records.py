"""Package, replay, or regenerate exact flow trees on four-set systems.

A bundle is a gzipped JSON list. Each record contains n, masks, weights and
tree. The tree is the full preorder token stream described in proof.cpp.
Regeneration runs the deterministic search using only the masks and weights
as mathematical inputs, then compares every token with the stored proof.
"""
from __future__ import annotations

import argparse
import gzip
import hashlib
import json
from pathlib import Path
import tempfile

from batch import WORK, problem, read_cases, run


def validate(record):
    if set(record) != {"n", "masks", "weights", "tree"}:
        raise ValueError("unexpected certificate fields")
    n = record["n"]
    if type(n) is not int or not 1 <= n <= 10:
        raise ValueError("bad dimension")
    masks, weights, tree = (record[k] for k in ("masks", "weights", "tree"))
    if not all(type(v) is list and v and all(type(x) is int for x in v)
               for v in (masks, weights, tree)):
        raise ValueError("empty or nonintegral field")
    if len(set(masks)) != len(masks) or any(
            x < 0 or x >= 1 << n or x.bit_count() != 4 for x in masks):
        raise ValueError("invalid four-set masks")
    if len(weights) != n or min(weights) < 0 or max(weights) > 100000 or not sum(weights):
        raise ValueError("invalid weights")
    if any(t < 0 or t > 1 << n for t in tree):
        raise ValueError("invalid tree token")
    return tuple(sorted(masks))


def dump(path, cases):
    rows = []
    seen = set()
    for g, w, tree in cases:
        if tree is None:
            tag = hashlib.sha256(problem(g, w).encode()).hexdigest()[:24]
            tree = WORK / (tag + ".tree")
        obj = {"n": len(w), "masks": list(g), "weights": list(w),
               "tree": list(map(int, tree.read_text().split()))}
        key = validate(obj)
        if key in seen:
            raise ValueError("repeated family")
        seen.add(key)
        rows.append(obj)
    if not rows:
        raise ValueError("empty bundle")
    data = json.dumps(rows, separators=(",", ":")).encode()
    path.write_bytes(gzip.compress(data, compresslevel=9, mtime=0))
    print(f"PACKED {len(rows)} records, {sum(len(r['tree']) for r in rows)} nodes")


def replay(path, expected, regenerate=False):
    rows = json.loads(gzip.decompress(path.read_bytes()))
    if not isinstance(rows, list) or not rows:
        raise ValueError("empty or invalid bundle")
    seen = set()
    total = 0
    WORK.mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory(dir=WORK) as temp:
        tree = Path(temp) / "replay.tree"
        for i, obj in enumerate(rows, 1):
            key = validate(obj)
            if key in seen:
                raise ValueError("repeated family")
            seen.add(key)
            tokens = obj["tree"]
            if regenerate:
                result = run(obj["masks"], obj["weights"], tree, len(tokens), 0)
                if result.startswith("PASS ") and list(map(int, tree.read_text().split())) != tokens:
                    raise ValueError(f"regeneration differs at record {i}")
            else:
                tree.write_text("\n".join(map(str, tokens)) + "\n")
                result = run(obj["masks"], obj["weights"], tree, None, None, replay=True)
            print(i, result, flush=True)
            if not result.startswith(f"PASS nodes {len(tokens)} "):
                raise ValueError(f"failed record {i}")
            total += len(tokens)
    if expected:
        want = {tuple(sorted(g)) for file in expected for g, _ in read_cases(file)}
        if seen != want:
            raise ValueError(f"missing {len(want - seen)}, extra {len(seen - want)}")
    label = "REGENERATED" if regenerate else "VERIFIED"
    print(f"{label} {len(rows)} records, {total} nodes")


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("action", choices=("pack", "replay", "regenerate"))
    ap.add_argument("bundle", type=Path)
    ap.add_argument("inputs", type=Path, nargs="*", help="case files for packing or coverage")
    args = ap.parse_args()
    if args.action == "pack":
        dump(args.bundle, ((g, w, None) for path in args.inputs for g, w in read_cases(path)))
    else:
        replay(args.bundle, args.inputs, args.action == "regenerate")


if __name__ == "__main__":
    main()

