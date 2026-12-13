"""Build the rank and inverse-rank tables for the five-deck certificate.

Use --verify to recompute the tables from the deposited triangular rows.
With --regenerate or no flags replace the Lean files using the same rows.
Always rebuild the fourth-power keys, even if old fifth-power files exist.
"""
import argparse
import os
from pathlib import Path
from struct import iter_unpack, pack
import subprocess
import sys

HERE = Path(__file__).resolve().parent
FOUR = HERE.parent / "DeckFour"
sys.path.insert(0, str(FOUR))
sys.path.insert(0, str(HERE))
from FiveTables import tree_commands
from FiveDeckAudit import unpack


def words(path):
    return [n for (n,) in iter_unpack("<Q", path.read_bytes())]


def compact_commands(name, entries):
    block_size = 16
    packed = []
    for pos in range(0, len(entries), block_size):
        block = entries[pos:pos + block_size]
        width = max(1, max(block).bit_length())
        if width >= 512:
            raise ValueError("Record is too wide")
        value = sum(x << (width * i) for i, x in enumerate(block))
        packed.append(width + 512 * value)

    definitions = []

    def tree(start, stride):
        if start >= len(packed):
            return "(.leaf 0)"
        if start + stride >= len(packed):
            return f"(.leaf {packed[start]:#x})"
        left = tree(start, 2 * stride)
        right = tree(start + stride, 2 * stride)
        term = f"(.node {left} {right})"
        if len(term) > 9000 or stride == 1:
            key = f"{name}_{start}_{stride}"
            definitions.append(f"private def {key} : WordTree := {term}")
            return key
        return term

    root = tree(0, 1)
    definitions.append(f"""def {name} (i : Nat) : Nat :=
  let q := {root}.word (i / 16)
  let width := q % 512
  (q >>> (9 + width * (i%16))) % (2^width)""")
    return "\n\n".join(definitions)


def emit(base, m, expected, verify):
    source = list(unpack(m, expected))
    rows = base / f"reps{m}.bin"
    rows.write_bytes(b"".join(pack("<Q", x) for x in source))
    subprocess.run([base / "DeckFiveMoment.exe", str(m), rows, "bounded", "3",
                    "omitIntervals", base / f"ordP{m}.bin"], check=True)
    order = words(base / f"ordP{m}.bin")
    if len(source) != expected or sorted(order) != source or len(set(order)) != expected:
        raise ValueError(f"Incorrect order table on {m} vertices")
    rank = {code: i for i, code in enumerate(order)}
    inverse = [rank[code] for code in source]
    records = []
    previous = 0
    counts = [0] * 4
    keys = (base / f"ordP{m}.bin.keys").read_bytes()
    for d, e, p, w, length in iter_unpack("<5Q", keys):
        if not 1 <= length <= 4:
            raise ValueError("Invalid prefix length")
        prefix = 0
        for v in (d, e, p, w)[:length]:
            prefix = (prefix << 64) + v
        low = prefix << (64 * (4-length))
        high = (prefix+1) << (64 * (4-length))
        if low < previous:
            raise ValueError("Overlapping rank intervals")
        previous = high
        records.append(4*prefix + length-1)
        counts[length-1] += 1
    if len(records) != expected:
        raise ValueError("Incorrect number of prefix records")
    print(f"{m} vertices, {counts} rows by prefix length")
    commands = [
        "import DeckFour.FiveTree",
        "namespace ThreeProblems.FiveOrder",
        "open FiveRows",
        "set_option maxRecDepth 8192",
        tree_commands(f"sorted{m}", order),
        tree_commands(f"rank{m}", inverse),
        compact_commands(f"record{m}", records),
        "end ThreeProblems.FiveOrder",
    ]
    destination = HERE / f"FiveOrderRows{m}.lean"
    built = "\n\n".join(commands) + "\n"
    if verify:
        if destination.read_text(encoding="utf-8") != built:
            raise ValueError(f"Recomputed ranks differ from {destination.name}")
    else:
        destination.write_text(built, encoding="utf-8", newline="\n")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--verify", action="store_true")
    mode.add_argument("--regenerate", action="store_true")
    args = parser.parse_args()
    work = HERE / ".build" / "fourth"
    work.mkdir(parents=True, exist_ok=True)
    env = dict(os.environ, TEMP=str(work), TMP=str(work))
    subprocess.run(["clang++", "-std=c++20", "-O3", HERE / "DeckFiveMoment.cpp",
                    "-o", work / "DeckFiveMoment.exe"], check=True, cwd=work, env=env)
    for size, count in ((8, 16999), (9, 183231)):
        emit(work, size, count, args.verify)
