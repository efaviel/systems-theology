"""Verify that the two branches list exactly the ten-point certificate subjects.

Run FCPositive/Replay.ps1 separately to check the actual positive proof trees.
"""

from collections import Counter
import gzip
import json
from pathlib import Path


HERE = Path(__file__).resolve().parent
WORK = HERE / ".build"
CERTIFICATES = HERE.parent / "FCPositive"


def canonical(masks):
    if (len(masks) != 20 or len(set(masks)) != 20 or
            any(type(a) is not int or a < 0 or a >= 1024 or a.bit_count() != 4 for a in masks)):
        raise ValueError("Invalid family of twenty four-sets")
    return tuple(sorted(masks))


def read_branch(name, counts):
    families = []
    histogram = Counter()
    for line in (WORK / f"{name}.final.txt").read_text().splitlines():
        m, *blocks = map(int, line.split())
        if m != 20:
            raise ValueError(f"Invalid block count in {name}")
        families.append(canonical(blocks))
        minimum = min(sum((a >> i) & 1 for a in blocks) for i in range(10))
        histogram[minimum] += 1
    if len(set(families)) != len(families) or histogram != counts:
        raise ValueError(f"Unexpected {name} branch or duplicate family, counts {histogram}")
    print(f"{name} has {len(families)} distinct rows with degree counts {dict(sorted(histogram.items()))}")
    return set(families)


def main():
    rows = read_branch("low", {5: 62, 6: 8, 7: 1})
    rows.update(read_branch("regular", {8: 4}))
    covered = set()
    for name in ("priority", "degreeSeven", "twentyA", "twentyB"):
        with gzip.open(CERTIFICATES / f"{name}.json.gz", "rt", encoding="utf-8") as stream:
            records = json.load(stream)
        for rec in records:
            if rec["n"] != 10:
                raise ValueError(f"Wrong ground set in {name}")
            if name == "priority" and len(rec["masks"]) == 21:
                continue
            family = canonical(rec["masks"])
            if family in covered:
                raise ValueError(f"Duplicate certificate in {name}")
            covered.add(family)
    if rows != covered:
        raise ValueError(f"Missing {len(rows - covered)} certificates and {len(covered - rows)} extras")
    print(f"PASS. The {len(rows)} generated families match the certificate subjects exactly.")


if __name__ == "__main__":
    main()
