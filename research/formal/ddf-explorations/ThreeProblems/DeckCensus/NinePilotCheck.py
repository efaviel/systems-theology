"""Verify the fixed fourteen-point pilot and the elementary exclusion counts."""

from collections import Counter
from hashlib import sha256
from math import comb
from pathlib import Path
import gzip
import json


TOTAL = {12: 1104891746, 13: 33823827452, 14: 1338193159771, 15: 68275077901156}
CONNECTED = (0, 1, 1, 3, 10, 44, 238, 1650, 14512, 163341)


def component_count(n):
    """Coefficient for sums of connected components of sizes two through nine."""
    coeff = [1] + [0] * n
    for size in range(2, 10):
        prior = coeff[:]
        for t in range(n + 1):
            coeff[t] = sum(comb(CONNECTED[size] + j - 1, j) * prior[t - size*j]
                           for j in range(t // size + 1))
    return coeff[n]


def output(n, name=None):
    path = Path(".build") / (name or f"nine-{n}.log")
    data = path.read_bytes()
    lines = data.decode("utf-16" if data[:2] in (b"\xff\xfe", b"\xfe\xff") else "utf-8-sig").splitlines()
    assert lines[-1] == "PASS"
    rows = {}
    for line in lines:
        if not line.startswith("PILOT "):
            continue
        fields = dict(token.split("=", 1) for token in line.split()[1:])
        degree = fields.pop("degree")
        assert int(fields.pop("n")) == n and degree not in rows
        result = {key: float(value) if key in ("seconds", "generate") else int(value)
                  for key, value in fields.items()}
        assert result["restored"] <= result["types"] - result["restored"] <= result["kept"] <= result["raw"]
        assert result["removable"] + result["smallComponents"] <= result["types"]
        steps = [result[key] for key in ("candidates","moment","block","star","flag","eight","nine","hits")]
        assert steps == sorted(steps, reverse=True)
        rows[degree] = result
    return rows


def check():
    jobs = [line.strip() for line in Path("NinePilotJobs.txt").read_text().splitlines()
            if line.strip() and not line.startswith("#")]
    for a in jobs:
        assert all(a == b or not b.startswith(a) for b in jobs)
    assert len(jobs) == len(set(jobs))
    baseline = {}
    for line in gzip.decompress(Path("ThirteenCounts.jsonl.gz").read_bytes()).splitlines():
        archive = json.loads(line)
        word = archive["Job"]
        digits = "".join(f"{(word >> (4*i)) & 15:x}" for i in range(word >> 56))
        baseline[digits] = archive["Count"]
    a = output(13)
    assert set(a) == {s for s in jobs if len(s) <= 13}
    checked = 0
    for prefix, count in a.items():
        matches = [row for s, row in baseline.items() if s.startswith(prefix)]
        if not matches:
            assert any(prefix.startswith(s) for s in baseline)
            continue
        for key in ("raw", "kept", "types", "restored"):
            assert count[key] == sum(row[key.capitalize()] for row in matches)
        checked += 1
    assert checked >= 16
    print(f"Verified all four enumeration counts in {checked} complete prior-size groups.")

    b = output(14)
    assert set(b) == set(jobs)
    total = Counter()
    for row in b.values():
        total.update(row)
    peak = max(row["peakMiB"] for row in b.values())
    total.pop("peakMiB")
    assert total["nine"] == total["hits"] == 0
    parallel = output(14, "nine-parallel.log")
    assert set(parallel) == set(b)
    for degree in b:
        for key in b[degree]:
            if key not in ("generate", "seconds", "peakMiB"):
                assert b[degree][key] == parallel[degree][key]
    print("All individual fourteen-point counts agree in the one- and four-worker runs.")
    removable14 = 3*TOTAL[13] - TOTAL[12]
    removable15 = 3*removable14 - TOTAL[13]
    global14 = removable14 + component_count(14)
    global15 = removable15 + component_count(15)
    outside = total["types"] - total["removable"] - total["smallComponents"]
    fields = ("raw", "kept", "types", "restored", "removable", "smallComponents", "candidates",
              "moment", "block", "star", "flag", "eight", "nine", "hits")
    stable = "".join(s + " " + " ".join(str(b[s][key]) for key in fields) + "\n" for s in sorted(b))
    print("Stable SHA-256 of per-prefix numerical counts", sha256(stable.encode("ascii")).hexdigest())
    print(f"{len(b)} disjoint fourteen-point prefixes, {dict(total)}, peak {peak:,} MiB.")
    print(f"One-worker rate {total['types']/total['seconds']:,.0f} restored types per second.")
    print(f"m=14 structural {global14:,}, additional pilot {outside:,}, total {global14+outside:,}.")
    print(f"m=15 structural {global15:,}.")
    structural_file=Path(".build/nine-structural.log")
    if structural_file.exists():
        data=structural_file.read_bytes()
        lines=data.decode("utf-16" if data[:2] in (b"\xff\xfe",b"\xfe\xff") else "utf-8-sig").splitlines()
        assert lines[-1]=="PASS"
        observed={}
        for line in lines:
            if line.startswith("STRUCTURAL "):
                item=dict(t.split("=",1) for t in line.split()[1:])
                d=item.pop("degree")
                observed[d]={k:int(v) for k,v in item.items()}
        fixed=[json.loads(s) for s in Path("FourteenFixed.jsonl").read_text().splitlines()]
        assert len(observed)==len(fixed)
        for row in fixed:
            assert observed[row.pop("degree")]==row
        print("All fixed structural counts agree with FourteenFixed.jsonl.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions for this audit")
    check()
