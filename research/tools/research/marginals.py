"""Exact bounds for an incomplete joint table. No independence assumption."""
from collections import Counter
from fractions import Fraction as F
from itertools import product
import json
from pathlib import Path


def parity(i):
    return 1 if i.bit_count() % 2 == 0 else -1


def cube(values):
    t = tuple(values)
    if len(t) < 2 or len(t) & (len(t)-1):
        raise ValueError("Use a nonempty binary panel with 2^n cells")
    if any(isinstance(x, (bool, float)) for x in t):
        raise TypeError("Use exact rational numbers or strings")
    return tuple(map(F, t))


def bounds(scores, law=None):
    """Range of the mean over all laws matching every one-bit deletion of law.

    Cells use integer mask order. If law is absent, use the uniform table,
    which attains the largest possible width among all base tables.
    """
    f = cube(scores)
    n = len(f)
    p = (F(1, n),)*n if law is None else cube(law)
    if len(p) != n or min(p) < 0 or sum(p) != 1:
        raise ValueError("Expected one normalized nonnegative table on the same panel")
    a = sum(x * parity(i) for i, x in enumerate(f))
    lo, hi = -min(p[i] for i in range(n) if parity(i) == 1), min(p[i] for i in range(n) if parity(i) == -1)

    def endpoint(t):
        weights = tuple(x + t * parity(i) for i, x in enumerate(p))
        return sum(x*y for x, y in zip(weights, f)), weights
    (lower, low), (upper, high) = sorted([endpoint(lo), endpoint(hi)])
    return dict(lower=lower, upper=upper, minimumLaw=low, maximumLaw=high,
                alternating=a, worstWidth=abs(a)*2/n, determinedForEveryLaw=(a == 0))


def modal():
    profiles = list(product(range(2), repeat=4))
    valid = [int(r != d and (d or e and s)) for r, e, s, d in profiles]
    mixed = [v * (1-e) for v, (_, e, _, _) in zip(valid, profiles)]
    if valid != [int(e+s+r+3*d-4*r*d > 2) for r, e, s, d in profiles]:
        raise AssertionError("Modal score changed")
    if mixed != [int(r+e < d) for r, e, s, d in profiles]:
        raise AssertionError("Contingency score changed")
    return {"consistency": bounds(valid), "contingent": bounds(mixed)}


def contrast(code):
    """Compare attempted parity panels, then condition separately on acceptance."""
    if len(code) != 8 or set(code) - set("CAT-"):
        raise ValueError("Expected the eight certified completion results")
    if any(code[i] != "-" for i in (2, 3, 4, 5)):
        raise ValueError("The Synoptic alignment no longer holds")
    panels = [Counter(c for i, c in enumerate(code) if parity(i) == sign) for sign in (1, -1)]
    yes = [4-p["-"] for p in panels]
    same = yes[0] == yes[1] > 0
    shifted = same and panels[0] != panels[1]
    # On accepted backgrounds Mark = Matthew. The remaining table is 2 by 2.
    # An absent cell in the support makes the two given margins determine it.
    square = [code[i] for i in (0, 1, 6, 7)]
    after = "-" not in square and Counter(square[::3]) != Counter(square[1:3])
    return dict(even=dict(panels[0]), odd=dict(panels[1]), equalYield=same,
                verdictShift=shifted, acceptedSinglesInsufficient=after,
                strictReversal=(same and any(panels[i]["C"] == panels[1-i]["A"] == yes[0]
                                              for i in range(2))))


def readings():
    path = Path(__file__).resolve().parents[2] / "docs/research/library/reading-transfer.json"
    data = json.loads(path.read_bytes())
    bg = data["backgrounds"]
    axes = [list(dict.fromkeys(x)) for x in zip(*bg, strict=True)]
    if [len(a) for a in axes] != [2, 2, 2] or bg != list(map(list, product(*axes))):
        raise ValueError("Background order changed")
    result = {}
    for mode in ("global", "specific"):
        rows = [(group, ids, word, contrast(word)) for group, entry in data["exceptions"].items()
                for ids, word in entry.get(mode, {}).get("restored", [])]
        counts = {label: sum(int(r[label]) for *_, r in rows)
                  for label in ("equalYield", "verdictShift", "strictReversal", "acceptedSinglesInsufficient")}
        john = [r for r in rows if r[0] == "PHIL.CG.005" and r[1] == ["R.GA.JOHN1.CREATOR_LOGOS"]]
        if len(john) != 1:
            raise ValueError("Expected one John 1 completion per mode")
        result[mode] = dict(restored=len(rows), **counts, john=john[0], patterns=dict(Counter(x[2] for x in rows)))
    return result


if __name__ == "__main__":
    print(json.dumps(dict(modal=modal(), readings=readings()), default=str, indent=2))
