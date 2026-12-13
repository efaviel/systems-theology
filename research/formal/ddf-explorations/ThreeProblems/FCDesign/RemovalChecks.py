"""Count blocks hit by the best four-point deletion in the local FC catalogues."""
from ast import literal_eval
from functools import cache
from itertools import combinations
from pathlib import Path
import re


SEEDS = {
    5: [15, 23, 27, 29],
    6: [15, 23, 27, 39, 43, 53],
    7: [15, 23, 27, 39, 43, 71, 75, 51, 83],
    8: [201, 202, 204, 209, 210, 212, 225, 226, 228, 232, 240],
    9: [71, 75, 77, 78, 401, 402, 404, 408, 417, 418, 420, 424, 432, 464, 480],
    10: [15, 23, 27, 39, 43, 71, 75, 135, 139, 240, 263, 267, 368, 432,
         519, 523, 624, 688, 848],
}

PREFIXES = [(4, (7, 11), (15,)),
            (5, (7, 25), (15, 23, 27)),
            (6, (7, 11, 52), (15, 39))]
EXPECTED = [4, 6, 9, 10, 11, 13, 15, 17, 19, 21, 22, 24]


@cache
def cuts(n):
    return tuple(sum(1 << x for x in quad) for quad in combinations(range(n), 4))


def minimum_hit(n, blocks):
    return min(sum(bool(block & cut) for block in blocks) for cut in cuts(n))


def lift(n, blocks, k, triples, quads):
    cross = [triple | (1 << (k+x)) for triple in triples for x in range(n)]
    return [block << k for block in blocks] + cross + list(quads)


def catalogue(n, filename):
    source = Path(__file__).resolve().parent.parent / "FCExact" / filename
    text = source.read_text(encoding="utf-8")
    pattern = r"^def keep(\d+) : Array \(List Nat\) := #([\d,\[\]\s]+)"
    rows = 0
    for size, array in re.findall(pattern, text, flags=re.MULTILINE):
        for blocks in literal_eval(array.strip()):
            assert len(blocks) == int(size) and len(set(blocks)) == len(blocks)
            assert all(b < 1 << n and b.bit_count() == 4 for b in blocks)
            rows += 1
            yield n, blocks
    assert rows > 0


def check():
    highest = {}
    candidates = list(SEEDS.items())
    for n, filename in [(7, "SevenData.lean"), (8, "EightData.lean")]:
        candidates.extend(catalogue(n, filename))
    for n, blocks in candidates:
        highest[n] = max(highest.get(n, 0), minimum_hit(n, blocks))
        for k, triples, quads in PREFIXES:
            value = minimum_hit(n+k, lift(n, blocks, k, triples, quads))
            highest[n+k] = max(highest.get(n+k, 0), value)
    assert [highest[n] for n in range(5, 17)] == EXPECTED, highest
    print(f"{len(candidates)} seed and catalogue entries, each checked with and without each prefix")
    print("Order, maximum of minimum hit, proposed budget")
    for n in sorted(highest):
        print(n, highest[n], 2*n-7)
    print("Canonical seed minima", {n: minimum_hit(n, g) for n, g in SEEDS.items()})


if __name__ == "__main__":
    check()

