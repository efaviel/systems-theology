"""Reproduce the small-order certificate tables. Lean checks every entry."""
from collections import Counter
from itertools import combinations, permutations, product
from pathlib import Path


def degrees(r):
    return [(sum(c >> j & 1 for c in r), x.bit_count()) for j, x in enumerate(r)]


def permute(r, p):
    return tuple(sum((r[j] >> i & 1) << k for k, i in enumerate(p)) for j in p)


def canonical(r):
    d = degrees(r)
    groups = [permutations(i for i, v in enumerate(d) if v == x) for x in sorted(set(d))]
    return min((permute(r, p), p) for parts in product(*groups) for p in [sum(parts, ())])


def bounded(r):
    return (0,) + tuple(1 + 2 * x for x in r) + ((2 << len(r)) - 1,)


def degree_score(r):
    return sum((o + 9 * i)**4 for o, i in degrees(bounded(r)))


def deck_score(r):
    b = bounded(r)
    return sum(sum(o**2 for o, _ in degrees(permute(b, s)))**3
               for s in combinations(range(len(b)), 4))


def pack(a, bits):
    return sum(x << (bits * i) for i, x in enumerate(a))


def extend(rows):
    n = len(rows[0])
    traces = {}
    targets = {}
    for r in rows:
        for x in range(1 << n):
            bad = next((8*j+i for j, col in enumerate(r) if x >> j & 1
                        for i in range(n) if col >> i & 1 and not x >> i & 1), None)
            if bad is not None:
                traces[r, x] = bad
                continue
            a = r + (x,)
            k, p = canonical(a)
            s, q = targets.setdefault(k, (a, p))
            traces[r, x] = s, pack((q[p.index(i)] for i in range(n+1)), 3)
    freq = Counter(degree_score(r) for r, _ in targets.values())

    def score(r):
        d = degree_score(r)
        return d, deck_score(r) if freq[d] > 1 else 0

    new = sorted((r for r, _ in targets.values()), key=score)
    for r, s in zip(new, new[1:]):
        if score(r) == score(s):
            dual = tuple(sum((c >> i & 1) << j for j, c in enumerate(s)) for i in range(n+1))
            a, p = canonical(r)
            b, q = canonical(dual)
            assert a == b
            print("Dual pair", r, s, pack(r, 8), pack(s, 8),
                  "permutation", pack((q[p.index(i)] for i in range(n+1)), 3))
    index = {r: i for i, r in enumerate(new)}

    def word(r, x):
        v = traces[r, x]
        return v if isinstance(v, int) else (index[v[0]] + 1) * 2**21 + v[1]

    data = [pack(r, 8) + (pack((word(r, x) for x in range(1 << n)), 32) << 56)
            for r in rows]
    return new, data


def output(tables):
    root = Path(__file__).resolve().parent
    text = """import Init

/-!
# Small-order relabeling witnesses

Reproducible with generate.py. Each low byte column stores the predecessors
of its vertex. The high bits store the down-set checks and permutations for
the next size. See Cover.lean for the decoder and proof of sufficiency.
-/

namespace DeckFour

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

"""
    for n, data in enumerate(tables):
        chunks = []
        width = 1 if n == 6 else 3 if n == 5 else 6
        for j in range(0, len(data), 48):
            chunk = data[j:j+48]
            lines = [", ".join(hex(x) for x in chunk[k:k+width]) for k in range(0,len(chunk),width)]
            chunks.append("  [" + ",\n   ".join(lines) + "]")
        for j, chunk in enumerate(chunks):
            text += f"private def block{n}_{j} : List Nat :=\n{chunk}\n\n"
        names = [f"block{n}_{j}" for j in range(len(chunks))]
        text += f"def table{n} : List (List Nat) := [\n  "
        text += ",\n  ".join(", ".join(names[j:j+7]) for j in range(0, len(names), 7))
        text += "]\n\n"
    (root / "Tables.lean").write_text(text + "end DeckFour\n", encoding="utf8")


if __name__ == "__main__":
    rows = [()]
    tables = []
    for n in range(7):
        rows, entries = extend(rows)
        tables.append(entries)
        print(n+1, len(rows))
    tables.append([pack(r, 8) for r in rows])
    output(tables)
