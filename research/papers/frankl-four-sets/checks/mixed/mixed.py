"""Coexisting triples in maximum four-set families. Standard Python 3.10+."""
from itertools import combinations, permutations
import json
from pathlib import Path
import subprocess
import sys

# Order, terminal four-sets, a maximal permitted collection of triples,
# and trigger multiplicities in increasing bit order.
bases = [
    (4, (15,), (7, 11), (5, 5, 2, 2)),
    (5, (15, 23, 27, 29), (7,), (73, 51, 51, 26, 26)),
    (6, (23, 29, 30, 51, 58, 60), (), (1589, 2369, 2434, 2434, 4528, 1589)),
    (6, (27, 29, 30, 53, 58, 60), (), (10890, 11381, 16813, 23196, 32023, 10890)),
    (6, (15, 23, 30, 39, 46, 54), (7, 14), (45, 166, 166, 45, 16, 16)),
    (6, (23, 30, 39, 46, 53, 60), (), (147, 212, 404, 147, 212, 212)),
    (7, (101, 102, 105, 106, 108, 113, 114, 116, 120), (100, 104),
     (208, 208, 1041, 1041, 612, 4842, 4842)),
    (8, (15, 46, 209, 210, 212, 216, 225, 226, 228, 232, 240), (208, 224),
     (2656, 10864, 10864, 10864, 31689, 38544, 86933, 86933)),
    (8, (202, 204, 209, 210, 212, 216, 225, 226, 228, 232, 240), (208, 224),
     (52, 5980, 5980, 17606, 29956, 29956, 139345, 139345)),
    (8, (201, 202, 204, 209, 210, 212, 225, 226, 228, 232, 240), (200, 224),
     (36, 36, 36, 1813, 1776, 1850, 10848, 10848)),
]


def negative(index, n, G, T, mult):
    assert len(mult) == n and min(mult) > 0
    assert all(0 < t < 1 << n and t.bit_count() == 4 for t in G)
    assert all(0 < t < 1 << n and t.bit_count() == 3 for t in T)
    balance = [0] * n
    for i in range(n):
        triggers = [t for t in G + T if t >> i & 1]
        if index == 9 and i in (6, 7):
            triggers.append(208)
        rows = {s for s in range(1 << n)
                if not (s >> i & 1) or any(t & s == t for t in triggers)}
        assert all(a | b in rows for a in rows for b in rows)
        assert all(a | t in rows for a in rows for t in G + T)
        for j in range(n):
            balance[j] += mult[i] * (2 * sum(s >> j & 1 for s in rows) - len(rows))
    assert max(balance) < 0
    return max(balance)


def automorphisms(n, G, triples):
    for perm in permutations(range(n)):
        def move(s):
            return sum(1 << perm[j] for j in range(n) if s >> j & 1)
        if all(move(e) in G for e in G):
            yield {t: move(t) for t in triples}


def terminals(exe):
    records = json.loads(Path(__file__).with_name("positive.json").read_text())
    prices = {(l, tuple(t)): w for l, t, w in records}
    assert len(prices) == len(records)
    jobs = []
    negatives = []
    for l, (n, G, T, mult) in enumerate(bases):
        negatives.append(negative(l, n, G, T, mult))
        triples = [s for s in range(1 << n) if s.bit_count() == 3]
        autos = list(automorphisms(n, G, triples))
        allowed = {tuple(sorted(p[t] for t in choice)) for p in autos
                   for k in range(len(T) + 1) for choice in combinations(T, k)}
        bad = set()
        for k in range(1, len(T) + 2):
            for t in combinations(triples, k):
                if t in allowed:
                    continue
                if any(t[:i] + t[i + 1:] not in allowed for i in range(k)):
                    continue
                bad.add(min(tuple(sorted(p[e] for e in t)) for p in autos))
        print("row", l, "allowed", sorted(allowed, key=lambda t: (len(t), t)),
              "forbidden orbits", len(bad))
        for t in sorted(bad):
            w = prices.pop((l, t))
            assert len(w) == n and all(type(v) is int for v in w)
            assert min(w) >= 0 and 1 <= max(w) <= 2000
            jobs.append([n, len(G) + len(t), *G, *t, *w])
    assert not prices
    print("largest coordinate of each negative balance", negatives)
    data = "".join(" ".join(map(str, job)) + "\n" for job in jobs)
    answer = subprocess.run([str(exe.resolve(strict=True))], input=data,
                            text=True, capture_output=True, check=True).stdout.strip()
    assert answer.startswith(f"positive {len(jobs)} branches ")
    print(answer)


def crossings():
    # At a,b,x,c use digits on abx,abc,T. At a point j of T outside
    # the block use abxj,abcj,T. At all other outside points use 110.
    table = [
        ("3333", "110 110 101 011"),
        ("33222", "111 111 100 010 001"),
        ("43323", "345 110 101 010 012"),
        ("33333", "110 110 201 021 112"),
        ("432233", "314 110 100 010 112 112"),
        ("334233", "210 210 101 010 012 012"),
    ]
    cases = [13, 19, 21, 28, 49, 52]
    expected = {min((s & 3).bit_count(), 2) * 10 + (s & 12).bit_count()
                for s in range(512) if s.bit_count() == 3 and s & 15 and s not in (7, 11)}
    assert len(cases) == len(expected) == 6
    assert expected == {10 * (s & 3).bit_count() + (s & 12).bit_count() for s in cases}
    checked = 0
    for t, (digits, ratios) in zip(cases, table):
        w = [2 * int(v) for v in digits] + [3] * (9 - len(digits))
        distributions = ratios.split() + ["110"] * (9 - len(digits))
        assert len(distributions) == len(w) == 9
        def price(s):
            return sum(v for j, v in enumerate(w) if s >> j & 1)
        for core in (7, 11):
            assert sum(w) >= 2 * price(core)
        for i in range(9):
            bit = 1 << i
            masks = (7, 11, t) if i < 4 else (7 | bit, 11 | bit, t)
            selected = [(e ^ bit, p) for e, p in zip(masks, map(int, distributions[i])) if p]
            assert selected and all(not (e & bit) for e, _ in selected)
            support = 0
            for e, _ in selected:
                support |= e
            s = support
            while s:
                if not any(e != s and e & s == e for e, _ in selected):
                    cost = sum(p * ((1 << (e & s).bit_count()) - 1) for e, p in selected)
                    assert w[i] * cost <= price(s) * sum(p for _, p in selected)
                    checked += 1
                s = (s - 1) & support
    print("six crossings, nonempty support inequalities", checked)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    if len(sys.argv) != 2:
        raise SystemExit("Pass the path to the compiled mixed_flow executable")
    # The six-label representatives use a different labeling from the seed table.
    sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'structure'))
    from small_maxima import TABLE, canonical
    found = {(n, canonical(g, n)[0]) for n, g, _, _ in bases if n > 4}
    expected = {(int(key[0]), entry[0]) for key, entry in TABLE.items() if key != '9'}
    assert found == expected and len(found) == 9
    crossings()
    terminals(Path(sys.argv[1]))
