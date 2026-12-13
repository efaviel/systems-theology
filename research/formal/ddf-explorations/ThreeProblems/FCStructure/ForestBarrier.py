"""Exact finite inputs for the Petersen layered price counterexample."""
from collections import Counter
from fractions import Fraction
from itertools import combinations
from random import Random

from PriceBarrier import cut_separator, require


SEED = 584291773


def petersen():
    vertices = list(combinations(range(5), 2))
    edges = [(u, v) for u, v in combinations(range(10), 2)
             if set(vertices[u]).isdisjoint(vertices[v])]
    Random(SEED).shuffle(edges)
    return [sum(1 << i for i, e in enumerate(edges) if v in e) for v in range(10)]


def verify_source(triples):
    require(len(triples) == 10 and all(g.bit_count() == 3 for g in triples), "Source size")
    require(all(sum((g >> i) & 1 for g in triples) == 2 for i in range(15)), "Degree two")
    require(all((a & b).bit_count() <= 1 for a, b in combinations(triples, 2)), "Linearity")
    counts = Counter()
    for subset in range(1 << 15):
        s = subset.bit_count()
        if s > 9:
            continue
        induced = [t for t in triples if t & subset == t]
        counts[s, len(induced)] += 1
        adjacent = {t: [u for u in induced if t != u and t & u] for t in induced}
        require(len(induced) <= (3 if s <= 8 else 4), ("Too many triples", subset))
        if len(induced) <= 3:
            degrees = [len(v) for v in adjacent.values()]
            require(sum(degrees) <= 2*max(len(induced)-1, 0), ("Short cycle", subset))
        else:
            degrees = sorted(len(v) for v in adjacent.values())
            require(degrees in ([1, 1, 2, 2], [1, 1, 1, 3]), ("Non-tree", subset))
    for s in range(5,10):
        print(s, "source coordinates, counts by number of triples",
              [counts[s, t] for t in range(5)])


def verify_prices(triples, r):
    groups = [range(15*i, 15*(i+1)) for i in range(r)]
    blocks = set()
    row = {p: set() for p in combinations(range(15*r), 2)}
    for i, left in enumerate(groups):
        for g in triples:
            t = [left[j] for j in range(15) if g & (1 << j)]
            for p in combinations(t,2):
                row[p].update(set(t) - set(p))
            for right in groups[i+1:]:
                for z in right:
                    blocks.add(tuple(t) + (z,))
                    for j in t:
                        row[j,z].add(min(set(t) - {j}))
    require(all(len(v) <= 2 for v in row.values()), "Pair-price budget")
    for b in blocks:
        for p in combinations(b, 2):
            require(bool(row[p] & (set(b)-set(p))), "Opposite pair demand")
    n = 15*r
    require(3*len(blocks) == n*n-15*n, "Block count")
    print(n, "layered vertices,", len(blocks), "blocks, max unit-price row",
          max(map(len, row.values())))


def verify_voltage_cover():
    # A signed coordinate sum on a lifted walk records the twenty-four
    # basis displacements for the edges of K(3,8).
    counts = Counter()
    delta = [0] * 24
    def extend(v, parents, remaining, start):
        if remaining == 0:
            if v == 0 and parents[-1] != parents[0]:
                counts[start] += 1
                require(any(x % 5 for x in delta), "A short incidence cycle closed")
            return
        choices = range(3,11) if v < 3 else range(3)
        for u in choices:
            k = 8*min(u,v)+max(u,v)-3
            if parents and parents[-1] == k:
                continue
            sign = 1 if v < 3 else -1
            delta[k] += sign
            parents.append(k)
            extend(u, parents, remaining-1, start)
            parents.pop()
            delta[k] -= sign
    for length in (4,6,8):
        extend(0, [], length, length)
    require(all(counts[k] > 0 for k in (4,6,8)), "Empty cycle test")
    alpha = Fraction(7,20)
    require(1/alpha < 3 and 8*alpha < 3, "Voltage profile price budget")
    print("Projected closed walks at lengths 4,6,8", *(counts[k] for k in (4,6,8)))


def main():
    verify_voltage_cover()
    triples = petersen()
    verify_source(triples)
    for r in (2, 3, 4):
        verify_prices(triples, r)
    examples = [
        ("singleton triple", 3, [7], [1,1,1]),
        ("two loose triples", 5, [7,25], [2,1,1,1,1]),
        ("loose triple path", 7, [13,19,98], [5,5,2,2,3,2,2]),
        ("four-vertex path with a satellite", 10, [512+g for g in (25,35,70,388)],
         [2,2,2,1,1,1,1,1,1,4]),
        ("claw with a satellite", 10, [512+g for g in (7,25,98,388)],
         [2,2,2,1,1,1,1,1,1,4]),
        ("three-sunflower times two satellites", 9,
         [g + (1 << z) for g in (7,25,97) for z in (7,8)],
         [11,3,3,3,3,3,3,4,4]),
    ]
    for name, n, gs, w in examples:
        print(name, cut_separator(n, gs, w))


if __name__ == "__main__":
    main()
