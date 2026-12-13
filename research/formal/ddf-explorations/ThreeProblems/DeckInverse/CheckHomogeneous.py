"""Finite checks for the homogeneous-complement reconstruction arguments."""
from itertools import combinations, permutations, product
from math import prod
from pathlib import Path
from random import Random
import re


def bits(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def catalogue():
    path = Path(__file__).resolve().parent.parent / "DeckFour" / "Tables.lean"
    source = path.read_text(encoding="utf-8-sig")
    for n in range(8):
        for pattern in re.findall(rf"private def block{n}_\d+ : List Nat :=\s*\[([^\]]+)\]", source):
            for token in re.findall(r"0x[0-9a-f]+", pattern):
                code = int(token, 16)
                yield tuple((code >> (8*i)) & 255 for i in range(n))


def profile(predecessors, homogeneous, chain, check_orbits):
    n = len(predecessors)
    ground = (1 << n) - 1
    c = n - homogeneous.bit_count()
    successors = [sum(1 << j for j in range(n) if predecessors[j] >> i & 1)
                  for i in range(n)]
    comparable = [p | q for p, q in zip(predecessors, successors)]
    graph = [ground ^ comparable[i] ^ (1 << i) if chain else comparable[i]
             for i in range(n)]
    assert all(not (graph[i] & homogeneous) for i in bits(homogeneous))
    high = sum(1 << i for i in range(n) if graph[i].bit_count() > c)
    active = sum(1 << i for i in bits(ground ^ high) if graph[i] & (ground ^ high))
    a, b = high.bit_count(), active.bit_count()
    assert not high & homogeneous
    assert b <= (c + 1)*(c - a)
    assert a*(c + 2) + b <= c*(c + 2)

    core = high | active
    exterior = ground ^ core
    inside, outside = tuple(bits(core)), tuple(bits(exterior))

    if chain:
        cuts = {v: ((predecessors[v] & exterior).bit_count(),
                    (successors[v] & exterior).bit_count()) for v in inside}
        for j, x in enumerate(outside):
            assert predecessors[x] & exterior == sum(1 << y for y in outside[:j])
            for v, (lower, upper) in cuts.items():
                assert (j < lower) == bool(predecessors[v] >> x & 1)
                assert (j >= len(outside) - upper) == bool(predecessors[x] >> v & 1)
        if check_orbits:
            classes = {}
            for i in inside:
                key = (bool(high >> i & 1), (predecessors[i] & core).bit_count(),
                       (successors[i] & core).bit_count())
                classes.setdefault(key, []).append(i)
            old = tuple(i for group in classes.values() for i in group)
            orbits = {i: set() for i in inside}
            for images in product(*(permutations(group) for group in classes.values())):
                perm = dict(zip(old, (i for group in images for i in group)))
                if all(bool(predecessors[y] >> x & 1) ==
                       bool(predecessors[perm[y]] >> perm[x] & 1)
                       for x in inside for y in inside):
                    for i in inside:
                        orbits[i].add(perm[i])
            distinct = set(map(frozenset, orbits.values()))
            assert sum(len(o) - 1 for o in distinct) <= c
            assert sum(len(o)*(len(o) - 1)//2 for o in distinct) <= c*(c + 1)//2
    else:
        for x in outside:
            assert comparable[x] & ~high == 0
            for y in outside:
                if (predecessors[x] & high, successors[x] & high) == (
                        predecessors[y] & high, successors[y] & high):
                    assert (predecessors[x], successors[x]) == (predecessors[y], successors[y])


def homogeneous_set(predecessors, chain):
    n = len(predecessors)
    best = 0
    for mask in range(1 << n):
        if mask.bit_count() <= best.bit_count():
            continue
        if all(bool(predecessors[j] >> i & 1) == chain
               for i, j in combinations(bits(mask), 2)):
            best = mask
    return best


def isolate(words):
    chosen, arities, factors = [], [], []
    left = list(words)
    while len(left) > 1:
        i = next(i for i in range(len(left[0])) if len({w[i] for w in left}) > 1)
        fibres = {}
        for w in left:
            fibres.setdefault(w[i], []).append(w)
        value = min(fibres, key=lambda v: len(fibres[v]))
        arities.append(len(fibres))
        factors.extend((i, other) for other in fibres if other != value)
        left = fibres[value]
        chosen.append(i)
    return left[0], chosen, arities, factors


def main():
    orders = 0
    for prec in catalogue():
        orders += 1
        for chain in (True, False):
            profile(prec, homogeneous_set(prec, chain), chain, True)
    assert orders == 2451
    print(f"Checked both core constructions on {orders} orders of sizes zero through seven.")

    for alphabet, dimension in ((2, 3), (3, 2)):
        cubes = tuple(product(range(alphabet), repeat=dimension))
        for subset in range(1, 1 << len(cubes)):
            words = [cubes[i] for i in bits(subset)]
            selected, coordinates, arities, factors = isolate(words)
            assert len(coordinates) <= len(words).bit_length() - 1
            assert prod(arities) <= len(words)
            assert len(factors) == sum(h - 1 for h in arities)
            assert [w for w in words if all(w[i] == selected[i] for i in coordinates)] == [selected]
            assert [w for w in words if prod(w[i] - a for i, a in factors)] == [selected]
    print("Checked separating products on all 255 binary three-cube and 511 ternary two-cube subsets.")

    rng = Random(739107)
    for n in (24, 51, 100):
        for c in range(1, 9):
            for _ in range(3):
                exceptions = rng.sample(range(n), c)
                hom = ((1 << n) - 1) ^ sum(1 << x for x in exceptions)
                for chain in (True, False):
                    pre = [0]*n
                    if chain:
                        last = None
                        for i in range(n):
                            if hom >> i & 1:
                                if last is not None:
                                    pre[i] |= (1 << last) | pre[last]
                                last = i
                            for j in range(i):
                                if (not ((hom >> i) & (hom >> j) & 1)
                                        and rng.randrange(n//3 + 1) == 0):
                                    pre[i] |= (1 << j) | pre[j]
                    else:
                        for y in range(c, n):
                            pre[y] = sum(1 << x for x in range(c) if rng.randrange(3))
                        hom = ((1 << n) - 1) ^ ((1 << c) - 1)
                    profile(tuple(pre), hom, chain, False)
    print("Checked 144 larger chain or antichain completions, through 100 points.")


if __name__ == "__main__":
    main()

