"""Exact small quotient checks, using the seven-point coverage certificates."""
from collections import Counter, defaultdict
from functools import cache
from itertools import permutations, product
from math import prod

from TrialChecks import (automorphisms, check_small, compositions, degree_table,
                         degrees, dual, permute, quotient_reps, twin_free)


def canonical_orderings(rows):
    """Orders consistent with the stable directed color partition."""
    n = len(rows)
    past, future = rows, dual(rows)
    colors = [0] * n
    while True:
        classes = sorted(set(colors))
        masks = [sum(1 << i for i,c in enumerate(colors) if c == color) for color in classes]
        signatures = [(colors[i],
                       tuple((past[i] & mask).bit_count() for mask in masks),
                       tuple((future[i] & mask).bit_count() for mask in masks))
                      for i in range(n)]
        index = {s:j for j,s in enumerate(sorted(set(signatures)))}
        refined = [index[s] for s in signatures]
        if len(set(refined)) == len(classes):
            break
        colors = refined
    classes = [[i for i,c in enumerate(refined) if c == j] for j in range(len(index))]
    return (sum(parts, ()) for parts in product(*(permutations(c) for c in classes)))


@cache
def canonical(rows):
    return min(permute(rows, ordering) for ordering in canonical_orderings(rows))


def representatives8():
    result = {}
    for rows in quotient_reps(7):
        for x in range(128):
            if any(col & ~x for j,col in enumerate(rows) if x >> j & 1):
                continue
            extension = rows + (x,)
            result.setdefault(canonical(extension), extension)
    assert len(result) == 16999
    return result.values()


def group_info(rows):
    group = list(automorphisms(rows))
    orbits = tuple(sorted({tuple(sorted({p[i] for p in group})) for i in range(len(rows))}))
    return group, orbits


def classify_small_actions(reps):
    types = Counter()
    for rows in reps:
        if not twin_free(rows):
            continue
        group, orbits = group_info(rows)
        g = len(group)
        if g <= 2:
            continue
        if g in (6,24):
            moving = sorted((o for o in orbits if len(o)>1), key=min)
            lower, upper = moving
            p = len(lower)
            assert len(upper)==p and p in (3,4)
            neighbors = [set(i for i in lower if rows[j]>>i & 1) for j in upper]
            if any(len(s)==0 for s in neighbors):
                lower, upper = upper, lower
                neighbors = [set(i for i in lower if rows[j]>>i & 1) for j in upper]
            assert {len(s) for s in neighbors} in ({1},{p-1}) and len({tuple(sorted(s)) for s in neighbors})==p
            assert all(all((rows[i]>>j & 1)==0 for j in upper) for i in lower)
            types["matching or crown"]+=1
        elif g==4:
            assert all(all(p[p[i]]==i for i in range(len(rows))) for p in group)
            if all(len(o)==2 for o in orbits):
                signs = {tuple(int(p[o[0]]!=o[0]) for p in group) for o in orbits}
                assert len(signs)==2
                types["two signs"]+=1
            else:
                assert rows==(0,0,1,2,1,2,15,51)
                types["three-level grid"]+=1
        else:
            assert g==8 and rows==(0,0,0,0,3,12,5,10)
            types["eight-cycle"]+=1
    return sorted(types.items())


def write_finite_inputs(reps):
    from pathlib import Path
    dest = Path(__file__).resolve().parent / ".build" / "eight-quotients.txt"
    with dest.open("w", encoding="ascii") as out:
        for rows in reps:
            if not twin_free(rows):
                continue
            group, orbits = group_info(rows)
            if len(group) == 1:
                continue
            print(*rows, len(group), file=out)
            for p in group:
                print(*p, file=out)


def inspect_quotients(reps):
    stats = Counter()
    shapes = Counter()
    for rows in reps:
        if not twin_free(rows):
            continue
        group, orbits = group_info(rows)
        stats[len(group)] += 1
        shapes[len(group), tuple(sorted(map(len,orbits)))] += 1
    print("Automorphisms", sorted(stats.items()), flush=True)
    print("Orbit shapes", sorted(shapes.items()), flush=True)


def square_check():
    from fractions import Fraction
    n=8
    rows=(0,0,0,0,3,6,12,9)
    group,_=group_info(rows)
    assert len(group)==8
    distinct=set()
    for w in product(range(1,4), repeat=n):
        if any(tuple(w[i] for i in p)<w for p in group):
            continue
        x,y=w[:4],w[4:]
        low=tuple(y[i-1]+y[i] for i in range(4))
        high=tuple(x[i]+x[(i+1)%4] for i in range(4))
        degrees_x=Counter()
        degrees_y=Counter()
        edges=Counter()
        for i in range(4):
            degrees_x[low[i]]+=x[i]
            degrees_y[high[i]]+=y[i]
            for j in ((i-1)%4,i):
                edges[low[i],high[j]]+=x[i]*y[j]
        quadratic=tuple(sum(w[p[i]]*w[p[j]] for p in group)
                        for i in range(n) for j in range(i+1))
        key=(sum(x), sum(y), quadratic, sum(Fraction(1,v) for v in x),
             sum(Fraction(1,v) for v in y), tuple(sorted(degrees_x.items())),
             tuple(sorted(degrees_y.items())),tuple(sorted(edges.items())))
        assert key not in distinct
        distinct.add(key)
    print("square weight orbits with entries 1 through 3",len(distinct))


if __name__ == "__main__":
    reps = list(representatives8())
    for n in range(1,8):
        print("symmetry models",n,classify_small_actions(quotient_reps(n)))
    print("symmetry models",8,classify_small_actions(reps))
    inspect_quotients(reps)
    square_check()
    write_finite_inputs(reps)
    for total in (14,15):
        for n in (6,7):
            weights=list(compositions(total,n))
            checked=tied=0
            for rows in quotient_reps(n):
                if not twin_free(rows):
                    continue
                group,orbits=group_info(rows)
                if len(group)<=9-n:
                    continue
                by_key=defaultdict(list)
                for w in weights:
                    if any(tuple(w[i] for i in p)<w for p in group):
                        continue
                    checked+=1
                    key=(prod(w),tuple(sum(w[i] for i in o) for o in orbits),degree_table(rows,w))
                    by_key[key].append(w)
                for group_weights in by_key.values():
                    if len(group_weights)>1:
                        tied+=1
                        assert len({check_small(rows,w,4) for w in group_weights})==len(group_weights)
            print("r",n,"m",total,"exceptional orbits",checked,"ties",tied)

