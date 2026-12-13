"""Independently check tiny endpoint maps, both row inequalities, and their constants."""
from itertools import combinations
from random import Random


def subsets(n):
    return range(1 << n)


def counts(family, c):
    upper = sum(c & u == c and (u ^ c) not in family for u in family)
    lower = sum(c & u == 0 and (u | c) not in family for u in family)
    defect = sum((u | c) not in family for u in family)
    return upper, lower, defect


def small():
    n = 4
    sets = list(subsets(n))
    configs = []
    for c in sets[1:]:
        for size in range(1, 4):
            candidates = [p for p in sets[1:] if p.bit_count() == size and not c & p]
            for r in range(1, len(candidates) + 1):
                for ps in combinations(candidates, r):
                    if all(not (x & y) for i, x in enumerate(ps) for y in ps[:i]):
                        configs.append((c, ps))
    uc_count = stable_count = charge_count = 0
    for word in range(1 << len(sets)):
        family = {s for s in sets if word >> s & 1}
        if any((x | y) not in family for x in family for y in family):
            continue
        uc_count += 1
        stats = [counts(family, c) for c in sets]
        for c, ps in configs:
            xc, lc, yc = stats[c]
            xp = sum(stats[p][0] for p in ps)
            lp = sum(stats[p][1] for p in ps)
            ye = sum(stats[c | p][2] for p in ps)
            a = (1 << c.bit_count()) - 1
            b = (1 << ps[0].bit_count()) - 1
            assert lp <= a * xc + ye
            assert len(ps) * lc <= b * xp + ye
            assert all(stats[c | p][0] <= xc + stats[p][0] for p in ps)
            charge_count += 1
            if ye == 0:
                assert len(ps)*yc <= a*b*xp
                stable_count += 1
    print("four points:", uc_count, "union-closed families,", charge_count,
          "perturbed tests,", stable_count, "stable defect tests")


def closure(gens):
    out = set()
    for g in gens:
        out.update(u | g for u in tuple(out))
        out.add(g)
    return out


def cube():
    admissible = 0
    maxima = [0, 0]
    for bits in range(128):
        family = {i for i in range(7) if bits >> i & 1}
        if any(x | y not in family for x in family for y in family):
            continue
        admissible += 1
        low_one = counts(family, 1)[1]
        low_pair = counts(family, 6)[1]
        maxima[0] = max(maxima[0], 16*low_pair + 5*low_one)
        maxima[1] = max(maxima[1], 8*low_one + 7*low_pair)
    assert admissible == 32 and maxima == [32, 32]
    print("top-absent three-cube:", admissible, "union-closed traces; sharp costs", maxima)



def large():
    rng = Random(14213077785139557166)
    config = [(9, 1, (6, 24, 96, 384), 5, 2, 4, 21),
              (6, 3, (4, 8, 16, 32), 7, 4, 2, 15)]
    for n, c, ps, wc, wp, denom, penalty in config:
        edges = tuple(c | p for p in ps)
        cases = stable = 0
        for trial in range(6000):
            seeds = [rng.randrange(1 << n) for _ in range(1 + rng.randrange(8))]
            family = closure(seeds)
            if trial % 2:
                ext = {0} | closure(edges)
                family = {u | v for u in family for v in ext}
            score = 0
            for u in family:
                score += wc * (2*(u & c).bit_count()-c.bit_count())
                score += sum(wp * (2*(u & p).bit_count()-p.bit_count()) for p in ps)
            edge = [counts(family, e) for e in edges]
            defects = sum(y for _, _, y in edge)
            assert sum(x for x, _, _ in edge) <= denom*score + penalty*defects
            cases += 1
            stable += defects == 0
        print("pattern on", n, "points:", cases, "valid row tests,", stable,
              "stable; lifting threshold", 49*penalty)


if __name__ == "__main__":
    cube()
    small()
    large()
