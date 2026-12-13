"""Replay the marked p-component row subtraction on finite posets."""

from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations, permutations, product

from CheckHomogeneous import bits, catalogue


def masks(mask, count):
    return (sum(1 << x for x in selected) for selected in combinations(bits(mask), count))


def path_masks(prec):
    points = range(len(prec))
    neighbours = [prec[x] | sum(1 << y for y in points if prec[y] >> x & 1)
                  for x in points]
    return [four for four in masks((1 << len(prec))-1, 4)
            if sorted((neighbours[x] & four).bit_count() for x in bits(four)) == [1, 1, 2, 2]]


def path_component(seed, points, paths):
    reached = seed
    while True:
        more = reached
        for path in paths:
            if not path & ~points and path & reached:
                more |= path
        if more == reached:
            return reached
        reached = more


@lru_cache(maxsize=None)
def canonical(prec, marked):
    """Put the marked subset first and minimize within intrinsic color classes."""
    n = len(prec)
    succ = [sum(1 << j for j in range(n) if prec[j] >> i & 1) for i in range(n)]
    groups = defaultdict(list)
    for x in range(n):
        key = (not bool(marked >> x & 1), prec[x].bit_count(), succ[x].bit_count(),
               (prec[x] & marked).bit_count(), (succ[x] & marked).bit_count())
        groups[key].append(x)
    best = None
    for arrangement in product(*(permutations(groups[key]) for key in sorted(groups))):
        order = [x for block in arrangement for x in block]
        row = tuple(sum(1 << i for i, x in enumerate(order) if prec[y] >> x & 1)
                    for y in order)
        if best is None or row < best:
            best = row
    return marked.bit_count(), best


def row(prec, marked, extra):
    ground = tuple(bits(marked | extra))
    projected = tuple(sum(1 << i for i, x in enumerate(ground) if prec[y] >> x & 1)
                      for y in ground)
    distinguished = sum(1 << i for i, x in enumerate(ground) if marked >> x & 1)
    return canonical(projected, distinguished)


@lru_cache(maxsize=None)
def correction(large_row, small, j):
    c, prec = large_row
    z = len(prec)-c
    correction_rows = Counter()
    if z > j or small+j-z > c:
        return correction_rows
    C = (1 << c)-1
    outside = ((1 << len(prec))-1) ^ C
    paths = path_masks(prec[:c])
    for W in masks(C, small):
        if path_component(W & -W, W, paths) == W:
            for inside in masks(C ^ W, j-z):
                correction_rows[row(prec, W, inside | outside)] += 1
    return correction_rows


def check(prec, attachments):
    n = len(prec)
    if n == 0:
        return 0, 0
    full = (1 << n)-1
    paths = path_masks(prec)
    components = set()
    covered = 0
    while covered != full:
        unused = full ^ covered
        C = path_component(unused & -unused, full, paths)
        components.add(C)
        covered |= C
    neighbours = [prec[x] | sum(1 << y for y in range(n) if prec[y] >> x & 1)
                  for x in range(n)]
    def connected(complement):
        reached = 1
        while True:
            more = reached
            for x in bits(reached):
                more |= (full ^ neighbours[x] ^ (1 << x)) if complement else neighbours[x]
            if more == reached:
                return reached == full
            reached = more

    outer = int(len(components) > 1 and connected(False) and connected(True))
    if outer:
        roots = [C for C in components if all(neighbours[x] & C not in (0, C)
                                             for x in bits(full ^ C))]
        assert len(roots) == 1
        J = roots[0]
        R = full ^ J
        x = next(bits(R))
        body = neighbours[x] & J
        legs = J ^ body
        assert all(neighbours[y] & J == body for y in bits(R))
        for a in bits(body):
            adjacent_legs = neighbours[a] & legs
            assert adjacent_legs
            for b in bits(adjacent_legs):
                assert (prec[b] >> a) & 1 == (prec[x] >> a) & 1
            assert all((prec[a] >> z) & 1 == (prec[a] >> x) & 1 for z in bits(R))
        key, extension = row(prec, J, 0), row(prec, J, 1 << x)
        assert attachments.setdefault(key, extension) == extension

    L = max(C.bit_count() for C in components)
    u = min(2, n-L)
    ground_rows = defaultdict(Counter)
    raw = defaultdict(Counter)
    for h in range(1, L+1):
        if h in (2, 3):
            continue
        for W in masks(full, h):
            if path_component(W & -W, W, paths) != W:
                continue
            for j in range(u+1):
                for extra in masks(full ^ W, j):
                    signature = row(prec, W, extra)
                    raw[h, j][signature] += 1
                    if W in components:
                        ground_rows[h, j][signature] += 1
    corrected = {}
    for h in range(L, 0, -1):
        if h in (2, 3):
            continue
        for j in range(u+1):
            result = raw[h, j].copy()
            for (c, z), larger in corrected.items():
                if c <= h or z > j:
                    continue
                for large_row, multiplicity in larger.items():
                    for target, coefficient in correction(large_row, h, j).items():
                        result[target] -= multiplicity*coefficient
            assert result == ground_rows[h, j]
            corrected[h, j] = +result
    return sum(sum(counts.values()) for counts in ground_rows.values()), outer


def spider(inner):
    n = len(inner)
    return ((0, 0) + tuple(1 | (p << 2) for p in inner)
            + (1, 3 | (((1 << n)-1) << 2)))


def main():
    cnt = total = outer = 0
    attachments = {}
    for prec in catalogue():
        cnt += 1
        rows, roots = check(prec, attachments)
        total += rows
        outer += roots
    N = spider(())
    larger = [spider(N), spider(spider(N)), spider((0, 0, 0, 3, 6))]
    for prec in larger:
        rows, roots = check(prec, attachments)
        total += rows
        outer += roots
    print(f"Verified unique directed attachments for {outer} outer components of {len(attachments)} types.")
    print(f"Recovered all {total} marked full-component extensions on {cnt} orders "
          f"through seven vertices and {len(larger)} nested orders through twelve.")


if __name__ == "__main__":
    main()

