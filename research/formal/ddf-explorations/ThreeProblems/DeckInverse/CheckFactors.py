"""Exact checks for the eight-sevenths histogram window and factor offsets."""
from collections import defaultdict
from itertools import accumulate, combinations, permutations
from math import comb, factorial
from random import Random


def multiply_linear(p, constant, slope):
    result = [0]*(len(p) + 1)
    for i, coefficient in enumerate(p):
        result[i] += constant*coefficient
        result[i+1] += slope*coefficient
    return result


def check_window():
    left, right = [1], [1]
    for constant, slope in [(1, 1), (2, 1), (2, 1)] + [(13+j, 13) for j in range(2, 15)]:
        left = multiply_linear(left, constant, slope)
    for j in range(1, 9):
        right = multiply_linear(multiply_linear(right, 8+j, 8), 8+j, 8)
    difference = [a-b for a, b in zip(left, right)]
    assert len(difference) == 17 and min(difference) > 0
    assert difference[0] == 230337499392000000 and difference[-1] == 21400129881597
    assert 8*factorial(14) == 429*factorial(8)**2
    left, right = [1], [1]
    for constant, slope in [(14, 1)]*3 + [(13*14+j, 13) for j in range(2, 15)]:
        left = multiply_linear(left, constant, slope)
    for j in range(1, 9):
        right = multiply_linear(multiply_linear(right, 8*14+j, 8), 8*14+j, 8)
    marked_difference = [a-b for a, b in zip(left, right)]
    assert len(marked_difference) == 17 and min(marked_difference) > 0
    assert marked_difference[0] == 3216664735796346381184555008000
    assert marked_difference[-1] == 21400129881597
    for d in range(1, 15):
        assert factorial(13*d+1)*factorial(d-1)*factorial(d)**2 > 4*d*d*factorial(8*d)**2
    for k in range(7, 2048):
        d = k//7
        assert comb(2*k-d+1, k) > 4*d*d*comb(k, d-1)*comb(k+d, d)**2
    assert 56*(11*2**9+9+comb(9, 2)-3) == 317744
    assert 56*(2**10-1+9*(1-2)+comb(9, 2)-2) == 58688
    print("All 34 recurrence coefficients are positive. The endpoint checks passed through k=2047.")


def offsets_from_moments(m, size, moments):
    count = moments[0]
    power = [count]
    elementary = [1]
    stirling = [1]
    for j in range(1, count+1):
        next_row = [0]*(j+1)
        for i, previous in enumerate(stirling):
            next_row[i] += i*previous
            next_row[i+1] += previous
        stirling = next_row
        power.append(sum(s*factorial(i)*moments[i] for i, s in enumerate(stirling)))
        numerator = sum((-1)**(i-1)*elementary[j-i]*power[i] for i in range(1, j+1))
        assert numerator % j == 0
        elementary.append(numerator//j)
    roots = []
    for x in range(m-size+1):
        value = 1
        for j, coeff in enumerate(elementary[1:], 1):
            value = value*x + (-1)**j*coeff
        if value == 0:
            roots.append(x)
    assert len(roots) == count
    return roots


def compositions(n):
    if n == 0:
        yield []
    for i in range(1, n+1):
        for tail in compositions(n-i):
            yield [i] + tail


def check_blocks(parts, rng):
    m = sum(parts)
    k = (7*m+7)//8
    if k < 4 or max(parts) >= k:
        return
    by_type = defaultdict(list)
    for s, offset in zip(parts, accumulate([0]+parts)):
        if s >= 2:
            by_type[s, rng.randrange(3)].append(offset)
    for (s, _), offsets in by_type.items():
        assert len(offsets) <= k-s
        moments = [sum(comb(x, j) for x in offsets) for j in range(len(offsets)+1)]
        assert offsets_from_moments(m, s, moments) == offsets


def check_spiders():
    from CheckHomogeneous import catalogue
    checked = forbidden = 0
    for prec in catalogue():
        n = len(prec)
        if n < 4:
            continue
        vertices = tuple(range(n))
        def below(x, y):
            return bool(prec[y] >> x & 1)
        def adjacent(x, y):
            return below(x, y) or below(y, x)
        paths = set()
        for four in combinations(vertices, 4):
            degrees = sorted(sum(adjacent(x, y) for y in four) for x in four)
            if degrees == [1, 1, 2, 2]:
                paths.add(four)
        sparse = all(sum(four in paths for four in combinations(five, 4)) <= 1
                     for five in combinations(vertices, 5))
        forbidden += (n == 5 and not sparse)
        if not sparse:
            continue
        def connected(complement):
            reached = {0}
            while True:
                neighbours = {y for y in vertices if any(
                    x != y and adjacent(x, y) != complement for x in reached)}
                more = reached | neighbours
                if more == reached:
                    return len(reached) == n
                reached = more
        if not connected(False) or not connected(True):
            continue
        def context(a, b, x, y):
            if not (below(a, b) and below(a, x) and below(y, b)):
                return False
            if adjacent(a, y) or adjacent(b, x) or adjacent(x, y):
                return False
            return all(below(a, z) and below(z, b) and not adjacent(x, z)
                       and not adjacent(y, z) for z in set(vertices) - {a, b, x, y})
        assert any(context(*roles) for roles in permutations(vertices, 4))
        checked += 1
    print(f"Checked all {checked} directed sparse spiders through seven points; "
          f"{forbidden} of the 63 five-point posets contain overlapping N orders.")


def check_absorption_and_growth():
    from CheckHomogeneous import bits, catalogue
    checked_modules = connected_orders = 0
    for prec in catalogue():
        n = len(prec)
        full = (1 << n) - 1
        neighbours = [prec[i] | sum(1 << x for x in range(n) if prec[x] >> i & 1)
                      for i in range(n)]
        for mask in range(1, full):
            if any(neighbours[x] & mask not in (0, mask) for x in bits(full ^ mask)):
                continue
            checked_modules += 1
            absorbed = mask
            for x in bits(full ^ mask):
                if prec[x] & mask and (neighbours[x] ^ prec[x]) & mask:
                    absorbed |= 1 << x
            for x in bits(full ^ absorbed):
                incidence = neighbours[x] & absorbed
                assert incidence == 0 or (incidence == absorbed
                       and (prec[x] & absorbed) in (0, absorbed))
            if any(neighbours[x] & mask == 0 for x in bits(full ^ mask)):
                assert absorbed != full

        if n < 4:
            continue
        paths = [sum(1 << x for x in four) for four in combinations(range(n), 4)
                 if sorted(sum(bool(neighbours[x] >> y & 1) for y in four)
                           for x in four) == [1, 1, 2, 2]]
        reached = 1
        while True:
            more = reached
            for path in paths:
                if path & reached:
                    more |= path
            if more == reached:
                break
            reached = more
        if reached != full:
            continue
        possible = set(paths)
        for size in range(4, n):
            possible |= {old | path for old in possible if old.bit_count() == size
                         for path in paths if (path & ~old).bit_count() == 1}
        assert full in possible
        connected_orders += 1
    print(f"Checked absorption on {checked_modules} graph modules and one-point growth "
          f"in all {connected_orders} path-connected comparability orders through seven points.")


def main():
    check_window()
    check_spiders()
    check_absorption_and_growth()
    rng = Random(739108)
    for m in range(4, 13):
        for parts in compositions(m):
            check_blocks(parts, rng)
    for _ in range(500):
        m = rng.randrange(14, 98)
        breaks = sorted(rng.sample(range(1, m), rng.randrange(1, min(20, m))))
        check_blocks([y-x for x, y in zip([0]+breaks, breaks+[m])], rng)
    print("Newton reconstruction passed over every composition at m=4..12 and 500 larger partitions.")


if __name__ == "__main__":
    main()

