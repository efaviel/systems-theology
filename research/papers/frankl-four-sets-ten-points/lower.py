"""The numerical witness in the ten-point working paper, using only Python integers."""
from itertools import combinations
from math import comb

blocks = (15, 23, 27, 39, 43, 71, 75, 135, 139, 240, 263, 267, 368, 432,
          519, 523, 624, 688, 848)
copies = (286, 286, 104, 104, 44, 32, 23, 16, 15, 15)
assert len(set(blocks)) == 19 and all(0 < g < 1024 and g.bit_count() == 4 for g in blocks)
base = {0}
for g in blocks:
    base |= {x | g for x in base}
tests = []
for i in range(10):
    roots = {g for g in ((7, 11) if i < 4 else blocks) if g >> i & 1}
    tests.append({x for x in range(1024) if not (x >> i & 1)
                  or any(g & x == g for g in roots)})
    assert base <= tests[-1]


def balance(rows):
    assert all(x | y in rows for x, y in combinations(rows, 2))
    return [2 * sum((x >> i) & 1 for x in rows) - len(rows) for i in range(10)]


sums = [0] * 10
n = 0
for label, a, rows in zip(['C'] + list(range(10)), (1,) + copies, [base] + tests):
    b = balance(rows)
    n += a * len(rows)
    sums = [x + a*y for x, y in zip(sums, b)]
    print(label, len(rows), a, *b)
assert sum(copies) <= comb(13, 8)
cubes = sum(comb(13, j) for j in range(9, 14))
n += 1024 * cubes
print('selected tags', sum(copies), 'available', comb(13, 8), 'neutral tags', cubes)
print('rows', n, 'balances', sums)
print('largest marked frequency', (n + max(sums)) // 2)
assert n == 1761693 and max(sums) == -1
