"""Check the two pair statistics, orbit sizes and deficit-one example."""
from small_maxima import TABLE, witness, group
from itertools import combinations
from math import factorial

if not __debug__:
    raise RuntimeError('Run with assertions enabled')

counts = {}
stats = []
for key, (g, spec, mult, _) in TABLE.items():
    n = len(mult)
    degrees = [sum(x & e == e for x in g) for i,j in combinations(range(n),2)
               for e in [(1 << i) | (1 << j)]]
    stats.append((degrees.count(2), sum(d % 4 == 1 for d in degrees) % 4))
    counts[n] = counts.get(n,0) + factorial(n)//len(group(n,spec))
    if n == 6:
        assert any(all(x >> i & 1 for x in g) for i in range(n))
    print(key, stats[-1])
assert counts == {5:5, 6:795, 7:210, 8:10080, 9:3780}
assert stats == list(zip([6,9,6,4,0,0,14,2,0,16],[0,0,3,1,2,2,2,3,1,3]))
example = (15,53,54,57,58)
assert not any(all(x >> i & 1 for x in example) for i in range(6))
assert witness(example,6,[7,7,7,7,11,11],{}) == [-1,-1,-1,-1,-7,-7]
print("Seed counts", counts, "and deficit-one witness checked.")
