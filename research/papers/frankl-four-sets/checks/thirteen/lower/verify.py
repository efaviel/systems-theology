"""An explicit deficient extension for the thirteen-point lower bound."""
from itertools import combinations
from math import comb

V = range(13)
parts = [(0,1), (2,3), (4,5), (6,7), (8,9,10,11), (12,)]
cores = (7, 11, 112, 176)
G = [15,240]
for c in cores:
    G += [c | (1 << i) for i in range(4 if c < 16 else 8, 13)]
G += [(1 << 12) | sum(1 << i for i in t) for t in combinations(range(8,12), 3)]
assert len(G) == len(set(G)) == 34 and all(e.bit_count()==4 for e in G)

def balances(f):
    return [2*sum(1 for row in f if row >> i & 1) - len(f) for i in V]

E = {0}
for edge in G:
    E |= {s | edge for s in E}
betas = []
sizes = []
for i in V:
    generators = [s for s in G + list(cores) if s >> i & 1]
    B = {x for x in range(1 << 13) if not (x >> i & 1) or any(x & s == s for s in generators)}
    assert E <= B
    betas.append(balances(B))
    sizes.append(len(B))
M = [[sum(betas[i][C[0]] for i in A) for A in parts] for C in parts]

counts = [m for part,m in zip(parts,(159,58,27,10,2,3)) for _ in part]
balance = [b+sum(counts[i]*betas[i][j] for i in V) for j,b in enumerate(balances(E))]
assert sum(counts) == 519 <= comb(12,6)
full = sum(comb(12,t) for t in range(7,13))
total = len(E) + sum(c*s for c,s in zip(counts,sizes)) + (1<<13)*full
print('base',len(E),balances(E))
print('grouped balance matrix, columns are classes of traces')
for row in M:
    print(*row)
print('total rows',total,'balances',balance)
assert max(balance) < 0
