"""An exact feasible pair-price table testing equal division of return walks."""
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations, permutations

def pair(i, j):
    return tuple(sorted((i,j)))

def check():
    leaves = list(range(3,103))
    extras = list(range(103,107))
    blocks = [(0,1,2,s) for s in leaves] + [(0,1,3,r) for r in extras]
    c = defaultdict(dict)
    L = defaultdict(lambda: F(1))
    c[0,1][2] = c[0,2][1] = F(1)
    c[1,2][0] = F(50,17)
    L[1,2] = F(17,50)
    for s in leaves:
        c[0,s][1] = F(17,50)
        c[1,s][0] = c[2,s][0] = F(1)
    for r in extras:
        c[0,1][r] = F(2,5)
        c[3,r][0] = F(5,2)
        c[1,r][0] = F(50,17)
        c[0,r][1] = F(1)
        L[3,r], L[1,r] = F(2,5), F(17,50)
    def price(i,j,k):
        return c[pair(i,j)].get(k,0)
    for g in blocks:
        for i,j in combinations(g,2):
            k,l = sorted(set(g)-{i,j})
            assert price(i,j,k) + price(i,j,l) >= L[k,l]/L[i,j]
    for p,row in c.items():
        loss = 5000*L[p]
        assert loss.denominator == 1 and loss>1
        assert sum(row.values()) <= 3*(loss-1)/loss
    triple_degree = Counter(t for g in blocks for t in combinations(g,3))
    g = blocks[0]
    direct = sum(price(i,j,k)*price(i,k,l) for i,j,k,l in permutations(g))
    returns = sum(F(price(i,j,k)*price(i,k,j),triple_degree[tuple(sorted((i,j,k)))])
                  for i,j,k,l in permutations(g))
    assert direct == F(67,25) and direct + returns < 3
    print("blocks",len(blocks),"focal direct",direct,"return",returns,"total",direct+returns)

if __name__ == "__main__":
    check()
