"""Exact small tests for the two-continuation proposal in D2_Raw.txt."""
from fractions import Fraction
from itertools import combinations
from random import Random

SEED = 330704658
A10 = [15, 23, 27, 39, 43, 71, 75, 135, 139, 240, 263, 267, 368, 432, 519, 523, 624, 688, 848]
M10 = [4770, 4770, 1736, 1736, 752, 545, 395, 267, 256, 256]


def example(n, blocks, multipliers):
    pairs = [2**i + 2**j for i, j in combinations(range(n), 2)]
    low = dict.fromkeys(pairs, 0)
    high = dict.fromkeys(pairs, 0)
    deficits = [0] * n
    rng = Random(SEED)
    order = list(range(n))
    rng.shuffle(order)
    for i in order:
        basis = [a for a in blocks if a >> i & 1]
        if blocks == A10 and i < 4:
            basis = [a for a in (7, 11) if a >> i & 1]
        b = {s for s in range(1 << n)
             if not s >> i & 1 or any(a & s == a for a in basis)}
        if not all((s | t) in b for s in b for t in b | set(blocks)):
            raise AssertionError("unstable test")
        for j in range(n):
            deficits[j] += multipliers[i] * sum(2 * ((s >> j) & 1) - 1 for s in b)
        for p in pairs:
            low[p] += multipliers[i] * sum(not s & p and (s | p) not in b for s in b)
            high[p] += multipliers[i] * sum(s & p == p and (s ^ p) not in b for s in b)
    if max(deficits) >= 0:
        raise AssertionError("not a strict separator")
    if not all(low[p] > high[p] for p in pairs):
        raise AssertionError("unbalanced prices")
    best = None
    for p in pairs:
        choices = [a ^ p for a in blocks if a & p == p]
        for r in range(1, min(len(choices), (n - 2) // 2) + 1):
            for matching in combinations(choices, r):
                if any(a & b for a, b in combinations(matching, 2)):
                    continue
                total = sum(low[q] for q in matching)
                if not total <= 3 * high[p]:
                    raise AssertionError("three-slot inequality")
                candidate = Fraction(total, high[p]), p, matching, total, high[p]
                best = candidate if best is None else max(candidate, best)
    print("n", n, "margins", deficits, "largest ratio over integral matchings", best)
    return best


def sunflower_counts(k):
    n = 2*k+2
    blocks = [3 | (3 << (2+2*j)) for j in range(k)]
    P = 1 << (2*k-2)
    for pivot in (0,2):
        stars = [g for g in blocks if g & (1<<pivot)]
        test = [s for s in range(1<<n)
                if not s & (1<<pivot) or any(s & g == g for g in stars)]
        row = [sum(1 if s>>i&1 else -1 for s in test) for i in range(n)]
        expected = ([-(4**k+3**k),4**k-3**k] + [3**(k-1)]*(2*k)
                    if pivot==0 else [P,P,-7*P,P]+[0]*(2*k-2))
        assert row == expected
    a,b = (k+9)*P, 2*3**k
    assert -2*3**k*a + 2*k*P*b < 0
    assert 2*3**(k-1)*a - 6*P*b < 0
    print("verified sunflower rows at",k,"petals")

def relaxed_ten():
    from NineCover import certificates
    leaves = range(2,9)
    G = [(0,1,i,j) for i,j in combinations(leaves,2) if (i,j) not in ((2,3),(4,5))]
    G.append((0,2,3,9))
    pairs = list(combinations(range(10),2))
    loss = {p:(72 if p==(0,1) else 22 if 9 in p else 40) for p in pairs}
    for p in pairs:
        comp = [tuple(x for x in g if x not in p) for g in G if set(p).issubset(g)]
        cover = {}
        i,j = p
        if p == (0,1):
            cover = dict.fromkeys(leaves,20)
        elif j == 9:
            if comp:
                assert len(comp)==1
                cover[comp[0][0]] = 40
        elif i == 0:
            cover = {1:40}
            if j in (2,3):
                cover[9] = 22
        elif i == 1:
            cover = {0:40}
        else:
            cover = {0:72}
        assert sum(cover.values()) < 2*(loss[p]-1)
        assert all(sum(cover.get(i,0) for i in q)>=loss[q] for q in comp)
    masks = {sum(1<<i for i in g) for g in G}
    _, sub = certificates()[5]
    perm = (0,1,4,8,6,5,7,2,3)
    assert all(sum(1<<perm[i] for i in range(9) if s>>i&1) in masks for s in sub)
    print("verified strict two-slot cover for",len(masks),"blocks and nine-point embedding")


if __name__ == "__main__":
    if example(4, [15], [1] * 4)[0] != 3:
        raise AssertionError("expected sharpness at four")
    example(10, A10, M10)
    example(10, [15,51,195,771], [4,4]+[1]*8)
    relaxed_ten()
    sunflower_counts(8)
