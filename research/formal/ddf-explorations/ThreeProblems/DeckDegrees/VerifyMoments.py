"""Verify joint degree recovery on the triangle i+j <= 14 with integer arithmetic."""
from itertools import combinations, combinations_with_replacement
import json
from math import comb
from pathlib import Path

HERE = Path(__file__).resolve().parent
POINTS = [(i, j) for i in range(15) for j in range(15 - i)]
DEGREES = [(a, d - a) for d in range(9) for a in range(d + 1)]
SLOPES = [(0, 1)] + [(1, b) for b in range(7)]
MOMENTS = [[comb(i, a) * comb(j, b) for i, j in POINTS] for a, b in DEGREES]
LINES = [[int((a*i + b*j) % 7 == r) for i, j in POINTS]
         for a, b in SLOPES for r in range(7)]
BASE = MOMENTS + LINES


def require(condition, message):
    if not condition:
        raise ValueError(message)


def newton(f):
    """Coefficient of binom(i,a) binom(j,b) is the (a,b) forward difference."""
    return [sum((-1)**(a+b-i-j)*comb(a,i)*comb(b,j)*f(i,j)
                for i in range(a+1) for j in range(b+1)) for a,b in DEGREES]


def modular_tests():
    tests = []
    for a,b in SLOPES:
        values = [(7, lambda r, k=k: int(r == k)) for k in range(7)]
        values.extend([(49, lambda r: r), (49, lambda r: comb(r,2))])
        for q,score in values:
            def f(i,j):
                return score((a*i+b*j) % 7)
            coeff = newton(f)
            for (i,j), entries in zip(POINTS, zip(*MOMENTS)):
                require((sum(h*v for h,v in zip(coeff,entries))-f(i,j)) % q == 0,
                        "incorrect projection congruence")
            tests.append((q,coeff))
    for k in range(3):
        multisets = list(combinations_with_replacement(range(7),k))
        signature = {(sum(t)%7,sum(comb(i,2) for i in t)%7) for t in multisets}
        require(len(signature) == len(multisets), "collision in a small residue multiset")
    return tests


def matrix_rank_mod(rows, p):
    a = [[v % p for v in r] for r in rows]
    pivot = 0
    for j in range(len(a[0])):
        k = next((r for r in range(pivot,len(a)) if a[r][j]),None)
        if k is None:
            continue
        a[pivot],a[k] = a[k],a[pivot]
        d = pow(a[pivot][j],-1,p)
        a[pivot] = [(x*d) % p for x in a[pivot]]
        for r in range(pivot+1,len(a)):
            d = a[r][j]
            if d:
                a[r] = [(x-d*y)%p for x,y in zip(a[r],a[pivot])]
        pivot += 1
    return pivot


def certificate():
    data = json.loads((HERE/"MomentWitness.json").read_text(encoding="utf-8"))
    require(len(POINTS)==120 and len(BASE)==101, "unexpected design matrix")
    modular_tests()
    active = set(range(len(POINTS)))
    margins = []
    for (i,j),coeff in data:
        target = POINTS.index((i,j))
        require(target in active and len(coeff)==len(BASE) and all(type(x) is int for x in coeff),
                "bad elimination row")
        values = [sum(t*y for t,y in zip(coeff,col)) for col in zip(*BASE)]
        active.remove(target)
        peak = max((abs(values[k]) for k in active),default=0)
        require(abs(values[target]) > 29*peak, "row does not separate an integer coefficient")
        margins.append((abs(values[target]),peak))
    p = 31
    rank = matrix_rank_mod([[row[k] for k in sorted(active)] for row in BASE], p)
    require(rank == len(active), "remaining columns are dependent modulo 31")
    return len(data),rank,margins


if __name__ == "__main__":
    count,rank,margins = certificate()
    print("Verified 72 projection congruences and all 36 residue multisets of size at most two.")
    print(f"Verified {count} integer dual rows and final column rank {rank} modulo 31.")
    print("Every integral measure of L1 norm at most 30 on i+j <= 14 with zero moments through degree eight is zero.")
