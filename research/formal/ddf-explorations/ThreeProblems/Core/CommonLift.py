"""Exhaust the finite two-slice criterion for small source patterns.

Masks print in the point order specified on the command line. An
unbounded interval endpoint is written as None.
"""
from fractions import Fraction
from itertools import combinations
import argparse


def audit(n, source, weights):
    assert n <= 4 and len(weights) == n
    width = 1 << n
    universe = range(width)
    tables = {}
    for bits in range(1 << width):
        sets = tuple(i for i in universe if bits & (1 << i))
        if any(not bits & (1 << (i | j)) for i, j in combinations(sets, 2)):
            continue
        add_source = 0
        for i in sets:
            for g in source:
                add_source |= 1 << (i | g)
        score = sum(sum(w if s >> j & 1 else -w for j, w in enumerate(weights))
                    for s in sets)
        tables[bits] = (sets, add_source, score)
    tight = [d for d, (_, req, q) in tables.items() if not req & ~d and not q]
    assert all(q >= 0 for d, (_, req, q) in tables.items() if not req & ~d)
    bottom = [Fraction(0), None]
    interior = [Fraction(0), None]
    counts = [0,0]
    def constrain(interval, q, loss):
        if q > 0:
            interval[0] = max(interval[0], Fraction(loss,q))
        elif q < 0:
            val = Fraction(loss,q)
            interval[1] = val if interval[1] is None else min(val, interval[1])
        elif loss > 0:
            raise ValueError(('zero-score cardinality loss', bits, d, loss))
    for d in tight:
        upper = tables[d][0]
        allowed = sum(1 << i for i in universe if all(d & (1 << (i|j)) for j in upper))
        for bits, (sets, req, q) in tables.items():
            if req & ~d or bits & ~allowed:
                continue
            counts[0] += 1
            loss = len(sets) - len(upper)
            constrain(bottom, q, loss)
            if not req & ~bits:
                counts[1] += 1
                constrain(interior, q, loss)
    return len(tables), len(tight), counts, bottom, interior


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('n', type=int, nargs='?', default=2)
    parser.add_argument('--source', type=int, nargs='+', default=[3])
    parser.add_argument('--weights', type=int, nargs='+', default=[1,1])
    args = parser.parse_args()
    print(audit(args.n,args.source,args.weights))
