"""Find or replay orbit-averaged pair-moment proofs for common-pair rectangles."""

import argparse
from collections import Counter
from fractions import Fraction
import json
from math import lcm
from pathlib import Path


HERE = Path(__file__).resolve().parent
SETTINGS = {"35": (3, 5, (15, 10, 8)), "44": (4, 4, (3, 2, 2))}


class Rectangle:
    def __init__(self, name):
        l, r, block_weights = SETTINGS[name]
        self.n = 2 + l + r
        self.size = 1 << self.n
        self.parts = [range(2), range(2, 2 + l), range(2 + l, self.n)]
        self.masks = [sum(1 << i for i in part) for part in self.parts]
        self.family = [3 | 1 << i | 1 << j for i in self.parts[1] for j in self.parts[2]]
        self.weights = [w for w, part in zip(block_weights, self.parts) for _ in part]
        self.profile = [sum((s & p).bit_count() << (4 * i) for i, p in enumerate(self.masks))
                        for s in range(self.size)]
        self.reps = {p: s for s, p in enumerate(self.profile)}

    def key(self, a, b):
        if a == b:
            return ("x", self.profile[a])
        u, v = sorted([self.profile[a], self.profile[b]])
        return ("y", u, v, self.profile[a & b])

    def terms(self, rule):
        kind, q, a, z = rule
        if not (0 <= q < self.size and 0 <= a < self.size and 0 <= z < self.size):
            raise ValueError("mask outside the ground set")
        one = (self.size, self.size)
        if kind == 0:
            return [(a, a)], [(q, a)]
        if kind == 1:
            return [one, (q, a)], [(q, q), (a, a)]
        if kind == 2:
            return [(q, q | a)], [(q, a)]
        if kind == 3:
            if a | z != q:
                raise ValueError("incorrect excluded union")
            return [one, (q, a), (q, z)], [(a, a), (z, z), (q, q)]
        if kind in (4, 5):
            if z not in self.family:
                raise ValueError("invalid generator")
            t = a | z
            if kind == 4:
                return [(q, t)], [(q, a)]
            return [(t, t), (q, a)], [(a, a), (q, t)]
        if kind == 6:
            if q != self.size - 1:
                raise ValueError("incorrect top")
            return [(q, q)], [one]
        raise ValueError("unknown rule")

    def cost(self, s):
        return sum(w if s >> i & 1 else -w for i, w in enumerate(self.weights))

    def verify(self, cert):
        coeff = Counter()
        one = (self.size, self.size)
        if type(cert["scale"]) is not int or cert["scale"] <= 0:
            raise ValueError("nonpositive scale")
        for amount, *rule in cert["proof"]:
            if any(type(x) is not int for x in [amount,*rule]) or amount <= 0:
                raise ValueError("invalid coefficient")
            plus, minus = self.terms(rule)
            for sign, pairs in [(1, plus), (-1, minus)]:
                for a, b in pairs:
                    k = ("one",) if (a, b) == one else self.key(a, b)
                    coeff[k] += sign * amount
        for s in range(self.size):
            coeff[self.key(s, s)] -= cert["scale"] * self.cost(s)
        if any(coeff.values()):
            raise ValueError("nonzero symbolic remainder")
        return len(coeff)

    def find(self, name):
        import numpy as np
        from scipy.optimize import linprog
        from scipy.sparse import coo_matrix
        cols = {("x", p): i for i, p in enumerate(self.reps)}
        rows = {}
        def put(rule):
            pos, neg = self.terms(rule)
            row = Counter()
            rhs = 0
            for sign, pairs in [(-1, pos), (1, neg)]:
                for a, b in pairs:
                    if a == self.size:
                        rhs -= sign
                        continue
                    key = self.key(a, b)
                    if key not in cols:
                        cols[key] = len(cols)
                    row[cols[key]] += sign
            t = tuple(sorted((j, c) for j, c in row.items() if c))
            if t:
                rows.setdefault((t, rhs), rule)
        for q in self.reps.values():
            seen = set()
            for a in range(self.size):
                key = (self.profile[a], self.profile[a & q])
                if key in seen:
                    continue
                seen.add(key)
                for kind in range(3):
                    put([kind, q, a, 0])
                if a | q == q:
                    outside = q ^ a
                    inside = 0
                    while True:
                        put([3, q, a, outside | inside])
                        if inside == a:
                            break
                        inside = (inside - a) & a
                for g in self.family:
                    if a | g != a:
                        put([4, q, a, g])
                        put([5, q, a, g])
        put([6, self.size-1, 0, 0])
        items = sorted(rows.items())
        I, J, V, B = [], [], [], []
        for idx, ((entries, b), _) in enumerate(items):
            B.append(b)
            for j, v in entries:
                I.append(idx); J.append(j); V.append(v)
        M = coo_matrix((V, (I, J)), shape=(len(B), len(cols))).tocsr()
        cost = np.zeros(len(cols))
        for s in range(self.size):
            cost[cols[self.key(s, s)]] += self.cost(s)
        print(name, "LP", M.shape, flush=True)
        opt = linprog(cost, A_ub=M, b_ub=B, bounds=(0, 1), method="highs-ds",
                      options={"time_limit": 180})
        if not opt.success:
            raise RuntimeError(opt.message)
        fs = [(j, Fraction(-float(v)).limit_denominator(1_000_000))
              for j, v in enumerate(opt.ineqlin.marginals) if v < -1.e-8]
        scale = lcm(*(v.denominator for _, v in fs))
        cert = dict(scale=scale, proof=[[int(v*scale), *items[j][1]] for j, v in fs])
        self.verify(cert)
        return cert


def main():
    args = argparse.ArgumentParser(description=__doc__)
    args.add_argument("cases", nargs="*", default=["35", "44"])
    args.add_argument("--find", action="store_true")
    options = args.parse_args()
    for name in options.cases:
        rect = Rectangle(name)
        path = HERE / f"K{name}.json"
        if options.find:
            cert = rect.find(name)
            path.write_text(json.dumps(cert, separators=(",", ":")) + "\n", encoding="ascii")
        cert = json.loads(path.read_bytes())
        kinds = Counter(row[1] for row in cert["proof"])
        print(f"K{name}: {len(cert['proof'])} inequalities, denominator {cert['scale']}, "
              f"{rect.verify(cert)} used moment classes, exact integer remainder 0; rules {dict(kinds)}")


if __name__ == "__main__":
    main()

