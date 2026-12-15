"""Check all three-pair choices by summing the actual cells in an orbit basis.

The ten integer candidates come from the Lean source. This cross-check uses
a different positivity test and constructs the three exceptional tables from
the formulas in the paper. No solver, external packages or tolerance tests.
"""

from itertools import combinations
from pathlib import Path
import re
import check_photonic as p

MASKS = (3, 5, 6, 9, 10, 12)
LOW = (0, 1, 4, 5)
HIGH = (0, 2, 8, 10)
DEN = 10**12
LO = 2058171027271


class C:
    """Gaussian integer coefficients, modulo t^4-4t^2-1."""

    def __init__(self, r=0, i=0, *, v=None):
        self.v = v if v is not None else [(r, i)] + [(0, 0)] * 3

    def __neg__(self):
        return C(v=[(-r, -i) for r, i in self.v])

    def bar(self):
        return C(v=[(r, -i) for r, i in self.v])

    def __add__(self, y):
        return C(v=[p.plus_all(z) for z in zip(self.v, y.v)])

    def __sub__(self, y):
        return self + (-y)

    def __mul__(self, y):
        v = [(0, 0)] * 7
        for j, a in enumerate(self.v):
            for k, b in enumerate(y.v):
                v[j + k] = p.plus_all((v[j + k], p.prod(a, b)))
        for i in range(6, 3, -1):
            v[i - 4] = p.plus_all((v[i - 4], v[i]))
            v[i - 2] = p.plus_all((v[i - 2], p.scale(4, v[i])))
        return C(v=v[:4])

    def __bool__(self):
        return any(a or b for a, b in self.v)

    def nonnegative(self, strict=False):
        assert all(b == 0 for _, b in self.v)
        lo = sum(
            a * (LO + (a < 0)) ** k * DEN ** (3 - k) for k, (a, _) in enumerate(self.v)
        )
        assert lo >= int(strict)


t = C(v=[(0, 0), (1, 0), (0, 0), (0, 0)])
i = C(0, 1)
u = C(1, 1)
v = u.bar()
# Entries 1 and 2 have an implicit divisor sqrt(2). For any fixed
# matrix position this cancels from every zero-sum condition.
psi = [
    [C(1), v, t * u, i],
    [t, -u, v, -i],
    [C(1), u, -u, -t],
    [C(1), -t * v, -v, C(-1)],
]


def analytic():
    a = C(-2500) * (t + i)
    c = C(0, 1250) * (t + i) * (t + i) * (C(5) - t * t)
    z = C()
    yield (
        (3, 5, 9),
        [(a, a.bar(), c), (z, z, z), (-i * a, i * a.bar(), t * c), (z, z, z)],
    )
    a, b, c = C(-4000, 3000), C(-6000, -4000), C(-3000)
    inv = t * t * t - C(4) * t
    d, e = i * a * inv, -i * b * inv
    yield (
        (5, 6, 9),
        [(a, d.bar(), c), (d, a.bar(), c), (b, e.bar(), t * c), (e, b.bar(), t * c)],
    )
    a, b, c, d = C(-146, -6), C(-114, 68), C(-143, -1), C(-89, -34)
    e, f = C(-130, 720), C(-1010, -690)
    scale = C(10)
    inv = (C(9) - C(2) * t * t) * (C(1) - i * t * t)
    x, y = -i * a + i * t * b, -t * c - i * d
    g, h = inv * (-i * a + t * b + i * t * x), inv * (i * t * c + i * d + t * y)
    yield (
        (5, 9, 10),
        [
            (scale * a, scale * c, e),
            (scale * b, scale * d, f),
            (g, h, t * e),
            (scale * x - t * g, scale * y - i * t * h, t * f),
        ],
    )


def special(vec, row):
    a, b, c = row
    n = C(10000)
    A, B, F = n + a, n + b, n + c
    # Check all principal minors of the 3 by 3 correlation matrix.
    squares = [x * x.bar() for x in (A, B, F)]
    for x in squares:
        (n * n - x).nonnegative()
    z = A * B.bar() * F.bar()
    (n * n * n + z + z.bar() - n * sum(squares, C())).nonnegative()
    delta = {(0, 1): a, (0, 2): c, (0, 3): a, (1, 2): b.bar(), (1, 3): C(), (2, 3): b}
    return {
        key: vec[j] * vec[k].bar() * x for key, x in delta.items() for j, k in [key]
    }


def agrees(ds, keep):
    for mask in keep:
        for cell in range(16):
            if cell & mask != cell:
                continue
            for j, k in ds[0]:
                total = C()
                for low, d in zip(LOW, ds, strict=True):
                    for r, high in enumerate(HIGH):
                        if (low | high) & mask == cell:
                            x = d[j, k]
                            total = total + (-x if (r & (j ^ k)).bit_count() % 2 else x)
                if total:
                    return False
    return True


def read(src, name):
    body = src.split(f"def {name} : Orbit :=", 1)[1].split("\ndef ", 1)[0]
    numbers = list(map(int, re.findall(r"-?\d+", body)))
    assert len(numbers) == 64
    it = iter(numbers)
    for _ in LOW:
        A = p.eye(4, 0)
        for j in range(4):
            A[j][j] = (next(it), 0)
        for j, k in [(0, 1), (2, 3), (0, 2), (1, 3), (0, 3), (1, 2)]:
            A[j][k] = next(it), next(it)
            A[k][j] = p.conj(A[j][k])
        yield A


def centers(target):
    # 10^4 (t^2+3) S (I-Q) S* in the simultaneous eigenbasis.
    # Here S = H/sqrt(2). Per-entry Q rounding is at most 1/p.S.
    Q = list(map(p.hermitian, p.projections()))
    p.enclose(Q)
    h = [
        [(x, 0) for x in row]
        for row in [(1, 0, 1, 0), (1, 0, -1, 0), (0, 1, 0, 1), (0, 1, 0, -1)]
    ]
    for w, A in zip(LOW, target, strict=True):
        R = p.mm(p.mm(h, p.sub(p.eye(4, p.S), Q[w])), list(zip(*h)))
        for j in range(4):
            for k in range(4):
                for x, y in zip(R[j][k], A[j][k]):
                    for a in (x - 4, x + 4):
                        for b in (LO, LO + 1):
                            den = 2 * p.S * DEN**2
                            assert abs(10000 * a * (b * b + 3 * DEN**2) - den * y) < den


def verify():
    if not __debug__:
        raise RuntimeError("Run without -O")
    assert (
        LO**4 - 4 * LO**2 * DEN**2 < DEN**4 < (LO + 1) ** 4 - 4 * (LO + 1) ** 2 * DEN**2
    )
    src = (
        Path(__file__).resolve().parents[2]
        / "formal/ddf-lean/DDF/UnifiedReality/QuantumAndRelativity/PanelThreeCover.lean"
    ).read_text(encoding="utf-8-sig")
    target = list(read(src, "target"))
    centers(target)
    triples = set(combinations(MASKS, 3))
    triangles = {s for s in triples if s[0] | s[1] | s[2] != 15}
    strict = set()
    for n in range(10):
        ds = []
        for A, B in zip(target, read(src, f"alt{n}"), strict=True):
            p.positive(p.sub(p.sub(A, p.times(-1, B)), p.eye(4, 10)))
            ds.append({(j, k): C(*B[j][k]) for j in range(4) for k in range(j, 4)})
        assert any(map(bool, ds[0].values()))
        strict.update(s for s in triples if agrees(ds, s))
    boundary = set()
    for keep, rows in analytic():
        ds = [special(vec, row) for vec, row in zip(psi, rows, strict=True)]
        assert any(map(bool, ds[0].values())) and agrees(ds, keep)
        boundary.add(keep)
    assert triples == triangles | strict | boundary
    assert (len(triangles), len(strict), len(boundary)) == (4, 13, 3)
    print(
        "All 20 triples fail: 4 miss a bit, 13 strict alternatives, 3 exact boundary alternatives."
    )


if __name__ == "__main__":
    verify()
