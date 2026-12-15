"""Recompute the IBM hardware tables offline from integer counts, Python 3.10+."""

import csv
from itertools import product
from math import isclose, log, sqrt
from pathlib import Path
from random import Random

PROBES = ("Z+", "Z-", "X+", "X-", "Y+", "Y-")
TAU = (0.20, 0.10, 0.05)
MASKS = (3, 5, 6)
WORDS = tuple(f"{i:03b}" for i in range(8))
INPUT = Path(__file__).with_name("ibm-counts.csv")
N = 3 * 8192
# Seven distinct nontrivial events per pair up to complementation.
TESTS = len(TAU) * (len(PROBES) * len(MASKS) * 7 + 2)
EPS = sqrt(log(2 * TESTS / 0.025) / N)


def read_counts(path=INPUT):
    blocks = {}
    with path.open(newline="", encoding="utf-8") as f:
        rows = csv.DictReader(f)
        for label, seed, shots in [("pilot", 1701, 4096), ("replica", 1701, 4096)] + [
            (f"main{i}", 4100 + i, 8192) for i in range(3)
        ]:
            block = blocks[label] = {}
            settings = (0.10,) if not label.startswith("main") else TAU
            keys = list(product(settings, (1, 2), PROBES))
            Random(seed).shuffle(keys)
            for order, key in enumerate(keys):
                row = next(rows, None)
                if not row or (
                    row["job"],
                    int(row["order"]),
                    float(row["tau"]),
                    int(row["r"]),
                    row["probe"],
                ) != (label, order, *key):
                    raise ValueError(
                        f"Unexpected or missing circuit at {label} position {order}"
                    )
                hist = tuple(int(row[w]) for w in WORDS)
                if min(hist) < 0 or sum(hist) != shots:
                    raise ValueError(f"Invalid counts in {label} position {order}")
                block[key] = hist
        if next(rows, None) is not None:
            raise ValueError("Extra row")
    return blocks


def pool(blocks):
    return {
        key: tuple(
            map(sum, zip(*(blocks[f"main{n}"][key] for n in range(3)), strict=True))
        )
        for key in blocks["main0"]
    }


def marginal(row, mask):
    return [
        sum(x for w, x in enumerate(row) if w & mask == cell)
        for cell in range(8)
        if cell & mask == cell
    ]


def tv(delta):
    return sum(map(abs, delta)) / 2


def stats(counts, t):
    """All quantities are probabilities, with no measurement error correction."""

    def dist(r, probe):
        v = counts[t, r, probe]
        return [x / sum(v) for x in v]

    pair = {}
    for q in PROBES:
        diff = [a - b for a, b in zip(dist(1, q), dist(2, q), strict=True)]
        for mask in MASKS:
            pair[q, mask] = marginal(diff, mask)
    odd = [sum(dist(r, "Z+")[w] for w in (1, 2, 4, 7)) for r in (1, 2)]
    # Each Z- shot has a single bounded score: number of 11 pairs / 3.
    score = sum(pair["Z-", mask][-1] for mask in MASKS) / 3
    cells = max(abs(x) for row in pair.values() for x in row)
    pair_tv = max(tv(row) for row in pair.values())
    z_tv = max(tv(pair["Z+", m]) for m in MASKS)
    z_cell = max(abs(x) for m in MASKS for x in pair["Z+", m])
    full_tv = tv([a - b for a, b in zip(dist(1, "Z+"), dist(2, "Z+"), strict=True)])
    gap = odd[1] - odd[0]
    # A qubit bound if the six prepared states are trusted (see the supplement).
    axes = [max(tv(pair[q, m]) for q, m in pair if q[0] == axis) for axis in "XYZ"]
    trusted = sqrt(sum((x + EPS) ** 2 for x in axes))
    if not (
        z_tv <= full_tv + 1e-12
        and abs(gap) <= full_tv + 1e-12
        and cells <= pair_tv + 1e-12
    ):
        raise ArithmeticError("Contraction check failed")
    return dict(
        M=odd[0],
        N=odd[1],
        gap=gap,
        Zcell=z_cell,
        Zpair=z_tv,
        Zfull=full_tv,
        cell=cells,
        pair=pair_tv,
        score=score,
        trusted=trusted,
    )


def check_ideal():
    # Self-test the reported statistics on independent exact Z and coherent laws.
    for t in TAU:
        data = {}
        for r in (1, 2):
            a = 1 / (4 * r)
            b = r * t * t
            for q in PROBES:
                x, y = {"Z+": (1, 0), "Z-": (0, 1)}.get(q, (0.5, 0.5))
                row = [(0.25 - a) * x] * 8
                row[7] += (1 - 4 * b) * y
                for w, sign in zip((0, 3, 5, 6), ("X+", "X-", "Y-", "Y+"), strict=True):
                    row[w] = a * x + b * y
                    if sign[0] == q[0]:
                        row[w] += (1 if q == sign else -1) * t / 2
                if min(row) < -1e-13 or not isclose(sum(row), 1):
                    raise ArithmeticError("Ideal normalization")
                data[t, r, q] = row
        result = stats(data, t)
        for key, value in dict(
            gap=0.5, Zpair=0, Zfull=0.5, score=3 * t * t, cell=3 * t * t, pair=3 * t * t
        ).items():
            if not isclose(result[key], value, abs_tol=1e-12):
                raise ArithmeticError(f"Ideal comparison failed for {key}")


def certified_minimum(data, t, r, resolution=10**7):
    """Use only pair probabilities to bracket the smallest singular value.

    Walsh characters of weight at most two give orthonormal coordinates
    for the projected frame. The factors 1/sqrt(8) and 1/sqrt(2) combine.
    """
    from fractions import Fraction as F

    def walsh(q, mask):
        pair = next(m for m in MASKS if mask & m == mask)
        v = data[t, r, q]
        if sum(v) != N:
            raise ValueError("Need all three main jobs")
        cells = [i for i in range(8) if i & pair == i]
        return F(
            sum(
                (-1) ** ((w & mask).bit_count()) * c
                for w, c in zip(cells, marginal(v, pair), strict=True)
            ),
            N,
        )

    frame = []
    for mask in range(7):
        x = [walsh(q, mask) for q in PROBES]
        frame.append([sum(x) / 12] + [(x[i] - x[i + 1]) / 4 for i in (0, 2, 4)])
    gram = [[sum(v[i] * v[j] for v in frame) for j in range(4)] for i in range(4)]

    def passes(k):
        # Positive pivots iff the Gram matrix strictly exceeds (k/resolution)^2 I.
        g = [v.copy() for v in gram]
        for i in range(4):
            g[i][i] -= F(k, resolution) ** 2
            if g[i][i] <= 0:
                return False
            for j in range(i + 1, 4):
                for col in range(i + 1, 4):
                    g[j][col] -= g[i][j] * g[i][col] / g[i][i]
        return True

    lo, hi = 0, 2 * resolution
    if passes(hi):
        raise ArithmeticError("Increase upper limit")
    while hi > lo + 1:
        m = (lo + hi) // 2
        if passes(m):
            lo = m
        else:
            hi = m
    return lo / resolution, hi / resolution


def check_comparisons(main, blocks):
    """Repeat the maximization directly over all 16 possible two-bit events."""
    for t in TAU:
        events = []
        for mask in MASKS:
            cells = [j for j in range(8) if j & mask == j]
            for choice in range(16):
                selected = {v for j, v in enumerate(cells) if choice >> j & 1}
                for q in PROBES:
                    events.append(
                        abs(
                            sum(
                                main[t, 1, q][i] - main[t, 2, q][i]
                                for i in range(8)
                                if i & mask in selected
                            )
                        )
                        / N
                    )
        if not isclose(max(events), stats(main, t)["pair"]):
            raise ArithmeticError("Total variation differs from event enumeration")
    if (
        round(stats(main, 0.05)["gap"] * N) != 10667
        or round(stats(main, 0.05)["pair"] * N) != 409
        or round(100 * stats(blocks["replica"], 0.1)["gap"], 2) != 41.36
    ):
        raise ArithmeticError("Check the reported hardware comparison")
    print("All pair-event maxima verified by enumeration.")


def calibration(data):
    # Split total failure probability equally between TV comparisons and frames.
    radius = (sqrt(5 / 2) + sqrt(10 / 3 * log(6 / 0.025))) / sqrt(N)
    print(f"Simultaneous frame radius {radius:.8f} (six settings, alpha 0.025)")
    print("tau  r   projected interval        trusted lower   unknown qubit lower")
    floors = iter([859, 867, 344, 328, 63, 74])
    for t, r in product(TAU, (1, 2)):
        lo, hi = certified_minimum(data, t, r)
        floor = max(0, lo - radius)
        if int(floor * 10000 / sqrt(3)) != next(floors):
            raise ArithmeticError("Check the reported calibration bound")
        print(
            f"{t:.2f} {r}   [{lo:.7f}, {hi:.7f}]      {floor:.6f}        {floor / sqrt(3):.6f}"
        )


if __name__ == "__main__":
    check_ideal()
    blocks = read_counts()
    main = pool(blocks)
    print(
        "Fez pilot and Marrakesh check 49,152 shots each | Fez main 884,736 shots | Results in percentage points"
    )
    print(
        f"Simultaneous pair radius (alpha 0.025) {100 * EPS:.4f} pp over {TESTS} contrasts"
    )
    print("run    tau  " + " ".join(f"{key:>7}" for key in stats(main, 0.1)))
    for label, data in [*blocks.items(), ("pool", main)]:
        for t in (0.1,) if label in ("pilot", "replica") else TAU:
            result = stats(data, t)
            if label != "pool":
                result.pop("trusted")
            print(
                f"{label:<6} {t:.2f} "
                + " ".join(f"{100 * v:7.3f}" for v in result.values())
            )

    check_comparisons(main, blocks)
    calibration(main)
