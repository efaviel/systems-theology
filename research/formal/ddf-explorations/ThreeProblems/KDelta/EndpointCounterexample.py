"""Exact counterexample to two weighted endpoint strategies.

The code starts with 0. RUNS then alternates runs of ones and zeros, with
the last run a single one. For any nonterminal one at index j, put
D(j) = (S-j)(K(after the deletion) - K(before the deletion)). A run has
length c and first and last indices L and H. The two candidate sums are

    sum c D(H)
    sum c (D(L)+D(H))/2 + D(penultimate one)

over all one-runs except the first and last. Both sums are negative even
when the last deletion in the first run and first-gap insertion also lose.
Some other deletions increase K, so this example does not refute ascent.

All checks use rational arithmetic on runs. No expanded graph is required.
"""

from fractions import Fraction

RUNS = (
    90_000_000, 10_000_000, 7_499_999, 1, 1_875_000, 1, 468_750, 1,
    117_187, 1, 29_297, 1, 7_324, 1, 1_831, 1, 458, 1, 114, 1, 29, 1,
    7, 1, 2, 1, 1, 544_525_715_752, 1,
)


def evaluate(runs: tuple[int, ...]) -> tuple[int, Fraction]:
    """Return half-volume and K minus order plus one via the step formula."""
    assert all(c >= 0 for c in runs)
    assert len(runs) % 2 == 1 and runs[-1] > 0
    s = 0
    j = 1
    for n, c in enumerate(runs):
        if n % 2 == 0:
            s += c * (2 * j + c - 1) // 2
        j += c
    r = sum(runs[::2])
    j = 1
    p = 0
    value = Fraction(0)
    for n, c in enumerate(runs):
        b = 1 - (n % 2)
        t = p - b * j * (j - 1) // 2
        y = r + b * j
        # t and y stay fixed throughout a run. The reciprocals telescope.
        value += Fraction(2 * t * (s - t) * c, s * j * (j + c) * y)
        value -= Fraction(b * c, y)
        if b:
            p += c * (2 * j + c - 1) // 2
            r -= c
        j += c
    assert p == s and r == 0
    return s, value


def gain(position: int, changed: tuple[int, ...], direction: int) -> Fraction:
    s, old = evaluate(RUNS)
    new_s, new = evaluate(changed)
    assert new_s == s + direction * position and sum(changed) == sum(RUNS)
    return new_s * (new - old)


def main() -> None:
    a, gap = RUNS[:2]
    s, _ = evaluate(RUNS)
    assert s == 5_100_544_579_049_102
    assert sum(RUNS[::2]) == 100_000_000
    inserted = gain(a + 1, (a + 1, gap - 1) + RUNS[2:], 1)
    deleted = gain(a, (a - 1, gap + 1) + RUNS[2:], -1)
    assert inserted < 0 and deleted < 0

    right = balanced = Fraction(0)
    best = Fraction(0)
    for index in range(2, len(RUNS) - 1, 2):
        left_gap, c, right_gap = RUNS[index - 1:index + 2]
        start = 1 + sum(RUNS[:index])
        end = start + c - 1
        left = gain(
            start,
            RUNS[:index - 1] + (left_gap + 1, c - 1) + RUNS[index + 1:],
            -1,
        )
        last = gain(
            end,
            RUNS[:index] + (c - 1, right_gap + 1) + RUNS[index + 2:],
            -1,
        )
        right += c * last
        balanced += c * (left + last) / 2
        best = max(best, left, last)
    balanced += last
    assert right < 0 and balanced < 0 < best
    print("PASS exact endpoint counterexample")
    print("Scaled first insertion and deletion", float(inserted), float(deleted))
    print("Right and balanced endpoint sums", float(right), float(balanced))
    print("Best scaled deletion among tested endpoints", float(best))


if __name__ == "__main__":
    main()
