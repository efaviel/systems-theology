"""Check the finite inequalities in NearFull.tex using integer arithmetic."""

from bisect import bisect_right
from math import comb, gcd


def direction_cutoff(size):
    degree = size - 1
    total = 0
    width = 0
    while total <= degree:
        width += 1
        totient = sum(gcd(j, width) == 1 for j in range(1, width + 1))
        total += 3 * width * totient
    return width


def separated(degree, multiplicity, mass):
    return multiplicity > degree or (
        comb(degree + multiplicity, multiplicity)
        > mass**2 * comb(degree, multiplicity)
    )


def verify(k):
    # Interior order of the unfolded five-port construction.
    m = 5 * (k // 4) + 66
    assert separated(m - 2, k - 1, m * (m - 1)), ("interval", k)
    width = direction_cutoff(m)
    assert separated((m - 1) * width, k, 2 * m), ("degrees", k)

    # t is the smaller maximum size of a homogeneous set. The other
    # maximum h has binom(h,k) <= binom(t,k) * 2**(m-t).
    counts = [comb(t, k) for t in range(k, m + 1)]
    cutoff = k + 1
    lower = [comb(h + cutoff, cutoff) for h in range(k, m + 1)]
    upper = [comb(h, cutoff) for h in range(k, m + 1)]
    for t in range(k, m + 1):
        limit = counts[t - k] * 2 ** (m - t)
        i = bisect_right(counts, limit) - 1
        assert lower[i] > 4 * 9 ** (m - t) * upper[i], ("homogeneous", k, t, k + i)


def gram_check():
    # A direct calculation of the endpoint of the discrete orthogonal basis.
    for n in range(1, 13):
        for j in range(n + 1):
            values = []
            for x in range(n + 1):
                value = 0
                for i in range(j + 1):
                    y = x + i
                    term = comb(y, j) * comb(n + j - y, j)
                    value += (-1) ** i * comb(j, i) * term
                values.append(value)
            assert values[0] == (-1) ** j * comb(n, j)
            assert sum(v * v for v in values) == comb(2 * j, j) * comb(n + j + 1, 2 * j + 1)
            for s in range(j):
                assert sum(v * comb(x, s) for x, v in enumerate(values)) == 0


if __name__ == "__main__":
    gram_check()
    for k in range(265, 792):
        verify(k)
    print("Discrete orthogonality checked up to degree 12.")
    print("All three integer certificates passed for every k from 265 through 791.")
