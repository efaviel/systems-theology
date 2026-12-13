"""Exact supplement to FirstGap.lean for a bounded number of ones.

Enumerate all codes below the first-gap volume thresholds by the
nondecreasing offsets of the positions of their ones. The endpoint search
uses only integral comparisons. For R through 11 this checks every order
n >= 4 in combination with first_gap_improves. This finite search is an
external computation, separate from the Lean theorem.

The code stores exactly the zero-based positions of the ones. The first
is 1 and the final one fixes n. Every tested witness preserves both bits.
"""
from argparse import ArgumentParser
from math import lcm


def solve(r):
    threshold = r * (r + (1 if r >= 8 else 2))
    budget = threshold - 1 - r * (r + 1) // 2
    limit = r + 1 + budget

    def positions(prefix, offset, remaining):
        i = len(prefix) + 1
        if i > r:
            yield prefix
            return
        # Each later offset is at least as large as the current offset.
        for x in range(offset, remaining // (r + 1 - i) + 1):
            yield from positions(prefix + (i + x,), x, remaining - x)

    scale = lcm(*range(1, r + 2)) * lcm(*range(1, limit + 1))
    assert scale % 4 == 0
    weights = {
        k: [0] + [scale // (k * (k - 1) * q) for q in range(1, limit + 1)]
        for k in range(2, r + 2)
    }
    for k, row in weights.items():
        assert all(row[q] * k * (k - 1) * q == scale for q in range(1, limit + 1))

    # The result is scale * S * (K - n + 3/2). Every denominator divides
    # scale since k and k-1 are coprime and p+k never exceeds n.
    def score(ps, s):
        k = len(ps)
        d = s - k * (k + 1) // 2
        value = k * (k - 1) * scale // 4
        for i in range(k - 1):
            p = ps[i]
            g = k * (k - 1)
            value += (2 * d * (s - d) - g * s) * weights[k][p + k]
            k -= 1
            d -= k * (ps[i + 1] - p - 1)
        return value

    # The Wave 16 telescoping identity above applies to the original code
    # and each neighbor. Cross-multiplication removes both half-volumes.
    total = pineapples = complete = inserted = deleted = 0
    min_weighted = None
    for ps in positions((1,), 0, budget):
        n = ps[-1] + 1
        if n < 4:
            continue
        total += 1
        a = 1
        while a < r and ps[a] == a + 1:
            a += 1
        s = sum(ps)
        if a == r:
            # The complete graph has no gap. Delete its penultimate bit.
            complete += 1
            if score(ps[:-2] + ps[-1:], s - ps[-2]) * s <= score(ps, s) * (s - ps[-2]):
                raise AssertionError(("complete", ps))
            continue
        if a == r - 1:
            pineapples += 1
            continue
        assert s < threshold
        original = score(ps, s)
        j = a + 1
        candidate = ps[:a] + (j,) + ps[a:]
        if score(candidate, s + j) * s > original * (s + j):
            inserted += 1
            continue
        # If the first insertion failed, use the right endpoint of every
        # subsequent nonterminal one-run and the left endpoint of the
        # terminal one-run. Weight by the number of legal deletions in the
        # run. Positivity of the sum implies one of these deletions improves.
        weighted = 0
        start = a
        for i in range(a, r):
            terminal = i == r - 1
            if not terminal and ps[i + 1] == ps[i] + 1:
                continue
            h = i - start + int(not terminal)
            if h:
                idx = start if terminal else i
                j = ps[idx]
                candidate = ps[:idx] + ps[idx + 1:]
                weighted += h * (score(candidate, s - j) * s - original * (s - j))
            start = i + 1
        if weighted <= 0:
            # Failure of this stronger test would not settle the conjecture.
            # Inspect every legal flip before reporting such a case.
            improving = []
            for bit in range(1, n - 1):
                if bit in ps:
                    other = tuple(x for x in ps if x != bit)
                    volume = s - bit
                else:
                    other = tuple(sorted((*ps, bit)))
                    volume = s + bit
                if score(other, volume) * s > original * volume:
                    improving.append(bit)
            raise AssertionError(("weighted endpoint failure", ps, weighted, improving))
        if min_weighted is None or weighted * min_weighted[1] < min_weighted[0] * s:
            min_weighted = weighted, s, ps
        deleted += 1
    assert total == complete + pineapples + inserted + deleted
    print(r, total, complete, pineapples, inserted, deleted,
          None if min_weighted is None else min_weighted[2], flush=True)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--through", type=int, default=11)
    args = parser.parse_args()
    print("R low_volume complete pineapple insertion deletion minimum_weighted_case")
    for count in range(2, args.through + 1):
        solve(count)

