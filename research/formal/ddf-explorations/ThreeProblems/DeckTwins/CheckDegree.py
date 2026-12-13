"""Replay finite checks for the color interpolation and degree estimates."""

from collections import Counter
from itertools import permutations, product
from math import prod


def multiply_by_root(polynomial, root):
    coefficients = [0] * (len(polynomial) + 1)
    for degree, value in enumerate(polynomial):
        coefficients[degree] -= root * value
        coefficients[degree + 1] += value
    return coefficients


def divide_by_root(polynomial, root):
    quotient = [0] * (len(polynomial) - 1)
    carry = 0
    for degree in range(len(quotient), 0, -1):
        carry = polynomial[degree] + root * carry
        quotient[degree - 1] = carry
    return quotient


def evaluate(polynomial, point):
    value = 0
    for coefficient in reversed(polynomial):
        value = point * value + coefficient
    return value


def check_tuples():
    alphabet = (-2, 0, 3, 7)
    verified = 0
    for size in range(1, len(alphabet) + 1):
        labels = alphabet[:size]
        for counts in product(range(1, 4), repeat=size):
            stock = dict(zip(labels, counts))
            for target in labels:
                for arity in range(1, stock[target] + 1):
                    cutoff = [1]
                    for label in labels:
                        cap = arity - 1 if label == target else min(arity, stock[label])
                        for _ in range(cap):
                            cutoff = multiply_by_root(cutoff, label)
                    normalizer = prod(
                        (target - label) ** min(arity, stock[label])
                        for label in labels if label != target
                    )
                    for sample in product(labels, repeat=arity):
                        if any(count > stock[label] for label, count in Counter(sample).items()):
                            continue
                        polynomial = cutoff
                        for point in sample[:-1]:
                            polynomial = divide_by_root(polynomial, point)
                        observed = evaluate(polynomial, sample[-1])
                        expected = normalizer if sample == (target,) * arity else 0
                        assert observed == expected, (stock, target, sample, observed, expected)
                        verified += 1
    return verified


def partitions(total, minimum=1):
    if total == 0:
        yield ()
        return
    for first in range(minimum, total + 1):
        for tail in partitions(total - first, first):
            yield (first,) + tail


def pair_cost(frequencies):
    # The input is increasing, so the earlier entry is the minimum of each pair.
    return sum(count * (len(frequencies) - i - 1) for i, count in enumerate(frequencies))


def check_histograms(limit):
    verified = 0
    equalities = 0
    for total in range(1, limit + 1):
        bound = (total - 1) ** 2 // 4 + 3
        for frequencies in partitions(total):
            colors = len(frequencies)
            extra = total - colors
            omitted = max(0, colors - extra - 2)
            # Omitting the smallest frequencies attains the largest partial cost.
            cost = pair_cost(frequencies) - pair_cost(frequencies[:omitted])
            assert cost <= bound, (frequencies, cost, bound)
            verified += 1
            equalities += cost == bound
    return verified, equalities



def check_fences(maximum):
    checked = 0
    for s in range(2, maximum + 1):
        width = s + 2
        rows = [
            (j, width + j) for j in range(1, s + 1)
        ] + [(0,), (width,), (width - 1,), (2 * width - 1,), (2 * width,)]
        target_rows = rows.copy()
        target_rows[s + 2], target_rows[s + 3] = target_rows[s + 3], target_rows[s + 2]
        edges = set()
        for copy in range(2):
            for j in range(width - 1):
                left = copy * width + j
                right = left + 1
                edges.add((left, right) if j % 2 == 0 else (right, left))
        for mask in range(1 << len(rows)):
            chosen = [i for i in range(len(rows)) if (mask >> i) & 1]
            source = [x for i in chosen for x in rows[i]]
            target = {x for i in chosen for x in target_rows[i]}
            source_edges = [(a, b) for a, b in edges if a in source and b in source]
            target_edges = {(a, b) for a, b in edges if a in target and b in target}
            same = False
            if len(source_edges) == len(target_edges):
                for block_images in product(*(permutations(target_rows[i]) for i in chosen)):
                    image = dict(zip(source, (y for block in block_images for y in block)))
                    if all((image[a], image[b]) in target_edges for a, b in source_edges):
                        same = True
                        break
            required = (all(i in chosen for i in range(s))
                        and any(i in chosen for i in (s, s + 1))
                        and any(i in chosen for i in (s + 2, s + 3)))
            assert same != required, (s, mask, same, required)
            checked += 1
    return checked


if __name__ == "__main__":
    print("Feasible Hermite tuples", check_tuples())
    count, equalities = check_histograms(35)
    print("Frequency histograms through 35 positions", count)
    print("Histograms attaining the degree bound", equalities)

    print("Directed fence color restrictions through seven internal colors", check_fences(7))

