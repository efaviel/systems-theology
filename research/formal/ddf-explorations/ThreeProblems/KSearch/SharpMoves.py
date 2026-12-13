"""Trace strict Kemeny ascent or check every canonical threshold code up to an order.

The production Lean theorem in KemenyAscent/KSearch/SharpMoves.lean proves
termination and optimality independently of this exact arithmetic experiment.
"""

import argparse
from fractions import Fraction
from itertools import product
from math import lcm


def score(word):
    """Evaluate kemenyStep from ThresholdKemenyFourRunElimination over integers."""
    n = len(word)
    volume = 2 * sum(i for i, b in enumerate(word) if b == "1")
    remaining, prefix = word.count("1"), 0
    # i and i+1 are coprime, so their product divides lcm(1,...,n).
    # The second copy of the lcm clears z, which is also at most n.
    scale = lcm(*range(1, n + 1)) ** 2
    total = (n - 1) * volume * scale
    for i, bit in enumerate(word[1:], 1):
        b = int(bit)
        w = 2 * prefix - b * i * (i - 1)
        z = remaining + b * i
        total += w * (volume - w) * (scale // (z * i * (i + 1)))
        total -= b * volume * (scale // z)
        prefix += b * i
        remaining -= b
    return Fraction(total, volume * scale)


def matrix_score(word):
    """Independently compute tr((I - P + 1πᵀ)⁻¹) - 1 from the threshold graph."""
    n = len(word)
    edges = [[int(i != j and word[max(i, j)] == "1") for j in range(n)] for i in range(n)]
    degrees = list(map(sum, edges))
    volume = sum(degrees)
    a = []
    for i, row in enumerate(edges):
        eye = [int(i == j) for j in range(n)]
        a.append([eye[j] - Fraction(row[j], degrees[i]) + Fraction(degrees[j], volume)
                  for j in range(n)] + eye)
    for j in range(n):
        pivot = next(i for i in range(j, n) if a[i][j])
        a[j], a[pivot] = a[pivot], a[j]
        a[j] = [v / a[j][j] for v in a[j]]
        for i in range(n):
            if i != j and a[i][j]:
                a[i] = [x - a[i][j] * y for x, y in zip(a[i], a[j])]
    return sum(a[i][n + i] for i in range(n)) - 1


def flips(word):
    for i in range(1, len(word) - 1):
        yield word[:i] + ("0" if word[i] == "1" else "1") + word[i + 1:]


def swap(word):
    p = word.index("1")
    if 2 <= p < len(word) - 1:
        return word[:p - 1] + "10" + word[p + 1:]
    return None


def walk(word):
    """Choose the largest gain, keeping the first listed move on a tie."""
    while True:
        current = score(word)
        print(f"{word}  K = {current}")
        candidates = [(f"flip {i}", d) for i, d in enumerate(flips(word), 1)]
        if extra := swap(word):
            candidates.append(("swap", extra))
        best, gain = word, 0
        for move, d in candidates:
            delta = score(d) - current
            print(f"  {move:8} {d}  gain {delta}")
            if delta > gain:
                best, gain = d, delta
        if not gain:
            print("Global optimum reached.")
            return
        word = best


def survey(n):
    """Count suboptimal single-flip traps and all their successful escapes."""
    values = {"0" + "".join(bits) + "1": None for bits in product("01", repeat=n - 2)}
    for word in values:
        values[word] = score(word)
        if n <= 8 and values[word] != matrix_score(word):
            raise ArithmeticError(f"Matrix disagreement at {word}")
    optimum = max(values.values())
    traps, best = [], []
    for word, value in values.items():
        if value == optimum:
            best.append(word)
        elif all(values[d] <= value for d in flips(word)):
            extra = swap(word)
            if extra is None or values[extra] <= value:
                raise ArithmeticError(f"Missing escape at {word}")
            traps.append(word)
    print(f"{n:3} {len(values):9} {len(best):7} {len(traps):7}  {traps[0] if traps else ''}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--word", help="canonical binary code, for example 00101")
    mode.add_argument("--through", type=int, metavar="N",
                      help="exhaust orders 4 to N (2^(N-2) codes at the last order)")
    args = parser.parse_args()
    if args.word is not None:
        if (len(args.word) < 4 or set(args.word) - {"0", "1"}
                or args.word[0] != "0" or args.word[-1] != "1"):
            parser.error("Expected at least four bits starting in 0 and ending in 1")
        walk(args.word)
    else:
        if args.through < 4:
            parser.error("Expected an order of at least four")
        print("  n     codes    best   traps  first trap")
        for order in range(4, args.through + 1):
            survey(order)
