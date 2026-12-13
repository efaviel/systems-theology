"""Inspect the binary certificates in the Lean sources using only the standard library.

Running this file is optional. Lean proves the search rules and checks every certificate.
Here the signed shares are computed from the displayed weights, and an independent
enumeration of edge masks checks which labels remain after the eleven moves.
"""

from itertools import combinations
from pathlib import Path
import re


ROOT = Path(__file__).resolve().parent
EDGES = list(reversed(list(combinations(range(6), 2))))


def bits(mask):
    while mask:
        b = mask & -mask
        yield b.bit_length() - 1
        mask ^= b


def require(condition, message):
    if not condition:
        raise ValueError(message)


def generators(name):
    if name == "completeFive":
        return {31 ^ (1 << i) for i in range(5)}
    return {63 ^ (1 << EDGES[i][0]) ^ (1 << EDGES[i][1])
            for i in bits(int(name.removeprefix("pattern")))}


def check_tree(name, blocks, weights, depth, code):
    score = [sum(w if x >> j & 1 else -w for j, w in enumerate(weights))
             for x in range(1 << len(weights))]
    counts = [0, 0]

    def visit(tree, left, present, absent, budget):
        if budget <= 0:
            return
        require(left > 0, f"{name} ran out of proof depth")
        a = (tree >> 1) & 63
        if tree & 1:
            counts[1] += 1
            b = (tree >> 7) & 63
            x = a | b
            require(a in present and (b in present or b in blocks) and x not in present,
                    f"{name} used an unjustified union")
            if x not in absent:
                visit(tree >> 13, left - 1, present | {x}, absent, budget - max(score[x], 0))
        else:
            counts[0] += 1
            require(a < len(score) and a not in present | absent, f"{name} used an invalid split")
            jump = (tree >> 7) & 1048575
            visit((tree >> 27) % (1 << jump), left - 1, present | {a}, absent,
                  budget - max(score[a], 0))
            visit(tree >> (27 + jump), left - 1, present, absent | {a},
                  budget - max(-score[a], 0))

    require(len(weights) in (5, 6) and sum(weights) > 0, f"{name} has invalid weights")
    visit(code, depth, set(), set(), sum(max(-c, 0) for c in score))
    return counts


def inspect_file(filename):
    text = (ROOT / filename).read_text(encoding="utf-8")
    proofs = re.findall(
        r"theorem (completeFive|pattern[0-9]+) :.*?\(k := (\d+)\).*?"
        r"\(code := (0x[0-9a-f]+)\)\s*!\[([0-9, ]+)\]", text, re.DOTALL)
    totals = [0, 0]
    verified = set()
    for name, depth, code, weight_text in proofs:
        weights = [int(w) for w in weight_text.split(",")]
        counts = check_tree(name, generators(name), weights, int(depth), int(code, 16))
        totals = [a + b for a, b in zip(totals, counts)]
        verified.add(name)
    print(f"{filename} verified {len(proofs)} trees, {totals[0]} splits and {totals[1]} forced unions")
    return verified


def check_masks(verified):
    core = (ROOT / "Core.lean").read_text(encoding="utf-8").split("def moves", 1)[1]
    moves = []
    for label, code in re.findall(r"\((\d+), (\d+)\)", core):
        p = [(int(label) >> (4 * i)) & 15 for i in range(6)]
        require(sorted(p) == list(range(6)), "Invalid vertex labeling")
        induced = [EDGES.index(tuple(sorted((p[a], p[b])))) for a, b in EDGES]
        require(all((int(code) >> (4 * i)) & 15 == j for i, j in enumerate(induced)),
                "Invalid edge labeling")
        moves.append(induced)
    require(len(moves) == 11, "Missing permutations")
    for size in (6, 7):
        total, left, exceptional = 0, 0, 0
        for indices in combinations(range(15), size):
            total += 1
            x = sum(1 << i for i in indices)
            if any(sum(((x >> j) & 1) << i for i, j in enumerate(p)) > x for p in moves):
                continue
            left += 1
            name = f"pattern{x}"
            if name not in verified:
                require(size == 6 and any(all(g >> j & 1 for g in generators(name))
                                           for j in range(6)), f"Uncovered mask {x}")
                exceptional += 1
        print(f"{size} blocks on six points, {total} masks, {left} retained, "
              f"{exceptional} left by the weight check with a common point")


if __name__ == "__main__":
    names = inspect_file("Patterns.lean") | inspect_file("SixLocal.lean")
    require(len(names) == 42 and "completeFive" in names, "Incomplete configuration list")
    check_masks(names)
