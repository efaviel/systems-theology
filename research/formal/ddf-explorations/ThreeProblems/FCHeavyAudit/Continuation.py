"""Exact saturation penalties for the rooted robust patterns in FCAsym."""
from ast import Assign, Name, literal_eval, parse
from fractions import Fraction
from itertools import permutations
from pathlib import Path
from runpy import run_path

ROOT = Path(__file__).resolve().parent.parent
PATTERNS = ROOT / "FCAsym" / "RobustAudit.py"
DESIGN_PATTERNS = ROOT / "FCDesign" / "ScoreProofs.py"


def penalty(n, generators, weights):
    """Maximize the mean positive row cost from a single defect."""
    assert len(weights) == n and len(set(generators)) == len(generators)
    assert all(0 < g < (1 << n) and g.bit_count() == 3 for g in generators)
    orders = tuple(permutations(generators))
    positive_row = []
    for mask in range(1 << n):
        row = sum(w if mask >> i & 1 else -w for i, w in enumerate(weights))
        possible_losses = sum((mask & g) == 0 for g in generators)
        positive_row.append(max(0, row + possible_losses))
    maximum = Fraction(0)
    for edge in generators:
        for source in range(1 << n):
            if source & edge == edge:
                continue
            total = 0
            for order in orders:
                possible = {source | edge}
                for later in order[order.index(edge) + 1:]:
                    possible |= {mask | later for mask in possible}
                total += sum(positive_row[mask] for mask in possible)
            maximum = max(maximum, Fraction(total, len(orders)))
    return maximum


def main():
    catalogues = run_path(str(PATTERNS))
    for node in parse(DESIGN_PATTERNS.read_text(encoding="utf-8-sig")).body:
        if isinstance(node, Assign) and len(node.targets) == 1:
            target = node.targets[0]
            if isinstance(target, Name) and target.id in {"CUBIC", "PULAJ"}:
                catalogues[target.id] = literal_eval(node.value)
    expected = {"FOUR": (Fraction(33, 2), Fraction(197, 12), 32, Fraction(203, 6),
                         Fraction(121, 6), Fraction(229, 12), Fraction(173, 4),
                         Fraction(173, 4), Fraction(173, 4), 47),
                "THREE": (11, Fraction(62, 3), 114),
                "CONTINUATIONS": (Fraction(1027, 12), Fraction(106, 3), Fraction(83, 6),
                                  Fraction(1421, 12), Fraction(389, 6), Fraction(247, 6),
                                  Fraction(109, 4), Fraction(887, 4)),
                "CUBIC": (27, Fraction(389, 6), Fraction(70, 3), 54, Fraction(19, 2),
                          Fraction(635, 12), Fraction(241, 6)),
                "PULAJ": (384, Fraction(322, 3), 854)}
    for family, target in expected.items():
        penalties = tuple(penalty(*pattern) for pattern in catalogues[family])
        assert penalties == target
        limit = 49*max(penalties)
        ceiling = -(-limit.numerator // limit.denominator)
        print(f"{family} penalties", ", ".join(map(str, penalties)), "cutoff", ceiling)


if __name__ == "__main__":
    main()
