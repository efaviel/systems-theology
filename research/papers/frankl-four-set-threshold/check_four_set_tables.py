"""Replay both certificate tables of the four-set paper with Python integers.

Run with Python 3.10 or later. Optionally pass the paper directory as the
only argument. The checker reads TeX and Lean as text and prints to stdout.
It checks the finite inequalities independently of Lean's radix encodings.
It does not type-check Lean or verify the rest of the paper.
"""

import re
import sys
from dataclasses import dataclass
from pathlib import Path

DEFAULT_PAPER = Path(__file__).resolve().parent
ROW = re.compile(
    r"^\s*([^&\n]+?)\s*&\s*(\d+)\s*&\s*\\\(([\d, ]+)\\\)"
    r"\s*&\s*\\\(([\d, ]+)\\\)(?:\s*&\s*(\d+))?\s*\\\\",
    re.MULTILINE,
)


def check(condition, message):
    if not condition:
        raise ValueError(message)


def field(pattern, text):
    found = re.search(pattern, text)
    check(found is not None, f"Missing certificate field {pattern}")
    return found[1]


def numbers(text):
    return tuple(int(x.strip(), 0) for x in text.split(","))


@dataclass(frozen=True)
class Pattern:
    name: str
    n: int
    masks: tuple[int, ...]
    weights: tuple[int, ...]
    cap: int

    @property
    def size(self):
        return 1 << self.n

    def scores(self):
        """Return coefficients of the required nonnegative linear form."""
        costs = []
        for x in range(self.size):
            score = sum(w if (x >> j) & 1 else -w for j, w in enumerate(self.weights))
            if self.cap:
                # A nonempty stable family contains the full mask.
                score += (x == 0) - (x == self.size - 1)
            else:
                # Subtract the excess of upper over lower endpoints.
                score -= sum((x & g == g) - (x & g == 0) for g in self.masks)
            costs.append(score)
        return costs

    def validate(self):
        check(len(self.weights) == self.n and min(self.weights) > 0, self.name)
        check(len(set(self.masks)) == len(self.masks), self.name)
        union = 0
        for mask in self.masks:
            check(mask.bit_count() == 3, self.name)
            union |= mask
        check(union == self.size - 1, f"{self.name} does not span its ground set")
        if self.cap:
            check(self.cap == 2 * self.size * sum(self.weights), f"{self.name} cap")


def replay_cone(row, source):
    """Check each allowed pair union and the full coefficient identity."""
    match = re.search(r"coneTerms%\s+(\d+)\s+(\d+)\s+(\d+)\s+(0x[\da-f]+)", source)
    check(match is not None, f"{row.name} has no cone data")
    n, width, count = map(int, match.groups()[:3])
    packed = int(match[4], 16)
    scale = int(field(r"scale\s*:=\s*(\d+)", source))
    check(n == row.n and scale > 0, f"{row.name} size or scale")
    totals = [0] * row.size
    for term in range(count):
        x = packed % row.size
        y = (packed >> n) % row.size
        z = (packed >> (2 * n)) % row.size
        multiplier = (packed >> (3 * n)) % (1 << width)
        packed >>= 3 * n + width
        reachable = 0
        for g in row.masks:
            if g | z == z:
                reachable |= g
        check((x | reachable) == (y | reachable) == z, f"{row.name} term {term}")
        totals[x | y] += multiplier
        totals[z] += multiplier
        totals[x] -= multiplier
        totals[y] -= multiplier
    check(packed == 0, f"{row.name} contains extra terms")
    for x, score in enumerate(row.scores()):
        check(totals[x] == scale * score, f"{row.name} coefficient {x}")
    print(f"PASS {row.name:>2}  terms={count}  coefficients={row.size}  scale={scale}")
    return count, row.size


def symmetries(row, source):
    """Check relabelings directly on every subset, including the generators."""
    tables = field(r"private def tableData .*?#\[([^\]]+)\]", source)
    group = []
    for table in numbers(tables):
        image = [(table >> (row.n * a)) % row.size for a in range(row.size)]
        points = [image[1 << j] for j in range(row.n)]
        check(sorted(points) == [1 << j for j in range(row.n)], row.name)
        for x in range(row.size):
            renamed = sum(b for j, b in enumerate(points) if x & (1 << j))
            check(image[x] == renamed, f"{row.name} permutation on subset {x}")
        check({image[g] for g in row.masks} == set(row.masks), row.name)
        scores = row.scores()
        check(all(scores[image[x]] == score for x, score in enumerate(scores)), row.name)
        group.append(image)
    check(list(range(row.size)) in group, f"{row.name} missing identity permutation")
    return group


def replay_tree(row, source):
    """Read the proof pieces as a decision tree, tracking explicit coefficients."""
    pieces = dict(re.findall(r"private def piece(\d+) : Piece m := (.+)", source))
    leaves = transfers = 0

    def visit_piece(key, costs, yes, no, group):
        tokens = iter(re.findall(
            r"\.update|\.leaf|\.split|\.boundary|0x[\da-f]+|\d+", pieces[key]
        ))
        visit(tokens, costs, yes, no, group)
        check(next(tokens, None) is None, f"{row.name} trailing instructions")

    def visit(tokens, costs, yes, no, group):
        nonlocal leaves, transfers
        node = next(tokens)
        if node == ".leaf":
            check(not any(costs), f"{row.name} leaf {leaves} has residual costs")
            leaves += 1
        elif node == ".boundary":
            key = next(tokens)
            check(all(next(tokens) == key for _ in range(4)), "Inconsistent piece")
            visit_piece(key, costs, yes, no, group)
        elif node == ".update":
            width, count = int(next(tokens)), int(next(tokens))
            packed = int(next(tokens), 16)
            transfers += count
            for _ in range(count):
                word = packed % (1 << width)
                packed >>= width
                a = word % row.size
                u = (word >> row.n) % row.size
                shortcut = (word >> (2 * row.n)) & 1
                amount = word >> (2 * row.n + 1)
                b = u if shortcut else a | u
                # Under these decisions membership of a implies membership of b.
                if shortcut:
                    check(a in no or b in yes, f"{row.name} invalid shortcut")
                else:
                    check(u in row.masks or u in yes, f"{row.name} invalid union")
                costs[a] += amount
                costs[b] -= amount
            check(packed == 0, f"{row.name} extra transfers")
            visit(tokens, costs, yes, no, group)
        else:
            check(node == ".split", f"Unknown instruction {node}")
            a = int(next(tokens))
            orbit = {p[a] for p in group}
            # If any orbit member is present, relabel so that a is present.
            fixes = [p for p in group if p[a] == a]
            preserves = [p for p in group if {p[b] for b in orbit} == orbit]
            visit(tokens, costs.copy(), yes | {a}, no, fixes)
            visit(tokens, costs.copy(), yes, no | orbit, preserves)

    perms = symmetries(row, source)
    visit_piece(str(len(pieces) - 1), row.scores(), set(), set(), perms)
    print(f"PASS {row.name:16} permutations={len(perms)}  leaves={leaves}  "
          f"transfers={transfers}  cap={row.cap or 'n/a'}")
    return leaves, transfers


def main(paper):
    article = paper / "main.tex"
    if not article.exists() and paper.name == "anc":
        article = paper.parent / "main.tex"
    tex = article.read_text(encoding="utf-8")
    root = paper / "FourSetProof" / "FourSets"

    def read(filename):
        return (root / filename).read_text(encoding="utf-8")

    rows = {}
    for name, n, masks, weights, cap in ROW.findall(tex):
        row = Pattern(name, int(n), numbers(masks), numbers(weights), int(cap or 0))
        row.validate()
        check(name not in rows, f"Duplicate row {name}")
        rows[name] = row
    check(len(rows) == 17, f"Expected 17 patterns, found {len(rows)}")
    print(f"Input: {paper.name}")
    print("Checking masks and coefficients against the printed TeX tables.")
    cones = read("FCDesign/ConeResidualScores.lean").split("namespace Row")[1:]
    cones.append(read("DeckGraphs/LongPathScore.lean"))
    check(len(cones) == 10, "Expected ten cone certificates")
    terms = coefficients = 0
    for i, source in enumerate(cones, 1):
        t, c = replay_cone(rows[str(i)], source)
        terms += t
        coefficients += c

    ambient = read("FCPositive/AmbientScores.lean")
    trees = {
        "R1": read("FCDesign/Score10.lean"),
        "R2": read("FCDesign/Score11.lean"),
        "R3": read("FCDesign/Score12Original.lean"),
        "Claw": read("FCPositive/ClawTerminal.lean"),
    }
    for name, namespace in [("Pair star", "PairStar"), ("Matching star", "MatchingStar"),
                            ("Adjacent doubles", "AdjacentDouble")]:
        tag = "FCPositive.Ambient." + namespace
        trees[name] = ambient.split("namespace " + tag)[1].split("end " + tag)[0]
    leaves = transfers = 0
    for name, source in trees.items():
        a, b = replay_tree(rows[name], source)
        leaves += a
        transfers += b

    cutoff = max(49 * row.size * (sum(row.weights) + len(row.masks))
                 for row in rows.values() if not row.cap)
    cap = max(row.cap for row in rows.values())
    d = 8 * (cutoff - 1) + 32
    error = 12 * d + 48 + 432 * cap
    check((cutoff, cap, error) == (11289600, 12288, 1089110352), "Unexpected bounds")
    print(f"PASS 17 patterns, {terms} terms, {coefficients} coefficients, "
          f"{leaves} leaves, {transfers} transfers")
    print(f"L+1={cutoff}  D={d}  largest common-leaf cap={cap}  C0={error}")
    print("Checked the finite table arithmetic only. No Lean build or external calls.")


if __name__ == "__main__":
    if len(sys.argv) > 2:
        raise SystemExit("Usage: python -B check_four_set_tables.py [paper_directory]")
    main(Path(sys.argv[1]) if len(sys.argv) == 2 else DEFAULT_PAPER)
