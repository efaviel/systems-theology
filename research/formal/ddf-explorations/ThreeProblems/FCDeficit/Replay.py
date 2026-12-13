"""Compare the admissible graphs at all 7,955 roots with the supplied leaf tables.

Run with native Python from this checkout. Each chosen graph is a 21-bit mask
over the two-element seven-bit masks in ascending numerical order.
"""
from collections import Counter
from pathlib import Path


SOURCE = Path(__file__).resolve().parents[1] / "FCNineCover" / ".build" / "double"
EDGES = [mask for mask in range(128) if mask.bit_count() == 2]
ENDS = [tuple(i for i in range(7) if edge & (1 << i)) for edge in EDGES]


def numbers(name):
    return [list(map(int, line.split())) for line in (SOURCE / name).read_text().splitlines()]


def marked_rows():
    cores = [row[1:1 + row[0]] for row in numbers("cores.txt")]
    marks = [(cores[row[0]], row[2:]) for row in numbers("normalized.txt")]
    return [(*marks[row[0]], row[2:]) for row in numbers("pairs.txt")]


def candidates(core, first, second):
    blocks = core + first + second
    minimum = 16 - len(core) - len(second)
    gaps = [max(0, minimum - sum((edge >> i) & 1 for edge in blocks)) for i in range(7)]
    accepted = set()
    visits = 0

    def walk(j, left, selected):
        nonlocal visits
        visits += 1
        if left > len(EDGES) - j or max(gaps) > left or sum(gaps) > 2 * left:
            return
        if left == 0:
            accepted.add(selected)
            return
        walk(j + 1, left, selected)
        a, b = ENDS[j]
        old_a, old_b = gaps[a], gaps[b]
        gaps[a], gaps[b] = max(0, old_a - 1), max(0, old_b - 1)
        walk(j + 1, left - 1, selected | (1 << j))
        gaps[a], gaps[b] = old_a, old_b

    walk(0, 16 - len(blocks), 0)
    return accepted, visits


def main():
    pairs, cuts = marked_rows(), numbers("cuts.txt")
    if len(pairs) != 7955 or len(pairs) != len(cuts):
        raise ValueError("invalid pair index range")
    total, active, leaves = 0, 0, 0
    for i, ((core, first, second), words) in enumerate(zip(pairs, cuts, strict=True)):
        for masks, rank in ((core, 4), (first, 3), (second, 3)):
            if len(set(masks)) != len(masks) or any(m >= 128 or m.bit_count() != rank for m in masks):
                raise ValueError((i, "malformed mask row"))
        graph, visits = candidates(core, first, second)
        recorded = Counter(words[1::2])
        if len(words) != 1 + 2 * words[0] or any(n != 1 for n in recorded.values()):
            raise ValueError((i, "malformed cut table"))
        if graph != set(recorded):
            raise ValueError((i, "leaf mismatch", sorted(graph.symmetric_difference(recorded))))
        total += visits
        active += bool(graph)
        leaves += len(graph)
    print(f"PASS {len(pairs)} roots, {active} with completions, {total} search nodes, {leaves} exact leaves")


if __name__ == "__main__":
    main()

