"""Reproduce the Jeremiah 43:6,9 sensitivity tables with Python 3.10 or later.

Run python jeremiah.py. No third-party packages or network access are needed.
Data source: M. Naaijer, https://martijnnaaijer.github.io/mt_dss_jeremiah/
(MT 43:6,9 / Greek 50:6,9, accessed 13 December 2026). M = Masoretic Text,
D = 4Q72a, G = Greek. An entry records a visible feature before polarization.
T = title of Nebuzaradan, R = explicit relative before the entrance,
S = son of Shaphan, H = house of Pharaoh. The script tests the transcription
decisions printed in the article. It does not extract text from a facsimile.
"""

from itertools import combinations, product

STREAMS = "MDG"
ORDER = "TRSH"
PRESENT = {"T": "100", "R": "110", "S": "100", "H": "101"}
BASELINE = {"T": "0", "R": "1", "S": "0", "H": "0"}


def supports(observed, reverse):
    """Complement a whole row if its proposed direction of change is reversed."""
    return {
        label: frozenset(
            tip for tip, bit in zip(STREAMS, row, strict=True)
            if (bit == BASELINE[label]) != (label in reverse)
        )
        for label, row in observed.items()
    }


def crossings(rows):
    return [
        a + b for (a, x), (b, y) in combinations(rows.items(), 2)
        if x & y and x - y and y - x
    ]


def fits_a_tree(rows):
    """Independently enumerate the three possible rooted binary resolutions.

    Empty and full supports are constant rows. Ignore them when checking fit.
    """
    informative = {subset for subset in rows.values() if 0 < len(subset) < 3}
    tips = {frozenset(tip) for tip in STREAMS}
    return any(
        informative <= tips | {frozenset(pair)}
        for pair in combinations(STREAMS, 2)
    )


def orientations(observed, linked=False):
    labels = list(observed)
    for mask in range(1 << len(labels)):
        reverse = "".join(b for i, b in enumerate(labels) if mask & (1 << i))
        if linked and (("T" in reverse) != ("S" in reverse)):
            continue
        rows = supports(observed, reverse)
        conflicts = crossings(rows)
        assert fits_a_tree(rows) == (not conflicts)
        yield mask, reverse, rows, conflicts


def accepted(observed, linked=False):
    return {m for m, _, _, problems in orientations(observed, linked) if not problems}


def report():
    assert "".join(PRESENT) == ORDER
    print("mask  reversed    T    R    S    H   crossings (or fit)")
    for mask, reverse, rows, conflicts in orientations(PRESENT):
        values = ["".join(t for t in STREAMS if t in row) for row in rows.values()]
        words = ", ".join(conflicts) or "fit"
        print(f"{mask:4}  {reverse or '-':8} " + "".join(f"{v:>5}" for v in values)
              + f"   {words}")

    # A missing Greek relative in the proposed Hebrew source has two completions.
    # In the second completion R is constant. Retaining its bit counts each
    # remaining direction twice, so also report the row-deletion analysis.
    completed = accepted(PRESENT)
    constant = accepted(dict(PRESENT, R="111"))
    assert sorted(completed) == [2, 3, 5, 6, 7, 15]
    assert len(constant) == 10 and completed <= constant
    print("Fit under at least one completion:", sorted(completed | constant))
    print("Fit under both completions:", sorted(completed & constant))

    for labels, linked, expected in [
        ("TR", False, (3, 4)),
        ("TRSH", False, (6, 16)),
        ("TRSH", True, (4, 8)),
        ("TSH", False, (5, 8)),
        ("TSH", True, (3, 4)),
    ]:
        observed = {b: PRESENT[b] for b in labels}
        permitted = list(orientations(observed, linked))
        good = [r for _, r, _, problems in permitted if not problems]
        assert (len(good), len(permitted)) == expected
        cost = lambda r: len(r) - int(linked and "S" in r)
        best = min(map(cost, good))
        nearest = [r or "none" for r in good if cost(r) == best]
        print(labels, "linked" if linked else "separate", f"{len(good)}/{len(permitted)}",
              "minimum", best, "reverse", ", ".join(nearest))

    # Check the algebraic cost formula on a grid of positive integer weights.
    for weights in product(range(1, 5), repeat=4):
        actual = min(sum(w for i, w in enumerate(weights) if mask & (1 << i))
                     for mask in completed)
        t, r, s, h = weights
        assert actual == min(r, t + s)
    print("All fit and count checks passed, including 256 cost vectors.")


if __name__ == "__main__":
    report()
