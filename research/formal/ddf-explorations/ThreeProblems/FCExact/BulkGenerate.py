"""Build and independently check the eight-point permutation packets used by Lean."""
from pathlib import Path

ROOT = Path(__file__).resolve().parent
WORK = ROOT / ".build"
ADJACENT = [
    (vertex, vertex + 1)
    for phase in range(8)
    for vertex in range(phase % 2, 7, 2)
]


def network(words):
    """Route each certificate's original pattern to its proposed location.

    The witness stores the inverse placement in eight 4-bit labels above
    bit 15. Sorting its inverse labels gives the adjacent transpositions
    that send the original pattern into the marked family.
    """
    selectors = [0] * len(ADJACENT)
    for lane, word in enumerate(words):
        placement = word >> 16
        inverse = [(placement >> (4 * vertex)) & 15 for vertex in range(8)]
        keys = [inverse.index(vertex) for vertex in range(8)]
        for stage, (left, right) in enumerate(ADJACENT):
            if keys[left] > keys[right]:
                keys[left], keys[right] = keys[right], keys[left]
                selectors[stage] |= 1 << lane
        assert keys == list(range(8))
    return selectors


def row_table(filename):
    with (WORK / filename).open() as source:
        return sorted(tuple(map(int, line.split()[1:])) for line in source)


def family_bits(masks):
    return sum(1 << mask for mask in masks)


def permute_points(family, left, right):
    image = 0
    while family:
        least = family & -family
        mask = least.bit_length() - 1
        family ^= least
        if ((mask >> left) ^ (mask >> right)) & 1:
            mask ^= (1 << left) | (1 << right)
        image |= 1 << mask
    return image


def script(blocks, old_size, old_index):
    from SmallCases import source

    entries = source(blocks)[old_size, old_index]
    sample = [(marked, word) for marked, word in entries if word % 4 != 3][:128]
    old = [row for row in row_table("n7.txt") if len(row) == old_size][old_index]
    tables = [
        row_table("used7.txt"),
        row_table("used8.txt"),
        row_table(f"o8_{blocks}.txt"),
    ]
    triples = [mask for mask in range(128, 256) if mask.bit_count() == 4]
    references = {}
    originals, items, lanes, outputs = [], [], [], []
    for marked, word in sample:
        ref = word & 65535
        if ref not in references:
            references[ref] = len(originals)
            originals.append(family_bits(tables[ref % 4][ref // 4]))
        target = references[ref]
        items.append((marked << 16) | target)
        lanes.append(originals[target])
        outputs.append(family_bits(old) | family_bits(
            mask for index, mask in enumerate(triples) if (marked >> index) & 1
        ))

    selectors = network([word for _, word in sample])
    for selected, (left, right) in zip(selectors, ADJACENT):
        for lane, family in enumerate(lanes):
            if (selected >> lane) & 1:
                lanes[lane] = permute_points(family, left, right)
    assert all((family & output) == family for family, output in zip(lanes, outputs))

    def literals(values):
        return "[" + ",".join(hex(value) for value in values) + "]"

    lines = [
        "import FCExact.Bulk128",
        "namespace ThreeProblems.FCExact.BulkBits.Sample",
        "set_option maxRecDepth 131072",
        "set_option maxHeartbeats 0",
        f"private def targets : Array Nat := #{literals(originals)}",
        f"private def batch : Packet := ⟨#{literals(items)},{literals(selectors)}⟩",
        f"theorem checked : batch.check {literals(old)} "
        "(fun i => (targets[i]?).getD 0) := by decide +kernel",
        "#print axioms checked\nend ThreeProblems.FCExact.BulkBits.Sample\n",
    ]
    (ROOT / "BulkSample.lean").write_text("\n\n".join(lines), encoding="utf-8")
    return len(sample)


if __name__ == "__main__":
    print(script(8, 5, 0), "simultaneous embeddings")

