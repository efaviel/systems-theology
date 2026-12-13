"""Create the three-codegree seven-block seed tables and their Lean certificates."""
from collections import defaultdict
from itertools import combinations
from pathlib import Path
from sys import argv

import SmallCases

ROOT = Path(__file__).resolve().parent
WORK = ROOT / ".build"


def clauses():
    cases = defaultdict(dict)
    with (WORK / "cap3-selected.txt").open() as file:
        for line in file:
            old_size, index, count = map(int, line.split())
            cases[old_size][index] = [
                tuple(map(int, next(file).split())) for _ in range(count)
            ]
    return cases


def admissible(family):
    for point in range(8):
        if sum((block >> point) & 1 for block in family) < 2:
            return False
    for first, second in combinations(range(8), 2):
        pair = (1 << first) | (1 << second)
        if sum((block & pair) == pair for block in family) > 3:
            return False
    return True


def write_data(cases):
    with (WORK / "o8_7.txt").open() as file:
        all_rows = sorted(tuple(map(int, line.split()[1:])) for line in file)
    rows = [family for family in all_rows if admissible(family)]
    positive = {
        (word & 65535) // 4 for group in cases.values() for entries in group.values()
        for _, word in entries if word % 4 == 1
    }
    pages = []
    source = [
        "import FCExact.PackedSmall",
        "/-! Seven-block seeds of minimum degree at least two and codegree at most three. -/",
        "namespace ThreeProblems.FCExact.CapThree",
        "open ThreeProblems.FCExact.Packed",
    ]
    for start in range(0, len(rows), 256):
        name = f"part{start // 256}"
        pages.append(name)
        entries = [
            hex(sum(block << (8 * i) for i, block in enumerate(row)))
            for row in rows[start:start + 256]
        ]
        lines = [",".join(entries[k:k + 12]) for k in range(0, len(entries), 12)]
        source.append("private def " + name + " : Array Nat := #[" + ",\n  ".join(lines) + "]")
    source += [
        "def codes : Pages := " + SmallCases.vec(pages),
        "def keep : Array (List Nat) := rows 7 codes",
        f"def eightPositiveMask : Nat := {sum(1 << j for j in positive):#x}",
        "end ThreeProblems.FCExact.CapThree",
    ]
    SmallCases.write_when_changed(ROOT / "CapData.lean", "\n\n".join(source) + "\n")
    return rows, positive


def render(old_size, index, entries, batched=False):
    base = f"((Seven.keep{old_size}[{index}]?).getD [])"
    degree = 7 - old_size
    name = f"row{old_size}_{index}"
    result = f"(good : EightPositive) : Row codes {degree} {base}"
    if entries[0][0] == 0:
        assert len(entries) == 1
        word = SmallCases.action_word(entries[0][1])
        return (f"theorem {name} {result} :=\n"
                f"  empty_row good (w:={word}) (by decide +kernel)\n")
    ordinary = (SmallCases.render_batched(7, old_size, index, entries)
                if batched else SmallCases.render(7, old_size, index, entries))
    return (ordinary
            .replace(f"SmallCoverage.accepts Eight.codes7 7 {degree} ", f"accepted {degree} ")
            .replace(f"SmallCoverage.checked_row t{old_size}_{index} b7 b8", f"local_row t{old_size}_{index} good")
            .replace(f"SmallPackets.accepts 7 {degree} Eight.codes7 ", f"packetChoice {degree} ")
            .replace(f"SmallPackets.row_checked t{old_size}_{index} p{old_size}_{index} b7 b8",
                     f"packet_row t{old_size}_{index} p{old_size}_{index} good")
            .replace(f"(b7 : Bad7) (b8 : Bad8) : Row 7 {degree} Eight.codes7 {base}", result)
            .replace("Eight.codes7","codes"))


def write_layer(old_size, rows, batched):
    units, names = [], []
    chunk = []
    count = 0
    def flush():
        name = f"Cap{'Packet' if batched else 'Layer'}{old_size}_{len(units):03}"
        text = [
            "import FCExact.CapPacked" if batched else "import FCExact.CapLocal",
            "namespace ThreeProblems.FCExact.CapThree",
            "open ThreeProblems.FCExact ThreeProblems.FCSeedEight",
            "open ThreeProblems.FCExact.SmallCoverage (words58)",
            "set_option maxRecDepth 131072",
            "set_option maxHeartbeats 0",
            *(render(old_size, idx, entries, batched) for idx, entries in chunk),
            "end ThreeProblems.FCExact.CapThree",
        ]
        SmallCases.write_when_changed(ROOT / (name + ".lean"), "\n\n".join(text) + "\n")
        units.append(name)
    for index, entries in sorted(rows.items()):
        if chunk and (count + len(entries) > 1200 or len(chunk) >= 15):
            flush()
            chunk, count = [], 0
        chunk.append((index, entries))
        names.append(f"⟨((Seven.keep{old_size}[{index}]?).getD []),row{old_size}_{index}⟩")
        count += len(entries)
    if chunk:
        flush()
    name = f"CapGroup{old_size}"
    lines = [
        *(f"import FCExact.{unit}" for unit in units),
        "import FCExact.CapReduction",
        "namespace ThreeProblems.FCExact.CapThree",
        "set_option maxRecDepth 131072",
        "set_option maxHeartbeats 0",
        f"private def results : List (Subject {7-old_size}) := [" + ",\n  ".join(names) + "]",
        f"theorem stage{old_size} (good : EightPositive) : Good {old_size} Seven.keep{old_size} :=\n"
        f"  group_checked Seven.keep{old_size} results (by decide +kernel) (by decide +kernel) good",
        "end ThreeProblems.FCExact.CapThree",
    ]
    SmallCases.write_when_changed(ROOT / (name + ".lean"), "\n\n".join(lines) + "\n")
    return [*units, name]


def generate(batched=False):
    cases = clauses()
    rows, positive = write_data(cases)
    units = []
    for old_size, group in sorted(cases.items()):
        units.extend(write_layer(old_size, group, batched))
    if batched:
        from PackLayers import pack
        pack("capped",units)
    (WORK / "cap3-modules.txt").write_text("\n".join(units) + "\n", encoding="utf-8")
    print(len(rows), "retained labelled representatives and", len(positive), "eight-point positive indices")


if __name__ == "__main__":
    if argv[1:] not in ([], ["--batched"]):
        raise SystemExit("Use CapCases.py or CapCases.py --batched")
    generate(argv[1:] == ["--batched"])
