"""Serialize the widened catalogue, in the order of the existing Lean witnesses."""
from pathlib import Path
from sys import argv
from BulkGenerate import row_table
from SmallCases import write_when_changed

ROOT = Path(__file__).resolve().parent


def generate():
    retained = [r for r in row_table("n8.txt") if len(r) == 9]
    added = [r for r in row_table("used8.txt") if len(r) == 9]
    rows = retained + added
    chunks = []
    names = []
    for start in range(0, len(rows), 256):
        group = rows[start:start + 256]
        values = [hex(sum(a << (8 * i) for i, a in enumerate(row))) for row in group]
        name = f"page{start // 256}"
        chunks.append(f"private def {name} : Array Nat := #[" +
                      ",\n".join(",".join(values[i:i+10]) for i in range(0,len(values),10)) + "]")
        names.append(name)
    source = [
        "import FCExact.EightData", "import FCExact.PackedSmall",
        "namespace ThreeProblems.FCExact.Weak",
        "set_option maxRecDepth 65536", "set_option maxHeartbeats 0",
        *chunks,
        "def codes : Packed.Pages := #[" + ",".join(names) + "]",
        "def rows : List (List Nat) := Eight.keep9.toList ++ Eight.positive.toList.filter (fun r => r.length==9)",
        "theorem packed_eq : (Packed.rows 9 codes).toList = rows := by decide +kernel",
        "theorem row_count : rows.length=360 := by decide +kernel",
        "end ThreeProblems.FCExact.Weak",
    ]
    write_when_changed(ROOT / "WeakData.lean", "\n\n".join(source) + "\n")
    print(len(retained), "retained plus", len(added), "undecided nine-block rows")


def emit_hits():
    source = ["import FCExact.WeakPositive", "namespace ThreeProblems.FCExact.Weak",
              "open ThreeProblems.FCExact.Catalogue",
              "open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny",
              "set_option maxRecDepth 65536", "set_option maxHeartbeats 0"]
    for n, label in ((8, "eight"), (9, "nine")):
        records, indices = [], set()
        with (ROOT / ".build" / f"weakhits{n}.txt").open() as file:
            for line in file:
                length, *values = map(int, line.split())
                row, index, labels = values[:length], *values[length:]
                records.append("⟨[" + ",".join(map(str, row)) + f"],{index},{labels}⟩")
                indices.add(index)
        source.extend([
            f"def indices{n} : List Nat := [" + ",".join(map(str, sorted(indices))) + "]",
            f"def hits{n} : List Hit := [" + ",\n".join(records) + "]",
            f"def residual{n} : List (List Nat) := hits{n}.map Hit.source",
            f"theorem positive{n} (h : Selected indices{n}) : ∀ r∈residual{n}, ¬HasDeficientExtension (unpack {n} r) :=\n"
            f"  {label}_hits h (by decide +kernel)",
            f"#print axioms positive{n}",
        ])
    source.append("end ThreeProblems.FCExact.Weak")
    write_when_changed(ROOT / "WeakHits.lean", "\n\n".join(source) + "\n")


if __name__ == "__main__":
    if argv[1:] == ["--hits"]:
        emit_hits()
    elif not argv[1:]:
        generate()
    else:
        raise SystemExit("Use WeakData.py or WeakData.py --hits")
