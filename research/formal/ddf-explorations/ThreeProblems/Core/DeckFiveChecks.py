"""Generate bounded proofs of all rows and combine their intervals.

The finite assertions use the Lean kernel. A failing row stops its batch.
Each source file can be checked through the ordinary Check.ps1 entry point.
"""
from pathlib import Path

BASE = Path(__file__).resolve().parent
N = {8: 16999, 9: 183231}
BATCH = 2048
LEAF = 48


def assemble(pieces):
    if len(pieces) == 1:
        return pieces[0]
    mid = len(pieces) // 2
    lo, cut, lhs = assemble(pieces[:mid])
    cut2, hi, rhs = assemble(pieces[mid:])
    if cut != cut2:
        raise ValueError("Intervals do not meet")
    return lo, hi, f"(join (mid := {cut}) {lhs} {rhs})"


def write(name, imports, body):
    text = "\n".join("import " + module for module in imports)
    text += "\n\nnamespace ThreeProblems.FiveOrder\n\n"
    text += "set_option maxHeartbeats 1000000000\nset_option maxRecDepth 16384\n\n"
    text += "\n\n".join(body) + "\n\nend ThreeProblems.FiveOrder\n"
    (BASE / f"{name}.lean").write_text(text, encoding="utf-8")


def generate(m):
    test, limit = f"test{m}", N[m]
    groups, imports = [], []
    for batch, lo in enumerate(range(0, limit, BATCH)):
        hi = min(lo + BATCH, limit)
        decls, leaves = [], []
        for j, a in enumerate(range(lo, hi, LEAF)):
            b = min(a + LEAF, hi)
            name = f"piece{j}"
            decls.append(
                f"private theorem {name} : Span (fun i => {test} i = true) {a} {b} :=\n"
                f"  checked (p := {test}) (lo := {a}) (len := {b-a}) (by decide +kernel)"
            )
            leaves.append((a, b, name))
        key = f"rows{m}_{batch:03d}"
        decls.append(
            f"theorem {key} : Span (fun i => {test} i = true) {lo} {hi} :=\n  "
            + assemble(leaves)[2]
        )
        filename = f"FivePart{m}_{batch:03d}"
        write(filename, ["Core.FiveTests"], decls)
        groups.append((lo, hi, key))
        imports.append("Core." + filename)
    write(f"FiveChecked{m}", imports, [
        f"theorem checked{m} : Span (fun i => {test} i = true) 0 {limit} :=\n  "
        + assemble(groups)[2],
        f"#print axioms checked{m}",
    ])


if __name__ == "__main__":
    for size in N:
        generate(size)
