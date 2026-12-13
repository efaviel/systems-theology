"""Generate constants for the kernel-checked factored Poonen verifier."""

import argparse
from functools import lru_cache
import sys
from pathlib import Path


@lru_cache(None)
def column(width, bits, coordinate):
    if bits == 0:
        return int(coordinate is None)
    lo = column(width, bits - 1, coordinate)
    hi = column(width, bits - 1, None) if coordinate == bits - 1 else lo
    return (hi << (width * (1 << (bits - 1)))) + lo


def image_table(n, code):
    points = [(code >> (4*j)) & 15 for j in range(n)]
    if sorted(points) != list(range(n)):
        raise ValueError("invalid packed point permutation")
    return sum(column(n, n, j) << i for i,j in enumerate(points))


def root_value(n, weights):
    if len(weights) != n or any(w < 0 for w in weights):
        raise ValueError("invalid weights")
    full = column(40, n, None)
    return sum(w * (2*column(40, n, i) - full) for i,w in enumerate(weights))


def declarations(n, weights, group):
    tables = ",\n  ".join(hex(image_table(n, p)) for p in group)
    value = root_value(n, weights)
    return f"""private def permutationWords : Array Nat := #[
  {tables}]

private def indices : List Nat := List.range {len(group)}

private def permutationCode (i : Nat) := group[i]?.getD 0
private def permutationWord (i : Nat) := permutationWords[i]?.getD 0

private def rootBalance : ThreeProblems.FCBulk.Balance := ⟨{value:#x}, {sum(weights)}⟩
"""


def read_record(path):
    sys.dont_write_bytecode = True
    sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "FCBulk"))
    from Factor import read_subject
    return read_subject(path)


def emit_module(path, namespace, matrix=False):
    """Render a full Lean module, including the checked factored transfer tree."""
    if not all(part.isascii() and part.isidentifier() for part in namespace.split(".")):
        raise ValueError("invalid Lean namespace")
    cert = read_record(path)
    from Factor import factor, lean
    if matrix:
        from Batches import produce
        return produce(cert, namespace, matrix=True)[0]
    tree, _ = factor(cert)
    n, family, weights, group = (cert[k] for k in ("n","family","weights","group"))
    base = lean(tree, n, family, weights, group, namespace)
    before, cursor, _ = base.partition("theorem positive :")
    if not cursor:
        raise ValueError("the external renderer did not supply a transfer tree")
    before = before.replace("import FCBulk.Transfer", "import FCDual.FactoredTables", 1)
    return before + declarations(n, weights, group) + f"""
theorem positive :
    ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension
      (ThreeProblems.FCDual.maskFamily {n} generators) :=
  ThreeProblems.FCDual.Residual.factoredForces (w := weights) (group := indices)
    (codes := permutationCode) (tables := permutationWord) (root := rootBalance)
    (tr := tree) (by decide +kernel)

#print axioms positive

end {namespace}
"""

def main():
    sys.stdout.reconfigure(encoding="utf-8")
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("record", type=Path, help="one factored or packed JSON record, optionally .gz")
    ap.add_argument("--module", help="emit a complete checked Lean module in this namespace")
    ap.add_argument("--matrix", action="store_true", help="combine every node's root-generator transfers")
    args = ap.parse_args()
    if args.matrix and not args.module:
        ap.error("--matrix requires --module")
    if args.module:
        print(emit_module(args.record, args.module, matrix=args.matrix))
        return
    data = read_record(args.record)
    print(declarations(data["n"], data["weights"], data["group"]))


if __name__ == "__main__":
    main()

