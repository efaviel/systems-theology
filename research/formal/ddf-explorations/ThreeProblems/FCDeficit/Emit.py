"""Generate finite Lean replay windows over the shared normalized pair tables.

Every run with a possible branch states its initial deficits as small
numerals. Lean checks the row-to-state equality before evaluating the tree.
The other runs can be checked consecutively without rebuilding proof terms
for individual rejected roots.
"""
from pathlib import Path
from Replay import marked_rows


HERE = Path(__file__).resolve().parent


def state(row):
    c, y, x = row
    blocks = c + y + x
    minimum = 16 - len(c) - len(x)
    return 16 - len(blocks), [max(0, minimum - sum((a >> i) & 1 for a in blocks)) for i in range(7)]


def merge(names):
    if len(names) == 1:
        return names[0]
    at = len(names) // 2
    return f"(concat_windows {merge(names[:at])} {merge(names[at:])})"


def emit_file(name, rows, start, stop):
    declarations = []
    parts = []
    i = start
    while i < stop:
        left, gaps = state(rows[i])
        if i == 0:
            declarations.append("private theorem r0 : window 0 1 = true := first_checked")
            length = 1
        elif max(gaps) <= left and sum(gaps) <= 2 * left:
            vec = "⟨" + ",".join(map(str, gaps)) + "⟩"
            declarations.append(
                f"private theorem r{i} : window {i} 1 = true :=\n"
                f"  one_window (from_state (left:={left}) (v:={vec}) "
                "(by decide +kernel) (by decide +kernel))")
            length = 1
        else:
            finish = i + 1
            while finish < min(stop, i + 32):
                amount, other = state(rows[finish])
                if max(other) <= amount and sum(other) <= 2 * amount:
                    break
                finish += 1
            length = finish - i
            declarations.append(f"private theorem r{i} : window {i} {length} = true := by decide +kernel")
        parts.append(f"r{i}")
        i += length
    declarations.append(f"theorem checked : window {start} {stop - start} = true :=\n  {merge(parts)}")
    text = f"""import FCDeficit.Dispatch

/-! Kernel replay of normalized pair indices from {start} through {stop - 1}. -/

namespace ThreeProblems.FCDeficit.{name}

open Dispatch
set_option maxRecDepth 65536
set_option maxHeartbeats 0

""" + "\n\n".join(declarations) + f"\n\n#print axioms checked\n\nend ThreeProblems.FCDeficit.{name}\n"
    (HERE / f"{name}.lean").write_text(text, encoding="utf-8")


def main():
    rows = marked_rows()
    if len(rows) != 7955:
        raise ValueError("unexpected catalogue length")
    spans = [("Block0", 0, 1024)]
    for i in range(1, 8):
        spans.append((f"Block{i}", 1024 * i, min(1024 * (i+1), len(rows))))
    for name, start, stop in spans:
        emit_file(name, rows, start, stop)
    imports = "\n".join(f"import FCDeficit.{name}" for name, _, _ in spans)
    joined = merge([f"{name}.checked" for name, _, _ in spans])
    text = imports + f"""

/-! All normalized pair classes satisfy the exhaustive two-mark edge scan. -/

namespace ThreeProblems.FCDeficit.Coverage

open Dispatch

theorem all_roots : window 0 7955 = true :=
  {joined}

theorem checked (i : Nat) (hi : i < 7955) : checkAt i = true :=
  within_window all_roots (Nat.zero_le _) hi

theorem safe {{i m : Nat}} {{X : List Nat}} {{mark : FCNineCover.Double.Mark}} (hi : i<7955)
    (hp : FCNineCover.Double.pairAt i=some (m,X)) (hm : FCNineCover.Double.marks[m]?=some mark)
    (sound : ∀ u, FCNineCover.Double.cut i u=true →
      ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension
        (FCDeletePair.pairFamily (FCExact.Catalogue.unpack 7 (mark.blocks FCNineCover.Double.cores))
          (FCExact.Catalogue.unpack 7 mark.marked) (FCExact.Catalogue.unpack 7 X) (chosen u))) :
    Safe (FCExact.Catalogue.unpack 7 (mark.blocks FCNineCover.Double.cores))
      (FCExact.Catalogue.unpack 7 mark.marked) (FCExact.Catalogue.unpack 7 X) :=
  safe_at checked hi hp hm sound

#print axioms checked
#print axioms safe

end ThreeProblems.FCDeficit.Coverage
"""
    (HERE / "Coverage.lean").write_text(text, encoding="utf-8")


if __name__ == "__main__":
    main()

