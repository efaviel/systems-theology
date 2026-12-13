"""Emit the one-block replay from integer fingerprints and checked permutations."""

from pathlib import Path

from Generate import HERE, code, degree, list_nat, read, refined


def write_data(k, output):
    lines = ["import FCNineCover.Invariant\n",
             "/-! # Nine-point catalogue representatives by block count -/\n",
             "namespace ThreeProblems.FCNineCover\n"]
    rows = read(k)
    if k in (14, 15):
        lines.append(f"def keep{k} : Array (List Nat) := #[" +
                     ",\n  ".join(map(list_nat, rows)) + "]\n")
    else:
        lines += ["set_option maxHeartbeats 4000000\nset_option maxRecDepth 65536\n",
                  "def row9 : Nat → Nat → List Nat\n"
                  "  | 0, _ => []\n  | m+1, k => k%512 :: row9 m (k >>> 9)\n"]
        integers = [sum(mask << (9*i) for i, mask in enumerate(row)) for row in rows]
        names = []
        for lo in range(0, len(integers), 128):
            page = integers[lo:lo+128]
            name = f"page{lo//128}"
            names.append(name)
            chunks = [",".join(map(hex, page[j:j+8])) for j in range(0,len(page),8)]
            lines.append(f"private def {name} : Array Nat := #[" + ",\n  ".join(chunks) + "]\n")
        lines += ["def pages13 : Array (Array Nat) := #[" + ", ".join(names) + "]\n",
                  "def keep13 : Array (List Nat) :=\n"
                  "  (pages13.toList.flatMap (fun p => p.toList.map (row9 13))).toArray\n"]
    lines.append("end ThreeProblems.FCNineCover\n")
    (output/f"Data{k}.lean").write_text("\n".join(lines), encoding="utf-8", newline="\n")


def balance(items, join):
    if len(items) == 1:
        return items[0]
    mid = len(items)//2
    return join(balance(items[:mid], join), balance(items[mid:], join))


def write_layer(k, chunk, output):
    rows = read(k)
    witness = (HERE/".build"/f"cases{k}.txt").read_text().splitlines()
    assert len(witness) == len(rows)
    fingerprint = {13:refined, 14:code, 15:degree}[k]
    inv = {13:"refinedNine", 14:"nineInvariant", 15:"degreeInvariant 9"}[k]
    label = {13:"Fourteen", 14:"Fifteen", 15:"Sixteen"}[k]
    imports = ["FCNineCover.Facts", "FCNineCover.NineData", f"FCNineCover.Data{k}"]
    if k < 15:
        imports.append(f"FCNineCover.Data{k+1}")
    if k == 15:
        imports.append("FCNineCover.Degrees")
    elif k == 13:
        imports += ["FCNineCover.Refined", "FCNineCover.LaneData"]
    s = "\n".join("import "+f for f in imports)
    s += f"""

/-! # Kernel replay of the {k+1}-block row on nine points -/

namespace ThreeProblems.FCNineCover

open ThreeProblems.FCExact.Catalogue

set_option maxRecDepth 131072
set_option maxHeartbeats 4000000

"""
    if k==13:
        s += ("def refinedNine : Invariant 9 := refineAt packedNine (deepInvariant 9 nineWeight\n"
              "  (fun a b _ hb => weights_correct ⟨a &&& b,Nat.and_lt_two_pow a hb⟩)) 19885063143424\n")
    if k==15:
        s += "def keep16 : Array (List Nat) := #[]\n"
    keys = sorted(set(map(fingerprint, rows)))
    s += f"\nprivate def codes : Array Nat := #{list_nat(keys)}\n\nprivate def inv := {inv}\n"
    allowed = "(tableAllows codes)"
    if k==13:
        s += """
private def Agree (rows : List (List Nat)) : Prop :=
  ∀ A ∈ rows, Good 9 A ∧ tableAllows codes (inv.value A) = true

private theorem agreeJoin {x y : List (List Nat)} (hx : Agree x) (hy : Agree y) : Agree (x++y) := by
  intro r hr
  rcases List.mem_append.mp hr with h | h
  · exact hx r h
  · exact hy r h

"""
        names = []
        for j in range(0,len(rows),32):
            length = min(32,len(rows)-j)
            names.append(f"facts{j}")
            s += (f"private theorem facts{j} : Agree (keep13.toList.drop {j} |>.take {length}) := "
                  "facts_of_check (by decide +kernel)\n")
        s += "\nprivate theorem facts : Agree keep13.toList :=\n  "
        s += balance(names,lambda l,r:f"(agreeJoin {l} {r})")+"\n"
    else:
        s += (f"\nprivate theorem facts : ∀ A ∈ keep{k}.toList, Good 9 A ∧ tableAllows codes (inv.value A) = true :=\n"
              "  facts_of_check (by decide +kernel)\n")
    chunks = []
    for j in range(0,len(rows),chunk):
        size = min(chunk,len(rows)-j)
        chunks.append(f"chunk{j}")
        s += (f"\nprivate theorem chunk{j} : Checked 9 inv.value {allowed} keep{k+1} fourBlocks "
              f"(keep{k}.toList.drop {j} |>.take {size}) :=\n  checked_of_layer (ws := [")
        s += ",\n    ".join(witness[j:j+size])+"]) (by decide +kernel)\n"
    s += (f"\nprivate theorem verified : Checked 9 inv.value {allowed} keep{k+1} fourBlocks keep{k}.toList := by\n  exact " +
          balance(chunks,lambda l,r:f"({l}.join {r})")+"\n")
    s += f"""
theorem covers{k+1} (base : Covers 9 {k} keep{k}.toList) : Covers 9 {k+1} keep{k+1}.toList :=
  advance inv _ base facts four_complete verified

#print axioms covers{k+1}

end ThreeProblems.FCNineCover
"""
    (output/f"{label}.lean").write_text(s,encoding="utf-8",newline="\n")


if __name__ == "__main__":
    for k, chunk in ((15,1),(14,2),(13,8)):
        write_data(k, HERE)
        write_layer(k, chunk, HERE)
