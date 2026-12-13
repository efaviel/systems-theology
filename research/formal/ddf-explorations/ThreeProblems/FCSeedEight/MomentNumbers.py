"""Render certificates for the triangle moments of the eight-point nine-block boundary."""
from itertools import combinations
from pathlib import Path
from Catalogues import read_tables

root = Path(__file__).resolve().parent

def record(row):
    incidence = [[(block >> i) & 1 for block in row] for i in range(8)]
    entries = [[sum(x * y for x, y in zip(a, b)) if i != j else 0
                for j, b in enumerate(incidence)] for i, a in enumerate(incidence)]
    board = sum(c << (4 * (8 * i + j)) for i, line in enumerate(entries) for j, c in enumerate(line))
    score = 6 * sum((entries[i][j] * entries[i][k] * entries[j][k]) ** 3
                    for i, j, k in combinations(range(8), 3))
    return f"⟨[{','.join(map(str,row))}],{hex(board)},{score}⟩", score

header = """import FCSeedEight.TriangleMoment
import FCExact.WeakData

/-! The nine-block boundary has 360 different triangle moments. -/

namespace ThreeProblems.FCSeedEight.TriangleMoment

open ThreeProblems.FCExact ThreeProblems.FCExact.Catalogue
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option Elab.async false

abbrev boundary := ThreeProblems.FCExact.Weak.rows

private structure Entry where
  row : List Nat
  board : Nat
  value : Nat

private def boardEdge (p : Nat) (i j : Fin 8) := (p >>> (4*(8*i.val+j.val))) % 16

private def Entry.check (t : Entry) : Bool :=
  decide t.row.Nodup && t.row.all (fun a => decide (a<256)) &&
  decide (∀ i j : Fin 8, maskEdge t.row i.val j.val = boardEdge t.board i j) &&
  decide (moment (boardEdge t.board) = t.value)

private theorem Entry.sound {t : Entry} (yes : t.check) :
    t.row.Nodup ∧ (∀ a ∈ t.row, a<256) ∧ rowScore 8 t.row=t.value := by
  simp only [Entry.check,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at yes
  obtain ⟨⟨⟨nd,bounds⟩,board⟩,value⟩ := yes
  refine ⟨nd,bounds,?_⟩
  exact (congrArg moment (funext fun i => funext fun j => board i j)).trans value
"""

conclusion = """
private theorem rows_eq : ledger.map Entry.row = boundary := by decide +kernel

private theorem values_distinct : (ledger.map Entry.value).Nodup := by decide +kernel

theorem boundary_size : boundary.length = 360 := ThreeProblems.FCExact.Weak.row_count

theorem boundary_scores_nodup : (boundary.map (rowScore 8)).Nodup := by
  rw [←rows_eq,List.map_map]
  have hv : ledger.map (rowScore 8 ∘ Entry.row) = ledger.map Entry.value := by
    apply List.map_congr_left
    intro t ht
    exact (Entry.sound (List.all_eq_true.mp ledger_ok t ht)).2.2
  rw [hv]
  exact values_distinct

theorem boundary_iso_iff_eq {r s : List Nat} (hr : r ∈ boundary) (hs : s ∈ boundary) :
    UpTo (unpack 8 r) s ↔ r=s := by
  constructor
  · intro h
    apply List.inj_on_of_nodup_map boundary_scores_nodup hr hs
    rw [←rows_eq] at hr hs
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hr
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hs
    have eu := Entry.sound (List.all_eq_true.mp ledger_ok u hu)
    have ev := Entry.sound (List.all_eq_true.mp ledger_ok v hv)
    exact eq_of_upTo h eu.1 eu.2.1 ev.1 ev.2.1
  · rintro rfl
    exact ⟨Equiv.refl _,by simp⟩

theorem keep9_iso_iff_eq {r s : List Nat} (hr : r ∈ Eight.keep9.toList) (hs : s ∈ Eight.keep9.toList) :
    UpTo (unpack 8 r) s ↔ r=s :=
  boundary_iso_iff_eq (List.mem_append_left _ hr) (List.mem_append_left _ hs)

#print axioms keep9_iso_iff_eq

end ThreeProblems.FCSeedEight.TriangleMoment
"""

def generate():
    _, _, positive, retained = read_tables()
    rows = retained + [r for r in positive if len(r) == 9]
    records = list(map(record, rows))
    assert len({s for _,s in records}) == len(rows) == 360
    proofs = []
    names = []
    for first in range(0,len(rows),12):
        name = f"part{first//12}"
        names.append(name)
        data = ",\n  ".join(s for s,_ in records[first:first+12])
        proofs += [f"private def {name} : List Entry := [\n  {data}]",
                   f"private theorem {name}_ok : {name}.all Entry.check := by decide +kernel"]
    build = names[-1]
    checked = names[-1] + "_ok"
    for name in reversed(names[:-1]):
        build = name + " ++ (" + build + ")"
        checked = "⟨" + name + "_ok," + checked + "⟩"
    proofs += ["private def ledger : List Entry := " + build,
               "private theorem ledger_ok : ledger.all Entry.check := by\n"
               "  simp only [ledger,List.all_append,Bool.and_eq_true]\n  exact " + checked]
    text = header + "\n" + "\n\n".join(proofs) + "\n" + conclusion
    path = root / "TriangleCatalogue.lean"
    if not path.exists() or path.read_text(encoding="utf-8") != text:
        path.write_text(text,encoding="utf-8")

if __name__ == "__main__":
    generate()

