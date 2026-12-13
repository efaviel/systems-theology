"""Generate labelled nine-to-ten embeddings; Lean checks each concrete witness."""
from pathlib import Path
import sys
ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT.parent / "FCDual"))
from NineCover import certificates, read_targets, embedding

nine = certificates()
targets = list(read_targets([ROOT.parent / "FCSearch" / ".build" / name
                             for name in ("low.final.txt", "regular.final.txt")]))
assert list(map(lambda x:len(x[1]), targets)) == [71, 4]
def ls(a):
    return "[" + ",".join(map(str,a)) + "]"
def vec(a):
    return "!"+ls(a)
s = """import FCDual.Embedding
import FCDual.Masks

/-!
# The seventy-five ten-point survivors and their nine-point embeddings

The two enumerations produce 71 families of minimum degree at most seven and
four regular families. Each row gives an explicit source and injection.
-/

namespace FCPositive

open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny

def ninePatterns : Fin 13 → List ℕ := ![
"""
s += ",\n".join("  "+ls(g) for _,g in nine)+"]\n\n"
s += """structure Witness where
  target : List ℕ
  pattern : Fin 13
  f : Fin 9 → Fin 10

def rows : List Witness := [
"""
rows=[]
for _,cases in targets:
    for g in cases:
        for i,(_,pat) in enumerate(nine):
            p=embedding(pat,g)
            if p is not None:
                rows.append("  ⟨"+ls(g)+", "+str(i)+", "+vec(p)+"⟩")
                break
        else: raise ValueError(g)
s += ",\n".join(rows)+"]\n\n"
s += """def survivors : List (List ℕ) := rows.map Witness.target

/-- A numeral encodes the set of positions of its one bits. -/
abbrev decode (n a : ℕ) : Finset (Fin n) := ThreeProblems.FCDual.maskSet n a

private def valid (w : Witness) : Bool :=
  decide (∀ i j, w.f i = w.f j → i = j) &&
    (ninePatterns w.pattern).all fun a => w.target.any fun b =>
      (decode 9 a).image w.f == decode 10 b

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cover_checked : rows.all valid = true := by decide +kernel

theorem survivor_counts : survivors.length = 75 ∧ survivors.Nodup := by decide +kernel

/-- Checked maps and containment for any semantic decoding of the mask lists. -/
theorem positive_of_patterns
    (fam : (n : ℕ) → List ℕ → Family (Fin n))
    (mem : ∀ {n} {A : List ℕ} {s : Finset (Fin n)}, s ∈ fam n A ↔ ∃ a ∈ A, decode n a = s)
    (positive : ∀ i, ¬ HasDeficientExtension (fam 9 (ninePatterns i))) :
    ∀ A ∈ survivors, ¬ HasDeficientExtension (fam 10 A) := by
  intro A hA
  obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hA
  have hv := List.all_eq_true.mp cover_checked w hw
  dsimp only [valid] at hv
  obtain ⟨inj, contain⟩ := Bool.and_eq_true_iff.mp hv
  have hi : ∀ i j, w.f i = w.f j → i = j := of_decide_eq_true inj
  let e : Fin 9 ↪ Fin 10 := ⟨w.f, fun {i j} he => hi i j he⟩
  apply fun bad => positive w.pattern (ThreeProblems.FCDual.pullback_deficient e ?_ bad)
  intro s hs
  obtain ⟨a, ha, rfl⟩ := mem.mp hs
  obtain ⟨b, hb, he⟩ := List.any_eq_true.mp (List.all_eq_true.mp contain a ha)
  refine mem.mpr ⟨b, hb, ?_⟩
  have eq : (decode 9 a).image w.f = decode 10 b := eq_of_beq he
  rw [← eq, Finset.map_eq_image]
  rfl

theorem survivors_positive
    (positive : ∀ i, ¬ HasDeficientExtension (ThreeProblems.FCDual.maskFamily 9 (ninePatterns i))) :
    ∀ A ∈ survivors, ¬ HasDeficientExtension (ThreeProblems.FCDual.maskFamily 10 A) :=
  positive_of_patterns ThreeProblems.FCDual.maskFamily ThreeProblems.FCDual.mem_maskFamily positive

end FCPositive
"""
(ROOT/"Subjects.lean").write_text(s,encoding="utf-8")

