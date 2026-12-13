import FCExact.CapThree
import FCExact.CapData
import FCBulk.SevenFive

/-! The capped search uses only five-block seven-point positives and the
indicated subset of the eight-point positive catalogue. -/

namespace ThreeProblems.FCExact.CapThree

open ThreeProblems.FCExact ThreeProblems.FCExact.Catalogue ThreeProblems.FCSeedEight ThreeProblems.FCDual
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyCaptureAndSingleBitConvexity

def EightPositive : Prop :=
  ∀ i, eightPositiveMask.testBit i = true → ∀ r, Eight.positive[i]? = some r →
    ¬ HasDeficientExtension (unpack 8 r)

theorem of_all_positive (all : Bad8) : EightPositive :=
  fun _ _ r h => all r (Array.mem_of_getElem? h)

def allowed (w : Nat) : Bool :=
  let j := (w >>> 2)%16384
  if w%4=0 then Seven.positive[j]?.any (fun r => r.length == 5)
  else if w%4=1 then eightPositiveMask.testBit j else true

def accepted (d : Nat) (base : List Nat) (u w : Nat) : Bool :=
  allowed w && rowOK codes d base u w

theorem local_hit {d u w : Nat} {base : List Nat} {H : Family (Fin 8)}
    (good : EightPositive) (size : H.card=7) (bad : HasDeficientExtension H) (cap : ThreeProblems.FCRegular.Capped 3 H)
    (low : ∀ v, d ≤ vertexDegree H v) (high : ∀ v, vertexDegree H v ≤ 28-7*d)
    (old : ∀ b ∈ base, maskSet 8 b ∈ H)
    (live : ∀ i, u.testBit i=true → maskSet 8 (ThreeProblems.FCSearch.Augment.vertex pool i) ∈ H)
    (checked : accepted d base u w) : Covered H keep.toList := by
  obtain ⟨permitted,yes⟩ := Bool.and_eq_true_iff.mp checked
  unfold rowOK at yes
  split at yes
  · exact False.elim (pairTest_false cap (fun _ hb => Fast.supply old live hb) yes)
  · apply SmallCoverage.accepts_sound_at _ _ H size bad low high old live yes
    · intro h0 row hr
      have eq : row.length=5 := by simpa [allowed,h0,hr] using permitted
      exact ThreeProblems.FCBulk.seven_five_checked row (Array.mem_of_getElem? hr) eq
    · intro h1 row hr
      have h0 : ¬w%4=0 := by omega
      exact good _ (by simpa [allowed,h0,h1] using permitted) row hr

theorem local_row {d : Nat} {base : List Nat} (t : Table) (good : EightPositive)
    (cert : t.cells.toList.all (genericCheckCell (accepted d base)))
    (scan : FCSeedEight.scan t d 0 [0]) : Row codes d base := by
  intro H size bad cap lo hi old L hL hlen hmarks
  by_contra hn
  apply scan_covered t d _ cert scan (fun i => maskSet 8 (ThreeProblems.FCSearch.Augment.vertex pool i) ∈ H) _ L hL hlen hmarks
  exact fun _ _ yes live => hn (local_hit good size bad cap lo hi old live yes)

theorem empty_row {d w : Nat} {base : List Nat} (good : EightPositive)
    (check : accepted d base 0 w) : Row codes d base := by
  intro H size bad cap lo hi old L hL hlen hmarks
  exact local_hit good size bad cap lo hi old (by intro i h; simp at h) check

#print axioms local_row

end ThreeProblems.FCExact.CapThree
