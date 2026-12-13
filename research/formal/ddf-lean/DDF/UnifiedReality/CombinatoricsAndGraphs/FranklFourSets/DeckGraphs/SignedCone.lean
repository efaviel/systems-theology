import DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCBulk.ConeRadix
import DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCDesign.RobustKernel

/-! Unconditional pair-union certificates for arbitrary signed subset scores. -/

namespace DeckGraphs.SignedCone

open DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCDual DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCDual.Residual DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCBulk
open DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCBulk.ConeRadix DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCAnchors.UnionCone
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny

set_option maxHeartbeats 1600000

def check (n width scale bound : ℕ) (A : List ℕ) (raw : ℕ → ℤ) (ts : List Term) : Bool :=
  ts.all (fun t => legal n A t && bounded n t) &&
    (List.range (2^n)).all (fun i => decide (|(scale : ℤ)*raw i| ≤ (bound : ℤ))) &&
    decide (4*(mass ts : ℤ) + bound < (2 : ℤ)^width) &&
    (transferValue width ts == dot (2^n) (fun i => (scale : ℤ)*raw i) (unitAt width))

private theorem terms_nonnegative {n A} (x : Test n A) (ts : List Term)
    (ok : ∀ t ∈ ts, legal n A t = true) :
    0 ≤ ∑ i ∈ Finset.range (2^n), coefficient ts i * bit x i := by
  induction ts with
  | nil => simp [coefficient]
  | cons t ts ih =>
    have h := atom_nonnegative x t (ok t (by simp))
    have tail := ih (fun s hs => ok s (List.mem_cons_of_mem t hs))
    simpa only [coefficient,List.map_cons,List.sum_cons,add_mul,Finset.sum_add_distrib]
      using add_nonneg h tail

/-- An exactly balanced positive multiple of a signed score is nonnegative on every stable test. -/
theorem checked {n width scale bound : ℕ} {A : List ℕ} {ts : List Term}
    (q : Finset (Fin n) → ℤ) (raw : ℕ → ℤ) (hs : 0 < scale)
    (hq : ∀ i : Fin (2^n), raw i = q (maskSet n i))
    (ok : check n width scale bound A raw ts = true) :
    ∀ B, StableTest (maskFamily n A) B → 0 ≤ ∑ s ∈ B, q s := by
  simp only [check,Bool.and_eq_true] at ok
  obtain ⟨⟨⟨ht,hb⟩,hsmall⟩,heq⟩ := ok
  have term (t) (h : t ∈ ts) := Bool.and_eq_true_iff.mp (List.all_eq_true.mp ht t h)
  have val := (value_list (width := width) (fun t h => (term t h).2)).trans (beq_iff_eq.mp heq)
  have zero : dot (2^n) (fun i => coefficient ts i - (scale : ℤ)*raw i) (unitAt width) = 0 := by
    simpa [dot,sub_mul,Finset.sum_sub_distrib] using sub_eq_zero.mpr val
  have digit := zero_digits width (2^n) (fun i => coefficient ts i - (scale : ℤ)*raw i)
    (fun i hi => (abs_sub _ _).trans_lt <|
    (add_le_add (coefficient_limit ts i)
      (of_decide_eq_true (List.all_eq_true.mp hb i (List.mem_range.mpr hi)))).trans_lt
      (of_decide_eq_true hsmall)) zero
  intro B stable
  let x : Test n A := ⟨B,stable⟩
  have nonneg := terms_nonnegative x ts (fun t h => (term t h).1)
  have score : (∑ i ∈ Finset.range (2^n), coefficient ts i * bit x i) =
      (scale : ℤ) * FCDesign.RobustKernel.row q x := by
    rw [← FCDesign.RobustKernel.masked_row q x,dot,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    have lim := Finset.mem_range.mp hi
    have eq := sub_eq_zero.mp (digit i lim)
    have entry : raw i = q (maskSet n i) := hq ⟨i,lim⟩
    rw [eq,entry,mul_assoc]
    by_cases h : maskSet n i ∈ x.val <;> simp [bit,bitValue,member,lim,h]
  exact nonneg_of_mul_nonneg_right (nonneg.trans_eq score) (by exact_mod_cast hs)

end DeckGraphs.SignedCone
