import DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCStructure.RobustLift

/-! Conversion of per-set signed certificate scores to the full-row robust inequality. -/

namespace DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCStructure.RobustLift

open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open Sunflower Finset

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Sign of the two extreme traces in a generator direction. -/
def boundaryTerm (E u : Finset ι) : ℤ :=
  (if E ⊆ u then 1 else 0) - (if Disjoint u E then 1 else 0)

/-- Integer contribution checked by a finite flow and branching certificate. -/
def signedCost (A : Family ι) (w : ι → ℤ) (margin : ℤ) (u : Finset ι) : ℤ :=
  (∑ i, w i * (if i ∈ u then 1 else -1)) - margin * (∑ E ∈ A, boundaryTerm E u)

omit [Fintype ι] in
/-- Stability pairs every present disjoint trace with its present full trace.
The remaining full traces are precisely the unmatched upper endpoints. -/
theorem boundary_sum {A B : Family ι} (st : StableTest A B) {E : Finset ι} (he : E ∈ A) :
    ∑ u ∈ B, boundaryTerm E u = (high B E).card := by
  let full := B.filter fun u => E ⊆ u
  let empty := B.filter fun u => Disjoint u E
  have pairs : empty.card = (full.filter (fun v => v \ E ∈ B)).card := by
    refine card_bij' (fun u _ => u ∪ E) (fun v _ => v \ E) ?_ ?_ ?_ ?_
    · intro u hu
      obtain ⟨hb,hd⟩ := mem_filter.mp hu
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨st.2 u hb E he,subset_union_right⟩,
        by rwa [union_sdiff_cancel_right hd]⟩
    · intro v hv
      obtain ⟨hf,hm⟩ := mem_filter.mp hv
      exact mem_filter.mpr ⟨hm,sdiff_disjoint⟩
    · intro u hu
      exact union_sdiff_cancel_right (mem_filter.mp hu).2
    · intro v hv
      exact sdiff_union_of_subset (mem_filter.mp (mem_filter.mp hv).1).2
  have parts := full.card_filter_add_card_filter_not (fun v => v \ E ∈ B)
  have left : (∑ u ∈ B, boundaryTerm E u) = (full.card : ℤ) - empty.card := by
    simp only [boundaryTerm,sum_sub_distrib,full,empty,card_filter]
    push_cast
    rfl
  change _ + (high B E).card = full.card at parts
  omega

/-- A verified signed score table supplies a local robustness certificate at
its stated integer scale, including tests that omit the empty set. -/
theorem robust_of_cost {A : Family ι} {w : ι → ℤ} {margin : ℤ}
    (checked : ∀ B, StableTest A B → 0 ≤ ∑ u ∈ B, signedCost A w margin u) :
    Robust A (fun i => (w i : ℝ)) (margin : ℝ) := by
  intro B st
  have h := checked B st
  simp only [signedCost,sum_sub_distrib,← mul_sum] at h
  have rows : (∑ u ∈ B, ∑ i, w i * (if i ∈ u then (1 : ℤ) else -1)) =
      ∑ i, w i * frequencyRow B i := by
    change _ = ∑ i, w i * (∑ u ∈ B, if i ∈ u then (1 : ℤ) else -1)
    rw [sum_comm]
    simp only [mul_sum]
  have bounds : (∑ u ∈ B, ∑ E ∈ A, boundaryTerm E u) =
      ∑ E ∈ A, ((high B E).card : ℤ) := by
    rw [sum_comm]
    exact sum_congr rfl (fun _ he => boundary_sum st he)
  rw [rows,bounds] at h
  have hc : ((margin * (∑ E ∈ A, ((high B E).card : ℤ)) : ℤ) : ℝ) ≤
      ((∑ i, w i * frequencyRow B i : ℤ) : ℝ) := Int.cast_le.mpr (sub_nonneg.mp h)
  push_cast at hc
  exact hc


end DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCStructure.RobustLift
