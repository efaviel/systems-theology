import DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCStructure.CommonSlice
import DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.Core.CommonCube

/-!
# Lifting an old root-point certificate to common satellites

Scale every old weight by the number of satellites and put the total old
weight on each satellite. A positive upper slice pays for its incoming
losses and for one possible edge from the empty satellite trace.
-/

namespace DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCStructure.CommonLift

open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open FCHeavyAudit Finset

variable {α β γ : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  [Fintype γ] [DecidableEq γ]

private theorem pay {H : Family α} {G B : Family (α ⊕ β)} {w : α → ℕ}
    (hne : H.Nonempty) (root : RootPoint H w) (st : StableTest G B)
    (gens : ∀ E ∈ H, ∀ y : β, E.disjSum {y} ∈ G)
    (large : 2 ^ (Fintype.card α + 1) * (∑ i, w i) ≤ Fintype.card β)
    {U : Finset β} (hU : U.Nonempty) :
    0 ≤ (Fintype.card β : ℤ) * score w (part B U) +
        (∑ i, (w i : ℤ)) * (∑ y ∈ U, (((part B U).card : ℤ) - (part B (U.erase y)).card)) +
        (if U.card = 1 then score w (part B ∅) else 0) := by
  have W : 0 ≤ ∑ i, (w i : ℤ) := sum_nonneg fun i _ => Nat.cast_nonneg _
  have old := (root _ (stable_part st gens hU)).1
  by_cases zero : score w (part B U) = 0
  · have inc (y : β) (hy : y ∈ U) := tight_contains hne root st gens hy zero
    by_cases single : U.card = 1
    · obtain ⟨y,rfl⟩ := card_eq_one.mp single
      have inside : part B ∅ ⊆ part B {y} := by simpa using inc y (mem_singleton_self y)
      simpa [zero,add_comm] using gap_score w zero inside
    · simp only [zero,mul_zero,zero_add,ite_eq_right single,add_zero]
      apply mul_nonneg W (sum_nonneg ?_)
      intro y hy
      exact sub_nonneg.mpr (by exact_mod_cast card_le_card (inc y hy))
  · have one : 1 ≤ score w (part B U) := by omega
    have cost := mul_le_mul_of_nonneg_left (incoming_delta st U) W
    have empty_bound : ((part B (∅ : Finset β)).card : ℤ) ≤ 2 ^ Fintype.card α := by
      exact_mod_cast (show (part B (∅ : Finset β)).card ≤ 2 ^ Fintype.card α by
        simpa using card_le_univ (part B (∅ : Finset β)))
    have base := (score_range w (part B (∅ : Finset β))).1
    have guard : -(∑ i, (w i : ℤ)) * 2 ^ Fintype.card α ≤
        (if U.card=1 then score w (part B ∅) else 0) := by
      split
      · linarith only [base,mul_le_mul_of_nonneg_left empty_bound W]
      · exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr W) (by positivity)
    have cap : (2 ^ Fintype.card α : ℤ) * 2 * (∑ i, (w i : ℤ)) ≤ Fintype.card β := by
      exact_mod_cast (by simpa only [pow_succ] using large :
        2 ^ Fintype.card α * 2 * (∑ i, w i) ≤ Fintype.card β)
    linarith only [cap,cost,guard,mul_le_mul_of_nonneg_left one (Nat.cast_nonneg (Fintype.card β) : (0 : ℤ) ≤ _)]

private theorem slice_total {H : Family α} {G B : Family (α ⊕ β)} {w : α → ℕ}
    (hne : H.Nonempty) (root : RootPoint H w) (st : StableTest G B)
    (gens : ∀ E ∈ H, ∀ y : β, E.disjSum {y} ∈ G)
    (large : 2 ^ (Fintype.card α + 1) * (∑ i, w i) ≤ Fintype.card β) :
    0 ≤ (Fintype.card β : ℤ) * (∑ U, score w (part B U)) +
      (∑ i, (w i : ℤ)) * (∑ y : β, frequencyRow B (.inr y)) := by
  classical
  let a (U : Finset β) := score w (part B U)
  let d (U : Finset β) := ∑ y ∈ U, (((part B U).card : ℤ) - (part B (U.erase y)).card)
  have ten (U : Finset β) : 0 ≤ (Fintype.card β : ℤ) * a U +
      (∑ i, (w i : ℤ)) * d U + (if U.card=1 then (1:ℤ) else 0) * a ∅ -
      (if U=∅ then (Fintype.card β : ℤ) else 0) * a ∅ := by
    by_cases hu : U = ∅
    · simp [hu,d]
    · have h := pay hne root st gens large (nonempty_iff_ne_empty.mpr hu)
      by_cases single : U.card=1 <;> simpa [hu,single,a,d] using h
  have total := sum_nonneg (s := (univ : Finset (Finset β))) (fun U _ => ten U)
  simp only [sum_sub_distrib,sum_add_distrib,← mul_sum,← sum_mul] at total
  rw [Core.CommonCube.singleton_sum] at total
  simp at total
  have sat : (∑ y : β, frequencyRow B (.inr y)) = ∑ U, d U := by
    simp only [row_sat]
    exact Core.CommonCube.edge_sum (fun U => ((part B U).card : ℤ))
  rw [sat]
  exact total

/-- The common-satellite cylinder on the sum of the old and satellite grounds. -/
def cylinder (H : Family α) (β : Type) [Fintype β] [DecidableEq β] : Family (α ⊕ β) :=
  univ.filter fun u => u.toLeft ∈ H ∧ u.toRight.card=1

private theorem cylinder_FC {H : Family α} {w : α → ℕ}
    (hne : H.Nonempty) (wpos : 0 < ∑ i, w i) (root : RootPoint H w)
    (large : 2 ^ (Fintype.card α + 1) * (∑ i, w i) ≤ Fintype.card β) :
    ¬PoonenNonFC (cylinder H β) := by
  classical
  let weight : α ⊕ β → ℕ := Sum.elim (fun i => Fintype.card β * w i) (fun _ => ∑ i, w i)
  have bpos : 0 < Fintype.card β := lt_of_lt_of_le (Nat.mul_pos (by positivity) wpos) large
  obtain ⟨y⟩ := Fintype.card_pos_iff.mp bpos
  intro bad
  apply bad
  refine ⟨fun z => (weight z : ℝ), fun _ => Nat.cast_nonneg _, ⟨.inr y,?_⟩, ?_⟩
  · change 0 < ((∑ i, w i : ℕ) : ℝ)
    exact_mod_cast wpos
  · intro B st
    have good := slice_total hne root st (fun E hE y => by simp [cylinder,hE]) large
    have old : (∑ i, (w i : ℤ) * frequencyRow B (.inl i)) = ∑ U, score w (part B U) := by
      simp only [row_old,mul_sum,score_rows]
      rw [sum_comm]
    have eq : (∑ z, (weight z : ℤ) * frequencyRow B z) =
        (Fintype.card β : ℤ) * (∑ U, score w (part B U)) +
        (∑ i, (w i : ℤ)) * (∑ y : β, frequencyRow B (.inr y)) := by
      rw [Fintype.sum_sum_type]
      simp only [weight,Sum.elim_inl,Sum.elim_inr,Nat.cast_mul,Nat.cast_sum,mul_assoc,← mul_sum,old]
    have hZ := eq.symm ▸ good
    have hR : ((0 : ℤ) : ℝ) ≤ ((∑ z, (weight z : ℤ) * frequencyRow B z : ℤ) : ℝ) := Int.cast_le.mpr hZ
    push_cast at hR
    exact hR

/-- Transfer an FC family through any injection, allowing extra ambient generators. -/
theorem embed_FC {C : Family α} (fc : ¬PoonenNonFC C) (e : α ↪ γ)
    {G : Family γ} (inc : ∀ E ∈ C, E.map e ∈ G) : ¬PoonenNonFC G := by
  classical
  intro non
  have allowed : ∃ w : α → ℝ, (∀ i, 0 ≤ w i) ∧ (∃ i, 0 < w i) ∧ TestsNonnegative C w :=
    Classical.byContradiction fc
  obtain ⟨w,hw,⟨i,wi⟩,ok⟩ := allowed
  apply non
  let v (x : γ) := ∑ j, if e j = x then w j else 0
  refine ⟨v,fun x => sum_nonneg fun j _ => by split <;> simp [hw j],⟨e i,by simpa [v] using wi⟩,?_⟩
  intro B st
  have robust : RobustLift.Robust C w 0 := by
    intro D hd
    simpa using ok D hd
  have a := RobustLift.ambient hw (le_refl 0) robust e B st.1
  have nod (E : Finset α) (hE : E ∈ C) : defect B (E.map e) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro s h
    obtain ⟨hs,hm⟩ := mem_filter.mp h
    exact hm (st.2 s hs _ (inc E hE))
  have hzero : (∑ E ∈ C, ((defect B (E.map e)).card : ℝ)) = 0 :=
    sum_eq_zero fun E hE => by simp [nod E hE]
  have good : 0 ≤ ∑ j, w j * (frequencyRow B (e j) : ℝ) := by simpa [hzero] using a
  change 0 ≤ ∑ x, v x * (frequencyRow B x : ℝ)
  simp only [v,sum_mul]
  rw [sum_comm]
  simpa [ite_mul] using good

/-- The embedded cylinder is FC once the number of common satellites reaches
twice the support cube size times the total old weight. -/
theorem from_rootPoint {H : Family α} {w : α → ℕ}
    (hne : H.Nonempty) (wpos : 0 < ∑ i, w i) (root : RootPoint H w)
    (cutoff : 2 ^ (Fintype.card α + 1) * (∑ i, w i) ≤ Fintype.card β)
    (e : α ⊕ β ↪ γ) (G : Family γ)
    (copies : ∀ E ∈ H, ∀ y : β, (E.disjSum {y}).map e ∈ G) :
    ¬PoonenNonFC G := by
  apply embed_FC (cylinder_FC hne wpos root cutoff) e
  intro u hu
  obtain ⟨hE,hs⟩ := (mem_filter.mp hu).2
  obtain ⟨y,hy⟩ := card_eq_one.mp hs
  have eq := u.toLeft_disjSum_toRight
  rw [hy] at eq
  exact eq ▸ copies u.toLeft hE y

/-- A top-minus-bottom signed-score certificate suffices when the old generators span. -/
theorem from_top_bottom {H : Family α} {w : α → ℕ}
    (hne : H.Nonempty) (wpos : 0 < ∑ i, w i) (span : ∀ i, ∃ E ∈ H, i ∈ E)
    (checked : ∀ D, StableTest H D →
      (if univ ∈ D then (1 : ℤ) else 0) - (if ∅ ∈ D then 1 else 0) ≤ score w D)
    (cutoff : 2 ^ (Fintype.card α + 1) * (∑ i, w i) ≤ Fintype.card β)
    (e : α ⊕ β ↪ γ) (G : Family γ)
    (copies : ∀ E ∈ H, ∀ y : β, (E.disjSum {y}).map e ∈ G) :
    ¬PoonenNonFC G :=
  from_rootPoint hne wpos (rootPoint_of_top_bottom span checked) cutoff e G copies


end DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCStructure.CommonLift
