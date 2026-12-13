import DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCStructure.RobustLift

/-! Exact slices at the common satellites and their incoming cardinality losses. -/

namespace DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCStructure.CommonLift

open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open Finset

variable {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

def share (w : α → ℕ) (s : Finset α) : ℤ :=
  ∑ i, (w i : ℤ) * (if i ∈ s then 1 else -1)

def score (w : α → ℕ) (D : Family α) : ℤ := ∑ s ∈ D, share w s

theorem score_rows (w : α → ℕ) (D : Family α) :
    score w D = ∑ i, (w i : ℤ) * frequencyRow D i := by
  change (∑ s ∈ D, ∑ i, (w i : ℤ) * (if i ∈ s then 1 else -1)) =
    ∑ i, (w i : ℤ) * (∑ s ∈ D, if i ∈ s then (1 : ℤ) else -1)
  rw [sum_comm]
  simp only [mul_sum]

theorem score_range (w : α → ℕ) (D : Family α) :
    -(∑ i, (w i : ℤ)) * D.card ≤ score w D ∧ score w D ≤ (∑ i, (w i : ℤ)) * D.card := by
  have each (s : Finset α) : -(∑ i, (w i : ℤ)) ≤ share w s ∧ share w s ≤ ∑ i, (w i : ℤ) := by
    unfold share
    rw [← sum_neg_distrib]
    constructor <;> apply sum_le_sum <;> intro i _ <;> split <;> simp
  have hl := sum_le_sum (s := D) fun s _ => (each s).1
  have hh := sum_le_sum (s := D) fun s _ => (each s).2
  simpa [score,mul_comm] using And.intro hl hh

theorem gap_score (w : α → ℕ) {A D : Family α} (hd : score w D = 0) (sub : A ⊆ D) :
    0 ≤ score w A + (∑ i, (w i : ℤ)) * ((D.card : ℤ) - A.card) := by
  have h := sum_sdiff (f := share w) sub
  change score w (D \ A) + score w A = score w D at h
  have b := (score_range w (D \ A)).2
  rw [card_sdiff_of_subset sub,Nat.cast_sub (card_le_card sub)] at b
  linarith

/-- An old test has nonnegative score, and a nonempty tight test contains the empty set. -/
def RootPoint (H : Family α) (w : α → ℕ) : Prop :=
  ∀ D, StableTest H D → 0 ≤ score w D ∧ (D.Nonempty → ∅ ∉ D → 0 < score w D)

theorem rootPoint_of_top_bottom {H : Family α} {w : α → ℕ}
    (span : ∀ i, ∃ E ∈ H, i ∈ E)
    (checked : ∀ D, StableTest H D →
      (if univ ∈ D then (1 : ℤ) else 0) - (if ∅ ∈ D then 1 else 0) ≤ score w D) :
    RootPoint H w := by
  intro D stable
  by_cases ne : D.Nonempty
  · obtain ⟨d,hd,largest⟩ := exists_max_image D Finset.card ne
    have all : d = univ := by
      apply eq_univ_of_forall
      intro i
      obtain ⟨E,hE,hi⟩ := span i
      have eq := eq_of_subset_of_card_le (subset_union_left : d ⊆ d ∪ E)
        (largest (d∪E) (stable.2 d hd E hE))
      exact eq.symm ▸ mem_union_right d hi
    have ht : univ ∈ D := all ▸ hd
    have h := checked D stable
    by_cases hbot : ∅ ∈ D <;> simp [ht,hbot] at h ⊢ <;> omega
  · have empty := not_nonempty_iff_eq_empty.mp ne
    simp [empty,score]

/-- The exact family of old sets appearing at the indicated satellite trace. -/
def part (B : Family (α ⊕ β)) (U : Finset β) : Family α :=
  univ.filter fun p => p.disjSum U ∈ B

omit [Fintype β] in
@[simp] theorem mem_part {B : Family (α ⊕ β)} {p : Finset α} {U : Finset β} :
    p ∈ part B U ↔ p.disjSum U ∈ B := by simp [part]

private def splitEquiv : (Finset α × Finset β) ≃ Finset (α ⊕ β) where
  toFun z := z.1.disjSum z.2
  invFun s := (s.toLeft,s.toRight)
  left_inv _ := by simp
  right_inv _ := toLeft_disjSum_toRight

omit [Fintype α] [Fintype β] in
private theorem unite (p q : Finset α) (U V : Finset β) :
    p.disjSum U ∪ q.disjSum V = (p ∪ q).disjSum (U ∪ V) := by
  ext (i|y) <;> simp

theorem row_old (B : Family (α ⊕ β)) (i : α) :
    frequencyRow B (.inl i) = ∑ U, frequencyRow (part B U) i := by
  change (∑ s ∈ B, if Sum.inl i ∈ s then (1 : ℤ) else -1) =
    ∑ U, ∑ p ∈ part B U, if i ∈ p then 1 else -1
  rw [← sum_ite_mem_eq B,← splitEquiv.sum_comp,Fintype.sum_prod_type,sum_comm]
  simp [splitEquiv,part,sum_filter]

theorem row_sat (B : Family (α ⊕ β)) (y : β) :
    frequencyRow B (.inr y) = ∑ U : Finset β, if y ∈ U then ((part B U).card : ℤ) else -(part B U).card := by
  change (∑ s ∈ B, if Sum.inr y ∈ s then (1 : ℤ) else -1) = _
  rw [← sum_ite_mem_eq B,← splitEquiv.sum_comp,Fintype.sum_prod_type,sum_comm]
  apply sum_congr rfl
  intro U _
  by_cases hy : y ∈ U
  · simp [splitEquiv,part,hy]
  · simp [splitEquiv,part,hy]
    rw [← sum_filter]
    simp

omit [Fintype β] in
theorem mixed {G B : Family (α ⊕ β)} (st : StableTest G B)
    {p q : Finset α} {U V : Finset β} (hp : p ∈ part B U) (hq : q ∈ part B V) :
    p ∪ q ∈ part B (U ∪ V) := by
  rw [mem_part,← unite]
  exact st.1 _ (mem_part.mp hp) _ (mem_part.mp hq)

omit [Fintype β] in
theorem extend {H : Family α} {G B : Family (α ⊕ β)} (st : StableTest G B)
    (gens : ∀ E ∈ H, ∀ y : β, E.disjSum {y} ∈ G)
    {p : Finset α} {U : Finset β} (hp : p ∈ part B U) {E : Finset α} (hE : E ∈ H) (y : β) :
    p ∪ E ∈ part B (insert y U) := by
  have h := st.2 _ (mem_part.mp hp) _ (gens E hE y)
  simpa only [unite,union_singleton,mem_part] using h

omit [Fintype β] in
theorem stable_part {H : Family α} {G B : Family (α ⊕ β)} (st : StableTest G B)
    (gens : ∀ E ∈ H, ∀ y : β, E.disjSum {y} ∈ G) {U : Finset β} (hu : U.Nonempty) :
    StableTest H (part B U) := by
  constructor
  · intro p hp q hq
    simpa using mixed st hp hq
  · intro p hp E hE
    obtain ⟨y,hy⟩ := hu
    simpa [insert_eq_of_mem hy] using extend st gens hp hE y

omit [Fintype β] in
theorem tight_contains {H : Family α} {G B : Family (α ⊕ β)} {w : α → ℕ}
    (ne : H.Nonempty) (root : RootPoint H w) (st : StableTest G B)
    (gens : ∀ E ∈ H, ∀ y : β, E.disjSum {y} ∈ G)
    {U : Finset β} {y : β} (hy : y ∈ U) (tight : score w (part B U) = 0) :
    part B (U.erase y) ⊆ part B U := by
  intro p hp
  obtain ⟨E,hE⟩ := ne
  have hE' : p ∪ E ∈ part B U := by simpa [insert_erase hy] using extend st gens hp hE y
  have r := (root _ (stable_part st gens ⟨y,hy⟩)).2 ⟨_,hE'⟩
  have bot : ∅ ∈ part B U := by
    by_contra miss
    have := r miss
    omega
  have h := mixed st hp bot
  simpa only [union_empty,union_eq_right.mpr (erase_subset y U)] using h

omit [Fintype β] in
/-- For an absent old set in the upper slice, at most one immediate predecessor contains it. -/
theorem incoming_loss {G B : Family (α ⊕ β)} (st : StableTest G B) (U : Finset β) :
    ∑ y ∈ U, (part B (U.erase y) \ part B U).card ≤ 2 ^ Fintype.card α := by
  classical
  have small : (U.sigma (fun y => part B (U.erase y) \ part B U)).card ≤
      (univ : Family α).card := by
    apply card_le_card_of_injOn (fun z : (Σ _ : β, Finset α) => z.2)
    · intro _ _
      exact mem_univ _
    · rintro ⟨x,p⟩ hx ⟨y,q⟩ hy eq
      change p = q at eq
      subst q
      obtain ⟨_,hxp,hmiss⟩ := (show x ∈ U ∧ p ∈ part B (U.erase x) ∧ p ∉ part B U from
        by simpa only [mem_coe,mem_sigma,mem_sdiff] using hx)
      obtain ⟨_,hyp,_⟩ := (show y ∈ U ∧ p ∈ part B (U.erase y) ∧ p ∉ part B U from
        by simpa only [mem_coe,mem_sigma,mem_sdiff] using hy)
      have same : x=y := by
        by_contra diff
        have eu : U.erase x ∪ U.erase y = U := by
          ext z
          simp only [mem_union,mem_erase]
          grind
        exact hmiss (by simpa only [union_self,eu] using mixed st hxp hyp)
      subst y
      rfl
  simpa only [card_sigma,card_univ,Fintype.card_finset] using small

omit [Fintype β] in
theorem incoming_delta {G B : Family (α ⊕ β)} (st : StableTest G B) (U : Finset β) :
    -(2 ^ Fintype.card α : ℤ) ≤ ∑ y ∈ U,
      (((part B U).card : ℤ) - (part B (U.erase y)).card) := by
  have edge (y : β) : -( (part B (U.erase y) \ part B U).card : ℤ) ≤
      ((part B U).card : ℤ) - (part B (U.erase y)).card := by
    let P := part B (U.erase y)
    let D := part B U
    have inc : P ⊆ (P \ D) ∪ D := by
      intro z hz
      by_cases hd : z ∈ D
      · exact mem_union_right _ hd
      · exact mem_union_left _ (mem_sdiff.mpr ⟨hz,hd⟩)
    have ni : P.card ≤ (P \ D).card + D.card := (card_le_card inc).trans (card_union_le _ _)
    change -((P \ D).card : ℤ) ≤ (D.card : ℤ) - P.card
    omega
  have h := sum_le_sum (s := U) (fun y _ => edge y)
  rw [sum_neg_distrib] at h
  have bound : (∑ y ∈ U, ((part B (U.erase y) \ part B U).card : ℤ)) ≤ 2 ^ Fintype.card α := by
    exact_mod_cast incoming_loss st U
  exact (neg_le_neg bound).trans h


end DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCStructure.CommonLift
