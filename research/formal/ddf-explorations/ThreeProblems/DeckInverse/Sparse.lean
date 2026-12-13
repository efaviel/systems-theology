import Mathlib.Data.Finset.Card
import Mathlib.Tactic

/-! A finite collection of distinct words has a member specified by at
most the base-two logarithm of its cardinality many coordinates. -/
namespace DeckInverse

open Finset

variable {ι α : Type*} [DecidableEq α]

private theorem small_fiber (S : Finset (ι → α)) (many : 1 < S.card) :
    ∃ i a, (S.filter fun y => y i=a).Nonempty ∧
      2*(S.filter fun y => y i=a).card ≤ S.card := by
  classical
  obtain ⟨v,hv,w,hw,ne⟩ := one_lt_card.mp many
  obtain ⟨i,hi⟩ : ∃ i, v i ≠ w i := by
    by_contra! eq
    exact ne (funext eq)
  let U := S.filter fun y => y i=v i
  let V := S.filter fun y => y i=w i
  have dis : Disjoint U V := disjoint_left.mpr fun y yu yv =>
    hi ((mem_filter.mp yu).2.symm.trans (mem_filter.mp yv).2)
  have cap : U.card+V.card ≤ S.card := by
    rw [← card_union_of_disjoint dis]
    exact card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
  by_cases h : 2*U.card ≤ S.card
  · exact ⟨i,v i,⟨v,mem_filter.mpr ⟨hv,rfl⟩⟩,h⟩
  · exact ⟨i,w i,⟨w,mem_filter.mpr ⟨hw,rfl⟩⟩,show 2*V.card ≤ S.card by omega⟩

/-- At least one word in a nonempty collection of fewer than 2^(r+1)
distinct words is isolated by at most r coordinates. -/
theorem isolating_coordinates (r : ℕ) (S : Finset (ι → α)) (hne : S.Nonempty)
    (size : S.card < 2^(r+1)) :
    ∃ x ∈ S, ∃ C : Finset ι, C.card ≤ r ∧
      ∀ y ∈ S, (∀ i ∈ C, y i=x i) → y=x := by
  classical
  have singleton (S : Finset (ι → α)) (h : S.Nonempty) (le : S.card ≤ 1) (r : ℕ) :
      ∃ x ∈ S, ∃ C : Finset ι, C.card ≤ r ∧
        ∀ y ∈ S, (∀ i ∈ C, y i=x i) → y=x := by
    obtain ⟨x,hx⟩ := h
    exact ⟨x,hx,∅,by simp,fun y hy _ => card_le_one.mp le y hy x hx⟩
  induction r generalizing S with
  | zero =>
    exact singleton S hne (by norm_num at size; omega) _
  | succ r ih =>
    by_cases one : S.card≤1
    · exact singleton S hne one _
    obtain ⟨i,a,yes,sm⟩ := small_fiber S (by omega)
    have bound : (S.filter fun y => y i=a).card < 2^(r+1) := by
      rw [pow_succ] at size
      omega
    obtain ⟨x,hx,C,hc,only⟩ := ih _ yes bound
    refine ⟨x,(mem_filter.mp hx).1,insert i C,(card_insert_le _ _).trans (by omega),?_⟩
    intro y hy eq
    apply only y (mem_filter.mpr ⟨hy,(eq i (mem_insert_self _ _)).trans (mem_filter.mp hx).2⟩)
    exact fun j hj => eq j (mem_insert_of_mem hj)

end DeckInverse

#print axioms DeckInverse.isolating_coordinates

