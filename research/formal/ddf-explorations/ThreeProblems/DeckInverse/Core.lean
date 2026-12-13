import Mathlib.Data.Finset.Card
import Mathlib.Tactic

/-! A degree threshold exposes a bounded suborder for either homogeneous
complement. The ambient graph can be a comparability or incomparability graph. -/
namespace DeckInverse

open Finset

variable {α : Type*} [Fintype α] [DecidableEq α]

def high (N : α → Finset α) (c : ℕ) : Finset α :=
  univ.filter fun x => c < (N x).card

def residual (N : α → Finset α) (D : Finset α) : Finset α :=
  (univ \ D).filter fun x => (N x \ D).Nonempty

theorem core_budget (N : α → Finset α) (C : Finset α)
    (symm : ∀ x y, x ∈ N y → y ∈ N x)
    (cover : ∀ x y, y ∈ N x → x ∈ C ∨ y ∈ C) :
    high N C.card ⊆ C ∧
    (residual N (high N C.card)).card ≤
      (C.card+1)*(C.card-(high N C.card).card) ∧
    (high N C.card).card*(C.card+2)+(residual N (high N C.card)).card ≤ C.card*(C.card+2) := by
  classical
  let D := high N C.card
  let B := residual N D
  have sub : D ⊆ C := by
    intro x hx
    by_contra out
    have small : N x ⊆ C := fun y hy => (cover _ _ hy).resolve_left out
    exact (not_lt_of_ge (card_le_card small)) (mem_filter.mp hx).2
  let R := C \ D
  have inc : B ⊆ R ∪ R.biUnion N := by
    intro x hx
    obtain ⟨outside,openEdge⟩ := mem_filter.mp hx
    have notD := (mem_sdiff.mp outside).2
    by_cases c : x∈C
    · exact mem_union_left _ (mem_sdiff.mpr ⟨c,notD⟩)
    · obtain ⟨y,hy⟩ := openEdge
      obtain ⟨adj,yd⟩ := mem_sdiff.mp hy
      exact mem_union_right _ (mem_biUnion.mpr
        ⟨y,mem_sdiff.mpr ⟨(cover _ _ adj).resolve_left c,yd⟩,symm _ _ adj⟩)
  have each (x : α) (hx : x∈R) : (N x).card ≤ C.card := by
    by_contra! gt
    exact (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨mem_univ _,gt⟩)
  have all : (R.biUnion N).card ≤ R.card*C.card := by
    calc
      _ ≤ ∑ x ∈ R, (N x).card := card_biUnion_le
      _ ≤ ∑ _x ∈ R, C.card := sum_le_sum each
      _ = _ := by simp
  have rb : B.card ≤ (C.card+1)*R.card := by
    have u := (card_le_card inc).trans (card_union_le _ _)
    nlinarith
  have split : R.card+D.card=C.card := card_sdiff_add_card_eq_card sub
  have dc := card_le_card sub
  refine ⟨sub,?_,?_⟩
  · have diff : C.card-D.card=R.card := by omega
    change B.card ≤ (C.card+1)*(C.card-D.card)
    simpa only [diff] using rb
  · change D.card*(C.card+2)+B.card ≤ C.card*(C.card+2)
    nlinarith only [rb,dc,congrArg (fun z : ℕ => z*(C.card+1)) split]

end DeckInverse

#print axioms DeckInverse.core_budget

