import Mathlib.Data.Finset.Card
import Mathlib.Tactic

/-! A poset with a marked core and a linearly ordered complement is
determined by the two cut sizes of every core vertex. -/
namespace DeckInverse

open Finset

private theorem lower_eq_of_card {α : Type*} [LinearOrder α] {s t : Finset α}
    (hs : ∀ x ∈ s, ∀ y, y<x → y∈s) (ht : ∀ x ∈ t, ∀ y, y<x → y∈t)
    (size : s.card=t.card) : s=t := by
  by_cases h : s ⊆ t
  · exact eq_of_subset_of_card_le h size.ge
  obtain ⟨x,hx,xt⟩ := not_subset.mp h
  apply Eq.symm (eq_of_subset_of_card_le ?_ size.le)
  intro y hy
  rcases lt_trichotomy y x with h | h | h
  · exact hs _ hx _ h
  · exact h ▸ hy |> xt |> False.elim
  · exact (xt (ht _ hy _ h)).elim

private theorem upper_eq_of_card {α : Type*} [LinearOrder α] {s t : Finset α}
    (hs : ∀ x ∈ s, ∀ y, x<y → y∈s) (ht : ∀ x ∈ t, ∀ y, x<y → y∈t)
    (size : s.card=t.card) : s=t :=
  @lower_eq_of_card αᵒᵈ _ s t hs ht size

/-- With the core already identified, one predecessor and one
successor cardinality per core vertex determine every remaining edge. -/
theorem chain_extension_eq {κ α : Type*} [Fintype α] [LinearOrder α]
    (r s : Sum κ α → Sum κ α → Prop) [DecidableRel r] [DecidableRel s]
    (tr : ∀ {x y z}, r x y → r y z → r x z)
    (ts : ∀ {x y z}, s x y → s y z → s x z)
    (core : ∀ v w, r (.inl v) (.inl w) ↔ s (.inl v) (.inl w))
    (cr : ∀ x y, r (.inr x) (.inr y) ↔ x<y)
    (cs : ∀ x y, s (.inr x) (.inr y) ↔ x<y)
    (lo : ∀ v, (univ.filter fun x => r (.inr x) (.inl v)).card =
      (univ.filter fun x => s (.inr x) (.inl v)).card)
    (hi : ∀ v, (univ.filter fun x => r (.inl v) (.inr x)).card =
      (univ.filter fun x => s (.inl v) (.inr x)).card) :
    r = s := by
  classical
  have lower (v : κ) : (univ.filter fun x => r (.inr x) (.inl v)) =
      univ.filter fun x => s (.inr x) (.inl v) := by
    apply lower_eq_of_card _ _ (lo v)
    · intro x hx y lt
      simpa using tr ((cr _ _).2 lt) (mem_filter.mp hx).2
    · intro x hx y lt
      simpa using ts ((cs _ _).2 lt) (mem_filter.mp hx).2
  have upper (v : κ) : (univ.filter fun x => r (.inl v) (.inr x)) =
      univ.filter fun x => s (.inl v) (.inr x) := by
    apply upper_eq_of_card _ _ (hi v)
    · intro x hx y lt
      simpa using tr (mem_filter.mp hx).2 ((cr x y).2 lt)
    · intro x hx y lt
      simpa using ts (mem_filter.mp hx).2 ((cs x y).2 lt)
  funext x y
  apply propext
  cases x with
  | inl v =>
    cases y with
    | inl w => exact core v w
    | inr y => simpa using (Iff.of_eq (congrArg (fun U : Finset α => y∈U) (upper v)))
  | inr x =>
    cases y with
    | inl w => simpa using (Iff.of_eq (congrArg (fun U : Finset α => x∈U) (lower w)))
    | inr y => exact (cr _ _).trans (cs _ _).symm

end DeckInverse

#print axioms DeckInverse.chain_extension_eq

