import DeckFork.SeventeenAnchorCyclicDegrees

/-! Degenerate incidences in the punctured cyclic template give matchings
in the only additional case allowed by the directed three-deck. -/

namespace DeckFork.SeventeenAnchor.Cyclic
open Finset
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open scoped Classical
noncomputable section

private theorem matching_reversal {V : Type} (q : V→V→Prop) (unique : ∀x y z,
    (q x y ∨ q y x) → (q x z ∨ q z x) → y=z) : Nonempty (q ≃r (fun x y => q y x)) := by
  let f (x : V) := if h : ∃y,q x y ∨ q y x then h.choose else x
  have pair (x y : V) (xy : q x y ∨ q y x) : f x=y := by
    have h : ∃z,q x z ∨ q z x := ⟨y,xy⟩
    exact (dite_eq_left h).trans (unique x _ y h.choose_spec xy)
  have inv (x : V) : f (f x)=x := by
    by_cases h : ∃y,q x y ∨ q y x
    · rw [pair x _ h.choose_spec]
      exact pair _ _ h.choose_spec.symm
    · have eq : f x=x := dite_eq_right h
      rw [eq,eq]
  let e : V ≃ V := ⟨f,f,inv,inv⟩
  refine ⟨{toEquiv := e,map_rel_iff' := fun {x y} => ⟨?_,?_⟩}⟩
  · intro h
    change q (f y) (f x) at h
    have a := pair (f y) (f x) (Or.inl h)
    have b := pair (f x) (f y) (Or.inr h)
    rw [inv] at a b
    rwa [←a,←b] at h
  · intro h
    change q (f y) (f x)
    rw [pair y x (Or.inr h),pair x y (Or.inl h)]
    exact h

private theorem single_left : ∀ t : G,∀ x y z : Carrier,
    (Raw {t} ∅ ∅ x y ∨ Raw {t} ∅ ∅ y x) → (Raw {t} ∅ ∅ x z ∨ Raw {t} ∅ ∅ z x) → y=z := by
  decide +kernel
private theorem single_right : ∀ t : G,∀ x y z : Carrier,
    (Raw ∅ {t} ∅ x y ∨ Raw ∅ {t} ∅ y x) → (Raw ∅ {t} ∅ x z ∨ Raw ∅ {t} ∅ z x) → y=z := by
  decide +kernel

/-- With arbitrary shift subsets, any reversal-invariant ordinary deck from
three through fourteen cards forces an actual anti-isomorphism. -/
theorem puncture_self_dual {k : ℕ} (floor : 3≤k) (room : k≤14)
    (S T U : Finset G) (cover : ∀ z,HasSum S T z → z∈U)
    (deck : SameDeck (order S T U) (fun x y => order S T U y x) k) :
    Nonempty (order S T U ≃r (fun x y => order S T U y x)) := by
  have low : S.card≤5 := by simpa using S.card_le_univ
  have high : T.card≤5 := by simpa using T.card_le_univ
  have raw : Nonempty (Raw S T U ≃r (fun x y => Raw S T U y x)) := by
    by_cases same : S.card=T.card
    · exact reversal same cover
    have defect := vanishing_product floor room S T U deck
    have diff : (S.card:ℤ)-T.card≠0 := sub_ne_zero.2 (by exact_mod_cast same)
    have eqn := (mul_eq_zero.1 defect).resolve_left diff
    have empty : S=∅ ∨ T=∅ := by
      by_contra! none
      exact same (counts_equal_general floor room S T U cover none.1 none.2 deck)
    rcases empty with rfl|rfl
    · simp only [card_empty,Nat.cast_zero,sub_zero] at eqn
      have zero : U=∅ := card_eq_zero.1 (by omega)
      have ht : T.card=1 := by omega
      obtain ⟨t,rfl⟩ := card_eq_one.1 ht
      rw [zero]
      exact matching_reversal _ (single_right t)
    · simp only [card_empty,Nat.cast_zero,sub_zero] at eqn
      have zero : U=∅ := card_eq_zero.1 (by omega)
      have hs : S.card=1 := by omega
      obtain ⟨t,rfl⟩ := card_eq_one.1 hs
      rw [zero]
      exact matching_reversal _ (single_left t)
  obtain ⟨f⟩ := raw
  let i : Raw S T U ≃r order S T U := ⟨toIndex,by intro x y; simp [order]⟩
  let j : (fun x y => Raw S T U y x) ≃r (fun x y => order S T U y x) := ⟨toIndex,by intro x y; simp [order]⟩
  exact ⟨i.symm.trans (f.trans j)⟩

#print axioms puncture_self_dual
end
end DeckFork.SeventeenAnchor.Cyclic

