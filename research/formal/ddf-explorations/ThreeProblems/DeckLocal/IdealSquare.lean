import DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny

/-! A directed rectangle in a transitive irreflexive order is an induced pair of
disjoint two-element chains. Its two ordered descriptions exchange the chains. -/

namespace DeckLocal.Ideal

open DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants
open DDF.FrontierDiscovery.SpacetimeCausalSetReconstructionAndDiscreteness

variable {α : Type*} {r : α → α → Prop} {a b c d : α}

structure Crossing (r : α → α → Prop) (a b c d : α) : Prop where
  ac : r a c
  bd : r b d
  ad : ¬r a d
  bc : ¬r b c

def OnlyCrossing (r : α → α → Prop) (a b c d : α) : Prop :=
  ∀ i j u v, Crossing r i j u v →
    (i=a ∧ j=b ∧ u=c ∧ v=d) ∨ (i=b ∧ j=a ∧ u=d ∧ v=c)

def AtMostOneCrossing (r : α → α → Prop) : Prop :=
  ∀ a b c d, Crossing r a b c d → OnlyCrossing r a b c d

theorem Crossing.rows (h : Crossing r a b c d) : a ≠ b := by
  rintro rfl
  exact h.bc h.ac

theorem Crossing.cols (h : Crossing r a b c d) : c ≠ d := by
  rintro rfl
  exact h.ad h.ac

theorem Crossing.disjoint (h : Crossing r a b c d)
    (irrefl : ∀ x, ¬r x x) (trans : ∀ {x y z}, r x y → r y z → r x z) :
    a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d := by
  refine ⟨fun e => irrefl a (e ▸ h.ac),?_,?_,fun e => irrefl b (e ▸ h.bd)⟩
  · rintro rfl
    exact h.bc (trans h.bd h.ac)
  · rintro rfl
    exact h.ad (trans h.ac h.bd)

theorem Crossing.flip (h : Crossing r a b c d) : Crossing (fun x y => r y x) c d a b :=
  ⟨h.ac,h.bd,h.bc,h.ad⟩

theorem OnlyCrossing.flip (h : OnlyCrossing r a b c d) : OnlyCrossing (fun x y => r y x) c d a b := by
  intro i j u v cross
  rcases h u v i j cross.flip with e | e
  · exact Or.inl ⟨e.2.2.1,e.2.2.2,e.1,e.2.1⟩
  · exact Or.inr ⟨e.2.2.1,e.2.2.2,e.1,e.2.1⟩

def ComparableIdeal (r : α → α → Prop) (y : α) : Prop :=
  ∀ z, (∀ x, r x z → r x y) ∨ (∀ x, r x y → r x z)

theorem OnlyCrossing.comparable (h : OnlyCrossing r a b c d)
    {y : α} (hc : y ≠ c) (hd : y ≠ d) : ComparableIdeal r y := by
  classical
  intro z
  by_cases sub : ∀ x, r x z → r x y
  · exact Or.inl sub
  right
  by_contra rev
  push Not at sub rev
  obtain ⟨i,hiy,hiz⟩ := rev
  obtain ⟨j,hjz,hjy⟩ := sub
  rcases h i j y z ⟨hiy,hjz,hiz,hjy⟩ with e | e
  · exact hc e.2.2.1
  · exact hd e.2.2.1

theorem comparable_of_no_crossing (h : ∀ a b c d, ¬ Crossing r a b c d) (y : α) :
    ComparableIdeal r y := by
  classical
  intro z
  by_cases sub : ∀ x, r x z → r x y
  · exact Or.inl sub
  right
  by_contra rev
  push Not at sub rev
  obtain ⟨i,hiy,hiz⟩ := rev
  obtain ⟨j,hjz,hjy⟩ := sub
  exact h i j y z ⟨hiy,hjz,hiz,hjy⟩

theorem rows_agree_off (square : Crossing r a b c d) (onlyOne : OnlyCrossing r a b c d)
    {z : α} (hc : z ≠ c) (hd : z ≠ d) : r a z ↔ r b z := by
  constructor
  · intro az
    by_contra bz
    rcases onlyOne a b z d ⟨az,square.bd,square.ad,bz⟩ with e | e
    · exact hc e.2.2.1
    · exact square.rows e.1
  · intro bz
    by_contra az
    rcases onlyOne b a z c ⟨bz,square.ac,square.bc,az⟩ with e | e
    · exact square.rows e.1.symm
    · exact hd e.2.2.1

section Counts

variable [Fintype α] {p q : α → Prop} [DecidablePred p] [DecidablePred q]

theorem equal_pred_of_sub (sub : ∀ x, p x → q x)
    (card : (Finset.univ.filter p).card = (Finset.univ.filter q).card) (x : α) : p x ↔ q x := by
  have incl : Finset.univ.filter p ⊆ Finset.univ.filter q := by
    intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,sub i (Finset.mem_filter.mp hi).2⟩
  have eqn := Finset.eq_of_subset_of_card_le incl card.ge
  simpa only [Finset.mem_filter,Finset.mem_univ,true_and] using
    (show x ∈ Finset.univ.filter p ↔ x ∈ Finset.univ.filter q from eqn ▸ Iff.rfl)

private theorem exchange_of_same_card
    (card : (Finset.univ.filter p).card = (Finset.univ.filter q).card)
    {i : α} (yes : p i) (no : ¬ q i) : ∃ j, q j ∧ ¬p j := by
  classical
  by_contra none
  push Not at none
  exact no ((equal_pred_of_sub none card.symm i).mpr yes)

theorem two_cells (card : (Finset.univ.filter p).card = (Finset.univ.filter q).card)
    {i j : α} (pi : p i) (pj : ¬p j)
    (others : ∀ z, z ≠ i → z ≠ j → (p z ↔ q z)) : q i ↔ ¬q j := by
  classical
  constructor
  · intro qi qj
    obtain ⟨z,hp,hq⟩ := exchange_of_same_card card.symm qj pj
    by_cases ei : z=i
    · exact hq (ei ▸ qi)
    by_cases ej : z=j
    · exact pj (ej ▸ hp)
    exact hq ((others z ei ej).mp hp)
  · intro qj
    by_contra qi
    obtain ⟨z,hq,hp⟩ := exchange_of_same_card card pi qi
    by_cases ei : z=i
    · exact hp (ei ▸ pi)
    by_cases ej : z=j
    · exact qj (ej ▸ hq)
    exact hp ((others z ei ej).mpr hq)

theorem equal_ideals [DecidableRel r] {i j : α}
    (cmp : ComparableIdeal r i) (eqn : inDeg r i = inDeg r j) (x : α) :
    r x i ↔ r x j := by
  rcases cmp j with f | f
  · exact (equal_pred_of_sub f eqn.symm x).symm
  · exact equal_pred_of_sub f eqn x

end Counts
end DeckLocal.Ideal

