import DeckLocal.ComponentsSmallOrdinal
import DeckLocal.ComponentsInnerBounds

/-! The possible small factors surrounding a large ordinal part of a minimum witness. -/

namespace DeckLocal.Components

open DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open DDF.UnifiedReality.CombinatoricsAndGraphs.ConnectedFiveInvariantCausalDecks
open scoped Classical

/-- If at most five points lie in a designated initial and final ordinal
factor together, either at most one occurs, or all five are on one side. -/
theorem small_ordinal_complement {n k : ℕ} (hk : 3 ≤ k) (A B : BoundedCausalSet (Fin n))
    [DecidableRel A.before] [DecidableRel B.before] (minimum : n=sInf (CollisionSizes k))
    (five : SameFiveInvariants A B) (decks : ∀ j ≤ k,SameDeck A.before B.before j) (different : ¬IsoOrDual A.before B.before)
    {L U : Set {x | IsInterior A x}} (low : matchesCut True False (inner A) L)
    (high : matchesCut False True (inner A) U) (small : L.ncard+U.ncard ≤ 5) :
    L.ncard+U.ncard ≤ 1 ∨ (L.ncard=5 ∧ U.ncard=0) ∨ (L.ncard=0 ∧ U.ncard=5) := by
  classical
  have ll := no_two_to_four_ordinal_end hk A B minimum five decks different (Or.inl low)
  have uu := no_two_to_four_ordinal_end hk A B minimum five decks different (Or.inr high)
  have no : ¬(L.ncard=1 ∧ U.ncard=1) := by
    rintro ⟨one,two⟩
    obtain ⟨u,onlyU⟩ := Set.ncard_eq_one.mp one
    obtain ⟨v,onlyV⟩ := Set.ncard_eq_one.mp two
    apply no_bounded_interior_at_minimum hk A B minimum five decks different
    refine ⟨u,v,?_,?_⟩
    · intro y ny
      have hu : u∈L := onlyU ▸ Set.mem_singleton u
      have hy : y∉L := fun h => ny (Set.mem_singleton_iff.mp (onlyU ▸ h))
      exact (low u hu y hy).1.mpr trivial
    · intro y ny
      have hv : v∈U := onlyV ▸ Set.mem_singleton v
      have hy : y∉U := fun h => ny (Set.mem_singleton_iff.mp (onlyV ▸ h))
      exact (high v hv y hy).2.mpr trivial
  omega

/-- For a 16-event minimum a designated middle part of at least ten
interior points leaves at most one exterior interior point in total. At
17 events the only further case is one five-point ordinal end. -/
theorem nine_large_ordinal_part {n : ℕ} (A B : BoundedCausalSet (Fin n))
    [DecidableRel A.before] [DecidableRel B.before] (size : n=16 ∨ n=17) (minimum : n=sInf (CollisionSizes 9))
    (five : SameFiveInvariants A B) (decks : ∀ j ≤ 9,SameDeck A.before B.before j) (different : ¬IsoOrDual A.before B.before)
    {L U : Set {x | IsInterior A x}} (low : matchesCut True False (inner A) L)
    (high : matchesCut False True (inner A) U) (disjoint : Disjoint L U) (large : 10 ≤ (L ∪ U)ᶜ.ncard) :
    L.ncard+U.ncard ≤ 1 ∨ n=17 ∧ ((L.ncard=5 ∧ U.ncard=0) ∨ (L.ncard=0 ∧ U.ncard=5)) := by
  classical
  obtain ⟨_,_,_,_,_,sa,_⟩ := actual_interior_full (m:=n-2) A B (by omega) (by omega) five decks different
  have total := (L∪U).ncard_add_ncard_compl
  rw [Set.ncard_union_eq disjoint] at total
  have allowed := small_ordinal_complement (by omega) A B minimum five decks different low high (by omega)
  omega

#print axioms nine_large_ordinal_part

end DeckLocal.Components
