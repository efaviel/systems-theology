import DeckLocal.ComponentsGap
import DeckLocal.ComponentsNoCommon

/-! Minimum collision interiors have no isolated point, with explicit nine-card component budgets. -/

namespace DeckLocal.Components

open DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open DDF.UnifiedReality.CombinatoricsAndGraphs.ConnectedFiveInvariantCausalDecks
open scoped Classical

theorem no_isolated_at_minimum {n k : ℕ} (hk : 3 ≤ k) (A B : BoundedCausalSet (Fin n))
    [DecidableRel A.before] [DecidableRel B.before] (minimum : n=sInf (CollisionSizes k))
    (five : SameFiveInvariants A B) (decks : ∀ j ≤ k,SameDeck A.before B.before j) (different : ¬IsoOrDual A.before B.before)
    (x : {v | IsInterior A v}) : ¬Isolated (inner A) x := by
  classical
  intro isolated
  have low := (le_max_right 8 (k+3)).trans (connected_five_invariant_causal_deck_linear_bounds.1 k).1
  obtain ⟨_,deg,_,_,_,_,_⟩ := actual_interior_full (m:=n-2) A B (by omega) (by omega) five decks different
  obtain ⟨e,labels⟩ := Separation.degree_alignment (inner A) (inner B) deg
  have z := (zero_iff_isolated _ _).mpr isolated
  have other : Isolated (inner B) (e x) := (zero_iff_isolated _ _).mp
    ⟨(labels x).1.trans z.1,(labels x).2.trans z.2⟩
  apply no_common_parallel_at_minimum hk A B minimum five decks different (Set.singleton_nonempty x)
    (isolated_cut isolated) (isolated_cut other)
  refine ⟨⟨e.subtypeEquiv (fun v => by simp),?_⟩⟩
  intro i j
  have eq : i=j := Subtype.ext (i.property.trans j.property.symm)
  subst j
  exact iff_of_false (B.irrefl _) (A.irrefl _)

/-- If a 16- or 17-event minimum has a disconnected first interior, its
largest component has at least ten points. At size 16 the complement has
two to four points. At size 17 it has two to five points. -/
theorem nine_minimum_disconnected {n : ℕ} (A B : BoundedCausalSet (Fin n))
    [DecidableRel A.before] [DecidableRel B.before] (size : n=16 ∨ n=17) (minimum : n=sInf (CollisionSizes 9))
    (five : SameFiveInvariants A B) (decks : ∀ j ≤ 9,SameDeck A.before B.before j) (different : ¬IsoOrDual A.before B.before)
    (apart : ¬InteriorConnected A) :
    ∃ S,IsComponent (inner A) S ∧ 10 ≤ S.ncard ∧ 2 ≤ Sᶜ.ncard ∧ Sᶜ.ncard ≤ n-12 := by
  classical
  obtain ⟨_,_,_,_,_,sa,_⟩ := actual_interior_full (m:=n-2) A B (by omega) (by omega) five decks different
  obtain ⟨S,connected,big⟩ := (large_components_necessary (m:=n-2) A B (by omega) (by omega) (by omega)
    (decks 9 (by omega)) (fun hi => different (.inl hi))).1
  have proper : S≠Set.univ := by
    rintro rfl
    exact apart (interiorConnected_of_inner A (connected_iso
      (show restrict (inner A) Set.univ ≃r inner A from ⟨Equiv.Set.univ _,Iff.rfl⟩) connected.1))
  have lt := Set.ncard_lt_ncard (Set.ssubset_univ_iff.mpr proper)
  rw [Set.ncard_univ] at lt
  have total := S.ncard_add_ncard_compl
  refine ⟨S,connected,big,?_,by omega⟩
  by_contra! small
  have one : Sᶜ.ncard=1 := by omega
  obtain ⟨x,only⟩ := Set.ncard_eq_one.mp one
  have out : x∉S := show x∈Sᶜ from only ▸ Set.mem_singleton x
  apply no_isolated_at_minimum (by omega) A B minimum five decks different x
  intro y
  by_cases ins : y∈S
  · exact ⟨(connected.2 y ins x out).2.mp,(connected.2 y ins x out).1.mp⟩
  · have eq : y=x := Set.mem_singleton_iff.mp (only ▸ (ins : y∈Sᶜ))
    subst y
    exact ⟨A.irrefl _,A.irrefl _⟩

#print axioms nine_minimum_disconnected
#print axioms no_isolated_at_minimum

end DeckLocal.Components
