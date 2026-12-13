import Core.FiveExact
import Core.CollisionExtension

/-!
# All sizes admitting a five-deck collision

A first collision with connected interiors at twelve events propagates
to every larger size. Removing the two bounds gives the ordinary spectrum.
-/

namespace ThreeProblems.FiveOrder

open ThreeProblems.Core.CollisionExtension DeckLocal.Deletion
open DDF.FrontierDiscovery.SpacetimeCausalSetReconstructionAndDiscreteness
open DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open DDF.UnifiedReality.CombinatoricsAndGraphs.ConnectedFiveInvariantCausalDecks

theorem collision_iff {n : ℕ} : n ∈ CollisionSizes 5 ↔ 12 ≤ n :=
  ⟨five_deck_floor, extend_to (by decide) twelve⟩

theorem connected_iff {n : ℕ} : n ∈ ConnectedCollisionSizes 5 ↔ 12 ≤ n := by
  constructor
  · rintro ⟨A,B,da,db,hf,hd,ne,_,_⟩
    exact five_deck_floor ⟨A,B,da,db,hf,hd,ne⟩
  · intro hn
    rcases hn.eq_or_lt with rfl|gt
    · exact connected_twelve
    · have h : n-1 ∈ CollisionSizes 5 := collision_iff.mpr (by omega)
      simpa only [Nat.sub_add_cancel (show 1 ≤ n by omega)] using successor_connected (by decide) h

theorem reduced_iff {n : ℕ} : n ∈ reducedSizes ↔ 12 ≤ n := by
  refine ⟨fun h => reduced_exact_five.2 h,fun hn => ?_⟩
  obtain ⟨A,B,da,db,_,hd,ne⟩ := collision_iff.mpr hn
  exact ⟨by omega,A,B,da,db,hd ⟨5,by decide⟩,ne⟩

theorem ordinary_iff {m : ℕ} : m ∈ OrdinarySizes 5 ↔ 10 ≤ m :=
  ⟨fun h => ordinary_exact_five.2 h,fun hm => ordinary_of_causal (collision_iff.mpr (by omega))⟩

/-- For a nonempty deck this is the complete range of directed reconstruction. -/
theorem reconstructs_iff {m : ℕ} (lo : 5 ≤ m) : Reconstructs 5 m ↔ m ≤ 9 := by
  refine ⟨fun h => ?_, bare_ordinary_five lo⟩
  by_contra! ten
  obtain ⟨_,P,Q,dp,dq,deck,apart⟩ := ordinary_iff.mpr (show 10 ≤ m by omega)
  exact apart (Or.inl (h P Q deck))

#print axioms collision_iff
#print axioms connected_iff
#print axioms reduced_iff
#print axioms ordinary_iff
#print axioms reconstructs_iff

end ThreeProblems.FiveOrder
