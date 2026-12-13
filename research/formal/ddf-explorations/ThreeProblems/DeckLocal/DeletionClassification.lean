import DeckLocal.ComponentsGap
import DeckLocal.DeletionReversal

/-! The two smallest collision levels and the direction of any ordinary reconstruction obstruction. -/

namespace DeckLocal.Deletion

open DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants
open DDF.FrontierDiscovery.SpacetimeCausalSetReconstructionAndDiscreteness
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open DDF.UnifiedReality.CombinatoricsAndGraphs.ConnectedFiveInvariantCausalDecks
open DDF.Explorations.ThreeProblems.DeckAll.Ordinary

theorem same_next_size {k : ℕ} (hk : 3 ≤ k) :
    k+4∈ConnectedCollisionSizes k ↔ k+4∈CollisionSizes k := by
  constructor
  · rintro ⟨A,B,dA,dB,five,decks,neq,_,_⟩
    exact ⟨A,B,dA,dB,five,decks,neq⟩
  · intro h
    rcases Components.near_endpoint_alternative hk h with ⟨X,Y,pair,ne⟩|c
    · exact connected_next_of_deletion_mates hk X Y pair (fun a => ne (.inl a))
    · exact c

/-- If vertex reconstruction fails at this order and every mate is
isomorphic or dual, both causal minima are exactly k+4. -/
theorem exact_of_dual_only {k : ℕ} (hk : 3 ≤ k) (P Q : CausalSet (Fin (k+1)))
    (mate : SameDeletionDeck P Q) (different : ¬Nonempty (P.before ≃r Q.before))
    (upToDual : ∀ X Y : CausalSet (Fin (k+1)), SameDeletionDeck X Y → IsoOrDual X.before Y.before) :
    sInf (CollisionSizes k)=k+4 ∧ sInf (ConnectedCollisionSizes k)=k+4 := by
  have dl := (gap_four_iff hk).1.mpr upToDual
  have cu := Nat.sInf_le (connected_next_of_deletion_mates hk P Q mate different)
  have le := (connected_five_invariant_causal_deck_linear_bounds.1 k).2.1
  omega

/-- Ordinary reconstruction failure at order k+1 forces the two causal
minima to coincide and fixes their only two possible values. -/
theorem ordinary_failure_classifies_minima {k : ℕ} (hk : 3 ≤ k) (P Q : CausalSet (Fin (k+1)))
    (mate : SameDeletionDeck P Q) (different : ¬Nonempty (P.before ≃r Q.before)) :
    sInf (CollisionSizes k)=sInf (ConnectedCollisionSizes k) ∧
      (sInf (CollisionSizes k)=k+3 ∨ sInf (CollisionSizes k)=k+4) := by
  have h := connected_five_invariant_causal_deck_linear_bounds.1 k
  have low := (le_max_right 8 (k+3)).trans h.1
  have high := h.2.1.trans (Nat.sInf_le (connected_next_of_deletion_mates hk P Q mate different))
  exact ⟨Components.equal_minima_near_endpoint hk high,by omega⟩

theorem ordinary_reconstruction_of_different_minima {k : ℕ} (hk : 3 ≤ k)
    (different : sInf (CollisionSizes k)≠sInf (ConnectedCollisionSizes k)) (P Q : CausalSet (Fin (k+1)))
    (mate : SameDeletionDeck P Q) : Nonempty (P.before ≃r Q.before) := by
  by_contra ne
  exact different (ordinary_failure_classifies_minima hk P Q mate ne).1

#print axioms same_next_size
#print axioms ordinary_failure_classifies_minima
#print axioms ordinary_reconstruction_of_different_minima

end DeckLocal.Deletion
