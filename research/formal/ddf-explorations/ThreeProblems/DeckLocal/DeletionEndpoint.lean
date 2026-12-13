import DeckLocal.ComponentsBound
import DeckLocal.DeletionVertices
import DeckLocal.DeletionHistograms
import DeckLocal.DeletionMargins

/-! Exact equivalence between the causal lower endpoint and ordinary nondual vertex mates. -/

namespace DeckLocal.Deletion

open DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants
open DDF.FrontierDiscovery.SpacetimeCausalSetReconstructionAndDiscreteness
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open DDF.UnifiedReality.CombinatoricsAndGraphs.ConnectedFiveInvariantCausalDecks
open DDF.Explorations.ThreeProblems.DeckAll.Ordinary

theorem capped_full_data {k m : ℕ} (hk : 3 ≤ k) (P Q : CausalSet (Fin m))
    [DecidableRel P.before] [DecidableRel Q.before]
    (proper : ∀ j ≤ k, SameDeck P.before Q.before j) (hom : HomogeneousCounts P.before Q.before)
    (degree : degreeProfile P.before=degreeProfile Q.before)
    (intervals : ∀ t, intervalAbundance P.before t=intervalAbundance Q.before t) :
    SameFiveInvariants (capped P) (capped Q) ∧
      ∀ j ≤ k, SameDeck (capped P).before (capped Q).before j := by
  have all := (sameDeck_addBounds_iff _ _ _).mpr proper
  have hs := homogeneous_histograms (capped P).toCausalSet (capped Q).toCausalSet (homogeneous_capped hom)
  exact ⟨⟨fun t => (hs t).1,intervals_capped P Q degree intervals,fun t => (hs t).2,
    degree_capped degree,sameDeck_three_preserves_subposet3Count _ _ (all 3 hk)⟩,all⟩

theorem capped_vertex_mate_data {k : ℕ} (hk : 3 ≤ k) (P Q : CausalSet (Fin (k+1)))
    [DecidableRel P.before] [DecidableRel Q.before] (mate : SameDeletionDeck P Q) :
    SameFiveInvariants (capped P) (capped Q) ∧
      ∀ j ≤ k, SameDeck (capped P).before (capped Q).before j := by
  have raw := (deletionDeck_iff P Q).mpr mate
  exact capped_full_data hk P Q (fun _ hj => DeckLocal.sameDeck_down raw (by omega) hj)
    (homogeneousCounts_of_vertex_deck (by omega) P Q raw)
    (degreeProfile_of_deletion P Q mate (by simp only [Fintype.card_fin]; omega))
    (intervalAbundance_of_deletion P Q mate (by simp only [Fintype.card_fin]; omega))

/-- Every ordinary nondual reconstruction pair gives an actual bounded
five-profile collision at the universal lower endpoint. -/
theorem endpoint_of_deletion_mates {k : ℕ} (hk : 3 ≤ k) (P Q : CausalSet (Fin (k+1)))
    (mate : SameDeletionDeck P Q) (different : ¬IsoOrDual P.before Q.before) : k+3∈CollisionSizes k := by
  classical
  obtain ⟨five,decks⟩ := capped_vertex_mate_data hk P Q mate
  exact ⟨capped P,capped Q,inferInstance,inferInstance,five,fun j => decks j (by omega),
    fun eq => different (isoOrDual_addBounds_iff.mp eq)⟩

theorem endpoint_iff_deletion_mates {k : ℕ} (hk : 3 ≤ k) :
    k+3∈CollisionSizes k ↔
      ∃ P Q : CausalSet (Fin (k+1)), SameDeletionDeck P Q ∧ ¬IsoOrDual P.before Q.before :=
  ⟨endpoint_requires_deletion_mates,fun ⟨P,Q,mate,ne⟩ => endpoint_of_deletion_mates hk P Q mate ne⟩

theorem connected_endpoint_iff {k : ℕ} (hk : 3 ≤ k) :
    k+3∈ConnectedCollisionSizes k ↔ k+3∈CollisionSizes k := by
  constructor
  · rintro ⟨A,B,dA,dB,five,deck,ne,_,_⟩
    exact ⟨A,B,dA,dB,five,deck,ne⟩
  · exact Components.endpoint_connected (by omega)

private theorem endpoint_min {X : Set ℕ} {k : ℕ} (lo : k+3 ≤ sInf X) :
    sInf X=k+3 ↔ k+3∈X := by
  have ne : X.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty.mp h] at lo
    simp at lo
  constructor
  · intro eq
    exact eq ▸ Nat.sInf_mem ne
  · intro mem
    exact Nat.le_antisymm (Nat.sInf_le mem) lo

/-- Equality of either causal minimum with k+3 is equivalent to ordinary
vertex-deck reconstruction failing up to order reversal on k+1 points. -/
theorem endpoint_minima {k : ℕ} (hk : 3 ≤ k) :
    (sInf (CollisionSizes k)=k+3 ↔
      ∃ P Q : CausalSet (Fin (k+1)), SameDeletionDeck P Q ∧ ¬IsoOrDual P.before Q.before) ∧
    (sInf (ConnectedCollisionSizes k)=k+3 ↔
      ∃ P Q : CausalSet (Fin (k+1)), SameDeletionDeck P Q ∧ ¬IsoOrDual P.before Q.before) := by
  have linear := connected_five_invariant_causal_deck_linear_bounds.1 k
  have lo := (le_max_right 8 (k+3)).trans linear.1
  exact ⟨(endpoint_min lo).trans (endpoint_iff_deletion_mates hk),
    (endpoint_min (lo.trans linear.2.1)).trans ((connected_endpoint_iff hk).trans (endpoint_iff_deletion_mates hk))⟩

/-- An improvement of one at the lower endpoint is exactly ordinary
reconstruction up to reversal, at the corresponding single order. -/
theorem gap_four_iff {k : ℕ} (hk : 3 ≤ k) :
    (k+4 ≤ sInf (CollisionSizes k) ↔
      ∀ P Q : CausalSet (Fin (k+1)), SameDeletionDeck P Q → IsoOrDual P.before Q.before) ∧
    (k+4 ≤ sInf (ConnectedCollisionSizes k) ↔
      ∀ P Q : CausalSet (Fin (k+1)), SameDeletionDeck P Q → IsoOrDual P.before Q.before) := by
  classical
  have main := endpoint_minima hk
  have lb := connected_five_invariant_causal_deck_linear_bounds.1 k
  have lo := (le_max_right 8 (k+3)).trans lb.1
  have convert (v : ℕ) (base : k+3 ≤ v) (endpoint : v=k+3 ↔
      ∃ P Q : CausalSet (Fin (k+1)), SameDeletionDeck P Q ∧ ¬IsoOrDual P.before Q.before) :
      k+4 ≤ v ↔ ∀ P Q : CausalSet (Fin (k+1)), SameDeletionDeck P Q → IsoOrDual P.before Q.before := by
    constructor
    · intro g P Q pair
      by_contra ne
      have eq := endpoint.mpr ⟨P,Q,pair,ne⟩
      omega
    · intro reconstruction
      by_contra! short
      obtain ⟨P,Q,pair,ne⟩ := endpoint.mp (by omega)
      exact ne (reconstruction P Q pair)
  exact ⟨convert _ lo main.1,convert _ (lo.trans lb.2.1) main.2⟩

#print axioms capped_vertex_mate_data
#print axioms endpoint_minima
#print axioms gap_four_iff

end DeckLocal.Deletion
