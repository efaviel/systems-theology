import Core.DeckSwapConnected
import DeckLocal.ComponentsMinimum

/-! Entry points for ordinary vertex-deletion mates and actual witnesses
in the bounded five-invariant collision sets. -/

namespace ThreeProblems.Core.DeckSwap

open DeckLocal DeckLocal.Components
open DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants
open DDF.FrontierDiscovery.SpacetimeCausalSetReconstructionAndDiscreteness
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open DDF.UnifiedReality.CombinatoricsAndGraphs.ConnectedFiveInvariantCausalDecks
open DDF.Explorations.ThreeProblems.DeckAll.Ordinary
open scoped Classical
noncomputable section

theorem from_deletion {k : ℕ} (hk : 3 ≤ k) (P Q : CausalSet (Fin (k+1)))
    (same : SameDeletionDeck P Q) (different : ¬Nonempty (P.before ≃r Q.before)) :
    let both := Nonempty (P.before ≃r flipRel P.before) ∧ Nonempty (Q.before ≃r flipRel Q.before)
    (if both then 2*(k+1)+3 else 2*(k+1)+2)∈ConnectedCollisionSizes (k+1) := by
  classical
  have raw := (Deletion.deletionDeck_iff P Q).mpr same
  exact next_connected P Q (by omega) (by omega) different (counts_of_raw_deck raw (by omega))
    (Deletion.homogeneousCounts_of_vertex_deck (by omega) P Q raw)
    (degreeProfile_of_deletion P Q same (by simp only [Fintype.card_fin]; omega))

/-- The operation applies to a member of the unrestricted collision set,
including disconnected interiors, and gives connected outputs. -/
theorem from_collision {n m k : ℕ} (size : n=m+2) (enough : 3 ≤ k) (room : k ≤ m)
    (collision : n∈CollisionSizes k) :
    2*m+2∈ConnectedCollisionSizes (k+1) ∨ 2*m+3∈ConnectedCollisionSizes (k+1) := by
  classical
  obtain ⟨A,B,da,db,five,ds,apart⟩ := collision
  have full (j : ℕ) (hj : j ≤ k) : SameDeck A.before B.before j := ds ⟨j,by omega⟩
  obtain ⟨P,Q,dp,dq,⟨f⟩,⟨g⟩,_⟩ := Deletion.remove_bounds A B size full
  let a := innerIso A f
  let b := innerIso B g
  obtain ⟨h,d,_,c,ne,_,_⟩ := actual_interior_full A B size room five full apart
  have ordinary : ¬Nonempty (P.before ≃r Q.before) := fun ⟨e⟩ => ne (Or.inl ⟨a.trans (e.trans b.symm)⟩)
  have answer := next_connected P Q (by omega) room ordinary (counts_congr a b c)
    (Deletion.homogeneous_congr a b h) ((degreeProfile_congr a).symm.trans (d.trans (degreeProfile_congr b)))
  dsimp only at answer
  split at answer
  · exact Or.inr answer
  · exact Or.inl answer

#print axioms from_deletion
#print axioms from_collision

end
end ThreeProblems.Core.DeckSwap
