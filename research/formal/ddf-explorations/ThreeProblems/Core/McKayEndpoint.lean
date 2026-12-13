import Core.SeventeenFrontier

/-! Interface to the ten-point instance of Brendan McKay's published
reduced vertex-deck computation for finite posets, Australasian Journal
of Combinatorics 83 (2022), p. 455. The finite result is an explicit
hypothesis in this module. -/

namespace ThreeProblems.Core.SeventeenFrontier

open Finset DeckLocal DeckLocal.Components
open DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants
open DDF.FrontierDiscovery.SpacetimeCausalSetReconstructionAndDiscreteness
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open DDF.UnifiedReality.CombinatoricsAndGraphs.ConnectedFiveInvariantCausalDecks
open scoped Classical

/-- Just the isomorphism types that occur, without their multiplicity. -/
def reducedVertexDeck (P : CausalSet (Fin 10)) : Set Deletion.Shape :=
  {t | t∈Deletion.induced P.before univ 9}

def TenPointReducedReconstruction : Prop :=
  ∀ P Q : CausalSet (Fin 10),reducedVertexDeck P=reducedVertexDeck Q → Nonempty (P.before ≃r Q.before)

theorem ten_of_reduced (mc : TenPointReducedReconstruction) (P Q : CausalSet (Fin 10))
    [DecidableRel P.before] [DecidableRel Q.before] (deck : SameDeck P.before Q.before 9) :
    Nonempty (P.before ≃r Q.before) := by
  apply mc
  ext t
  change t∈Deletion.induced P.before univ 9 ↔ t∈Deletion.induced Q.before univ 9
  rw [Deletion.induced_of_sameDeck deck]

private theorem no_twelve (mc : TenPointReducedReconstruction) (h : HardPair 12) : False := by
  classical
  obtain ⟨A,B,da,db,_,deck,apart,_⟩ := h
  obtain ⟨P,Q,dp,dq,⟨f⟩,⟨g⟩,raw⟩ := Deletion.remove_bounds (m:=10) (k:=9) A B rfl
    (fun j hj => sameDeck_down deck (by decide) hj)
  obtain ⟨e⟩ := ten_of_reduced mc P Q (raw 9 le_rfl)
  exact apart (.inl ⟨f.trans ((addBoundsRel_congr e).trans g.symm)⟩)

private theorem no_ten (mc : TenPointReducedReconstruction) (h : OrdinalBlocks.ChiralNine 10) : False := by
  obtain ⟨P,dp,deck,apart⟩ := h
  exact apart (ten_of_reduced mc P (OrdinalBlocks.reverseStrict P) deck)

/-- The graph and poset card sizes coincide with the ten-point
vertex-deletion theorem only at this lower endpoint. -/
theorem seventeen_with_ten (mc : TenPointReducedReconstruction) :
    17∈CollisionSizes 9 ↔ (∃ n,13 ≤ n ∧ n ≤ 17 ∧ HardPair n) ∨ (∃ m,11 ≤ m ∧ m ≤ 14 ∧ ChiralCore m) := by
  rw [seventeen_iff]
  constructor
  · rintro (⟨n,lo,hi,h⟩|⟨m,lo,hi,h⟩)
    · have ne : n≠12 := by rintro rfl; exact no_twelve mc h
      exact .inl ⟨n,by omega,hi,h⟩
    · have ne : m≠10 := by
        rintro rfl
        obtain ⟨P,dp,deck,ne,_⟩ := h
        exact no_ten mc ⟨P,dp,deck,ne⟩
      exact .inr ⟨m,by omega,hi,h⟩
  · rintro (⟨n,lo,hi,h⟩|⟨m,lo,hi,h⟩)
    · exact .inl ⟨n,by omega,hi,h⟩
    · exact .inr ⟨m,by omega,hi,h⟩

#print axioms ten_of_reduced
#print axioms seventeen_with_ten

end ThreeProblems.Core.SeventeenFrontier
