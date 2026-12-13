import Core.SeventeenChiralFork
import Core.SeventeenChiralConnected
import Core.ComparabilityForcing
import DeckLocal.EightAtSeventeen
import DeckLocal.SeventeenDisconnected
import DeckLocal.SeventeenCoverageMiddleDelete
import DeckFork.SeventeenAnchorBounded
import DeckFork.SeventeenAnchorPuncture

/-! Joint audit of the seventeen-event reductions. -/

namespace ThreeProblems.Core.SeventeenFrontier

open DeckLocal DeckLocal.Components DeckLocal.RigidCore
open DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants
open DDF.FrontierDiscovery.SpacetimeCausalSetReconstructionAndDiscreteness
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open DDF.UnifiedReality.CombinatoricsAndGraphs.ConnectedFiveInvariantCausalDecks
open scoped Classical

/-- Nine directed cards and connectedness of the source suffice to
exclude every seventeen-event source with at most eight twin classes. -/
theorem connected_class_floor (A B : BoundedCausalSet (Fin 17))
    [DecidableRel A.before] [DecidableRel B.before]
    (deck : SameDeck A.before B.before 9) (connected : InteriorConnected A)
    (apart : ¬Nonempty (A.before ≃r B.before)) : 9 ≤ Fintype.card (Classes (inner A)) := by
  by_contra! few
  by_cases lo : Fintype.card (Classes (inner A)) ≤ 7
  · exact apart (NineResults.seven_interior (m:=15) A B rfl (by decide) deck lo)
  · exact apart (EightAtSeventeen.bounded_seventeen A B deck connected (by omega))

def HardPair (n : ℕ) : Prop :=
  ∃ (A B : BoundedCausalSet (Fin n)) (_ : DecidableRel A.before) (_ : DecidableRel B.before),
    SameFiveInvariants A B ∧ SameDeck A.before B.before 9 ∧ ¬IsoOrDual A.before B.before ∧
    Connected (incomparable (inner A)) ∧
    (n=17 → InteriorConnected A → 9 ≤ Fintype.card (Classes (inner A)))

private theorem harder {n : ℕ} (h : OrdinalBlocks.IndecomposablePair n) : HardPair n := by
  obtain ⟨A,B,da,db,five,deck,apart,comp⟩ := h
  refine ⟨A,B,da,db,five,deck,apart,comp,?_⟩
  rintro rfl con
  exact connected_class_floor _ _ deck con (fun h => apart (.inl h))

abbrev ChiralCore := OrdinalBlocks.TwoConnectedChiral

/-- At least one obstruction of the stated types is necessary and
either one is sufficient. The statement has no census premise. -/
theorem seventeen_iff :
    17∈CollisionSizes 9 ↔ (∃ n,12 ≤ n ∧ n ≤ 17 ∧ HardPair n) ∨ (∃ m,10 ≤ m ∧ m ≤ 14 ∧ ChiralCore m) := by
  constructor
  · intro h
    rcases OrdinalBlocks.reduced_seventeen_iff.mp h with ⟨n,lo,hi,w⟩|⟨m,lo,hi,w⟩
    · exact .inl ⟨n,lo,hi,harder w⟩
    · exact .inr ⟨m,lo,hi,OrdinalBlocks.both_connected (by omega) hi w⟩
  · rintro (⟨n,lo,hi,A,B,da,db,five,deck,apart,ord,_⟩|⟨m,lo,hi,P,dp,deck,ne,_⟩)
    · exact OrdinalBlocks.seventeen_iff.mpr (.inl ⟨n,lo,hi,A,B,da,db,five,deck,apart,ord⟩)
    · exact OrdinalBlocks.seventeen_iff.mpr (.inr ⟨m,by omega,hi,P,dp,deck,ne⟩)

#print axioms connected_class_floor
#print axioms seventeen_iff

end ThreeProblems.Core.SeventeenFrontier
