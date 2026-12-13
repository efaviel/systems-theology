import DeckFork.ForkTrimPlacement
import DeckLocal.SeparationDual

/-! The fork reconstruction theorems also hold when both arrows point toward the stem. -/

namespace DeckFork
open DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open DeckLocal.Separation (reverseOrder sameDeck_flip)

variable {n k : ℕ} {P Q : BoundedCausalSet (Fin n)} [DecidableRel P.before] [DecidableRel Q.before]

theorem reverse_five (five : SameFiveInvariants P Q) : SameFiveInvariants (reverseOrder P) (reverseOrder Q) := by
  rcases five with ⟨hc,hi,ha,hd,ht⟩
  refine ⟨fun i => ?_,fun i => ?_,fun i => ?_,?_,fun i => ?_⟩
  · exact (chainHistogram_flip P.before i).trans ((hc i).trans (chainHistogram_flip Q.before i).symm)
  · exact (intervalAbundance_flip P.before i).trans ((hi i).trans (intervalAbundance_flip Q.before i).symm)
  · exact (antichainHistogram_flip P.before i).trans ((ha i).trans (antichainHistogram_flip Q.before i).symm)
  · exact (degreeProfile_flip P.before).trans ((congrArg dualDegreeProfile hd).trans (degreeProfile_flip Q.before).symm)
  · exact (subposet3Count_flip P.before i).trans ((ht i.dual).trans (subposet3Count_flip Q.before i).symm)

theorem reconstruct_complete_inverted_fork (F : MiddleFork (reverseOrder P)) (full : CompleteBase (reverseOrder P))
    (deck : SameDeck P.before Q.before k) (hkn : k ≤ n) (hk : 9 ≤ k) (five : SameFiveInvariants P Q) :
    Nonempty (P.before ≃r Q.before) := by
  have rev : SameDeck (reverseOrder P).before (reverseOrder Q).before k :=
    sameDeck_flip (r := P.before) (s := Q.before) deck
  obtain ⟨e⟩ := reconstruct_complete_fork (Q := reverseOrder Q) F full rev hkn hk (reverse_five five)
  exact ⟨relIsoFlip e⟩

theorem reconstruct_inverted_fork_table (F : MiddleFork (reverseOrder P)) {T : EdgeTable}
    (base : TableBase F T) (deck : SameDeck P.before Q.before k) (hkn : k ≤ n) (hk : 9 ≤ k)
    (five : SameFiveInvariants P Q) : Nonempty (P.before ≃r Q.before) := by
  have rev : SameDeck (reverseOrder P).before (reverseOrder Q).before k :=
    sameDeck_flip (r := P.before) (s := Q.before) deck
  obtain ⟨e⟩ := reconstruct_fork_table (Q := reverseOrder Q) F base rev hkn hk (reverse_five five)
  exact ⟨relIsoFlip e⟩

theorem reconstruct_asymmetric_inverted_fork (F : MiddleFork (reverseOrder P)) {T : EdgeTable}
    (base : OrientedBase F T) (common : CommonUpper F) (different : DeckLocal.Height.label
      (reverseOrder P).before F.left ≠ DeckLocal.Height.label (reverseOrder P).before F.right)
    (deck : SameDeck P.before Q.before k) (hkn : k ≤ n) (hk : 9 ≤ k) (five : SameFiveInvariants P Q) :
    Nonempty (P.before ≃r Q.before) := by
  have rev : SameDeck (reverseOrder P).before (reverseOrder Q).before k :=
    sameDeck_flip (r := P.before) (s := Q.before) deck
  obtain ⟨e⟩ := reconstruct_asymmetric_table (Q := reverseOrder Q) F base common different rev hkn hk (reverse_five five)
  exact ⟨relIsoFlip e⟩

theorem reconstruct_oriented_inverted_fork {m : ℕ} {A B : BoundedCausalSet (Fin (m+1))}
    [DecidableRel A.before] [DecidableRel B.before] (F : MiddleFork (reverseOrder A)) {T : EdgeTable}
    (base : OrientedBase F T) (geometry : DeckLocal.Height.label (reverseOrder A).before F.left ≠
      DeckLocal.Height.label (reverseOrder A).before F.right ∨ CommonUpper F)
    (deck : SameDeck A.before B.before k) (hkn : k ≤ m+1) (hk : 9 ≤ k) (five : SameFiveInvariants A B) :
    Nonempty (A.before ≃r B.before) := by
  have rev : SameDeck (reverseOrder A).before (reverseOrder B).before k :=
    sameDeck_flip (r := A.before) (s := B.before) deck
  obtain ⟨e⟩ := reconstruct_oriented_fork (Q := reverseOrder B) F base geometry rev hkn hk (reverse_five five)
  exact ⟨relIsoFlip e⟩

#print axioms reconstruct_oriented_inverted_fork
end DeckFork
