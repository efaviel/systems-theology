import FastMoments.Bounded
import DeckLocal.SeventeenCoverageHalfProfile

/-! In the half-size range, the raw deck supplies the joint degree profile
of a height-two interior. Four active rows then give an actual isomorphism. -/

namespace FastMoments.Raw

open ThreeProblems.Core ThreeProblems.Core.SmallSource DeckLocal.Components
open DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants
open DDF.FrontierDiscovery.SpacetimeCausalSetReconstructionAndDiscreteness
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open DDF.UnifiedReality.CombinatoricsAndGraphs.ConnectedFiveInvariantCausalDecks
open scoped Classical
noncomputable section

/-- A raw nine-card deck suffices on a bounded order with between nine
and seventeen interior points, one height-two interior, and one shore of
at most four nonisolated vertices. -/
theorem bounded {n m : ℕ} (A B : BoundedCausalSet (Fin n)) [DecidableRel A.before] [DecidableRel B.before]
    (size : n = m+2) (room : 9 ≤ m) (cap : m ≤ 17) (deck : SameDeck A.before B.before 9)
    (height : ComparabilityDeck.TwoLevels (inner A))
    (few : countRows (inner A) ≤ 4 ∨ countRows (flipRel (inner A)) ≤ 4) : Nonempty (A.before ≃r B.before) := by
  classical
  obtain ⟨P,Q,dp,dq,⟨f⟩,⟨g⟩,decks⟩ := DeckLocal.Deletion.remove_bounds (k:=9) A B size
    (fun j hj => DeckLocal.sameDeck_down deck (by omega) hj)
  let a := (innerIso A f).symm
  have pure (y) : ¬ DeckLocal.SeventeenCoverage.Middle.BetweenSides P.before y := by
    rintro ⟨⟨x,xy⟩,⟨z,yz⟩⟩
    exact height (a x) (a y) (a z) (a.map_rel_iff.mpr xy) (a.map_rel_iff.mpr yz)
  have profile := DeckLocal.SeventeenCoverage.HalfDegree.profile (k:=8) (decks 9 (le_refl _))
    (by decide) room (.inr ⟨by decide, by omega⟩) pure
  have degree := (degreeProfile_congr f).trans
    ((DeckLocal.Deletion.degree_capped_iff.mpr profile).trans (degreeProfile_congr g).symm)
  exact Bounded.bounded A B size room deck degree height few

/-- The five auxiliary invariants are unnecessary for this obstruction. -/
theorem seventeen (A B : BoundedCausalSet (Fin 17)) [DecidableRel A.before] [DecidableRel B.before]
    (deck : SameDeck A.before B.before 9) (apart : ¬ IsoOrDual A.before B.before)
    (height : ComparabilityDeck.TwoLevels (inner A)) :
    5 ≤ countRows (inner A) ∧ 5 ≤ countRows (flipRel (inner A)) := by
  have no (few : countRows (inner A) ≤ 4 ∨ countRows (flipRel (inner A)) ≤ 4) : False :=
    apart (.inl (bounded (m:=15) A B (by decide) (by decide) (by decide) deck height few))
  exact ⟨Nat.lt_of_not_ge (fun h => no (.inl h)), Nat.lt_of_not_ge (fun h => no (.inr h))⟩

#print axioms bounded
#print axioms seventeen

end
end FastMoments.Raw
