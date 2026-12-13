import FCSearch.RootReduction
import FCSearch.Priority
import FCAnchors.DirectCover
import FCPositive.Survivors

/-! The named small witness sets needed for the ten-point boundary. -/

namespace ThreeProblems.FCSearch

open ThreeProblems.FCDual ThreeProblems.FCExact.Catalogue
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny

theorem five_from_priority (p7 : Priority.SevenPositive)
    (p8 : Priority.EightPositive FCBulk.degreeFiveEightIDs) : ExcludesRoots 5 Five.bases :=
  fun _ _ u d cov => Five.degree_five u d cov (Priority.five p7 p8 FCPositive.ninePatterns_positive)

theorem threshold_from_selected_witnesses
    (c13 : Covers 9 13 FCNineCover.keep13.toList)
    (c14 : Covers 9 14 FCNineCover.keep14.toList)
    (c15 : Covers 9 15 FCNineCover.keep15.toList)
    (red : ∀ f ∈ FCAnchors.directSources, ¬ HasDeficientExtension (maskFamily 9 f))
    (p7 : Priority.SevenPositive) (p8 : Priority.EightPositive FCBulk.smallEightIDs)
    (six : ExcludesRoots 6 Six.bases) (seven : ExcludesRoots 7 Seven.bases)
    (upper : fcFour 8 ≤ 12) (high : FCRegular.HighBoundary)
    (ch : FCRegular.TriangleChart) (nine : ch.NineBoundary) : fcFour 10 = 20 := by
  have five := five_from_priority p7 (fun i hi => p8 i (List.mem_append_left _ hi))
  apply threshold_from_roots c13 c14 c15 _ _ five six seven
    (FCRegular.regular_impossible upper high ch nine)
  · rw [seven_deletions]
    exact FCAnchors.direct_thirteen_complement red
  · rw [six_deletions]
    exact FCAnchors.direct_fourteen_complement red

#print axioms threshold_from_selected_witnesses
end ThreeProblems.FCSearch
