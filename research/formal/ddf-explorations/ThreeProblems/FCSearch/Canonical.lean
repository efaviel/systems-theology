import FCSearch.AnchoredUpper
import FCSearch.AnchorLists
import FCRegular.Regular

/-! The remaining numerical inputs are coverage and positivity statements
on at most nine points. -/

namespace ThreeProblems.FCSearch

open ThreeProblems.FCDual ThreeProblems.FCExact.Catalogue
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny

theorem exact_of_nine_and_triangle
    (c13 : Covers 9 13 FCNineCover.keep13.toList)
    (c14 : Covers 9 14 FCNineCover.keep14.toList)
    (c15 : Covers 9 15 FCNineCover.keep15.toList)
    (red13 : ∀ a ∈ FCAnchors.positive13Rows, ¬HasDeficientExtension (maskFamily 9 a))
    (red14 : ∀ a ∈ FCAnchors.positive14Rows, ¬HasDeficientExtension (maskFamily 9 a))
    (p7 : ∀ a ∈ ThreeProblems.FCExact.Seven.positive, ¬HasDeficientExtension (maskFamily 7 a))
    (p8 : ∀ a ∈ ThreeProblems.FCExact.Eight.positive, ¬HasDeficientExtension (maskFamily 8 a))
    (ps : ∀ a ∈ ThreeProblems.FCBulk.supplement, ¬HasDeficientExtension (maskFamily 8 a))
    (p9 : ∀ i, ¬HasDeficientExtension (maskFamily 9 (FCPositive.ninePatterns i)))
    (upper : fcFour 8 ≤ 12) (high : FCRegular.HighBoundary)
    (ch : FCRegular.TriangleChart) (nine : ch.NineBoundary) : fcFour 10 = 20 := by
  apply exact_of_anchored_coverage c13 c14 c15 _ _ p7 p8 ps p9
    (FCRegular.regular_impossible upper high ch nine)
  · rw [seven_deletions]
    exact FCAnchors.thirteen_complement red13
  · rw [six_deletions]
    exact FCAnchors.fourteen_complement red14

#print axioms exact_of_nine_and_triangle
end ThreeProblems.FCSearch
