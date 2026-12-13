import FCSearch.Compact
import FCSearch.Six
import FCSearch.Seven

namespace ThreeProblems.FCSearch

open ThreeProblems.FCDual ThreeProblems.FCExact.Catalogue
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny

/-- The complete ten-point low-degree calculation only uses the displayed
positive sources on smaller ground sets. -/
theorem threshold_from_selected_small_data
    (c13 : Covers 9 13 FCNineCover.keep13.toList)
    (c14 : Covers 9 14 FCNineCover.keep14.toList)
    (c15 : Covers 9 15 FCNineCover.keep15.toList)
    (red : ∀ f ∈ FCAnchors.directSources, ¬HasDeficientExtension (maskFamily 9 f))
    (p7 : Priority.SevenPositive) (p8 : Priority.EightPositive FCBulk.smallEightIDs)
    (upper : fcFour 8 ≤ 12) (high : FCRegular.HighBoundary)
    (ch : FCRegular.TriangleChart) (nine : ch.NineBoundary) : fcFour 10 = 20 :=
  threshold_from_selected_witnesses c13 c14 c15 red p7 p8
    (fun _ _ u d cov => Six.degree_six u d cov (Priority.six p7 p8 FCPositive.ninePatterns_positive))
    (fun _ _ u d cov => Seven.degree_seven u d cov (Priority.seven p7 p8 FCPositive.ninePatterns_positive))
    upper high ch nine

#print axioms threshold_from_selected_small_data
end ThreeProblems.FCSearch
