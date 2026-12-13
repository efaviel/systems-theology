import FCSearch.Five
import FCSearch.Six
import FCSearch.Seven
import FCSearch.RootReduction

/-!
# Reduction of the ten-point threshold to the proved augmentation branches

Deleting a minimum-degree point leaves one of the three nine-point layers.
Every six- or seven-fold negative anchor has its own finite certificate.
The regular branch has an independent two-vertex analysis.
-/

namespace ThreeProblems.FCSearch

open ThreeProblems.FCDual ThreeProblems.FCExact.Catalogue
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyCaptureAndSingleBitConvexity

/-- The only inputs are catalogue coverage, positivity of the named small
patterns and the independently analyzed regular case. -/
theorem exact_of_anchored_coverage
    (c13 : Covers 9 13 FCNineCover.keep13.toList)
    (c14 : Covers 9 14 FCNineCover.keep14.toList)
    (c15 : Covers 9 15 FCNineCover.keep15.toList)
    (comp13 : ∀ a ∈ FCNineCover.keep13, a ∉ Seven.bases → ¬HasDeficientExtension (maskFamily 9 a))
    (comp14 : ∀ a ∈ FCNineCover.keep14, a ∉ Six.bases → ¬HasDeficientExtension (maskFamily 9 a))
    (p7 : ∀ a ∈ ThreeProblems.FCExact.Seven.positive, ¬HasDeficientExtension (maskFamily 7 a))
    (p8 : ∀ a ∈ ThreeProblems.FCExact.Eight.positive, ¬HasDeficientExtension (maskFamily 8 a))
    (ps : ∀ a ∈ ThreeProblems.FCBulk.supplement, ¬HasDeficientExtension (maskFamily 8 a))
    (p9 : ∀ i, ¬HasDeficientExtension (maskFamily 9 (FCPositive.ninePatterns i)))
    (regular : ∀ H : Family (Fin 10), FourUniform H → H.card = 20 → HasDeficientExtension H →
      (∀ z, vertexDegree H z = 8) → False) : fcFour 10 = 20 := by
  exact threshold_from_roots c13 c14 c15 comp13 comp14
    (fun _ _ u deg cov => Five.degree_five u deg cov (Five.patterns_positive p7 p8 ps p9))
    (fun _ _ u deg cov => Six.degree_six u deg cov (Six.patterns_positive p7 p8 ps p9))
    (fun _ _ u deg cov => Seven.degree_seven u deg cov (Seven.patterns_positive p7 p8 ps p9))
    regular

#print axioms exact_of_anchored_coverage
end ThreeProblems.FCSearch

