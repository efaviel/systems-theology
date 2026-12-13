import FCSearch.PairedExact
import FCSearch.RootSeed
import FCRegular.NineOnly
import FCBulk.SevenAll
import FCBulk.ConePriority

namespace ThreeProblems.FCSearch

open ThreeProblems.FCExact.Catalogue
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny

theorem threshold_from_seed_and_regular_boundary
    (c13 : Covers 9 13 FCNineCover.keep13.toList)
    (c8 : Covers 8 9 FCExact.Eight.keep9.toList)
    (ch : FCRegular.TriangleChart) (boundary : ch.NineBoundary) : fcFour 10 = 20 := by
  exact threshold_from_paired_deletions (deficient_roots_from_seed c13)
    FCBulk.seven_checked FCBulk.ConePriority.checked
    (FCRegular.regular_impossible_from_seed c8 ch boundary)

#print axioms threshold_from_seed_and_regular_boundary
end ThreeProblems.FCSearch
