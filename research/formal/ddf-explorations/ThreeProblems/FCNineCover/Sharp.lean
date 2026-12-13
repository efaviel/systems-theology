import FCNineCover.DoubleUpper
import FCNineCover.OrbitComplete
import FCNineCover.DoubleCuts
import FCCorePerm.Coverage
import FCDeficit.Coverage

/-! The complete two-deletion bound from the eight-point catalogues. -/

namespace ThreeProblems.FCNineCover.Double

open ThreeProblems.FCExact.Catalogue

theorem no16 (upper : Covers 8 12 [])
    (cov : ∀ k, 9≤k → k≤11 → Covers 8 k (baseRows k).toList) : Covers 9 16 [] := by
  apply upper_from_pair_checks markComplete moveComplete core_moves _ upper cov
  intro i bound j X tag m found
  exact FCDeficit.Coverage.safe bound tag found (cut_mem_sound cov bound tag found)

#print axioms no16

end ThreeProblems.FCNineCover.Double
