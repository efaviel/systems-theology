import KLocal.MedianBridge
import KProof.MedianReplay
import KContinuum.MedianSingle

/-! # Unconditional finite median coverage for threshold codes -/

namespace ThreeProblems.KLocal

theorem finite_median_verified : ThreeProblems.KSearch.FiniteMedianCoverage :=
  median_coverage ThreeProblems.KContinuum.single_verified ThreeProblems.KProof.Median.several_checks

#print axioms finite_median_verified

end ThreeProblems.KLocal
