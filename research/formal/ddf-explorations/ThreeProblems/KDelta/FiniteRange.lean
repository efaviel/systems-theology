import KDelta.CheckedRank
import KDelta.FiniteRows
import KSearch.Finite

/-! # Verified rank coverage for all ordinary pairs below 225 -/

namespace ThreeProblems.KDelta

open ThreeProblems.KSearch

theorem finite_ranks : FiniteRanks 225 Exceptional :=
  Finite.rank_of_rows Finite.finite_rows

end ThreeProblems.KDelta
