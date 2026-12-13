import DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KDelta.CheckedRank
import DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KDelta.FiniteRows
import DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KSearch.Finite

/-! # Verified rank coverage for all ordinary pairs below 225 -/

namespace DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KDelta

open DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KSearch

theorem finite_ranks : FiniteRanks 225 Exceptional :=
  Finite.rank_of_rows Finite.finite_rows

end DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KDelta
