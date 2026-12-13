import DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KLocal.MedianBridge
import DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KProof.MedianReplay
import DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KContinuum.MedianSingle

/-! # Unconditional finite median coverage for threshold codes -/

namespace DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KLocal

theorem finite_median_verified : DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KSearch.FiniteMedianCoverage :=
  median_coverage DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KContinuum.single_verified DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KProof.Median.several_checks

end DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KLocal
