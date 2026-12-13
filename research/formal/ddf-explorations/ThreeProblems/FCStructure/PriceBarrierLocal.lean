import FCStructure.Bounds
import FCDual.Masks

/-!
# Strict separators for all small restrictions used by the affine templates

The ordinary point masks and integer multipliers are also checked by
PriceBarrier.py. Each finite frequency sum is reduced by the Lean kernel.
-/

namespace ThreeProblems.FCStructure.PriceBarrierLocal

open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open ThreeProblems.FCDual (maskFamily)
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

def fiveStar := maskFamily 5 [15, 23, 27, 29]

theorem fiveStar_separator : HasStrictSeparator fiveStar :=
  ⟨5, cutTest fiveStar, ![3, 2, 2, 2, 2], cut_stable _, by decide +kernel⟩

def sixPair := maskFamily 6 [15, 23, 27, 39, 43, 51]

theorem sixPair_separator : HasStrictSeparator sixPair :=
  ⟨6, cutTest sixPair, ![3, 3, 1, 1, 1, 1], cut_stable _, by decide +kernel⟩

def seven114 := maskFamily 7 [15, 23, 39, 71]

theorem seven114_separator : HasStrictSeparator seven114 :=
  ⟨7, cutTest seven114, ![2, 2, 2, 1, 1, 1, 1], cut_stable _, by decide +kernel⟩

def seven123 := maskFamily 7 [23, 27, 39, 43, 71, 75]

theorem seven123_separator : HasStrictSeparator seven123 :=
  ⟨7, cutTest seven123, ![5, 5, 2, 2, 1, 1, 1], cut_stable _, by decide +kernel⟩

def sevenPath := maskFamily 7 [43, 45, 51, 75, 77, 83]

theorem sevenPath_separator : HasStrictSeparator sevenPath :=
  ⟨7, cutTest sevenPath, ![11, 6, 3, 6, 3, 4, 4], cut_stable _, by decide +kernel⟩

def sevenTwoLines := maskFamily 7 [15, 113]

theorem sevenTwoLines_separator : HasStrictSeparator sevenTwoLines :=
  ⟨7, cutTest sevenTwoLines, ![1, 1, 1, 1, 1, 1, 1], cut_stable _, by decide +kernel⟩

#print axioms fiveStar_separator
#print axioms sixPair_separator
#print axioms seven114_separator
#print axioms seven123_separator
#print axioms sevenPath_separator
#print axioms sevenTwoLines_separator

end ThreeProblems.FCStructure.PriceBarrierLocal
