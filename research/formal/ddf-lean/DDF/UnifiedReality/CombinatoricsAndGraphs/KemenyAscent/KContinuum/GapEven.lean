import DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KContinuum.GapDefinitions

/-!
# Sign of the gap polynomial at both prefix endpoints

The homogeneous weights u and v interpolate between Q = q+2 and
Q = 3q+1. Each coefficient after expansion is nonnegative.
-/

namespace DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KContinuum

open DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KLocal

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem lowerEven (x w c u v e : ℚ)
    (hx : 0 ≤ x) (hw : 0 ≤ w) (hc : 0 ≤ c)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (he : 0 ≤ e) :
    0 ≤ trial x w c u v e 2 0 := by
  unfold trial gapPoly tri
  dsimp only
  ring_nf
  positivity

theorem upperEven (x w c u v e : ℚ)
    (hx : 0 ≤ x) (hw : 0 ≤ w) (hc : 0 ≤ c)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (he : 0 ≤ e) :
    0 ≤ trial x w c u v e 2 1 := by
  unfold trial gapPoly tri
  dsimp only
  ring_nf
  positivity

end DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KContinuum

