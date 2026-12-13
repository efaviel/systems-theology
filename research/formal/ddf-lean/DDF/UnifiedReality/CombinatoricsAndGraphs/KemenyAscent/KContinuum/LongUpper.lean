import DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KContinuum.LongDefinitions

namespace DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KContinuum

open DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KLocal

set_option maxHeartbeats 95000000
set_option maxRecDepth 65536

theorem longUpper (k x w v c e : ℚ)
    (hk : 0 ≤ k) (hx : 0 ≤ x) (hw : 0 ≤ w)
    (hv : 0 ≤ v) (hc : 0 ≤ c) (he : 0 ≤ e) :
    0 ≤ longTrial k x w v c e 1 := by
  unfold longTrial longPoly gapPoly tri
  dsimp only
  ring_nf
  positivity

end DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KContinuum

