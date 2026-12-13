import DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KContinuum.SmallInterpolation
import DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KContinuum.SmallNumbers

/-!
# Positive scalar lower bounds at small orders

At the prescribed rank, every admissible excess lies between the two
verified endpoints. Concavity gives the paired gain throughout the interval.
-/

namespace DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KContinuum

open DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KDelta

set_option maxHeartbeats 35000000
set_option maxRecDepth 65536

private theorem row5 : smallTestQ 5 = true := by decide +kernel
private theorem row6 : smallTestQ 6 = true := by decide +kernel
private theorem row7 : smallTestQ 7 = true := by decide +kernel
private theorem row8 : smallTestQ 8 = true := by decide +kernel
private theorem row9 : smallTestQ 9 = true := by decide +kernel

theorem small_rows_positive (R q G D : ℕ) (h5 : 5 ≤ R) (h9 : R ≤ 9) (h2 : 2 ≤ q)
    (hq : q < R) (hlo : smallCut R q ≤ D) (hhi : D ≤ smallMaxD R) (hG : 1 ≤ G)
    (hfeas : q + smallRank R q * (G-1) ≤ D) :
    0 < smallValue R q (smallRank R q) G D := by
  have hpass : smallTestQ R = true := by
    interval_cases R <;> first | exact row5 | exact row6 | exact row7 | exact row8 | exact row9
  have hl : smallLowD R q G ≤ D := max_le hlo hfeas
  obtain ⟨ha,hb⟩ := smallValue_endpoints R q G hpass h5 h9 h2 hq hG (hl.trans hhi)
  exact smallValue_between R q (smallRank R q) G _ _ _ (by exact_mod_cast hl)
    (by exact_mod_cast hhi) ha hb

end DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KContinuum
