import DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KSearch.LargeOrder
import DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KDelta.FiniteRange
import DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.Predictions.Exceptions

/-!
# Verified long initial runs and unconditional ascent from order 330

The ordinary rank certificate and the twelve exceptional pairs cover
10 ≤ R < 225. The variable-rank bound covers larger R. Only the small
and median cases remain as hypotheses for arbitrary graph orders.
-/

namespace DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KSearch

open DDF.UnifiedReality.CombinatoricsAndGraphs.ThresholdKemenyFourRunElimination
open DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyTheorem38AndAllRunsElimination
open DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyConjecture313CompleteProof
open DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KDelta (Exceptional)

set_option maxHeartbeats 2500000

theorem checked_exceptions : ExceptionalPairs 225 Exceptional := by
  intro a tail ha hl _ _ _ _ _ _ _ hx hd he hu
  exact DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.Predictions.exceptional_rank a tail ha hl hx hd he hu

theorem checked_long_below : LongHeadBelow 225 :=
  finite_long_head 225 Exceptional DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KDelta.finite_ranks checked_exceptions

theorem checked_long_head : LongHeadCoverage :=
  long_head_coverage 225 checked_long_below ranks_from_225

theorem all_orders_checked_long (small : PreservingSmallCoverage) (med : FiniteMedianCoverage)
    (c : List Bool) (hn : 4 ≤ c.length)
    (hv : ValidThresholdCode c) (h01 : ∃ tail, c = false :: true :: tail)
    (hnp : ∀ r : ℕ, 2 ≤ r → r + 1 < c.length → c ≠ pineappleCode c.length r) :
    ∃ i : ℕ, 2 ≤ i ∧ i + 1 < c.length ∧ (flipBitAt c i).length = c.length ∧
      ValidThresholdCode (flipBitAt c i) ∧ (∃ tail, flipBitAt c i = false :: true :: tail) ∧
      graphK (thresholdGraph c) < graphK (thresholdGraph (flipBitAt c i)) :=
  all_orders_preserving_ascent small med checked_long_head
    c hn hv h01 hnp

/-- Every connected non-pineapple code of order at least 330 beginning
with 01 has a strictly improving neighbor of the same order beginning with 01. -/
theorem checked_preserving_ascent (c : List Bool) (hn : 330 ≤ c.length)
    (hv : ValidThresholdCode c) (h01 : ∃ tail, c = false :: true :: tail)
    (hnp : ∀ r : ℕ, 2 ≤ r → r + 1 < c.length → c ≠ pineappleCode c.length r) :
    ∃ i : ℕ, 2 ≤ i ∧ i + 1 < c.length ∧ (flipBitAt c i).length = c.length ∧
      ValidThresholdCode (flipBitAt c i) ∧ (∃ tail, flipBitAt c i = false :: true :: tail) ∧
      graphK (thresholdGraph c) < graphK (thresholdGraph (flipBitAt c i)) := by
  apply preserving_assembly c (by omega) hv h01 hnp
  intro a tail hc ha hl hq
  apply gap_above_330 a tail ha hl hq (by rw [← hc]; exact hn)
  intro q R D hR hqr hd he
  exact checked_long_head a tail ha hl hq (by omega) hqr hd he

end DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KSearch
