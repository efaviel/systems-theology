import DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KSearch.Checked
import DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.Predictions.SmallFour
import DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KLocal.MedianVerified
import DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KContinuum.GreedyPath

/-! # Assembly with a finite check for five through nine ones -/

namespace DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KSearch

open DDF.UnifiedReality.CombinatoricsAndGraphs.ThresholdKemenyFourRunElimination
open DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyTheorem38AndAllRunsElimination
open DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyConjecture313CompleteProof
open DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KLocal
open DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KContinuum

set_option maxHeartbeats 2000000

/-- Below the first-gap volume thresholds, these five ranks suffice. -/
def FiveNine : Prop :=
  ∀ (a : ℕ) (tail : List Bool), 1 ≤ a → tail.getLast? = some true → 2 ≤ tail.count true →
    let R := a + tail.count true
    let S : ℚ := (onePositionsFrom 1 (gapCode a tail).tail).sum
    5 ≤ R → R ≤ 9 → S < (R : ℚ) * (R + (2 : ℚ)) →
      (8 ≤ R → S < (R : ℚ) * (R + (1 : ℚ))) → HasPreservingAscent (gapCode a tail)

theorem small_from_five_nine (five : FiveNine) : PreservingSmallCoverage := by
  intro a tail ha hl hq R S h9 high2 high1
  by_cases h5 : 5 ≤ R
  · exact five a tail ha hl hq h5 h9 high2 high1
  · apply DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.Predictions.small_four a tail ha hl hq (by omega)
    dsimp only
    simpa only [R, S, Nat.cast_add] using high2

theorem ascent_from_five_nine (five : FiveNine)
    (c : List Bool) (hn : 4 ≤ c.length)
    (hv : ValidThresholdCode c) (h01 : ∃ tail, c = false :: true :: tail)
    (hnp : ∀ r : ℕ, 2 ≤ r → r + 1 < c.length → c ≠ pineappleCode c.length r) :
    ∃ i : ℕ, 2 ≤ i ∧ i + 1 < c.length ∧ (flipBitAt c i).length = c.length ∧
      ValidThresholdCode (flipBitAt c i) ∧ (∃ tail, flipBitAt c i = false :: true :: tail) ∧
      graphK (thresholdGraph c) < graphK (thresholdGraph (flipBitAt c i)) :=
  all_orders_preserving_ascent (small_from_five_nine five) finite_median_verified checked_long_head
    c hn hv h01 hnp

theorem greedy_from_five_nine (five : FiveNine) (n : ℕ) (hn : 4 ≤ n)
    (c : List Bool) (hc : PrefixCode n c) :
    ∃ d, Relation.ReflTransGen (GreedyFlip n) c d ∧ PrefixCode n d ∧ GlobalBest n d :=
  greedy_path_to_global (small_from_five_nine five) finite_median_verified checked_long_head n hn c hc

end DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KSearch
