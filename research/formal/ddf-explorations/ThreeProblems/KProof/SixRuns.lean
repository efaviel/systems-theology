import KProof.Scores
import KProof.Evaluation

/-! # All-orders single-bit ascent for six runs with a single terminal one -/

namespace ThreeProblems.KProof

open DDF.UnifiedReality.CombinatoricsAndGraphs.ThresholdKemenyFourRunElimination
open DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyTheorem38AndAllRunsElimination
open DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyConjecture313CompleteProof

/-- In a six-run code whose terminal run is a single one, either adding
the first zero after the initial one-run or deleting the last nonfinal
one strictly improves graph Kemeny. Both positions are zero-based. -/
theorem six_run_single_terminal_ascent (a b c d : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hc : 1 ≤ c) (hd : 1 ≤ d) :
    graphK (thresholdGraph (sixCode a b c d)) <
      graphK (thresholdGraph (flipBitAt (sixCode a b c d) (a + 1))) ∨
    graphK (thresholdGraph (sixCode a b c d)) <
      graphK (thresholdGraph (flipBitAt (sixCode a b c d) (a + b + c))) := by
  have h := gain a b c d ha hb hc hd
  obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show b ≠ 0 by omega)
  obtain ⟨c, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show c ≠ 0 by omega)
  rw [add_bit, drop_bit, graphK_sixCode, graphK_sixCode, graphK_sixCode]
  unfold score at h
  simp only [Nat.cast_succ, add_sub_cancel_right] at h ⊢
  rcases h with h | h
  · left
    linarith only [h]
  · right
    linarith only [h]

end ThreeProblems.KProof

