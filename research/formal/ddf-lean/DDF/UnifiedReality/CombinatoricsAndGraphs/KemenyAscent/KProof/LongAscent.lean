import DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KProof.Junction
import DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KProof.RankBridge
import DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KLocal.Endpoints
import DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KDelta.RankChoice

/-! # A legal improving flip for the unbounded long-initial-run range -/

namespace DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KProof.LongHead

open DDF.UnifiedReality.CombinatoricsAndGraphs.ThresholdKemenyFourRunElimination
open DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyTheorem38AndAllRunsElimination
open DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyConjecture313CompleteProof
open DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KDelta
open DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KContinuum
open DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KLocal

set_option maxHeartbeats 4000000

/-- A uniform deletion rank for every trace with these counts and volume. -/
theorem long_head_rank (R q S : ℚ) (hR : 900 ≤ R) (hq : 2 ≤ q) (hqr : 3 * q ≤ R)
    (hD : 0 ≤ S - tri R) (he : R ^ 3 < 4 * (S - tri R) ^ 2) :
    ∃ h : ℕ, 2 * (h : ℚ) ≤ q - 2 ∧ UniversalRank R q (q - h) S := by
  rcases le_or_gt (q * R) (S - tri R) with hu | hu
  · refine ⟨0, by simp; linarith, ?_⟩
    rw [Nat.cast_zero, sub_zero]
    exact first_rank R q S (by linarith) hq hqr hu
  obtain ⟨t, h, ht, htR, hEq, hk, hhi, hlo, h32⟩ :=
    choose_rank R q (S - tri R) hR hq hqr hD he hu
  have hh : 0 ≤ (h : ℚ) := Nat.cast_nonneg h
  have hq32 : (h : ℚ) = 0 ∨ 32 ≤ q := by
    simpa only [Nat.cast_eq_zero] using h32
  have hd1 : q ≤ R * t / 2 := by
    have ht' := mul_le_mul_of_nonneg_left ht (show 0 ≤ R by linarith)
    linarith only [hqr, hR, ht']
  exact ⟨h, hk, rank_of_endpoints R q h S (R * t / 2) hq hqr hh hk hd1 hEq.ge hu.le
    (endpoint_one t R q h ht hR hq hqr hh hhi hlo)
    (endpoint_middle t R q h ht hR htR hq hqr hhi hq32)
    (endpoint_twoR t R q h ht hR hq hqr hh hhi hq32)⟩

/-- This flip leaves the leading 01 and terminal 1 unchanged. -/
theorem long_head_single_bit_ascent (a : ℕ) (tail : List Bool)
    (ha : 1 ≤ a) (hl : tail.getLast? = some true) (hq : 2 ≤ tail.count true) :
    let c := code a (false :: tail)
    let R := (a : ℚ) + tail.count true
    let S := ((onePositionsFrom 1 c.tail).sum : ℚ)
    900 ≤ R → 3 * (tail.count true : ℚ) ≤ R → 0 ≤ S - tri R →
      R ^ 3 < 4 * (S - tri R) ^ 2 →
      ∃ i : ℕ, 2 ≤ i ∧ i + 1 < c.length ∧
        graphK (thresholdGraph c) < graphK (thresholdGraph (flipBitAt c i)) := by
  intro c R S hR hqr hD he
  obtain ⟨h, hk, hu⟩ := long_head_rank R (tail.count true) S hR
    (by exact_mod_cast hq) hqr hD he
  have hlim : (h : ℚ) + 2 ≤ (tail.count true : ℚ) := by
    linarith only [hk, Nat.cast_nonneg (α := ℚ) h]
  exact rank_ascent_ge_two a tail h ha hl (by exact_mod_cast hlim) hu

end DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KProof.LongHead
