import DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KProof.Interval
import DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KDelta.LongRank
import DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KContinuum.LongVerified
import DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KSearch.FirstCaps

/-! # Uniform rank witnesses from three comparisons at a lower volume -/

namespace DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KProof.LongHead

open DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KDelta
open DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KContinuum
open DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KLocal
open DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KSearch

set_option maxHeartbeats 4000000

theorem rough_mono (R q h G d D : ℚ) (hR : 0 < R) (hq : 0 < q)
    (hh : 0 ≤ h) (hG : 0 < G) (hd : d ≤ D) :
    roughBound R q h G d ≤ roughBound R q h G D := by
  dsimp only [roughBound]
  gcongr

theorem first_rank (R q S : ℚ) (hR : 9 ≤ R) (hq : 2 ≤ q)
    (hqr : 3 * q ≤ R) (hD : q * R ≤ S - tri R) :
    UniversalRank R q q S := by
  apply rough_rank longTrials_verified _ _ _ _ hqr (by linarith)
  intro G hG _
  rw [sub_self]
  exact (first_caps R q G hR hq hqr hG).trans_le
    (rough_mono _ _ _ _ _ _ (by linarith) (by linarith) le_rfl (by linarith) hD)

theorem rank_of_endpoints (R q h S d : ℚ) (hq : 2 ≤ q) (hqr : 3 * q ≤ R)
    (hh : 0 ≤ h) (hk : 2 * h ≤ q - 2) (hd1 : q ≤ d) (hd : d ≤ S - tri R)
    (hu : S - tri R ≤ q * R)
    (h1 : 0 < roughBound R q h 1 d)
    (hm : 0 < roughBound R q h (d / q) d)
    (h2 : 0 < roughBound R q h (2 * R) d) :
    UniversalRank R q (q - h) S := by
  have hR0 : 0 < R := by linarith
  have hq0 : 0 < q := by linarith
  apply rough_rank longTrials_verified _ _ _ _ hqr (by linarith)
  intro G hG hKG
  have hG0 : 0 < G := by linarith
  have hg : G ≤ 2 * R := by
    apply le_of_mul_le_mul_left _ hq0
    have hih := mul_le_mul_of_nonneg_right (show q ≤ 2 * (q - h) by linarith) hG0.le
    linarith only [hih, hKG, hu]
  have hl : 1 ≤ d / q := by
    rw [le_div_iff₀ hq0, one_mul]
    exact hd1
  have hr : d / q ≤ 2 * R := by
    rw [div_le_iff₀ hq0]
    linarith only [hd, hu, mul_pos hq0 hR0]
  rw [sub_sub_cancel]
  exact (three_points R q h d G hq hqr hh hG hg hl hr h1 hm h2).trans_le
    (rough_mono _ _ _ _ _ _ hR0 hq0 hh hG0 hd)

end DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KProof.LongHead
