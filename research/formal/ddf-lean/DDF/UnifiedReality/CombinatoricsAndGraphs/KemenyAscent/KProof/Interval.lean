import DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KProof.LargeHead
import DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KDelta.LongBound

/-! # Three endpoint tests for the explicit lower bound -/

namespace DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KProof.LongHead

open DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KDelta

set_option maxHeartbeats 4000000

def leftScore (R q h D G : ℚ) : ℚ :=
  leftValue (R + 1) ((1 - 3 * q / R) * h / q) (h / (2 * q * (q - 1)))
    (4 / (3 * (R + 1))) ((R + 1) / (2 * q ^ 2)) (h + 1 / 2) q D G

def rightScore (R q h G : ℚ) : ℚ :=
  rightValue (R + 1) ((1 - 3 * q / R) * h / q) (h / (2 * q * (q - 1)))
    (4 / (3 * (R + 1))) G

theorem left_iff (R q h D G : ℚ) (hR : 0 < R) (hq : 1 < q)
    (hG : 0 < G) (hd : G ≤ D / q) :
    0 < roughBound R q h G D ↔ 0 < leftScore R q h D G := by
  have hq0 : 0 < q := by linarith
  have hq1 : 0 < q - 1 := by linarith
  have he : 0 ≤ D - q * G := by
    rw [sub_nonneg, mul_comm]
    exact (le_div_iff₀ hq0).mp hd
  have hEq : leftScore R q h D G = (R + 1 + G) * roughBound R q h G D := by
    dsimp only [leftScore, leftValue, roughBound]
    rw [max_eq_left he]
    field_simp
    ring
  rw [hEq, mul_pos_iff_of_pos_left (by positivity : 0 < R + 1 + G)]

theorem right_iff (R q h D G : ℚ) (hR : 0 < R) (hq : 1 < q)
    (hG : 0 < G) (hd : D / q ≤ G) :
    0 < roughBound R q h G D ↔ 0 < rightScore R q h G := by
  have hq0 : 0 < q := by linarith
  have hq1 : 0 < q - 1 := by linarith
  have he : D - q * G ≤ 0 := by
    rw [sub_nonpos, mul_comm]
    exact (div_le_iff₀ hq0).mp hd
  have hEq : rightScore R q h G = (R + 1 + G) / G ^ 2 * roughBound R q h G D := by
    dsimp only [rightScore, rightValue, roughBound]
    rw [max_eq_right he]
    field_simp
    ring
  rw [hEq, mul_pos_iff_of_pos_left (by positivity : 0 < (R + 1 + G) / G ^ 2)]

theorem three_points (R q h D G : ℚ) (hq : 2 ≤ q) (hqr : 3 * q ≤ R)
    (hh : 0 ≤ h) (hG : 1 ≤ G) (hg : G ≤ 2 * R)
    (hd1 : 1 ≤ D / q) (hd2 : D / q ≤ 2 * R)
    (h1 : 0 < roughBound R q h 1 D)
    (hm : 0 < roughBound R q h (D / q) D)
    (h2 : 0 < roughBound R q h (2 * R) D) :
    0 < roughBound R q h G D := by
  have hR0 : 0 < R := by linarith
  have hq0 : 0 < q := by linarith
  have hq1 : 1 < q := by linarith
  have hq2 : 0 < q - 1 := by linarith
  have hG0 : 0 < G := by linarith
  have hD0 : 0 < D / q := by linarith
  have hA : 0 ≤ (1 - 3 * q / R) * h / q := by
    have : 0 ≤ 1 - 3 * q / R := by
      rw [sub_nonneg, div_le_iff₀ hR0, one_mul]
      exact hqr
    positivity
  have hB : 0 ≤ h / (2 * q * (q - 1)) := by positivity
  have hC : 0 ≤ 4 / (3 * (R + 1)) := by positivity
  rcases le_total G (D / q) with hl | hu
  · have hM : 1 ≤ (R + 1) / (2 * q ^ 2) * q := by
      field_simp
      linarith
    apply (left_iff _ _ _ _ _ hR0 hq1 hG0 hl).mpr
    have l := (left_iff _ _ _ _ _ hR0 hq1 zero_lt_one hd1).mp h1
    have r := (left_iff _ _ _ _ _ hR0 hq1 hD0 le_rfl).mp hm
    exact left_positive _ _ _ _ _ _ _ _ _ _ _ (by positivity) hA hB hC hM
      zero_le_one hG hl l r
  · apply (right_iff _ _ _ _ _ hR0 hq1 hG0 hu).mpr
    have l := (right_iff _ _ _ _ _ hR0 hq1 hD0 le_rfl).mp hm
    have r := (right_iff _ _ _ _ _ hR0 hq1 (by positivity) hd2).mp h2
    exact right_positive _ _ _ _ _ _ _ (by positivity) hA hB hC hD0 hu hg l r

end DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KProof.LongHead

