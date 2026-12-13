import DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KProof.Interval

/-! # The endpoint at which the volume term vanishes -/

namespace DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KProof.LongHead

open DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KDelta

set_option maxHeartbeats 4000000

private theorem main_terms (t R m : ℚ) (ht : 30 ≤ t) (hR : 900 ≤ R)
    (htR : R ≤ t ^ 2) (hm : 0 ≤ m) (hm3 : 3 * m ≤ 1) :
    (1 - 3 * m) * 7 * m / t * (1 + 2 * m * (R + 1) / t) +
        4 / (3 * (R + 1)) * (1 + 2 * m * (R + 1) / t) ^ 2 ≤
      901 / 900 * (2 / 3) + 7 / 360 + 16 / 270 + 4 / 2703 := by
  have ht0 : 0 < t := by linarith
  have hR0 : 0 < R := by linarith
  have he :
      (1 - 3 * m) * 7 * m / t * (1 + 2 * m * (R + 1) / t) +
        4 / (3 * (R + 1)) * (1 + 2 * m * (R + 1) / t) ^ 2 =
      (R + 1) / t ^ 2 * (14 * m ^ 2 * (1 - 3 * m) + 16 * m ^ 2 / 3) +
        7 * m * (1 - 3 * m) / t + 16 * m / (3 * t) + 4 / (3 * (R + 1)) := by
    field_simp
    ring
  rw [he]
  have hc : (R + 1) / t ^ 2 ≤ 901 / 900 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  have h1 := mul_le_mul_of_nonneg_left (cubic_budget m hm)
    (show 0 ≤ (R + 1) / t ^ 2 by positivity)
  have h2 : 7 * m * (1 - 3 * m) / t ≤ 7 / 360 := by
    rw [div_le_iff₀ ht0]
    linarith only [ht, sq_nonneg (6 * m - 1)]
  have h3 : 16 * m / (3 * t) ≤ 16 / 270 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  have h4 : 4 / (3 * (R + 1)) ≤ 4 / 2703 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  linarith only [hc, h1, h2, h3, h4]

private theorem middle_loss (t R q h G : ℚ) (ht : 30 ≤ t) (hR : 900 ≤ R)
    (hq : 2 ≤ q) (hhi : h ≤ 7 * q ^ 2 / (R * t))
    (hq32 : h = 0 ∨ 32 ≤ q) (he : G = R * t / 2 / q) (hG : 1 / G ≤ 1 / 45) :
    h / (2 * q * (q - 1)) * (R + 1 + G) * (1 + 1 / G) ≤
      (7 / 2) * (32 / 31) * (901 / 27000 + 1 / 64) * (1 + 1 / 45) := by
  rcases hq32 with hz | hq32
  · rw [hz]
    norm_num
  have ht0 : 0 < t := by linarith
  have hR0 : 0 < R := by linarith
  have hq0 : 0 < q := by linarith
  have hq1 : 0 < q - 1 := by linarith
  have hG0 : 0 < G := by rw [he]; positivity
  have hEq :
      h / (2 * q * (q - 1)) * (R + 1 + G) * (1 + 1 / G) =
      (h * (R * t) / (2 * q ^ 2)) * (q / (q - 1)) *
        ((R + 1 + G) / (R * t)) * (1 + 1 / G) := by
    field_simp
  rw [hEq]
  have h1 : h * (R * t) / (2 * q ^ 2) ≤ 7 / 2 := by
    rw [le_div_iff₀ (by positivity)] at hhi
    rw [div_le_iff₀ (by positivity)]
    linarith
  have h2 : q / (q - 1) ≤ 32 / 31 := by
    rw [div_le_iff₀ hq1]
    linarith
  have h3 : (R + 1 + G) / (R * t) ≤ 901 / 27000 + 1 / 64 := by
    have hEq' : (R + 1 + G) / (R * t) = (R + 1) / R / t + 1 / (2 * q) := by
      rw [he]
      field_simp
    rw [hEq']
    have h31 : (R + 1) / R ≤ 901 / 900 := by
      rw [div_le_iff₀ hR0]
      linarith
    apply add_le_add
    · rw [div_le_iff₀ ht0]
      linarith
    · rw [div_le_iff₀ (by positivity)]
      linarith
  exact mul_le_mul (mul_le_mul (mul_le_mul h1 h2 (by positivity) (by norm_num))
    h3 (by positivity) (by norm_num)) (add_le_add_right hG 1) (by positivity) (by norm_num)

theorem endpoint_middle (t R q h : ℚ) (ht : 30 ≤ t) (hR : 900 ≤ R)
    (htR : R ≤ t ^ 2) (hq : 2 ≤ q) (hqr : 3 * q ≤ R)
    (hhi : h ≤ 7 * q ^ 2 / (R * t)) (hq32 : h = 0 ∨ 32 ≤ q) :
    0 < roughBound R q h (R * t / 2 / q) (R * t / 2) := by
  have ht0 : 0 < t := by linarith
  have hR0 : 0 < R := by linarith
  have hq0 : 0 < q := by linarith
  let m := q / R
  let G := R * t / 2 / q
  have hG0 : 0 < G := by dsimp only [G]; positivity
  have hm : 0 ≤ m := by dsimp only [m]; positivity
  have hm3 : 3 * m ≤ 1 := by
    dsimp only [m]
    field_simp
    linarith
  have hG : 1 / G ≤ 1 / 45 := by
    have he : 1 / G = 2 * m / t := by dsimp only [G, m]; field_simp
    rw [he, div_le_iff₀ ht0]
    linarith
  have hA : (1 - 3 * q / R) * h / q ≤ (1 - 3 * m) * 7 * m / t := by
    have hnon : 0 ≤ 1 - 3 * q / R := by
      rw [sub_nonneg, div_le_iff₀ hR0, one_mul]
      exact hqr
    refine le_trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hhi hnon) hq0.le)
      (le_of_eq ?_)
    dsimp only [m]
    field_simp
  have hs := main_terms t R m ht hR htR hm hm3
  have he : 2 * m * (R + 1) / t = (R + 1) / G := by
    dsimp only [m, G]
    field_simp
  rw [he] at hs
  have hs' := mul_le_mul_of_nonneg_right hA
    (show 0 ≤ 1 + (R + 1) / G by positivity)
  have hb := middle_loss t R q h G ht hR hq hhi hq32 rfl hG
  change 0 < roughBound R q h G (R * t / 2)
  apply (right_iff _ _ _ _ _ hR0 (by linarith) hG0 le_rfl).mpr
  dsimp only [rightScore, rightValue]
  linarith only [hG, hs, hs', hb, endpoint_constants.2.2]

end DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KProof.LongHead
