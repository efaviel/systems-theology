import DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KLocal.Median

/-!
# A four-fifths lower bound before subtracting the insertion slope

The median rank gives t = R-K ≥ (R-1)/2. Keeping the full dependence
on t and completing a square in the number of gaps yields a uniform bound
for R ≥ 21. The final inequality retains the exact initial-run term.
-/

namespace DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KSearch

open DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KLocal

set_option maxHeartbeats 3500000

private theorem cubic_nonneg (Q G : ℚ) (hQ : 22 ≤ Q) (hG : 0 ≤ G) :
    0 ≤ Q ^ 3 - 6 * Q ^ 2 * G - 6 * Q ^ 2 + 10 * Q * G ^ 2 +
      2 * Q * G + 12 * G ^ 3 - 12 * G ^ 2 := by
  let A := 16 * Q - 12
  let B := 27 * Q / 4 - 2
  have hA : 0 < A := by dsimp only [A]; linarith
  have hs : 0 ≤ Q - 22 := by linarith
  have hQ' : 0 < Q := by linarith
  apply nonneg_of_mul_nonneg_right _ (show 0 < 4 * A by positivity)
  have h :
      4 * A * (Q ^ 3 - 6 * Q ^ 2 * G - 6 * Q ^ 2 + 10 * Q * G ^ 2 +
        2 * Q * G + 12 * G ^ 3 - 12 * G ^ 2) =
      (2 * A * G - B * Q) ^ 2 + 48 * A * G * (G - Q / 4) ^ 2 +
        Q ^ 2 * (295 * (Q - 22) ^ 2 / 16 + 1625 * (Q - 22) / 4 + 1191 / 4) := by
    dsimp only [A, B]
    ring
  rw [h]
  positivity

private theorem raw_base (Q G : ℚ) (hQ : 22 ≤ Q) (hG : 0 ≤ G) :
    4 / 5 ≤ 2 * G / (Q + G) +
      Q ^ 2 * (Q - 2) / ((Q + G) * (Q + G - 1) * (Q + 2 * G)) := by
  have hQ' : 0 < Q := by linarith
  have hH : 0 < Q + G - 1 := by linarith
  field_simp
  linarith only [cubic_nonneg Q G hQ hG]

/-- Lower bound before subtracting the initial insertion rate. -/
theorem raw_four_fifths (Q G t : ℚ) (hQ : 22 ≤ Q) (hG : 0 ≤ G)
    (ht : (Q - 2) / 2 ≤ t) :
    4 / 5 ≤ 2 * G / (Q + G) +
      2 * Q * t * (t + 1) / ((Q + G) * (Q + G - 1) * (t + 1 + G)) := by
  have hQ' : 0 < Q := by linarith
  have ht' : 0 < t := by linarith
  have hH : 0 < Q + G - 1 := by linarith
  refine (raw_base Q G hQ hG).trans (add_le_add_right ?_ _)
  have h₁ : 0 ≤ 2 * t - (Q - 2) := by linarith
  have h₂ : 0 < Q - 2 := by linarith
  have h : 0 ≤ (2 * t - (Q - 2)) * (Q * (t + 1) + G * (2 * t + Q)) := by positivity
  field_simp
  linarith only [h]

theorem median_slope_four_fifths (R q K j P : ℚ) (gaps : List Gap)
    (hK : 2 ≤ K) (hq : 2 * (K - 1) ≤ q) (hR : q + 1 ≤ R)
    (hpos : 1 ≤ gaps.length) (hj : j + K = R + 1 + gaps.length)
    (hP : tri (R - K) ≤ P)
    (hg : ∀ (n : ℕ) (g : Gap), gaps[n]? = some g →
      0 ≤ g.p ∧ 1 < g.r ∧ g.r ≤ q ∧ g.h = R + 1 + n)
    (hr21 : 21 ≤ R) :
    (4 / 5 - (R - q + 2) / (R + 2)) / (q * (R + 1)) ≤ pairSlope R q K j P gaps := by
  set G : ℚ := (gaps.length : ℚ)
  have hG : 1 ≤ G := by dsimp only [G]; exact_mod_cast hpos
  have hq0 : 0 < q := by linarith
  have hR0 : 0 < R := by linarith
  have hk : 0 < K - 1 := by linarith
  have hj0 : 0 < j := by linarith
  have ht : 0 < R - K := by linarith
  have hu : 0 < j + K - 1 := by linarith
  have hh : 0 < j + K := by linarith
  have hb := raw_four_fifths (R + 1) G (R - K) (by linarith) (by linarith) (by linarith)
  rw [← hj, show R - K + 1 + G = j by linarith] at hb
  have hs := slope_sum_lower (R + 1) q j gaps (by linarith) hq0 hj0 hg
  change 2 * j * G / (q * (R + 1) * (R + 1 + G)) ≤ _ at hs
  rw [← hj] at hs
  have hp :
      2 * (R + 1) * (R - K) * (R - K + 1) / ((j + K) * (j + K - 1) * j) ≤
        q * (R + 1) * (2 * P / ((K - 1) * (j + K - 1) * (j + K))) / j := by
    have hpp : (K - 1) * ((R - K) * (R - K + 1)) ≤ q * P := by
      unfold tri at hP
      have h₁ := mul_le_mul_of_nonneg_left hP hq0.le
      have h₂ := mul_le_mul_of_nonneg_right hq (show 0 ≤ (R - K) * (R - K + 1) by positivity)
      linarith only [h₁, h₂]
    field_simp
    linarith only [hpp]
  have hs' := mul_le_mul_of_nonneg_left hs (show 0 ≤ q * (R + 1) / j by positivity)
  rw [show q * (R + 1) / j * (2 * j * G / (q * (R + 1) * (j + K))) =
    2 * G / (j + K) by field_simp] at hs'
  apply le_of_mul_le_mul_left _ (show 0 < q * (R + 1) by positivity)
  unfold pairSlope
  rw [show q * (R + 1) * ((4 / 5 - (R - q + 2) / (R + 2)) / (q * (R + 1))) =
    4 / 5 - (R - q + 2) / (R + 2) by field_simp]
  have hsub : q * (R + 1) * ((R - q + 2) / (q * (R + 1) * (R + 2))) =
      (R - q + 2) / (R + 2) := by field_simp
  rw [mul_sub, hsub]
  linear_combination hb + hp + hs'

/-- Increasing suffix excess by d improves the paired comparison
by at least the stated linear amount. -/
theorem median_gain_four_fifths (R q K j P S d : ℚ) (gaps : List Gap)
    (hK : 2 ≤ K) (hq : 2 * (K - 1) ≤ q) (hR : q + 1 ≤ R)
    (hpos : 1 ≤ gaps.length) (hj : j + K = R + 1 + gaps.length)
    (hP : tri (R - K) ≤ P)
    (hg : ∀ (n : ℕ) (g : Gap), gaps[n]? = some g →
      0 ≤ g.p ∧ 1 < g.r ∧ g.r ≤ q ∧ g.h = R + 1 + n)
    (hd : 0 ≤ d) (hr21 : 21 ≤ R) :
    pairTest R q K j P S gaps + d * (4 / 5 - (R - q + 2) / (R + 2)) / (q * (R + 1)) ≤
      pairTest R q K j P (S + d) gaps := by
  have he := pair_affine R q K j P S d gaps
  have hm := median_slope_four_fifths R q K j P gaps hK hq hR hpos hj hP hg hr21
  linear_combination mul_le_mul_of_nonneg_left hm hd - he

end DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KSearch

