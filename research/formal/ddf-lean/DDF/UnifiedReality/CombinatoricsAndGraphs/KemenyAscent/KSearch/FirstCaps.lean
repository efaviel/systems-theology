import DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KDelta.LongBound

/-!
# The first available deletion when the excess is at least qR

After clearing a positive denominator the estimate for G ≥ R is polynomial
with nonnegative coefficients in R - 9 and G - R. For 1 ≤ G ≤ R a lower
bound is concave in G, so it is enough to check the two endpoints.
-/

namespace DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KSearch

open DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KDelta

set_option maxHeartbeats 1200000

private def capBase (R G : ℚ) : ℚ :=
  12 * (R + 1) * G * (G - 1) - 16 * (R + 1 + G) ^ 2

private def capLeft (R G : ℚ) : ℚ :=
  capBase R G + 9 * (R + 1) * (2 * G + 1) * (R - G)

private theorem cap_right (R G : ℚ) (hR : 9 ≤ R) (hG : R ≤ G) :
    0 < capBase R G := by
  let x := R - 9
  let y := G - R
  have hx : 0 ≤ x := sub_nonneg.mpr hR
  have hy : 0 ≤ y := sub_nonneg.mpr hG
  have he : capBase R G =
      12 * x ^ 3 + 24 * x ^ 2 * y + 260 * x ^ 2 + 12 * x * y ^ 2 +
      380 * x * y + 1688 * x + 104 * y ^ 2 + 1432 * y + 2864 := by
    dsimp only [capBase, x, y]
    ring
  rw [he]
  positivity

private theorem cap_left (R G : ℚ) (hR : 9 ≤ R) (hG : 1 ≤ G) (h : G < R) :
    0 < capLeft R G := by
  have hf : 0 < capLeft R 1 := by
    have hx : 0 ≤ R - 9 := by linarith
    have he : capLeft R 1 = 11 * (R - 9) ^ 2 + 134 * (R - 9) + 224 := by
      unfold capLeft capBase
      ring
    rw [he]
    positivity
  have ht : 0 < capLeft R R := by
    simpa [capLeft] using cap_right R R hR le_rfl
  have he : (R - 1) * capLeft R G =
      (R - G) * capLeft R 1 + (G - 1) * capLeft R R +
        (R - 1) * (6 * (R + 1) + 16) * (G - 1) * (R - G) := by
    unfold capLeft capBase
    ring
  have hr : 0 < R - 1 := by linarith
  have hg : 0 ≤ G - 1 := sub_nonneg.mpr hG
  have hu : 0 < R - G := sub_pos.mpr h
  apply pos_of_mul_pos_right _ hr.le
  rw [he]
  positivity

theorem first_caps (R q G : ℚ) (hR : 9 ≤ R) (hq : 2 ≤ q) (hqr : 3 * q ≤ R)
    (hG : 1 ≤ G) : 0 < roughBound R q 0 G (q * R) := by
  have hq0 : 0 < q := by linarith
  have hr : 0 < R := by linarith
  have hg : 0 < G := by linarith
  have he : 12 * (R + 1) * (R + 1 + G) * roughBound R q 0 G (q * R) =
      capBase R G + 3 * (R + 1) ^ 2 * (2 * G + 1) / q ^ 2 * max (q * R - q * G) 0 := by
    simp [roughBound, capBase]
    field_simp
    ring
  apply pos_of_mul_pos_right _ (show 0 ≤ 12 * (R + 1) * (R + 1 + G) by positivity)
  rw [he]
  rcases le_or_gt R G with h|h
  · exact add_pos_of_pos_of_nonneg (cap_right R G hR h)
      (mul_nonneg (by positivity) (le_max_right _ _))
  · have hu : 0 < R - G := sub_pos.mpr h
    have hv : 0 < R + 1 - 3 * q := by linarith
    have hz : 0 ≤ q * R - q * G := by nlinarith
    have hid : capBase R G + 3 * (R + 1) ^ 2 * (2 * G + 1) / q ^ 2 * (q * R - q * G) =
        capLeft R G + 3 * (R + 1) * (2 * G + 1) * (R - G) * (R + 1 - 3 * q) / q := by
      unfold capLeft
      field_simp
      ring
    rw [max_eq_left hz, hid]
    exact add_pos (cap_left R G hR hG h) (by positivity)

end DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KSearch
