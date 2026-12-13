import DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KProof.Interval

/-!
# The middle endpoint at smaller ranks

Put m=q/R. The linear and quadratic costs in (R+1)/G collect into a
quadratic divided by t and a cubic multiplied by (R+1)/t². Below m=1/4
the smaller cubic compensates for the larger relative cost of q-1.
-/

namespace DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KLocal

open DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KDelta
open DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KProof.LongHead

set_option maxHeartbeats 4000000

private theorem cubic_low (m : ℚ) (hm : 0 ≤ m) (h : m ≤ 1/4) :
    101/6*m^2 - 69/2*m^3 ≤ 13/25 := by
  have ha : 0 ≤ 101/6*(1/4+m) - 69/2*(1/16+m/4+m^2) := by
    linarith only [hm, mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ m+1/8 by positivity)]
  linarith only [mul_nonneg (sub_nonneg.mpr h) ha]

private theorem cubic_high (m : ℚ) (hm : 0 ≤ m) :
    101/6*m^2 - 69/2*m^3 ≤ 119/200 := by
  have hb := mul_nonneg (sq_nonneg (202/621-m)) (show 0 ≤ 69/2*m+101/18 by positivity)
  linarith only [hb]

private theorem cubic_terms (t R m b : ℚ) (ht : 15 ≤ t) (hR : 225 ≤ R)
    (htR : R ≤ t^2) (hm3 : 3*m ≤ 1) (hb : 0 ≤ b)
    (hB : 101/6*m^2 - 69/2*m^3 ≤ b) :
    2*m/t + (1-3*m)*(23/4)*m/t*(1+2*m*(R+1)/t) +
      4/(3*(R+1))*(1+2*m*(R+1)/t)^2 ≤
      22/135 + b*(226/225) + 4/678 := by
  have ht0 : 0 < t := by linarith
  have hR0 : 0 < R := by linarith
  have he :
      2*m/t + (1-3*m)*(23/4)*m/t*(1+2*m*(R+1)/t) +
        4/(3*(R+1))*(1+2*m*(R+1)/t)^2 =
      ((22/3+23/4)*m - 69/4*m^2)/t +
        (101/6*m^2 - 69/2*m^3)*((R+1)/t^2) + 4/(3*(R+1)) := by
    field_simp
    ring
  rw [he]
  have h1 : ((22/3+23/4)*m - 69/4*m^2)/t ≤ 22/135 := by
    rw [div_le_iff₀ ht0]
    have hprod := mul_nonneg (show 0 ≤ 1/3-m by linarith) (show 0 ≤ 22/3-69/4*m by linarith)
    linarith only [hprod, ht]
  have h2 : (R+1)/t^2 ≤ 226/225 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  have h3 : 4/(3*(R+1)) ≤ 4/678 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  exact add_le_add (add_le_add h1 (mul_le_mul hB h2 (by positivity) hb)) h3

private theorem discrete_loss (t R q h G n : ℚ) (ht : 15 ≤ t) (hR : 225 ≤ R)
    (hq : 2 ≤ q) (hhi : h ≤ 23/4*q^2/(R*t)) (hn : 2 ≤ n)
    (hqn : h=0 ∨ n ≤ q) (he : G=R*t/2/q) (hG : 1/G ≤ 2/45) :
    h/(2*q*(q-1))*(R+1+G)*(1+1/G) ≤
      23/8*(n/(n-1))*(226/3375+1/(2*n))*(1+2/45) := by
  have hn0 : 0 < n := by linarith
  have hn1 : 0 < n-1 := by linarith
  rcases hqn with hz | hqn
  · rw [hz]
    simp
    positivity
  have ht0 : 0 < t := by linarith
  have hR0 : 0 < R := by linarith
  have hq0 : 0 < q := by linarith
  have hq1 : 0 < q-1 := by linarith
  have hG0 : 0 < G := by rw [he]; positivity
  have hEq :
      h/(2*q*(q-1))*(R+1+G)*(1+1/G) =
      h*(R*t)/(2*q^2)*(q/(q-1))*((R+1+G)/(R*t))*(1+1/G) := by
    field_simp
  rw [hEq]
  have h1 : h*(R*t)/(2*q^2) ≤ 23/8 := by
    rw [le_div_iff₀ (by positivity)] at hhi
    rw [div_le_iff₀ (by positivity)]
    linarith
  have h2 : q/(q-1) ≤ n/(n-1) := by
    rw [div_le_div_iff₀ hq1 hn1]
    linarith
  have h3 : (R+1+G)/(R*t) ≤ 226/3375+1/(2*n) := by
    have hEq' : (R+1+G)/(R*t) = (R+1)/R/t + 1/(2*q) := by
      rw [he]
      field_simp
    rw [hEq']
    have h31 : (R+1)/R ≤ 226/225 := by
      rw [div_le_iff₀ hR0]
      linarith
    apply add_le_add
    · rw [div_le_iff₀ ht0]
      linarith
    · gcongr
  exact mul_le_mul (mul_le_mul (mul_le_mul h1 h2 (by positivity) (by norm_num))
    h3 (by positivity) (by positivity)) (add_le_add_right hG 1) (by positivity) (by positivity)

theorem refined_middle (t R q h : ℚ) (ht : 15 ≤ t) (hR : 225 ≤ R)
    (htR : R ≤ t^2) (hq : 2 ≤ q) (hqr : 3*q ≤ R)
    (hhi : h ≤ 23/4*q^2/(R*t)) (hq24 : h=0 ∨ 24 ≤ q) :
    0 < roughBound R q h (R*t/2/q) (R*t/2) := by
  have ht0 : 0 < t := by linarith
  have hR0 : 0 < R := by linarith
  have hq0 : 0 < q := by linarith
  let m := q/R
  let G := R*t/2/q
  have hG0 : 0 < G := by dsimp only [G]; positivity
  have hm : 0 ≤ m := by dsimp only [m]; positivity
  have hm3 : 3*m ≤ 1 := by
    dsimp only [m]
    field_simp
    linarith
  have hi : 2*m/t = 1/G := by dsimp only [G,m]; field_simp
  have hG : 1/G ≤ 2/45 := by
    rw [← hi, div_le_iff₀ ht0]
    linarith
  have hA : (1-3*q/R)*h/q ≤ (1-3*m)*(23/4)*m/t := by
    have hnon : 0 ≤ 1-3*q/R := by
      rw [sub_nonneg, div_le_iff₀ hR0, one_mul]
      exact hqr
    refine le_trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hhi hnon) hq0.le)
      (le_of_eq ?_)
    dsimp only [m]
    field_simp
  have he : 2*m*(R+1)/t = (R+1)/G := by
    dsimp only [m,G]
    field_simp
  have hs' := mul_le_mul_of_nonneg_right hA (show 0 ≤ 1+(R+1)/G by positivity)
  change 0 < roughBound R q h G (R*t/2)
  apply (right_iff _ _ _ _ _ hR0 (by linarith) hG0 le_rfl).mpr
  dsimp only [rightScore, rightValue]
  rcases le_total m (1/4) with hlow | hhigh
  · have hs := cubic_terms t R m (13/25) ht hR htR hm3 (by norm_num) (cubic_low m hm hlow)
    rw [he,hi] at hs
    have hb := discrete_loss t R q h G 24 ht hR hq hhi (by norm_num) hq24 rfl hG
    linarith only [hs,hs',hb]
  · have hq56 : 56 ≤ q := by
      dsimp only [m] at hhigh
      rw [le_div_iff₀ hR0] at hhigh
      linarith
    have hs := cubic_terms t R m (119/200) ht hR htR hm3 (by norm_num) (cubic_high m hm)
    rw [he,hi] at hs
    have hb := discrete_loss t R q h G 56 ht hR hq hhi (by norm_num) (Or.inr hq56) rfl hG
    linarith only [hs,hs',hb]

end DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KLocal
