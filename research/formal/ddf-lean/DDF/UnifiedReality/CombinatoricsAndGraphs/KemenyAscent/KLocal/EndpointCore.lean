import Mathlib.Tactic

/-!
# Scalar bounds at the ends of the long-initial-run interval

The left estimate is bounded below by 8/5 minus 7/5 and twice 7/90.
At the other end the main positive term is at least R while the losses
are bounded by 7R/45, R/2 and 4. All assumptions are rational.
-/

namespace DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KLocal

set_option maxHeartbeats 3000000

private theorem size_bounds (t R q h : ℚ) (ht : 30 ≤ t) (hR : 900 ≤ R)
    (hq : 2 ≤ q) (hqr : 3*q ≤ R) (hh : 0 ≤ h) (hhi : h ≤ 7*q^2/(R*t)) :
    90*q ≤ R*t ∧ (1-3*q/R)*h/q ≤ 7/90 ∧ h/(q*(q-1)) ≤ 7/90 := by
  have hR0 : 0 < R := by linarith
  have ht0 : 0 < t := by linarith
  have hq0 : 0 < q := by linarith
  have hq1 : 0 < q-1 := by linarith
  have h90 : 90*q ≤ R*t := by nlinarith
  have hu : h ≤ 7/90*q := by
    apply hhi.trans
    rw [div_le_iff₀ (by positivity)]
    linear_combination (7/90)*q*h90
  have hn : 0 ≤ 3*q/R*h := by positivity
  refine ⟨h90, (div_le_iff₀ hq0).mpr (by linarith), ?_⟩
  rw [div_le_iff₀ (by positivity : 0 < q*(q-1))]
  nlinarith

theorem endpoint_one_scalar (t R q h : ℚ)
    (ht : 30 ≤ t) (hR : 900 ≤ R) (hq : 2 ≤ q) (hqr : 3*q ≤ R)
    (hh : 0 ≤ h) (hhi : h ≤ 7*q^2/(R*t)) (hlo : 7*q^2/(R*t) ≤ h+3/2) :
    0 < 1*(1-1)/(R+1+1) - (1-3*q/R)*h*1/q - h*1*(1+1)/(2*q*(q-1)) -
      4*(R+1+1)/(3*(R+1)) +
      (R+1)*(h+1+1/2)/(2*q^2*(R+1+1)) * max (R*t/2-q*1) 0 := by
  obtain ⟨h90,hfirst,hsecond⟩ := size_bounds t R q h ht hR hq hqr hh hhi
  have hR0 : 0 < R := by linarith
  have ht0 : 0 < t := by linarith
  have hq0 : 0 < q := by linarith
  have hq1 : 0 < q-1 := by linarith
  have hm : 22/45*(R*t) ≤ max (R*t/2-q*1) 0 :=
    le_trans (by linarith) (le_max_left _ _)
  have hl := (div_le_iff₀ (by positivity : 0 < R*t)).mp hlo
  have ha : 154/45*q^2 ≤ (h+1+1/2)*max (R*t/2-q*1) 0 := by
    have hc := mul_le_mul_of_nonneg_left hm (show 0 ≤ h+1+1/2 by positivity)
    linear_combination (22/45)*hl + hc
  have hg : 8/5 ≤ (R+1)*(h+1+1/2)/(2*q^2*(R+1+1))*max (R*t/2-q*1) 0 := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    have hb := mul_le_mul_of_nonneg_left ha (show 0 ≤ R+1 by positivity)
    have hx := mul_le_mul_of_nonneg_right hR (sq_nonneg q)
    linarith only [hb,hx,sq_nonneg q]
  have hb : 4*(R+1+1)/(3*(R+1)) ≤ 7/5 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  have he : h*1*(1+1)/(2*q*(q-1)) = h/(q*(q-1)) := by field_simp; ring
  rw [he, sub_self, mul_zero, zero_div, mul_one]
  linarith only [hfirst, hsecond, hg, hb]

theorem endpoint_twoR_scalar (t R q h : ℚ)
    (ht : 30 ≤ t) (hR : 900 ≤ R) (hq : 2 ≤ q) (hqr : 3*q ≤ R)
    (hh : 0 ≤ h) (hhi : h ≤ 7*q^2/(R*t)) (hq32 : h=0 ∨ 32 ≤ q) :
    0 < 2*R*(2*R-1)/(R+1+2*R) - (1-3*q/R)*h*(2*R)/q -
      h*(2*R)*(2*R+1)/(2*q*(q-1)) - 4*(R+1+2*R)/(3*(R+1)) +
      (R+1)*(h+2*R+1/2)/(2*q^2*(R+1+2*R)) * max (R*t/2-q*(2*R)) 0 := by
  obtain ⟨_,hfirst,_⟩ := size_bounds t R q h ht hR hq hqr hh hhi
  have hR0 : 0 < R := by linarith
  have ht0 : 0 < t := by linarith
  have hq0 : 0 < q := by linarith
  have hq1 : 0 < q-1 := by linarith
  have hmain : R ≤ 2*R*(2*R-1)/(R+1+2*R) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  have ha : (1-3*q/R)*h*(2*R)/q ≤ 7/45*R := by
    linear_combination (2*R)*hfirst
  have hb : h*(2*R)*(2*R+1)/(2*q*(q-1)) ≤ R/2 := by
    rcases hq32 with hz | h32
    · rw [hz]
      simp
      positivity
    have hu : h ≤ 7*32*q*(q-1)/(31*R*t) := by
      apply hhi.trans
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linear_combination 7*q*R*t*h32
    calc
      _ ≤ (7*32*q*(q-1)/(31*R*t))*(2*R)*(2*R+1)/(2*q*(q-1)) := by gcongr
      _ = 224*(2*R+1)/(31*t) := by field_simp; norm_num
      _ ≤ R/2 := by
        rw [div_le_iff₀ (by positivity)]
        nlinarith
  have hc : 4*(R+1+2*R)/(3*(R+1)) ≤ 4 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hd : 0 ≤ (R+1)*(h+2*R+1/2)/(2*q^2*(R+1+2*R))*max (R*t/2-q*(2*R)) 0 :=
    mul_nonneg (by positivity) (le_max_right _ _)
  linarith only [ha,hb,hc,hd,hmain,hR]

end DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KLocal

