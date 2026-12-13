import DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KDelta.LongBound

/-!
# Outer endpoints with a smaller deletion rank

Take t = 2D/R and round (23/4)q²/(Rt) down to a natural number h.
The half unit left over at G = 1 offsets the lower order costs. At
G = 2R the upper estimate on h alone suffices.
-/

namespace DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KLocal

open DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KDelta

set_option maxHeartbeats 4000000

private theorem outer_losses (t R q h : ℚ) (ht : 15 ≤ t) (hR : 225 ≤ R)
    (hq : 2 ≤ q) (hqr : 3*q ≤ R) (hhi : h ≤ 23/4*q^2/(R*t)) :
    (1-3*q/R)*h/q ≤ 1/(2*t) ∧ h/(q*(q-1)) ≤ 1/(10*t) := by
  have hR0 : 0 < R := by linarith
  have ht0 : 0 < t := by linarith
  have hq0 : 0 < q := by linarith
  have hq1 : 0 < q-1 := by linarith
  have hu : h ≤ 6*q^2/(R*t) := by
    refine hhi.trans (div_le_div_of_nonneg_right ?_ (by positivity))
    linarith only [sq_nonneg q]
  have hpos : 0 ≤ 1-3*q/R := by
    rw [sub_nonneg, div_le_iff₀ hR0, one_mul]
    exact hqr
  constructor
  · refine le_trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hu hpos) hq0.le) ?_
    field_simp
    linarith only [sq_nonneg (6*q-R)]
  · refine le_trans (div_le_div_of_nonneg_right hu (show 0 ≤ q*(q-1) by positivity)) ?_
    field_simp
    nlinarith

theorem refined_one (t R q h : ℚ) (ht : 15 ≤ t) (hR : 225 ≤ R)
    (htR : R ≤ t^2) (hq : 2 ≤ q) (hqr : 3*q ≤ R) (hh : 0 ≤ h)
    (hhi : h ≤ 23/4*q^2/(R*t)) (hlo : 23/4*q^2/(R*t) ≤ h+1) :
    0 < roughBound R q h 1 (R*t/2) := by
  obtain ⟨hfirst,hsecond⟩ := outer_losses t R q h ht hR hq hqr hhi
  have hR0 : 0 < R := by linarith
  have ht0 : 0 < t := by linarith
  have hq0 : 0 < q := by linarith
  have hq1 : 0 < q-1 := by linarith
  have hm : 43/90*(R*t) ≤ max (R*t/2-q*1) 0 :=
    le_trans (by nlinarith) (le_max_left _ _)
  have hl := (div_le_iff₀ (by positivity : 0 < R*t)).mp hlo
  have he : 9*q^2/t ≤ R*t := by
    rw [div_le_iff₀ ht0]
    have hu := mul_le_mul_of_nonneg_left htR hR0.le
    nlinarith
  have ha : (23/4 + 9/2/t)*q^2*(43/90) ≤ (h+1+1/2)*max (R*t/2-q*1) 0 := by
    have hc := mul_le_mul_of_nonneg_left hm (show 0 ≤ h+1+1/2 by positivity)
    linear_combination (43/90)*hl + (43/180)*he + hc
  have hg : 34/25 + 1/t ≤
      (R+1)*(h+1+1/2)/(2*q^2*(R+1+1))*max (R*t/2-q*1) 0 := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    have hb := mul_le_mul_of_nonneg_left ha (show 0 ≤ R+1 by positivity)
    have hc := mul_le_mul_of_nonneg_right hR (sq_nonneg q)
    have hd := mul_le_mul_of_nonneg_right hR (show 0 ≤ (1/t)*q^2 by positivity)
    rw [show 9/2/t = 9/2*(1/t) by ring] at hb
    linarith only [hb,hc,hd,sq_nonneg q, show 0 ≤ (1/t)*q^2 by positivity]
  have hb : 4*(R+1+1)/(3*(R+1)) ≤ 27/20 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hEq : h*1*(1+1)/(2*q*(q-1)) = h/(q*(q-1)) := by field_simp; ring
  dsimp only [roughBound]
  rw [hEq, sub_self, mul_zero, zero_div, mul_one]
  rw [show 1/(2*t) = 1/2*(1/t) by field_simp] at hfirst
  rw [show 1/(10*t) = 1/10*(1/t) by field_simp] at hsecond
  linarith only [hfirst, hsecond, hg, hb, show 0 ≤ 1/t by positivity]

theorem refined_twoR (t R q h : ℚ) (ht : 15 ≤ t) (hR : 225 ≤ R)
    (hq : 2 ≤ q) (hqr : 3*q ≤ R) (hh : 0 ≤ h)
    (hhi : h ≤ 23/4*q^2/(R*t)) (hq24 : h=0 ∨ 24 ≤ q) :
    0 < roughBound R q h (2*R) (R*t/2) := by
  obtain ⟨hfirst,_⟩ := outer_losses t R q h ht hR hq hqr hhi
  have hR0 : 0 < R := by linarith
  have ht0 : 0 < t := by linarith
  have hq0 : 0 < q := by linarith
  have hq1 : 0 < q-1 := by linarith
  have hmain : R ≤ 2*R*(2*R-1)/(R+1+2*R) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  have ha : (1-3*q/R)*h*(2*R)/q ≤ R/15 := by
    have hu : 1/(2*t) ≤ 1/30 := by rw [div_le_iff₀ (by positivity)]; linarith
    linear_combination (2*R)*(hfirst.trans hu)
  have hb : h*(2*R)*(2*R+1)/(2*q*(q-1)) ≤ 17*R/20 := by
    rcases hq24 with hz | h24
    · rw [hz]
      simp
      positivity
    have hu : h ≤ 6*q*(q-1)/(R*t) := by
      apply hhi.trans
      apply div_le_div_of_nonneg_right _ (by positivity)
      linear_combination q/4*h24
    calc
      _ ≤ (6*q*(q-1)/(R*t))*(2*R)*(2*R+1)/(2*q*(q-1)) := by gcongr
      _ = 6*(2*R+1)/t := by field_simp
      _ ≤ 17*R/20 := by
        rw [div_le_iff₀ (by positivity)]
        nlinarith
  have hc : 4*(R+1+2*R)/(3*(R+1)) ≤ 4 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hd : 0 ≤ (R+1)*(h+2*R+1/2)/(2*q^2*(R+1+2*R))*max (R*t/2-q*(2*R)) 0 :=
    mul_nonneg (by positivity) (le_max_right _ _)
  dsimp only [roughBound]
  linarith only [ha,hb,hc,hd,hmain,hR]

end DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KLocal
