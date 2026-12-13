import DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KContinuum.GapDefinitions

/-!
# The excess needed for median ascent

The first inequality separates the purely algebraic part of the estimate
from the positional argument. The last lemma reduces the budget to the
coarse lower bound on total excess forced by deleting the initial run end.
-/

namespace DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KContinuum

open DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KLocal

set_option maxHeartbeats 3500000

theorem gain_from_packed (R q K j S d M Z : ℚ)
    (hq : 0 < q) (hR : 0 < R) (hj : 0 < j)
    (hs : S = tri (j+K-1)-M)
    (hb : j*(3/2-K/((j+K)*(j+K-1))) +
        strongRate R q j * excess (R+1) (j+K) M ≤ Z) :
    (S+d-tri R)*(5*q-R-2)/(5*q*(R+1)*(R+2)) - K/((j+K)*(j+K-1)) -
      (R+q+2)/((R+1)*(R+2)) ≤
      Z/j - firstThreshold R q S + d*(4/5-(R-q+2)/(R+2))/(q*(R+1)) := by
  have hbound := (le_div_iff₀ hj).mpr (show
    (3/2-K/((j+K)*(j+K-1)) + 4*(S-tri R)/(5*q*(R+1))) * j ≤ Z by
        refine le_trans (le_of_eq ?_) hb
        rw [hs]
        unfold strongRate excess
        rw [add_sub_cancel_right]
        ring)
  have hterm :
      (S+d-tri R)*(5*q-R-2)/(5*q*(R+1)*(R+2)) - (R+q+2)/((R+1)*(R+2)) +
      firstThreshold R q S - d*(4/5-(R-q+2)/(R+2))/(q*(R+1)) =
      3/2 + 4*(S-tri R)/(5*q*(R+1)) := by
    unfold firstThreshold
    field_simp
    ring
  linarith only [hterm,hbound]

theorem positive_from_budget (R q K j S : ℚ) (hR : 0 < R) (hq : 0 < q)
    (hK : 0 ≤ K) (hlen : R+2 ≤ j+K)
    (hb : 5*q*(K+R+q+2) < (S-tri R)*(5*q-R-2)) :
    0 < (S-tri R)*(5*q-R-2)/(5*q*(R+1)*(R+2)) - K/((j+K)*(j+K-1)) -
      (R+q+2)/((R+1)*(R+2)) := by
  have hh : 0 < j+K := by linarith
  have hh1 : 0 < j+K-1 := by linarith
  have h₁ : K/((j+K)*(j+K-1)) ≤ K/((R+1)*(R+2)) := by
    rw [mul_comm (R+1)]
    gcongr
    linarith
  have h₂ : K/((R+1)*(R+2)) + (R+q+2)/((R+1)*(R+2)) <
      (S-tri R)*(5*q-R-2)/(5*q*(R+1)*(R+2)) := by
    rw [← add_div, show 5*q*(R+1)*(R+2) = 5*q*((R+1)*(R+2)) by ring,
        ← div_div _ (5*q) ((R+1)*(R+2))]
    exact (div_lt_div_iff_of_pos_right (by positivity)).mpr (by
      rw [lt_div_iff₀ (by positivity)]
      linarith only [hb])
  linarith

/-- A sufficient polynomial budget for every admissible median rank when
the order of the one positions is at least 66. -/
theorem budget_large (R q K D : ℚ) (hR : 66 ≤ R) (hu : R ≤ 3*q)
    (hr : q+1 ≤ R) (hk : 2*K ≤ q+2)
    (hd : 0 ≤ D) (he : R^3 < 4*D^2) :
    5*q*(K+R+q+2) < D*(5*q-R-2) := by
  have hq : 0 < q := by linarith
  have hD : 81*R < 20*D := by
    by_contra! hn
    have hs := mul_self_le_mul_self (by positivity : 0 ≤ 20*D) hn
    have hh := mul_le_mul_of_nonneg_right hR (sq_nonneg R)
    nlinarith only [hs,he,hh,sq_nonneg R]
  have h₁ := mul_nonneg (show 0 ≤ R by linarith) (show 0 ≤ 4*R-262 by linarith)
  have h₂ := mul_nonneg (show 0 ≤ q-R/3 by linarith)
    (show 0 ≤ 255*R-150*q-300 by linarith)
  have h₃ := mul_lt_mul_of_pos_right hD (show 0 < 5*q-R-2 by linarith)
  have h₄ := mul_le_mul_of_nonneg_left hk hq.le
  linarith only [h₁,h₂,h₃,h₄]

end DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KContinuum


