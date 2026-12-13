import DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KContinuum.PackedBound
import DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KLocal.Median

/-!
# Sufficient conditions for a positive median comparison

The packed bound controls the excess accumulated before the target one.
The lower bound on the slope of the comparison controls the remaining
excess. The same coefficient 1/16 works for both parts.
-/

namespace DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KContinuum

open DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KLocal

set_option maxHeartbeats 4000000

def rate (R q j : ℚ) : ℚ :=
  j * ((R-q+2)/(R+2) + 1/16) / (q*(R+1))

private theorem combine (R q K j S d M Z : ℚ)
    (hq : 0 < q) (hR : 0 < R) (hj : 0 < j)
    (hs : S = tri (j+K-1)-M)
    (hb : j*(3/2-K/((j+K)*(j+K-1))) +
        rate R q j * excess (R+1) (j+K) M ≤ Z) :
    (S+d-tri R)/(16*q*(R+1)) - K/((j+K)*(j+K-1)) -
      (R+q+2)/((R+1)*(R+2)) ≤ Z/j - firstThreshold R q S + d/(16*q*(R+1)) := by
  have hbound := (le_div_iff₀ hj).mpr (show
    (3/2-K/((j+K)*(j+K-1)) + ((R-q+2)/(R+2)+1/16) *
      (S-tri R)/(q*(R+1))) * j ≤ Z by
        refine le_trans (le_of_eq ?_) hb
        rw [hs]
        unfold rate excess
        rw [add_sub_cancel_right]
        ring)
  have hterm :
      (S+d-tri R)/(16*q*(R+1)) - (R+q+2)/((R+1)*(R+2)) +
      firstThreshold R q S - d/(16*q*(R+1)) =
      3/2 + ((R-q+2)/(R+2)+1/16)*(S-tri R)/(q*(R+1)) := by
    unfold firstThreshold
    field_simp
    ring
  linarith only [hterm,hbound]

/-- The local sufficient condition refers to the gaps strictly before the
chosen one. The volume here assumes a packed suffix. -/
def LocalBounds (R q K j : ℚ) (gs : List Gap) : Prop :=
  ∀ (n : ℕ) (g : Gap), gs[n]? = some g →
    g.h = R+1+n ∧ missing g = ((gs.take n).map gapPos).sum ∧
    0 ≤ g.p ∧ 1 < g.r ∧ g.r ≤ q ∧
    g.r*(g.h-(R+1)) ≤ excess (R+1) g.h (missing g) ∧
    charge (R+1) (j+K) K (rate R q j) g ≤
      gapCorrection (tri (j+K-1)-(gs.map gapPos).sum) j g

theorem median_lower_bound (R q K j P S : ℚ) (gs : List Gap)
    (hK : 2 ≤ K) (hq : 2*(K-1) ≤ q) (hR : q+1 ≤ R)
    (hpos : 1 ≤ gs.length) (hj : j+K = R+1+gs.length)
    (hP : tri (R-K) ≤ P) (hpref : P = tri (j-1) - (gs.map gapPos).sum)
    (hvol : tri (j+K-1)-(gs.map gapPos).sum ≤ S)
    (hg : LocalBounds R q K j gs) :
    (S-tri R)/(16*q*(R+1)) - K/((j+K)*(j+K-1)) -
      (R+q+2)/((R+1)*(R+2)) ≤ pairTest R q K j P S gs := by
  have hq0 : 0 < q := by linarith
  have hR0 : 0 < R := by linarith
  have hG : 1 ≤ (gs.length : ℚ) := by exact_mod_cast hpos
  have hj0 : 0 < j := by linarith
  have hC : 0 ≤ rate R q j := by
    have ha : 0 < R-q+2 := by linarith
    unfold rate
    positivity
  have hb := packed_bound (R+1) (j+K) K (rate R q j) gs
    (by linarith) (by linarith) hC hj.symm (by
      intro n g hn
      obtain ⟨hy,hm,_,_,_,he,hc⟩ := hg n g hn
      exact ⟨hy,hm,by rw [hy]; linarith [Nat.cast_nonneg (α := ℚ) n],he,
        by rw [add_sub_cancel_right]; exact hc⟩)
  dsimp only at hb
  rw [add_sub_cancel_right, ← hpref] at hb
  set S₀ := tri (j+K-1)-(gs.map gapPos).sum
  have hi := median_gain R q K j P S₀ (S-S₀) gs hK hq hR hpos hj hP
    (by
      intro n g hn
      obtain ⟨hy,_,hp,hr,hu,_⟩ := hg n g hn
      exact ⟨hp,hr,hu,hy⟩) (sub_nonneg.mpr hvol)
  have hc := combine R q K j S₀ (S-S₀) _ _ hq0 hR0 hj0 rfl hb
  rw [show S₀+(S-S₀) = S by ring] at hc hi
  exact hc.trans hi

/-- The excess threshold 40q is sufficient even after replacing both
finite-order error terms by their uniform bounds. -/
theorem median_positive (R q K j P S : ℚ) (gs : List Gap)
    (hK : 2 ≤ K) (hq : 2*(K-1) ≤ q) (hR : q+1 ≤ R)
    (hpos : 1 ≤ gs.length) (hj : j+K = R+1+gs.length)
    (hP : tri (R-K) ≤ P) (hpref : P = tri (j-1) - (gs.map gapPos).sum)
    (hvol : tri (j+K-1)-(gs.map gapPos).sum ≤ S)
    (hg : LocalBounds R q K j gs) (he : 40*q < S-tri R) :
    0 < pairTest R q K j P S gs := by
  have hG : 1 ≤ (gs.length : ℚ) := by exact_mod_cast hpos
  have hq0 : 0 < q := by linarith
  have hR0 : 0 < R := by linarith
  have hu : 0 < j+K-1 := by linarith
  have hv : 0 < j+K := by linarith
  have h₁ : K/((j+K)*(j+K-1)) ≤ 1/(2*(R+1)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    rw [show K*(2*(R+1)) = (2*K)*(R+1) by ring]
    exact mul_le_mul (by linarith) (by linarith) (by positivity) hv.le
  have h₂ : (R+q+2)/((R+1)*(R+2)) ≤ 2/(R+1) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have ha : 0 ≤ 3*(R+1) := by positivity
    linear_combination (R+1)*hR + ha
  have h₃ : 5/(2*(R+1)) < (S-tri R)/(16*q*(R+1)) := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    linear_combination 2*(R+1)*he
  apply lt_of_lt_of_le _ (median_lower_bound R q K j P S gs hK hq hR hpos hj hP hpref hvol hg)
  linarith only [h₁,h₂,h₃,show 1/(2*(R+1))+2/(R+1) = 5/(2*(R+1)) by field_simp; ring]

end DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KContinuum



