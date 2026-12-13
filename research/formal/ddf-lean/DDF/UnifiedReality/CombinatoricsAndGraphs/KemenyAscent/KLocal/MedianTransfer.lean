import DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KLocal.MedianScalar
import DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KLocal.Ascent

/-!
# Separating the two contributions to excess volume

The first zero contributes at the actual packed sum. The derivative
for all later contributions can be bounded independently of that sum.
-/

namespace DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KLocal

open DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KContinuum

set_option maxHeartbeats 4000000

theorem gap_slope_nonneg (j : ℚ) (g : Gap)
    (hj : 0 < j) (hp : 0 ≤ g.p) (hr : 1 < g.r) (hy : 1 < g.h) :
    0 ≤ correctionSlope j g := by
  have hr0 : 0 < g.r := by linarith
  have hr1 : 0 < g.r-1 := by linarith
  have hy0 : 0 < g.h := by linarith
  have hy1 : 0 < g.h-1 := by linarith
  have ha : 1/(g.r*g.h*(g.h+1)) ≤ 1/((g.r-1)*(g.h-1)*g.h) := by
    gcongr <;> linarith
  exact add_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr ha)) (by positivity)

theorem med_front_nonneg (R q K G : ℚ)
    (hK : 2 ≤ K) (hq : K ≤ q) (hr : q+1 ≤ R) (hu : R ≤ 3*q) (hG : 1 ≤ G) :
    0 ≤ medFront R q K G := by
  have hq0 : 0 < q := by linarith
  have hR0 : 0 < R := by linarith
  have hd : 0 < R-q := by linarith
  have hj : 0 < R+1+G-K := by linarith
  have hz := gap_slope_nonneg _ (medFirst R q) hj (by dsimp only [medFirst,tri]; positivity)
    (by dsimp only [medFirst]; linarith) (by dsimp only [medFirst]; linarith)
  have hc : 0 < 5*q-R-2 := by linarith
  exact add_nonneg (by dsimp only [medCredit]; positivity) hz

theorem med_main_affine (R q K G L U : ℚ) :
    medMain R q K G U = medMain R q K G L + medFront R q K G*(U-L) := by
  have hc := correction_affine (tri R+L) (R+1+G-K) (U-L) (medFirst R q)
  rw [show tri R+L+(U-L) = tri R+U by ring] at hc
  dsimp only [medMain,medFront]
  linear_combination hc

theorem med_slopes (R q K j P S : ℚ) (gs : List Gap) (hs : Admissible R q K j P S gs) :
    0 ≤ pairSlope R q K j P gs ∧
      medBack R q K gs.length ≤ j*pairSlope R q K j P gs := by
  have hK := hs.hK
  have hq : 2*(K-1) ≤ q := by rcases hs.hq with h|h <;> linarith
  have hR := hs.hR
  have hj := hs.hj
  have hG : (1 : ℚ) ≤ gs.length := by exact_mod_cast hs.hpos
  have hq0 : 0 < q := by linarith
  have hR0 : 0 < R := by linarith
  have hk1 : 0 < K-1 := by linarith
  have hj0 : 0 < j := by linarith
  have hu : 0 < j+K-1 := by linarith
  have hh : 0 < j+K := by linarith
  have hg : ∀ (n : ℕ) (g : Gap), gs[n]? = some g →
      0 ≤ g.p ∧ 1 < g.r ∧ g.r ≤ q ∧ g.h = R+1+n := by
    intro n g hn
    have h := hs.earlier n g hn
    have ht : 0 < R+1-g.r-1 := by linarith [h.high]
    exact ⟨le_trans (by unfold tri; positivity) h.massLow, by linarith [h.low], h.high, h.height⟩
  refine ⟨le_trans (by positivity) (median_slope _ _ _ _ _ _ hK hq hR hs.hpos hj hs.hP hg), ?_⟩
  have hc := slope_sum_lower _ q j gs (by linarith) hq0 hj0 hg
  rw [← hj] at hc
  have hp : (R-K)*(R-K+1)/((K-1)*(j+K-1)*(j+K)) ≤
      2*P/((K-1)*(j+K-1)*(j+K)) := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    have hm := hs.hP
    unfold tri at hm
    linarith
  dsimp only [medBack,pairSlope]
  rw [← hj, add_sub_cancel_right, mul_sub j, mul_div_cancel₀ _ hj0.ne']
  linear_combination hc + hp

private theorem mix_min (f b z L U D d : ℚ) (hf : 0 ≤ f) (hz : 0 ≤ z)
    (hb : b ≤ z) (hl : L ≤ U) (hu : U ≤ D) (hd : d ≤ D) :
    min f b * max (d-L) 0 ≤ f*(U-L) + z*(D-U) := by
  rcases le_total (min f b) 0 with hn|hn
  · exact le_trans (mul_nonpos_of_nonpos_of_nonneg hn (le_max_right _ _))
      (add_nonneg (mul_nonneg hf (sub_nonneg.mpr hl)) (mul_nonneg hz (sub_nonneg.mpr hu)))
  calc
    _ ≤ min f b * (D-L) := mul_le_mul_of_nonneg_left
      (max_le (by linarith) (by linarith)) hn
    _ = min f b * (U-L) + min f b * (D-U) := by ring
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right (min_le_left _ _) (sub_nonneg.mpr hl))
        (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans hb) (sub_nonneg.mpr hu))

theorem med_transfer (R q K j P S U d Z : ℚ) (gs : List Gap)
    (hs : Admissible R q K j P S gs) (hu : R ≤ 3*q)
    (hlo : medMin q K gs.length ≤ U) (hhi : tri R+U ≤ S) (hd : d ≤ S-tri R)
    (hp : medMain R q K gs.length U + Z ≤ j*pairTest R q K j P (tri R+U) gs) :
    medBound R q K gs.length d + Z ≤ j*pairTest R q K j P S gs := by
  have hK := hs.hK
  have hq : K ≤ q := by rcases hs.hq with h|h <;> linarith
  have hG : (1 : ℚ) ≤ gs.length := by exact_mod_cast hs.hpos
  have hj : 0 < j := by linarith [hs.hj,hs.hR]
  obtain ⟨hn,hb⟩ := med_slopes R q K j P S gs hs
  have hm := mix_min _ _ (j*pairSlope R q K j P gs) (medMin q K gs.length) U (S-tri R) d
    (med_front_nonneg R q K gs.length hK hq hs.hR hu hG) (mul_nonneg hj.le hn)
    hb hlo (by linarith) hd
  have ha := pair_affine R q K j P (tri R+U) (S-tri R-U) gs
  rw [show tri R+U+(S-tri R-U) = S by ring] at ha
  rw [med_main_affine R q K gs.length (medMin q K gs.length) U] at hp
  dsimp only [medBound]
  linear_combination hp + hm - j*ha

end DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KLocal
