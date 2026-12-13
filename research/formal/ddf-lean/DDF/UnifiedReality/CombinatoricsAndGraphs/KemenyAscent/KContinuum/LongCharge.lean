import DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KContinuum.LongDefinitions

/-!
# Passing from the two prefix endpoints to a general earlier gap

After the suffix is packed, the residue is affine in the prefix sum.
Increasing the suffix sum can only improve this local inequality.
-/

namespace DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KContinuum

open DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KLocal

set_option maxHeartbeats 15000000
set_option maxRecDepth 8192

private theorem long_interval (Q q y r K e P a b : ℚ)
    (hl : a ≤ P) (hu : P ≤ b)
    (ha : 0 ≤ longPoly Q q y r K e a)
    (hb : 0 ≤ longPoly Q q y r K e b) :
    0 ≤ longPoly Q q y r K e P := by
  rcases (hl.trans hu).eq_or_lt with h|h
  · rwa [show P = a by linarith]
  have hi : (b-a)*gapPoly Q q y r K e P 1 =
      (b-P)*gapPoly Q q y r K e a 1 + (P-a)*gapPoly Q q y r K e b 1 := by
    dsimp only [gapPoly]
    ring
  have he : (b-a)*longPoly Q q y r K e P =
      (b-P)*longPoly Q q y r K e a + (P-a)*longPoly Q q y r K e b := by
    dsimp only [longPoly]
    linear_combination (Q+1)*(q-1)*hi
  apply nonneg_of_mul_nonneg_right _ (sub_pos.mpr h)
  rw [he]
  exact add_nonneg (mul_nonneg (sub_nonneg.mpr hu) ha) (mul_nonneg (sub_nonneg.mpr hl) hb)

theorem longPoly_nonneg_of_trials (ht : LongTrials) (Q q y r K e P : ℚ)
    (hq : q ≤ 2*K-2) (hr : K ≤ r) (hrq : r ≤ q)
    (hQ : 3*q+1 ≤ Q) (hy : Q ≤ y) (he : 0 ≤ e)
    (hp : tri (Q-r-1) ≤ P) (hp' : P ≤ tri (Q-r-1)+(y-Q)*(q-r)) :
    0 ≤ longPoly Q q y r K e P := by
  have h := ht (2*K-2-q) (r-K) (q-r) (Q-(3*q+1)) (y-Q) e
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) he
  dsimp only [longTrial] at h
  rw [show 2*K-2-q+(r-K)+(q-r)+2 = K by ring, show K+(r-K) = r by ring,
      show r+(q-r) = q by ring, show 3*q+1+(Q-(3*q+1)) = Q by ring,
      show Q+(y-Q) = y by ring] at h
  simp only [zero_mul,add_zero,one_mul] at h
  exact long_interval Q q y r K e P _ _ hp hp' h.1 h.2

private theorem charge_difference (Q H K C D : ℚ) (g : Gap) :
    charge Q H K C g = charge Q H K D g +
      (C-D)*Q*H*g.r/(g.h*(g.h+1)) := by
  unfold charge
  ring

private theorem longPoly_eq (R q K j : ℚ) (g : Gap)
    (hQ : 0 < R+1) (hq : 1 < q) (hr : 1 < g.r) (hy : 1 < g.h) :
    let Q := R+1
    let H := j+K
    let y := g.h
    let h := q-K
    let c := y-Q
    let e := H-y-1
    let C := j*(Q-q+1)/(q*Q*(Q+1))
    let S₀ := g.p + g.r*gapPos g + tri g.r + K*e
    longPoly Q q y g.r K e g.p =
      5*q*(q-1)*(Q+1)*g.r*(g.r-1)*(y-1) *
        (y*(y+1)*(gapCorrection S₀ j g - charge Q H K C g) -
          (Q*(5*e-c)/2-(Q-4*q)*H*h/q-Q*y*h*(e+1)/(q*(q-1)))) := by
  have hq0 : 0 < q := by linarith
  have hq1 : 0 < q-1 := by linarith
  have hy0 : 0 < g.h := by linarith
  have hq2 : 0 < R+1+1 := by linarith
  dsimp only [longPoly]
  rw [show g.h+1+(j+K-g.h-1) = j+K by ring, add_sub_cancel_right,
    gapPoly_eq R q K j g hQ hq0 hr hy,
    charge_difference (R+1) (j+K) K (strongRate R q j)
      (j*(R+1-q+1)/(q*(R+1)*(R+1+1))) g]
  unfold strongRate
  field_simp
  ring

theorem long_gap_charge_of_trials (ht : LongTrials) (R q K j S : ℚ) (g : Gap)
    (hK : 2 ≤ K) (hq : q ≤ 2*K-2) (hr : K ≤ g.r) (hrq : g.r ≤ q)
    (hR : 3*q ≤ R) (hy : R+1 ≤ g.h) (he : g.h+1 ≤ j+K)
    (hp : tri (R+1-g.r-1) ≤ g.p)
    (hp' : g.p ≤ tri (R+1-g.r-1)+(g.h-(R+1))*(q-g.r))
    (hs : g.p + g.r*gapPos g + tri g.r + K*(j+K-g.h-1) ≤ S) :
    let Q := R+1
    let H := j+K
    let y := g.h
    let h := q-K
    let c := y-Q
    let e := H-y-1
    let C := j*(Q-q+1)/(q*Q*(Q+1))
    Q*(5*e-c)/2-(Q-4*q)*H*h/q-Q*y*h*(e+1)/(q*(q-1)) ≤
      y*(y+1)*(gapCorrection S j g - charge Q H K C g) := by
  have hq0 : 0 < q := by linarith
  have hq1 : 0 < q-1 := by linarith
  have hQ : 0 < R+1 := by linarith
  have hr0 : 0 < g.r := by linarith
  have hy0 : 0 < g.h := by linarith
  have hr1 : 0 < g.r-1 := by linarith
  have hy1 : 0 < g.h-1 := by linarith
  have hj : 0 < j := by linarith
  have hrp : 0 < R+1-g.r-1 := by linarith
  have hpp : 0 ≤ g.p := le_trans (by unfold tri; positivity) hp
  let S₀ := g.p + g.r*gapPos g + tri g.r + K*(j+K-g.h-1)
  have hk := longPoly_nonneg_of_trials ht (R+1) q g.h g.r K (j+K-g.h-1) g.p
    hq hr hrq (by linarith) hy (by linarith) hp hp'
  rw [longPoly_eq R q K j g hQ (by linarith) (by linarith) (by linarith)] at hk
  have hbase := sub_nonneg.mp (nonneg_of_mul_nonneg_right hk (by positivity))
  have hcmp : 1/(g.r*g.h*(g.h+1)) ≤ 1/((g.r-1)*(g.h-1)*g.h) := by
    gcongr <;> linarith
  have hsl : 0 ≤ correctionSlope j g :=
    add_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hcmp)) (by positivity)
  have ha := correction_affine S₀ j (S-S₀) g
  rw [show S₀+(S-S₀) = S by ring] at ha
  have hmono : gapCorrection S₀ j g ≤ gapCorrection S j g :=
    sub_nonneg.mp (ha.symm ▸ mul_nonneg (sub_nonneg.mpr hs) hsl)
  exact hbase.trans (mul_le_mul_of_nonneg_left (sub_le_sub hmono (le_refl _)) (by positivity))

end DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KContinuum

