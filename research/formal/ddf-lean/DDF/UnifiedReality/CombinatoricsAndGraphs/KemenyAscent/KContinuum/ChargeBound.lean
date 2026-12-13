import DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KContinuum.GapDefinitions

namespace DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KContinuum

open DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KLocal

set_option maxHeartbeats 6000000
set_option maxRecDepth 4096

theorem gapPoly_eq (R q K j : ℚ) (g : Gap)
    (hQ : 0 < R+1) (hq : 0 < q) (hr : 1 < g.r) (hy : 1 < g.h) :
    let e := j+K-g.h-1
    let S := g.p + g.r*gapPos g + tri g.r + K*e
    gapPoly (R+1) q g.h g.r K e g.p 1 =
      5*q*g.r*(g.r-1)*(g.h-1)*g.h*(g.h+1) *
      (gapCorrection S j g - charge (R+1) (j+K) K (strongRate R q j) g) := by
  have hy1 : 0 < g.h-1 := by linarith
  have hr1 : 0 < g.r-1 := by linarith
  have hr0 : 0 < g.r := by linarith
  have hy0 : 0 < g.h := by linarith
  dsimp only [gapPoly, charge, strongRate, gapCorrection, missing, gapPos, zeroTerm, tri]
  rw [sub_add_cancel]
  field_simp
  ring

private theorem endpoint_to_interval (Q q y r K e P a b : ℚ)
    (hl : a ≤ P) (hu : P ≤ b)
    (ha : 0 ≤ gapPoly Q q y r K e a 1)
    (hb : 0 ≤ gapPoly Q q y r K e b 1) :
    0 ≤ gapPoly Q q y r K e P 1 := by
  rcases (hl.trans hu).eq_or_lt with h|h
  · rwa [show P = a by linarith]
  have hi : (b-a)*gapPoly Q q y r K e P 1 =
      (b-P)*gapPoly Q q y r K e a 1 + (P-a)*gapPoly Q q y r K e b 1 := by
    dsimp only [gapPoly]
    ring
  apply nonneg_of_mul_nonneg_right _ (sub_pos.mpr h)
  rw [hi]
  exact add_nonneg (mul_nonneg (sub_nonneg.mpr hu) ha) (mul_nonneg (sub_nonneg.mpr hl) hb)

def TrialBounds : Prop :=
  ∀ x w c u v e : ℚ, 0 ≤ x → 0 ≤ w → 0 ≤ c → 0 ≤ u → 0 ≤ v → 0 ≤ e →
    ∀ z : ℚ, z = 1 ∨ z = 2 →
    0 ≤ trial x w c u v e z 0 ∧ 0 ≤ trial x w c u v e z 1

theorem gapPoly_nonneg_of_trials (ht : TrialBounds) (Q q y r K e P : ℚ)
    (hK : 2 ≤ K) (hq : 2*K-q = 1 ∨ 2*K-q = 2)
    (hr : K ≤ r) (hrq : r ≤ q) (hQ : q+2 ≤ Q) (hQ' : Q ≤ 3*q+1)
    (hy : Q ≤ y) (he : 0 ≤ e)
    (hp : tri (Q-r-1) ≤ P) (hp' : P ≤ tri (Q-r-1)+(y-Q)*(q-r)) :
    0 ≤ gapPoly Q q y r K e P 1 := by
  let u := (3*q+1-Q)/(2*q-1)
  let v := (Q-q-2)/(2*q-1)
  have hd : 0 < 2*q-1 := by linarith
  have hd0 : 2*q-1 ≠ 0 := hd.ne'
  have hu : 0 ≤ u := div_nonneg (by linarith) hd.le
  have hv : 0 ≤ v := div_nonneg (by linarith) hd.le
  have hsum : u+v = 1 := by
    unfold u v
    rw [← add_div, div_eq_iff hd0]
    ring
  have hcomb : (q+2)*u + (3*q+1)*v = Q := by
    unfold u v
    rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, div_eq_iff hd0]
    ring
  have h := ht (r-K) (q-r) (y-Q) u v e (by linarith) (by linarith) (by linarith)
    hu hv he (2*K-q) hq
  dsimp only [trial] at h
  rw [show r-K+(q-r)+(2*K-q) = K by ring, show K+(r-K) = r by ring,
      show r+(q-r) = q by ring, hsum, hcomb] at h
  simp only [mul_one,one_pow,zero_mul,add_zero,one_mul,
    show Q+(y-Q) = y by ring,
    show (Q-r)*(Q-(r+1))/2 = tri (Q-r-1) by unfold tri; ring] at h
  exact endpoint_to_interval Q q y r K e P _ _ hp hp' h.1 h.2

theorem gap_charge_of_trials (ht : TrialBounds) (R q K j S : ℚ) (g : Gap)
    (hK : 2 ≤ K) (hq : 2*K-q = 1 ∨ 2*K-q = 2)
    (hr : K ≤ g.r) (hrq : g.r ≤ q) (hR : q+1 ≤ R) (hR' : R ≤ 3*q)
    (hy : R+1 ≤ g.h) (he : g.h+1 ≤ j+K)
    (hp : tri (R+1-g.r-1) ≤ g.p)
    (hp' : g.p ≤ tri (R+1-g.r-1)+(g.h-(R+1))*(q-g.r))
    (hs : g.p + g.r*gapPos g + tri g.r + K*(j+K-g.h-1) ≤ S) :
    charge (R+1) (j+K) K (strongRate R q j) g ≤ gapCorrection S j g := by
  have hq0 : 0 < q := by linarith
  have hQ : 0 < R+1 := by linarith
  have hr0 : 0 < g.r := by linarith
  have hy0 : 0 < g.h := by linarith
  have hr1 : 0 < g.r-1 := by linarith
  have hy1 : 0 < g.h-1 := by linarith
  have hj : 0 < j := by linarith
  have hrp : 0 < R+1-g.r-1 := by linarith
  have hpp : 0 ≤ g.p := le_trans (by unfold tri; positivity) hp
  let S₀ := g.p + g.r*gapPos g + tri g.r + K*(j+K-g.h-1)
  have hk := gapPoly_nonneg_of_trials ht (R+1) q g.h g.r K (j+K-g.h-1) g.p
    hK hq hr hrq (by linarith) (by linarith) hy (by linarith) hp hp'
  rw [gapPoly_eq R q K j g hQ hq0 (by linarith) (by linarith)] at hk
  have hbase : charge (R+1) (j+K) K (strongRate R q j) g ≤ gapCorrection S₀ j g :=
    sub_nonneg.mp (nonneg_of_mul_nonneg_right hk (by positivity))
  have hcmp : 1/(g.r*g.h*(g.h+1)) ≤ 1/((g.r-1)*(g.h-1)*g.h) := by
    gcongr <;> linarith
  have hsl : 0 ≤ correctionSlope j g :=
    add_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hcmp)) (by positivity)
  have ha := correction_affine S₀ j (S-S₀) g
  rw [show S₀+(S-S₀) = S by ring] at ha
  exact hbase.trans (sub_nonneg.mp (ha.symm ▸ mul_nonneg (sub_nonneg.mpr hs) hsl))

end DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KContinuum




