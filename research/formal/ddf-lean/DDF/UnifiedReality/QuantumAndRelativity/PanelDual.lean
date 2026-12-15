module
public import DDF.UnifiedReality.QuantumAndRelativity.PanelFourBit

/-!
# A compression certificate for calibrated detectors

K is synthesis from the invisible coefficients and C is orthogonal
compression off the target rays. The dual table y prices a positive
compressed difference. Both its leakage and the inverse residual are
allowed to be nonzero. The certificate applies to general real inner
product spaces. The finite measurement instance is checked separately.
-/

@[expose] public section
set_option autoImplicit false
namespace DDF.UnifiedReality.QuantumAndRelativity.PanelRows
open scoped InnerProductSpace
noncomputable section
namespace DualCertificate

variable {E V : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]

structure Split (E V : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] where
  K : V →ₗᵢ[ℝ] E
  read : E →ₗ[ℝ] V
  C : E →ₗ[ℝ] E
  dual : ∀ z x, ⟪z,K x⟫_ℝ = ⟪read z,x⟫_ℝ
  symmetric : ∀ z w, ⟪z,C w⟫_ℝ = ⟪C z,w⟫_ℝ
  fixed : ∀ z, C (C z) = C z
  contract : ∀ z, ‖C z‖ ≤ ‖z‖

variable (s : Split E V) (x : V) (l y u : E)
  {a b c e : ℝ}

def gram : V →ₗ[ℝ] V := s.read.comp (s.C.comp s.K.toLinearMap)

theorem energy : ⟪gram s x,x⟫_ℝ = ‖s.C (s.K x)‖^2 := by
  change ⟪s.read (s.C (s.K x)),x⟫_ℝ = _
  rw [← s.dual,← real_inner_self_eq_norm_sq, s.symmetric (s.C (s.K x)) (s.K x),s.fixed]

theorem inverse_energy (hb : 0 ≤ b) (z : V) (inv : gram s z = x)
    (size : ‖z‖ ≤ b^2*‖x‖) : ‖x‖^2 ≤ b^2 * ⟪gram s x,x⟫_ℝ := by
  have h : ‖s.C (s.K z)‖^2 ≤ (b*‖x‖)^2 := by
    rw [← energy,inv,mul_pow]
    exact (real_inner_le_norm x z).trans
      ((mul_le_mul_of_nonneg_left size (norm_nonneg _)).trans (by exact le_of_eq (by ring)))
  have w := sq_le_sq.mp h
  rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (mul_nonneg hb (norm_nonneg _))] at w
  have j : ⟪s.C (s.K z),s.C (s.K x)⟫_ℝ = ‖x‖^2 := by
    rw [s.symmetric, s.fixed, s.dual]
    change ⟪gram s z,x⟫_ℝ = _
    rw [inv, real_inner_self_eq_norm_sq]
  have q := (real_inner_le_norm (s.C (s.K z)) (s.C (s.K x))).trans
    (mul_le_mul_of_nonneg_right w (norm_nonneg _))
  rw [j] at q
  rw [energy,← mul_pow]
  apply pow_le_pow_left₀ (norm_nonneg _)
  by_cases hz : x = 0
  · simp [hz]
  exact le_of_mul_le_mul_left (by linarith only [q]) (norm_pos_iff.mpr hz)

theorem bound (hb : 0 ≤ b)
    (lower : ‖x‖^2 ≤ b^2 * ⟪gram s x,x⟫_ℝ)
    (inCone : c*‖s.C (l+s.K x)‖ ≤ ⟪y,s.C (l+s.K x)⟫_ℝ)
    (off : s.C y = y) (centering : ⟪u,l⟫_ℝ = 0)
    (size : ‖y-u‖ ≤ a) (leak : ‖s.read y‖ ≤ e)
    (gap : b*e < c) :
    ‖s.K x‖ ≤ (b*(c+a)/(c-b*e))*‖l‖ := by
  have he := le_trans (norm_nonneg _) leak
  have hc : 0 ≤ c := (mul_nonneg hb he).trans gap.le
  rw [energy,mul_comm,← mul_pow] at lower
  have z := sq_le_sq.mp lower
  rw [abs_of_nonneg (norm_nonneg _),abs_of_nonneg (mul_nonneg (norm_nonneg _) hb)] at z
  have norm : ‖s.C (s.K x)‖ ≤ ‖s.C (l+s.K x)‖+‖l‖ := by
    simpa only [map_add,add_sub_cancel_left] using
      (norm_sub_le (s.C (l+s.K x)) (s.C l)).trans
        (add_le_add le_rfl (s.contract l))
  have h1 : ⟪y,l⟫_ℝ ≤ a*‖l‖ := by
    have h := (real_inner_le_norm (y-u) l).trans
      (mul_le_mul_of_nonneg_right size (norm_nonneg _))
    simpa [inner_sub_left,centering] using h
  have h2 := (real_inner_le_norm (s.read y) x).trans
    (mul_le_mul_of_nonneg_right leak (norm_nonneg _))
  rw [s.symmetric,off,inner_add_right,s.dual] at inCone
  have j := mul_le_mul_of_nonneg_left
    (z.trans (mul_le_mul_of_nonneg_right norm hb)) hc
  rw [s.K.norm_map,div_mul_eq_mul_div,le_div_iff₀ (sub_pos.mpr gap)]
  linarith only [j,mul_le_mul_of_nonneg_left (inCone.trans (add_le_add h1 h2)) hb]

theorem six_pairs (L X T δ : ℝ) (d : 0 ≤ δ) (m : 0 ≤ X)
    (low : L^2 ≤ 24*δ^2) (pointwise : T ≤ L+Real.sqrt 5/4*X)
    (high : X ≤ (6*(1/8+6)/(1/8-6*(1/100000)))*L) :
    T ≤ 850*δ := by
  have z : Real.sqrt 5 ≤ 56/25 := by
    rw [Real.sqrt_le_iff]
    norm_num
  have j : L ≤ 5*δ := by nlinarith [sq_nonneg δ]
  linarith only [d,j,pointwise,high,mul_le_mul_of_nonneg_right z m]

theorem four_pairs (L X T δ : ℝ) (d : 0 ≤ δ) (m : 0 ≤ X)
    (low : L^2 ≤ 16*δ^2) (pointwise : T ≤ L+Real.sqrt 7/4*X)
    (high : X ≤ (9*(1/160+9/8)/(1/160-9*(1/100000)))*L) :
    T ≤ 4500*δ := by
  have z : Real.sqrt 7 ≤ 8/3 := by
    rw [Real.sqrt_le_iff]
    norm_num
  have j : L ≤ 4*δ := by nlinarith
  linarith only [d,j,pointwise,high,mul_le_mul_of_nonneg_right z m]

end DualCertificate
end
end DDF.UnifiedReality.QuantumAndRelativity.PanelRows
end
