import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.LinearAlgebra.BilinearForm.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Raychaudhuri focusing in affine parameter

The scalar optical equation takes the Ricci contraction and the squared shear
and twist as data along a geodesic. In four spacetime dimensions the coefficient
of the expansion squared is one half for light rays and one third for unit
timelike geodesics. The comparison proof works for every positive coefficient.

A signed transverse scale gives a focal point a precise meaning in a scalar
Jacobi model. Inferring spacetime geodesic incompleteness additionally requires
global causal hypotheses that force a geodesic to remain free of focal points.
-/

namespace DDF.DeepReality.GeneralRelativityCausalStructure

noncomputable section

open Set Filter
open scoped Topology ContDiff

/-! ## Optical equation and convergence -/

/-- The squared shear and twist are scalar contractions on the transverse space.
The Ricci term is the contraction with the affine tangent twice. -/
structure OpticalTerms where
  shearSq : ℝ → ℝ
  twistSq : ℝ → ℝ
  ricci : ℝ → ℝ

/-- The affine Raychaudhuri equation, including the contribution of twist. -/
structure RaychaudhuriOn (c : ℝ) (θ : ℝ → ℝ) (terms : OpticalTerms) (a b : ℝ) : Prop where
  continuous : ContinuousOn θ (Icc a b)
  evolution : ∀ t ∈ Ioo a b, HasDerivAt θ
    (-c * θ t ^ 2 - terms.shearSq t + terms.twistSq t - terms.ricci t) t

/-- Endpoint continuity and the Riccati inequality in the open interval. -/
structure FocusingOn (c : ℝ) (θ : ℝ → ℝ) (a b : ℝ) : Prop where
  continuous : ContinuousOn θ (Icc a b)
  differentiable : ∀ t ∈ Ioo a b, DifferentiableAt ℝ θ t
  bound : ∀ t ∈ Ioo a b, deriv θ t ≤ -c * θ t ^ 2

/-- Nonnegative shear and Ricci convergence imply focusing for zero twist. -/
theorem RaychaudhuriOn.focusing {c a b : ℝ} {θ : ℝ → ℝ} {terms : OpticalTerms}
    (h : RaychaudhuriOn c θ terms a b)
    (hs : ∀ t ∈ Ioo a b, 0 ≤ terms.shearSq t)
    (hw : ∀ t ∈ Ioo a b, terms.twistSq t = 0)
    (hr : ∀ t ∈ Ioo a b, 0 ≤ terms.ricci t) : FocusingOn c θ a b where
  continuous := h.continuous
  differentiable t ht := (h.evolution t ht).differentiableAt
  bound t ht := by
    rw [(h.evolution t ht).deriv, hw t ht]
    linarith only [hs t ht, hr t ht]

/-! ## Reciprocal comparison -/

variable {c a b L : ℝ} {θ : ℝ → ℝ}

/-- The expansion can only decrease, even before its sign is known. -/
theorem FocusingOn.antitone (h : FocusingOn c θ a b) (hc : 0 ≤ c) :
    AntitoneOn θ (Icc a b) := by
  apply antitoneOn_of_deriv_nonpos (convex_Icc a b) h.continuous
  · rw [interior_Icc]
    exact fun t ht => (h.differentiable t ht).differentiableWithinAt
  · rw [interior_Icc]
    intro t ht
    exact (h.bound t ht).trans (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc) (sq_nonneg _))

theorem FocusingOn.negative (h : FocusingOn c θ a b) (hc : 0 ≤ c) (ha : θ a < 0)
    {t : ℝ} (ht : t ∈ Icc a b) : θ t < 0 :=
  (h.antitone hc (left_mem_Icc.mpr (ht.1.trans ht.2)) ht ht.1).trans_lt ha

/-- Differentiating the reciprocal divides by a strictly positive square. -/
theorem reciprocal_derivative_bound {t : ℝ} (hne : θ t ≠ 0)
    (hd : DifferentiableAt ℝ θ t) (hineq : deriv θ t ≤ -c * θ t ^ 2) :
    c ≤ deriv (fun s => (θ s)⁻¹) t := by
  change c ≤ deriv (θ⁻¹) t
  rw [(hd.hasDerivAt.inv hne).deriv]
  apply (le_div_iff₀ (sq_pos_of_ne_zero hne)).2
  linarith only [hineq]

/-- Integrated comparison between any two points of the closed segment. -/
theorem FocusingOn.reciprocal_comparison (h : FocusingOn c θ a b)
    (hne : ∀ t ∈ Icc a b, θ t ≠ 0) {x y : ℝ}
    (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) (hxy : x ≤ y) :
    c * (y - x) ≤ (θ y)⁻¹ - (θ x)⁻¹ := by
  apply (convex_Icc a b).mul_sub_le_image_sub_of_le_deriv
    (f := fun t => (θ t)⁻¹) (h.continuous.inv₀ hne) _ _ x hx y hy hxy
  · rw [interior_Icc]
    exact fun t ht => ((h.differentiable t ht).hasDerivAt.inv
      (hne t (Ioo_subset_Icc_self ht))).differentiableAt.differentiableWithinAt
  · rw [interior_Icc]
    exact fun t ht => reciprocal_derivative_bound (hne t (Ioo_subset_Icc_self ht))
      (h.differentiable t ht) (h.bound t ht)

/-- The strict endpoint estimate uses the finite, negative reciprocal at `b`. -/
theorem FocusingOn.length_lt (h : FocusingOn c θ a b) (hc : 0 < c)
    (hab : a ≤ b) (ha : θ a < 0) : b - a < 1 / (c * |θ a|) := by
  have hneg := fun t (ht : t ∈ Icc a b) => h.negative hc.le ha ht
  have hcomp := h.reciprocal_comparison (fun t ht => (hneg t ht).ne)
    (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab
  have hb := inv_lt_zero.mpr (hneg b (right_mem_Icc.mpr hab))
  have hstrict : c * (b - a) < -(θ a)⁻¹ := by linarith only [hcomp, hb]
  rw [← inv_neg, ← one_div] at hstrict
  rw [abs_of_neg ha]
  apply (lt_div_iff₀ (mul_pos hc (neg_pos.mpr ha))).2
  have hcleared := (lt_div_iff₀ (neg_pos.mpr ha)).mp hstrict
  linarith only [hcleared]

/-- Affine parameter starts at zero, with the initial datum named explicitly. -/
theorem finite_affine_parameter_focusing {θ₀ : ℝ} (h : FocusingOn c θ 0 L)
    (hc : 0 < c) (hL : 0 ≤ L) (hinit : θ 0 = θ₀) (h₀ : θ₀ < 0) :
    L < 1 / (c * |θ₀|) := by
  simpa only [sub_zero, hinit] using h.length_lt hc hL (hinit.trans_lt h₀)

theorem no_regular_continuation (hc : 0 < c) (h₀ : θ 0 < 0)
    (hL : 1 / (c * |θ 0|) ≤ L) : ¬ FocusingOn c θ 0 L := by
  have hT := one_div_pos.mpr (mul_pos hc (abs_pos.mpr h₀.ne))
  intro h
  exact (not_lt_of_ge hL)
    (finite_affine_parameter_focusing h hc (hT.le.trans hL) rfl h₀)

/-- A single initially contracting expansion cannot be regular on every finite
future segment if the focusing inequality persists. -/
theorem no_future_global_expansion (hc : 0 < c) (h₀ : θ 0 < 0) :
    ¬ ∀ L : ℝ, 0 ≤ L → FocusingOn c θ 0 L := by
  intro h
  exact no_regular_continuation hc h₀ (le_refl _) (h _ (by positivity))

/-- If the expansion survives on all shorter segments up to the comparison
time, its reciprocal is squeezed to zero from below at that time. -/
theorem blowup_at_comparison_time (hc : 0 < c) (h₀ : θ 0 < 0)
    (h : ∀ t ∈ Ico 0 (1 / (c * |θ 0|)), FocusingOn c θ 0 t) :
    Tendsto θ (𝓝[<] (1 / (c * |θ 0|))) atBot := by
  let T := 1 / (c * |θ 0|)
  have hT : 0 < T := one_div_pos.mpr (mul_pos hc (abs_pos.mpr h₀.ne))
  have hroot : c * T + (θ 0)⁻¹ = 0 := by
    dsimp [T]
    rw [abs_of_neg h₀]
    field_simp [hc.ne', h₀.ne]
    ring
  have bounds : ∀ᶠ t in 𝓝[<] T, c * t + (θ 0)⁻¹ ≤ (θ t)⁻¹ ∧ (θ t)⁻¹ < 0 := by
    filter_upwards [Ico_mem_nhdsLT hT] with t ht
    have hseg := h t ht
    have hn := fun x (hx : x ∈ Icc 0 t) => hseg.negative hc.le h₀ hx
    have he := right_mem_Icc.mpr ht.1
    have hcomp := hseg.reciprocal_comparison (fun x hx => (hn x hx).ne)
      (left_mem_Icc.mpr ht.1) he ht.1
    exact ⟨by linarith only [hcomp], inv_lt_zero.mpr (hn t he)⟩
  have hlin : ContinuousAt (fun t : ℝ => c * t + (θ 0)⁻¹) T := by fun_prop
  have hlim : Tendsto (fun t : ℝ => c * t + (θ 0)⁻¹) (𝓝[<] T) (𝓝 0) := by
    simpa only [hroot] using (hlin.continuousWithinAt (s := Iio T)).tendsto
  have hi : Tendsto (fun t => (θ t)⁻¹) (𝓝[<] T) (𝓝[<] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hlim.squeeze' tendsto_const_nhds
      (bounds.mono fun _ ht => ht.1) (bounds.mono fun _ ht => ht.2.le),
      bounds.mono fun _ ht => ht.2⟩
  simpa only [Function.comp_def, inv_inv] using tendsto_inv_nhdsLT_zero.comp hi

/-- Four-dimensional null congruence, with two transverse directions. -/
theorem null_focusing {terms : OpticalTerms} (h : RaychaudhuriOn (1 / 2) θ terms 0 L)
    (hs : ∀ t ∈ Ioo 0 L, 0 ≤ terms.shearSq t)
    (hw : ∀ t ∈ Ioo 0 L, terms.twistSq t = 0)
    (hr : ∀ t ∈ Ioo 0 L, 0 ≤ terms.ricci t) (hL : 0 ≤ L) (h₀ : θ 0 < 0) :
    L < 2 / |θ 0| := by
  have hlt := finite_affine_parameter_focusing (h.focusing hs hw hr) (by norm_num) hL rfl h₀
  convert hlt using 1
  ring

/-- Unit timelike congruence, with three transverse directions. -/
theorem timelike_focusing {terms : OpticalTerms} (h : RaychaudhuriOn (1 / 3) θ terms 0 L)
    (hs : ∀ t ∈ Ioo 0 L, 0 ≤ terms.shearSq t)
    (hw : ∀ t ∈ Ioo 0 L, terms.twistSq t = 0)
    (hr : ∀ t ∈ Ioo 0 L, 0 ≤ terms.ricci t) (hL : 0 ≤ L) (h₀ : θ 0 < 0) :
    L < 3 / |θ 0| := by
  have hlt := finite_affine_parameter_focusing (h.focusing hs hw hr) (by norm_num) hL rfl h₀
  convert hlt using 1
  ring

/-! ## Focal points of a signed transverse scale -/

/-- For isotropic transverse scale `r`, the expansion is the logarithmic
derivative multiplied by the number `1 / c` of transverse directions. -/
def scaleExpansion (c : ℝ) (r v : ℝ → ℝ) (t : ℝ) : ℝ := v t / (c * r t)

/-- The scalar Jacobi equation `r'' = -K r` gives the Riccati equation wherever
the transverse scale is nonzero. The effective Ricci contraction is `K / c`. -/
theorem jacobi_expansion_evolution {r v : ℝ → ℝ} {K t : ℝ}
    (hc : c ≠ 0) (hr : r t ≠ 0) (dr : HasDerivAt r (v t) t)
    (dv : HasDerivAt v (-K * r t) t) :
    HasDerivAt (scaleExpansion c r v) (-c * scaleExpansion c r v t ^ 2 - K / c) t := by
  refine (dv.div (dr.const_mul c) (mul_ne_zero hc hr)).congr_deriv ?_
  dsimp [scaleExpansion]
  field_simp [hc, hr]
  ring

/-- A Jacobi scale that starts positive and contracting has a zero by the
comparison time. Its signed continuation may exist beyond that zero. -/
theorem jacobi_focal_point {r v K : ℝ → ℝ} (hc : 0 < c)
    (hr₀ : 0 < r 0) (hv₀ : v 0 < 0)
    (dr : ∀ t ∈ Icc 0 L, HasDerivAt r (v t) t)
    (dv : ∀ t ∈ Icc 0 L, HasDerivAt v (-K t * r t) t)
    (hK : ∀ t ∈ Ioo 0 L, 0 ≤ K t)
    (hL : 1 / (c * |scaleExpansion c r v 0|) ≤ L) :
    ∃ t ∈ Ioc 0 L, r t = 0 := by
  have h₀ : scaleExpansion c r v 0 < 0 := div_neg_of_neg_of_pos hv₀ (mul_pos hc hr₀)
  by_contra! hfree
  have hn : ∀ t ∈ Icc 0 L, r t ≠ 0 := by
    intro t ht
    rcases ht.1.eq_or_lt with he | hp
    · simpa only [← he] using hr₀.ne'
    · exact hfree t ⟨hp, ht.2⟩
  have hevol (t : ℝ) (ht : t ∈ Icc 0 L) :=
    jacobi_expansion_evolution hc.ne' (hn t ht) (dr t ht) (dv t ht)
  apply no_regular_continuation hc h₀ hL
  constructor
  · exact fun t ht => (hevol t ht).continuousAt.continuousWithinAt
  · exact fun t ht => (hevol t (Ioo_subset_Icc_self ht)).differentiableAt
  · intro t ht
    rw [(hevol t (Ioo_subset_Icc_self ht)).deriv]
    exact sub_le_self _ (div_nonneg (hK t ht) hc.le)

/-- If a generator must stay free of focal points throughout its affine
domain, each available endpoint precedes the comparison time. The assumption
about focal points is where a global causal argument enters. -/
theorem focal_free_affine_domain_bound {D : Set ℝ} {r v K : ℝ → ℝ} (hc : 0 < c)
    (hr₀ : 0 < r 0) (hv₀ : v 0 < 0) (hseg : ∀ s ∈ D, Icc 0 s ⊆ D)
    (dr : ∀ t ∈ D, HasDerivAt r (v t) t) (dv : ∀ t ∈ D, HasDerivAt v (-K t * r t) t)
    (hK : ∀ t ∈ D, 0 ≤ K t) (hfree : ∀ t ∈ D, r t ≠ 0) :
    D ⊆ Iio (1 / (c * |scaleExpansion c r v 0|)) := by
  intro s hs
  change s < _
  apply lt_of_not_ge
  intro hlong
  obtain ⟨t, ht, hzero⟩ := jacobi_focal_point hc hr₀ hv₀
    (fun x hx => dr x (hseg s hs hx)) (fun x hx => dv x (hseg s hs hx))
    (fun x hx => hK x (hseg s hs (Ioo_subset_Icc_self hx))) hlong
  exact hfree t (hseg s hs ⟨ht.1.le, ht.2⟩) hzero

/-! ## The optimal comparison solution -/

/-- The shear-free, Ricci-flat model on the physical branch `t < T`. -/
def sharpExpansion (c T t : ℝ) : ℝ := (c * (t - T))⁻¹

theorem sharp_negative {T t : ℝ} (hc : 0 < c) (ht : t < T) :
    sharpExpansion c T t < 0 :=
  inv_lt_zero.mpr (mul_neg_of_pos_of_neg hc (sub_neg.mpr ht))

theorem sharp_evolution {T t : ℝ} (hc : c ≠ 0) (ht : t ≠ T) :
    HasDerivAt (sharpExpansion c T) (-c * sharpExpansion c T t ^ 2) t := by
  have hd := ((((hasDerivAt_id t).sub_const T).const_mul c).inv
    (mul_ne_zero hc (sub_ne_zero.mpr ht)))
  refine hd.congr_deriv ?_
  simp only [sharpExpansion, id_eq, mul_one, div_eq_mul_inv, inv_pow]

theorem sharp_reciprocal {T : ℝ} (x y : ℝ) :
    (sharpExpansion c T y)⁻¹ - (sharpExpansion c T x)⁻¹ = c * (y - x) := by
  simp only [sharpExpansion, inv_inv]
  ring

theorem sharp_comparison_time {T : ℝ} (hc : 0 < c) (hT : 0 < T) :
    1 / (c * |sharpExpansion c T 0|) = T := by
  rw [abs_of_neg (sharp_negative hc hT)]
  simp [sharpExpansion]
  field_simp

/-- A regular solution exists on every shorter segment. At the deadline the
closed-segment theorem rules out even continuity with the differential bound. -/
theorem sharp_regular_iff {T : ℝ} (hc : 0 < c) (hT : 0 < T) (hL : 0 ≤ L) :
    FocusingOn c (sharpExpansion c T) 0 L ↔ L < T := by
  constructor
  · intro h
    have hlt := finite_affine_parameter_focusing h hc hL rfl (sharp_negative hc hT)
    rwa [sharp_comparison_time hc hT] at hlt
  · intro hlt
    have hd (t : ℝ) (ht : t ∈ Icc 0 L) := sharp_evolution hc.ne' (ht.2.trans_lt hlt).ne
    exact ⟨fun t ht => (hd t ht).continuousAt.continuousWithinAt,
      fun t ht => (hd t (Ioo_subset_Icc_self ht)).differentiableAt,
      fun t ht => (hd t (Ioo_subset_Icc_self ht)).deriv.le⟩

/-- The equality solution diverges to negative infinity from the left. -/
theorem sharp_tendsto_atBot {T : ℝ} (hc : 0 < c) :
    Tendsto (sharpExpansion c T) (𝓝[<] T) atBot := by
  apply tendsto_inv_nhdsLT_zero.comp
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · have h : ContinuousAt (fun t : ℝ => c * (t - T)) T := by fun_prop
    simpa only [sub_self, mul_zero] using h.continuousWithinAt.tendsto (s := Iio T)
  · filter_upwards [self_mem_nhdsWithin (a := T) (s := Iio T)] with t ht
    exact mul_neg_of_pos_of_neg hc (sub_neg.mpr ht)

/-! ## Repulsive Ricci curvature -/

/-- Optical data for a shear-free, twist-free congruence of constant Ricci contraction
`Ric(v,v) = R`. -/
def isotropicTerms (R : ℝ) : OpticalTerms := ⟨fun _ => 0, fun _ => 0, fun _ => R⟩

/-- Constant negative Ricci curvature can exactly balance any initial
contraction, giving a finite negative expansion at every real parameter. -/
theorem eternal_contraction {θ₀ : ℝ} (hc : 0 < c) (h₀ : θ₀ < 0) :
    let R := -c * θ₀ ^ 2
    R < 0 ∧ ∀ a b : ℝ, RaychaudhuriOn c (fun _ => θ₀) (isotropicTerms R) a b := by
  dsimp only
  refine ⟨mul_neg_of_neg_of_pos (neg_neg_of_pos hc) (sq_pos_of_ne_zero h₀.ne), ?_⟩
  intro a b
  refine ⟨continuousOn_const, fun t _ => ?_⟩
  simpa [isotropicTerms] using hasDerivAt_const t θ₀

/-- In a closed de Sitter slicing of unit curvature radius the comoving scale
is `cosh(t - b)`. The parameter `b` locates its minimum. -/
def bounceScale (b t : ℝ) : ℝ := Real.cosh (t - b)

def bounceVelocity (b t : ℝ) : ℝ := Real.sinh (t - b)

def bounceExpansion (b : ℝ) : ℝ → ℝ := scaleExpansion (1 / 3) (bounceScale b) (bounceVelocity b)

theorem bounce_scale_pos (b t : ℝ) : 0 < bounceScale b t := Real.cosh_pos _

theorem bounce_expansion_smooth (b : ℝ) : ContDiff ℝ ∞ (bounceExpansion b) := by
  unfold bounceExpansion scaleExpansion
  apply ContDiff.div
  · unfold bounceVelocity
    fun_prop
  · unfold bounceScale
    fun_prop
  · exact fun t => (mul_pos (by norm_num : (0 : ℝ) < 1 / 3) (bounce_scale_pos b t)).ne'

theorem bounce_scale_deriv (b t : ℝ) : HasDerivAt (bounceScale b) (bounceVelocity b t) t := by
  change HasDerivAt (fun x => Real.cosh (x - b)) (Real.sinh (t - b)) t
  simpa only [Function.comp_def, id_eq, mul_one] using
    (Real.hasDerivAt_cosh (t - b)).comp t ((hasDerivAt_id t).sub_const b)

theorem bounce_velocity_deriv (b t : ℝ) : HasDerivAt (bounceVelocity b) (bounceScale b t) t := by
  change HasDerivAt (fun x => Real.sinh (x - b)) (Real.cosh (t - b)) t
  simpa only [Function.comp_def, id_eq, mul_one] using
    (Real.hasDerivAt_sinh (t - b)).comp t ((hasDerivAt_id t).sub_const b)

/-- Exact timelike equation for `Ric(u,u) = -3`. -/
theorem bounce_evolution (b t : ℝ) : HasDerivAt (bounceExpansion b)
    (-(1 / 3) * bounceExpansion b t ^ 2 + 3) t := by
  have hv : HasDerivAt (bounceVelocity b) (-(-1 : ℝ) * bounceScale b t) t := by
    simpa using bounce_velocity_deriv b t
  refine (jacobi_expansion_evolution (c := 1 / 3) (by norm_num) (bounce_scale_pos b t).ne'
    (bounce_scale_deriv b t) hv).congr_deriv ?_
  unfold bounceExpansion
  ring

theorem bounce_raychaudhuri (b a z : ℝ) :
    RaychaudhuriOn (1 / 3) (bounceExpansion b) (isotropicTerms (-3)) a z := by
  refine ⟨fun t _ => (bounce_evolution b t).continuousAt.continuousWithinAt, fun t _ => ?_⟩
  simpa [isotropicTerms] using bounce_evolution b t

/-- An initially contracting observer reaches zero expansion and then expands.
Its transverse scale stays positive on the entire real parameter line. -/
theorem repulsive_bounce {b : ℝ} (hb : 0 < b) :
    bounceExpansion b 0 < 0 ∧ bounceExpansion b b = 0 ∧
    (∀ t, b < t → 0 < bounceExpansion b t) ∧ (∀ t, 0 < bounceScale b t) := by
  have hden (t : ℝ) : 0 < (1 / 3 : ℝ) * bounceScale b t :=
    mul_pos (by norm_num) (bounce_scale_pos b t)
  refine ⟨div_neg_of_neg_of_pos ?_ (hden 0), ?_, ?_, bounce_scale_pos b⟩
  · exact Real.sinh_neg_iff.mpr (sub_neg.mpr hb)
  · simp [bounceExpansion, scaleExpansion, bounceVelocity]
  · intro t ht
    exact div_pos (Real.sinh_pos_iff.mpr (sub_pos.mpr ht)) (hden t)

/-- In an Einstein spacetime the cosmological Ricci term is proportional to
the metric. On a null tangent it vanishes, while on a unit timelike tangent
a positive cosmological constant gives a negative contraction. -/
theorem cosmological_contractions {V : Type*} [AddCommGroup V] [Module ℝ V]
    (g Ric : LinearMap.BilinForm ℝ V) {Λ : ℝ} (hΛ : 0 < Λ)
    (einstein : ∀ x y, Ric x y = Λ * g x y) {k u : V}
    (hk : g k k = 0) (hu : g u u = -1) : Ric k k = 0 ∧ Ric u u < 0 := by
  simp [einstein, hk, hu, hΛ]

end

end DDF.DeepReality.GeneralRelativityCausalStructure
