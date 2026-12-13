import DDF.DeepReality.BGVGeodesicIncompleteness
import DDF.UnifiedReality.QuantumAndRelativity.CurvedSpacetimeBernalSanchezProvidence
import DDF.UnifiedReality.MindBioAndFormation.ShiftedPacBayesGoodhartAndClinicalShift
import DDF.UnifiedReality.MetaphysicsAndTheology.FourPillarsAndSharedBudgetCoupling
import DDF.Reality.TypedBridgeConstitution
import DDF.Meta.KernelHygieneAndVacuityAudit
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LHopital
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Measure.Real

/-!
# Geodesic focusing and covariant horizon entropy

Proper time parametrizes the timelike equation. An affine parameter parametrizes
the null equation. The smooth interval includes both endpoints. A bound on its
right endpoint allows the singular time itself to equal the comparison deadline.

Areas use areal radius, entropy uses natural logarithms, and the Planck area is
the square of the Planck length. Ricci controls the growth of the entropy
current. A finite panel has a uniform-reference ceiling at every positive
order, and a likelihood-ratio condition characterizes the same ceiling for
its actual forecast.
-/

namespace DDF.UnifiedReality.QuantumAndRelativity.RaychaudhuriFocusingAndCovariantHorizonEntropy

noncomputable section

open Set Filter MeasureTheory
open scoped Topology BigOperators
open DDF.DeepReality.BGVGeodesicIncompleteness
open DDF.UnifiedReality.QuantumAndRelativity.CurvedSpacetimeBernalSanchezProvidence
open DDF.UnifiedReality.MindBioAndFormation.ShiftedPacBayesGoodhartAndClinicalShift
open DDF.UnifiedReality.MetaphysicsAndTheology.FourPillarsAndSharedBudgetCoupling
open DDF.Reality.TypedBridgeConstitution

/-! ## The vorticity-free optical scalar equation -/

/-- The transverse dimension is three for timelike congruences and two for
null screens in four spacetime dimensions. -/
structure CongruenceEvolution (T : ℝ) where
  time_nonneg : 0 ≤ T
  d : ℝ
  dimension_pos : 0 < d
  θ : ℝ → ℝ
  σSq : ℝ → ℝ
  Ric : ℝ → ℝ
  shear_nonneg : ∀ t ∈ Icc 0 T, 0 ≤ σSq t
  equation : ∀ t ∈ Icc 0 T,
    HasDerivAt θ (-(1 / d) * (θ t) ^ 2 - σSq t - Ric t) t

variable {T : ℝ}

/-- The timelike or null Ricci convergence condition along the chosen congruence. -/
def ConvergentRicci (C : CongruenceEvolution T) : Prop :=
  ∀ t ∈ Icc 0 T, 0 ≤ C.Ric t

private theorem slope_ceiling {f v : ℝ → ℝ} {b t : ℝ}
    (hd : ∀ u ∈ Icc 0 T, HasDerivAt f (v u) u)
    (hv : ∀ u ∈ Icc 0 T, v u ≤ b) (ht : t ∈ Icc 0 T) :
    f t - f 0 ≤ b * t := by
  have h := (convex_Icc (0 : ℝ) T).image_sub_le_mul_sub_of_deriv_le
    (fun u hu => (hd u hu).continuousAt.continuousWithinAt)
    (fun u hu => (hd u (interior_subset hu)).differentiableAt.differentiableWithinAt)
    (fun u hu => (hd u (interior_subset hu)).deriv ▸ hv u (interior_subset hu))
    0 ⟨le_rfl, ht.1.trans ht.2⟩ t ht ht.1
  simpa only [sub_zero] using h

theorem raychaudhuri_expansion_antitone (C : CongruenceEvolution T) (energy : ConvergentRicci C) :
    AntitoneOn C.θ (Icc 0 T) := by
  apply antitoneOn_of_deriv_nonpos (convex_Icc 0 T)
    (fun t ht => (C.equation t ht).continuousAt.continuousWithinAt)
    (fun t ht => (C.equation t (interior_subset ht)).differentiableAt.differentiableWithinAt)
  intro t ht
  have h := interior_subset ht
  rw [(C.equation t h).deriv]
  linarith [mul_nonneg (one_div_pos.mpr C.dimension_pos).le (sq_nonneg (C.θ t)),
    C.shear_nonneg t h, energy t h]

private theorem expansion_neg (C : CongruenceEvolution T) (energy : ConvergentRicci C)
    (initial : C.θ 0 < 0) {t : ℝ} (ht : t ∈ Icc 0 T) : C.θ t < 0 :=
  (raychaudhuri_expansion_antitone C energy ⟨le_rfl, C.time_nonneg⟩ ht ht.1).trans_lt initial

theorem raychaudhuri_strict_contraction (C : CongruenceEvolution T) (energy : ConvergentRicci C)
    (initial : C.θ 0 < 0) : StrictAntiOn C.θ (Icc 0 T) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc 0 T)
    (fun t ht => (C.equation t ht).continuousAt.continuousWithinAt)
  intro t ht
  have h := interior_subset ht
  rw [(C.equation t h).deriv]
  linarith [mul_pos (one_div_pos.mpr C.dimension_pos)
    (sq_pos_of_ne_zero (expansion_neg C energy initial h).ne), C.shear_nonneg t h, energy t h]

theorem raychaudhuri_reciprocal_derivative (C : CongruenceEvolution T) {t : ℝ}
    (ht : t ∈ Icc 0 T) (hne : C.θ t ≠ 0) :
    HasDerivAt (fun u => 1 / C.θ u)
      (1 / C.d + (C.σSq t + C.Ric t) / (C.θ t) ^ 2) t := by
  apply ((hasDerivAt_const t (1 : ℝ)).fun_div (C.equation t ht) hne).congr_deriv
  field_simp [hne, C.dimension_pos.ne']
  ring

/-- Integrating the reciprocal equation also proves that the comparison
denominator is positive on every smooth contracting segment. -/
theorem raychaudhuri_reciprocal_bound (C : CongruenceEvolution T) (energy : ConvergentRicci C)
    (initial : C.θ 0 < 0) {t : ℝ} (ht : t ∈ Icc 0 T) :
    1 / C.θ 0 + t / C.d ≤ 1 / C.θ t ∧
    0 < C.d + C.θ 0 * t ∧
    C.θ t ≤ (C.d * C.θ 0) / (C.d + C.θ 0 * t) := by
  have negθ {u : ℝ} (hu : u ∈ Icc 0 T) := expansion_neg C energy initial hu
  have growth := slope_ceiling
    (fun u hu => (raychaudhuri_reciprocal_derivative C hu (negθ hu).ne).neg)
    (b := -(1 / C.d)) (fun u hu => by
      exact neg_le_neg (le_add_of_nonneg_right
        (div_nonneg (add_nonneg (C.shear_nonneg u hu) (energy u hu)) (sq_nonneg _)))) ht
  change -(1 / C.θ t) - -(1 / C.θ 0) ≤ -(1 / C.d) * t at growth
  have bound : 1 / C.θ 0 + t / C.d ≤ 1 / C.θ t := by
    simp only [div_eq_mul_inv, one_mul] at growth ⊢
    linarith
  have fraction : 1 / C.θ 0 + t / C.d = (C.d + C.θ 0 * t) / (C.d * C.θ 0) := by
    field_simp [initial.ne, C.dimension_pos.ne']
  have hb := bound.trans_lt (one_div_neg.mpr (negθ ht))
  rw [fraction, div_lt_iff_of_neg (mul_neg_of_pos_of_neg C.dimension_pos initial), zero_mul] at hb
  refine ⟨bound, hb, ?_⟩
  have inv := one_div_le_one_div_of_neg_of_le (one_div_neg.mpr (negθ ht)) bound
  rw [fraction] at inv
  simpa only [one_div, inv_inv, inv_div] using inv

/-- A finite smooth closed segment ends strictly before the comparison pole. -/
theorem raychaudhuri_finite_time_caustic_wall (C : CongruenceEvolution T)
    (energy : ConvergentRicci C) (initial : C.θ 0 < 0) : T < -C.d / C.θ 0 := by
  have h := (raychaudhuri_reciprocal_bound C energy initial
    (show T ∈ Icc 0 T from ⟨C.time_nonneg, le_rfl⟩)).2.1
  apply (lt_div_iff_of_neg initial).2
  linarith

/-- Integrating the angular variable avoids division by the expansion. A positive
floor on shear plus Ricci focuses even an initially expanding congruence. -/
theorem shear_ricci_floor_focusing (C : CongruenceEvolution T) {c : ℝ} (hc : 0 < c)
    (floor : ∀ t ∈ Icc 0 T, c ≤ C.σSq t + C.Ric t) :
    let k := Real.sqrt (C.d * c)
    T < C.d / k * (Real.arctan (C.θ 0 / k) + Real.pi / 2) ∧
    (C.θ 0 = 0 → T < (Real.pi / 2) * Real.sqrt (C.d / c)) ∧
    T < Real.pi * Real.sqrt (C.d / c) := by
  intro k
  have hd := C.dimension_pos
  have hk : 0 < k := Real.sqrt_pos.2 (mul_pos hd hc)
  have hk2 : k ^ 2 = C.d * c := Real.sq_sqrt (mul_pos hd hc).le
  let angle := fun t => Real.arctan (C.θ t / k) + Real.pi / 2
  let velocity := fun t => k * (-(1 / C.d) * (C.θ t) ^ 2 - C.σSq t - C.Ric t) /
    ((C.θ t) ^ 2 + k ^ 2)
  have rate (t) (ht : t ∈ Icc 0 T) : HasDerivAt angle (velocity t) t := by
    apply ((((C.equation t ht).div_const k).arctan).add_const (Real.pi / 2)).congr_deriv
    dsimp [velocity]
    field_simp [hk.ne']
    ring
  have bound (t) (ht : t ∈ Icc 0 T) : velocity t ≤ -(k / C.d) := by
    apply (div_le_iff₀ (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hk))).2
    calc
      _ ≤ k * (-(1 / C.d) * (C.θ t) ^ 2 - c) := by
        apply mul_le_mul_of_nonneg_left _ hk.le
        linarith [floor t ht]
      _ = _ := by rw [hk2]; field_simp [hd.ne']; ring
  have decay := slope_ceiling rate bound (show T ∈ Icc 0 T from ⟨C.time_nonneg, le_rfl⟩)
  have pos : 0 < angle T := by dsimp [angle]; linarith [Real.neg_pi_div_two_lt_arctan (C.θ T / k)]
  have gap : k / C.d * T < angle 0 := by linarith only [decay, pos]
  have deadline := mul_lt_mul_of_pos_left gap (div_pos hd hk)
  rw [← mul_assoc, show C.d / k * (k / C.d) = 1 by field_simp, one_mul] at deadline
  have scale : C.d / k = Real.sqrt (C.d / c) := by
    apply (sq_eq_sq₀ (div_pos hd hk).le (Real.sqrt_nonneg _)).mp
    rw [div_pow, hk2, Real.sq_sqrt (div_pos hd hc).le]
    field_simp
  refine ⟨deadline, ?_, ?_⟩
  · intro stationary
    simpa [angle, stationary, scale, mul_comm] using deadline
  · rw [← scale, mul_comm Real.pi]
    exact deadline.trans (mul_lt_mul_of_pos_left (by
      dsimp [angle]; linarith [Real.arctan_lt_pi_div_two (C.θ 0 / k)]) (div_pos hd hk))

/-- For negative initial expansion the angular deadline is strictly earlier
than the reciprocal comparison pole. -/
theorem shear_strictly_accelerates_focusing (C : CongruenceEvolution T) (energy : ConvergentRicci C)
    (initial : C.θ 0 < 0) {σ₀ : ℝ} (hσ : 0 < σ₀) (floor : ∀ t ∈ Icc 0 T, σ₀ ≤ C.σSq t) :
    let k := Real.sqrt (C.d * σ₀)
    T < C.d / k * Real.arctan (-k / C.θ 0) ∧
      C.d / k * Real.arctan (-k / C.θ 0) < -C.d / C.θ 0 := by
  intro k
  have hk : 0 < k := Real.sqrt_pos.2 (mul_pos C.dimension_pos hσ)
  have bound := (shear_ricci_floor_focusing C hσ fun t ht =>
    (floor t ht).trans (le_add_of_nonneg_right (energy t ht))).1
  have angle : Real.arctan (-k / C.θ 0) = Real.arctan (C.θ 0 / k) + Real.pi / 2 := by
    rw [show -k / C.θ 0 = -(C.θ 0 / k)⁻¹ by rw [inv_div, neg_div],
      Real.arctan_neg, Real.arctan_inv_of_neg (div_neg_of_neg_of_pos initial hk)]
    ring
  refine ⟨angle ▸ bound, ?_⟩
  calc C.d / k * Real.arctan (-k / C.θ 0) < C.d / k * (-k / C.θ 0) :=
        mul_lt_mul_of_pos_left (Real.arctan_lt_self
          (div_pos_of_neg_of_neg (neg_lt_zero.mpr hk) initial)) (div_pos C.dimension_pos hk)
       _ = -C.d / C.θ 0 := by field_simp [hk.ne', initial.ne]

private theorem deSitter_scale_rate (H t : ℝ) :
    HasDerivAt (deSitter ℝ H).scale (H * (deSitter ℝ H).scale t) t := by
  simpa [deSitter, mul_comm] using ((hasDerivAt_id t).const_mul H).exp

private theorem deSitter_regular (H : ℝ) (I : Set ℝ) : RegularOn (deSitter ℝ H).scale I := by
  refine ⟨fun u _ => Real.exp_pos _, fun u _ => (deSitter_scale_rate H u).differentiableAt, ?_⟩
  rw [show deriv (deSitter ℝ H).scale = fun u => H * (deSitter ℝ H).scale u from
    funext fun u => (deSitter_scale_rate H u).deriv]
  exact continuousOn_const.mul (deSitter ℝ H).scale_smooth.continuous.continuousOn

private theorem deSitter_null_average (H : ℝ) {s t : ℝ} (hst : s < t) :
    nullAverage (deSitter ℝ H).scale s t = H := by
  let a := (deSitter ℝ H).scale
  have positive (u) : 0 < a u := Real.exp_pos _
  have hub (u) : hubble a u = H := by
    rw [hubble, (deSitter_scale_rate H u).deriv, mul_div_cancel_right₀ _ (positive u).ne']
  have len : 0 < nullLength a s t := intervalIntegral.intervalIntegral_pos_of_pos_on
    (((deSitter ℝ H).scale_smooth.continuous.div_const _).intervalIntegrable _ _)
    (fun u _ => div_pos (positive u) (positive t)) hst
  change nullExpansion a s t / nullLength a s t = H
  rw [nullExpansion]
  simp only [hub, intervalIntegral.integral_const_mul]
  exact mul_div_cancel_right₀ _ len.ne'

/-- Contracting de Sitter has constant expansion because its negative timelike
Ricci contraction exactly cancels the expansion-squared term. -/
def contractingDeSitter {U d : ℝ} (hU : 0 ≤ U) (hd : 0 < d) (H : ℝ) : CongruenceEvolution U where
  time_nonneg := hU
  d := d
  dimension_pos := hd
  θ := fun _ => -(d * H)
  σSq := fun _ => 0
  Ric := fun _ => -d * H ^ 2
  shear_nonneg := fun _ _ => le_rfl
  equation t _ := by
    apply (hasDerivAt_const t (-(d * H))).congr_deriv
    field_simp [hd.ne']
    ring

/-- In the flat four-dimensional slicing the timelike Ricci coefficient
sums three tidal terms. Each spatial coefficient sums the time-space
term and two spatial sectional curvatures, in the orthonormal frame. -/
def deSitterRicci4 (H : ℝ) (p v : ℝ × EuclideanSpace ℝ (Fin 3)) : ℝ :=
  let tidal := riemannXtxt (deSitter ℝ H) (p.1, 0)
  3 * tidal * v.1 ^ 2 + (2 * H ^ 2 - tidal) * ((deSitter (EuclideanSpace ℝ (Fin 3)) H).scale p.1 * ‖v.2‖) ^ 2

/-! ## Spherical cuts, optical silence and area transport -/

def horizonArea (r : ℝ) : ℝ := 4 * Real.pi * r ^ 2

def bekensteinHawkingEntropy (ℓ r : ℝ) : ℝ := horizonArea r / (4 * ℓ ^ 2)

theorem bekensteinHawkingEntropy_eq (ℓ r : ℝ) :
    bekensteinHawkingEntropy ℓ r = Real.pi * (r / ℓ) ^ 2 := by
  simp only [bekensteinHawkingEntropy, horizonArea, div_eq_mul_inv, mul_inv_rev]
  ring

private theorem entropy_increases_with_radius {ℓ r s : ℝ} (hℓ : 0 < ℓ) (hr : 0 ≤ r) (hrs : r < s) :
    bekensteinHawkingEntropy ℓ r < bekensteinHawkingEntropy ℓ s := by
  rw [bekensteinHawkingEntropy_eq, bekensteinHawkingEntropy_eq]
  exact mul_lt_mul_of_pos_left ((sq_lt_sq₀ (div_nonneg hr hℓ.le)
    (div_nonneg (hr.trans hrs.le) hℓ.le)).2 (div_lt_div_of_pos_right hrs hℓ)) Real.pi_pos

/-- The comoving silence radius must be multiplied by the scale factor
before using it as the areal radius of a spherical cut. -/
def silenceRadius (H t : ℝ) : ℝ := Real.exp (-H * t) / H

def deSitterEntropy (H ℓ : ℝ) : ℝ := Real.pi / (H * ℓ) ^ 2

theorem deSitter_areal_radius (E : Type*) [PseudoMetricSpace E] (H t : ℝ) :
    (deSitter E H).scale t * silenceRadius H t = 1 / H := by
  change Real.exp (H * t) * (Real.exp (-H * t) / H) = 1 / H
  rw [← mul_div_assoc, ← Real.exp_add, show H * t + -H * t = 0 by ring, Real.exp_zero]

theorem deSitter_entropy_of_radius (H ℓ : ℝ) :
    bekensteinHawkingEntropy ℓ (1 / H) = deSitterEntropy H ℓ := by
  rw [bekensteinHawkingEntropy_eq, deSitterEntropy, div_div]
  rw [one_div_pow]
  exact (div_eq_mul_one_div _ _).symm

theorem deSitter_entropy_strictAnti {ℓ H K : ℝ} (hℓ : 0 < ℓ) (hH : 0 < H) (hHK : H < K) :
    deSitterEntropy K ℓ < deSitterEntropy H ℓ := by
  rw [← deSitter_entropy_of_radius, ← deSitter_entropy_of_radius]
  exact entropy_increases_with_radius hℓ (one_div_pos.mpr (hH.trans hHK)).le
    (one_div_lt_one_div_of_lt hH hHK)

/-- At any emission epoch the optical reach fixes the round-screen capacity.
On a general spatial metric carrier the distance comparison uses a round
sphere at the corresponding physical separation. -/
theorem deSitter_horizon_entropy_and_silence_coupling (E : Type*) [PseudoMetricSpace E]
    {H ℓ : ℝ} (hH : 0 < H) (hℓ : 0 < ℓ) (t₀ : ℝ) :
    (∫ u in Ioi t₀, 1 / (deSitter E H).scale u) = silenceRadius H t₀ ∧
    bekensteinHawkingEntropy ℓ ((deSitter E H).scale t₀ * silenceRadius H t₀) = deSitterEntropy H ℓ ∧
    0 < deSitterEntropy H ℓ ∧
    (∀ K > H, deSitterEntropy K ℓ < deSitterEntropy H ℓ) ∧
    ∀ x y : E,
      (silenceRadius H t₀ ≤ dist x y ↔
        deSitterEntropy H ℓ ≤ bekensteinHawkingEntropy ℓ ((deSitter E H).scale t₀ * dist x y)) ∧
      (silenceRadius H t₀ ≤ dist x y → ∀ t ≥ t₀, ∀ s : ℝ, ¬ CurvedCausalLe (deSitter E H) (t, x) (s, y)) := by
  have scale := (deSitter E H).scale_pos t₀
  have radius : 0 < silenceRadius H t₀ := div_pos (Real.exp_pos _) hH
  refine ⟨deSitter_horizon_integral hH t₀, ?_, div_pos Real.pi_pos (sq_pos_of_pos (mul_pos hH hℓ)),
    fun _ => deSitter_entropy_strictAnti hℓ hH, ?_⟩
  · rw [deSitter_areal_radius, deSitter_entropy_of_radius]
  · intro x y
    refine ⟨?_, fun far _ ht s => curved_event_horizon_silence hH ht far s⟩
    rw [← deSitter_entropy_of_radius, ← deSitter_areal_radius E H t₀]
    constructor
    · intro h
      rcases h.eq_or_lt with eq | lt
      · rw [eq]
      · exact (entropy_increases_with_radius hℓ (mul_nonneg scale.le radius.le)
          (mul_lt_mul_of_pos_left lt scale)).le
    · intro h
      by_contra! lt
      exact (entropy_increases_with_radius hℓ (mul_nonneg scale.le dist_nonneg)
        (mul_lt_mul_of_pos_left lt scale)).not_ge h

/-- Recovering the boundary radius from its entropy places both the mass
law and the full exterior lapse obstruction at that very same radius. -/
theorem schwarzschild_horizon_entropy_monotone {X : Type*} [PseudoMetricSpace X]
    (G : CurvedSplitSpacetime X) (points : ℝ → ℝ × X) {ℓ m : ℝ} (hℓ : 0 < ℓ) (hm : 0 < m) :
    bekensteinHawkingEntropy ℓ (2 * m) = 4 * Real.pi * (m / ℓ) ^ 2 ∧
    (∀ M > m, bekensteinHawkingEntropy ℓ (2 * m) < bekensteinHawkingEntropy ℓ (2 * M)) ∧
    ¬ ∀ r > 0, G.lapse (points r) = Real.sqrt
      (r / (ℓ * Real.sqrt (bekensteinHawkingEntropy ℓ (2 * m) / Real.pi) + r)) := by
  have radius : ℓ * Real.sqrt (bekensteinHawkingEntropy ℓ (2 * m) / Real.pi) = 2 * m := by
    rw [bekensteinHawkingEntropy_eq, mul_div_cancel_left₀ _ Real.pi_ne_zero,
      Real.sqrt_sq (div_nonneg (by linarith) hℓ.le)]
    field_simp [hℓ.ne']
  refine ⟨?_, fun M hM => entropy_increases_with_radius hℓ (by linarith) (by linarith), ?_⟩
  · rw [bekensteinHawkingEntropy_eq]
    ring
  · rw [radius]
    exact schwarzschild_exterior_uniform_lapse_obstruction G hm points

/-- Smooth spherical cuts of a null sheet. The transport equation identifies
the scalar expansion with the logarithmic area derivative on that sheet. -/
structure CovariantLightSheet (T : ℝ) extends CongruenceEvolution T where
  screenDimension : d = 2
  nullConvergence : ConvergentRicci toCongruenceEvolution
  initiallyNonpositive : θ 0 ≤ 0
  radius : ℝ → ℝ
  radius_pos : ∀ t ∈ Icc 0 T, 0 < radius t
  area_transport : ∀ t ∈ Icc 0 T,
    HasDerivAt (fun u => horizonArea (radius u)) (θ t * horizonArea (radius t)) t

theorem light_sheet_remains_nonpositive_until_caustic (L : CovariantLightSheet T) :
    (∀ t ∈ Icc 0 T, L.θ t ≤ 0) ∧ (L.θ 0 < 0 → T < -2 / L.θ 0) := by
  refine ⟨fun t ht => (raychaudhuri_expansion_antitone _ L.nullConvergence
    ⟨le_rfl, L.time_nonneg⟩ ht ht.1).trans L.initiallyNonpositive, fun h => ?_⟩
  simpa only [L.screenDimension] using
    raychaudhuri_finite_time_caustic_wall L.toCongruenceEvolution L.nullConvergence h

theorem light_sheet_area_antitone (L : CovariantLightSheet T) :
    AntitoneOn (fun u => horizonArea (L.radius u)) (Icc 0 T) := by
  apply antitoneOn_of_deriv_nonpos (convex_Icc 0 T)
    (fun t ht => (L.area_transport t ht).continuousAt.continuousWithinAt)
    (fun t ht => (L.area_transport t (interior_subset ht)).differentiableAt.differentiableWithinAt)
  intro t ht
  rw [(L.area_transport t (interior_subset ht)).deriv]
  exact mul_nonpos_of_nonpos_of_nonneg ((light_sheet_remains_nonpositive_until_caustic L).1 t
    (interior_subset ht)) (by unfold horizonArea; positivity)

/-- For a null screen the dimension two in the Riccati comparison becomes
the square in the surviving entropy fraction. The derivative of area divided
by the square of the comparison denominator is nonpositive. For zero initial
expansion the factor equals one and area monotonicity gives the bound. -/
theorem light_sheet_focused_entropy_ceiling (L : CovariantLightSheet T) {ℓ : ℝ} (hℓ : 0 < ℓ)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    bekensteinHawkingEntropy ℓ (L.radius t) ≤
      bekensteinHawkingEntropy ℓ (L.radius 0) * (1 + L.θ 0 * t / 2) ^ 2 := by
  rcases L.initiallyNonpositive.lt_or_eq with initial | stationary
  case inr =>
    rw [stationary]
    simpa only [bekensteinHawkingEntropy, zero_mul, zero_div, add_zero, one_pow, mul_one] using
      div_le_div_of_nonneg_right (light_sheet_area_antitone L ⟨le_rfl, L.time_nonneg⟩ ht ht.1)
        (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) (sq_nonneg ℓ))
  let A := fun u => horizonArea (L.radius u)
  let v := fun u : ℝ => 2 + L.θ 0 * u
  have comparison (u) (hu : u ∈ Icc 0 T) : 0 < v u ∧ L.θ u ≤ 2 * L.θ 0 / v u := by
    simpa only [v, L.screenDimension] using
      (raychaudhuri_reciprocal_bound L.toCongruenceEvolution L.nullConvergence initial hu).2
  have dv (u : ℝ) : HasDerivAt v (L.θ 0) u := by
    apply (((hasDerivAt_const u (2 : ℝ)).add ((hasDerivAt_id u).const_mul (L.θ 0)))).congr_deriv
    ring
  let slope := fun u => (L.θ u * A u * v u ^ 2 - A u * (2 * v u * L.θ 0)) / (v u ^ 2) ^ 2
  have scaled (u) (hu : u ∈ Icc 0 T) : HasDerivAt (fun z => A z / v z ^ 2) (slope u) u := by
    apply ((L.area_transport u hu).fun_div ((dv u).pow 2) (pow_ne_zero 2 (comparison u hu).1.ne')).congr_deriv
    simp only [slope, A, Pi.pow_apply]
    ring
  have nonpos (u) (hu : u ∈ Icc 0 T) : slope u ≤ 0 := by
    apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg _)
    have q := (le_div_iff₀ (comparison u hu).1).mp (comparison u hu).2
    have sign : 0 ≤ A u * v u := mul_nonneg (by dsimp [A, horizonArea]; positivity) (comparison u hu).1.le
    nlinarith only [mul_le_mul_of_nonneg_right q sign]
  have fall := slope_ceiling scaled nonpos ht
  change A t / v t ^ 2 - A 0 / v 0 ^ 2 ≤ 0 * t at fall
  rw [show v 0 = 2 by simp [v]] at fall
  have area : A t ≤ A 0 / 4 * v t ^ 2 := (div_le_iff₀ (sq_pos_of_pos (comparison t ht).1)).mp
    (by linarith only [fall])
  have capacity := div_le_div_of_nonneg_right area (mul_pos (by norm_num : (0 : ℝ) < 4) (sq_pos_of_pos hℓ)).le
  apply capacity.trans_eq
  change A 0 / 4 * (2 + L.θ 0 * t) ^ 2 / (4 * ℓ ^ 2) =
    A 0 / (4 * ℓ ^ 2) * (1 + L.θ 0 * t / 2) ^ 2
  ring

/-- Integrates a supplied local flux inequality using only area transport.
The strict initial-area bound uses positivity of the surviving cut. -/
theorem covariant_light_sheet_entropy_bound (L : CovariantLightSheet T) {ℓ : ℝ} (hℓ : 0 < ℓ)
    (S flux : ℝ → ℝ) (rate : ∀ u ∈ Icc 0 T, HasDerivAt S (flux u) u)
    (budget : ∀ u ∈ Icc 0 T, flux u ≤ -(L.θ u * horizonArea (L.radius u)) / (4 * ℓ ^ 2))
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    S t - S 0 ≤ bekensteinHawkingEntropy ℓ (L.radius 0) - bekensteinHawkingEntropy ℓ (L.radius t) ∧
    S t - S 0 < bekensteinHawkingEntropy ℓ (L.radius 0) := by
  have fall := slope_ceiling (fun u hu => (rate u hu).add ((L.area_transport u hu).div_const (4 * ℓ ^ 2)))
    (b := 0) (fun u hu => by
      have h := budget u hu
      rw [neg_div] at h
      linarith only [h]) ht
  change S t + bekensteinHawkingEntropy ℓ (L.radius t) -
    (S 0 + bekensteinHawkingEntropy ℓ (L.radius 0)) ≤ 0 * t at fall
  have capacity : 0 < bekensteinHawkingEntropy ℓ (L.radius t) := by
    rw [bekensteinHawkingEntropy_eq]
    exact mul_pos Real.pi_pos (sq_pos_of_pos (div_pos (L.radius_pos t ht) hℓ))
  constructor <;> linarith

/-- The FMW matter and initial-current bounds propagate by Raychaudhuri's
equation. Area transport then gives the two-cut debit and strict initial ceiling. -/
theorem covariant_entropy_of_ricci_controlled_current (L : CovariantLightSheet T) {ℓ : ℝ} (hℓ : 0 < ℓ)
    (current currentSlope S : ℝ → ℝ) (rate : ∀ u ∈ Icc 0 T, HasDerivAt current (currentSlope u) u)
    (initial : current 0 ≤ -(L.θ 0) / (4 * ℓ ^ 2))
    (matter : ∀ u ∈ Icc 0 T, currentSlope u ≤ L.Ric u / (4 * ℓ ^ 2))
    (transport : ∀ u ∈ Icc 0 T, HasDerivAt S (current u * horizonArea (L.radius u)) u)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    S t - S 0 ≤ bekensteinHawkingEntropy ℓ (L.radius 0) - bekensteinHawkingEntropy ℓ (L.radius t) ∧
    S t - S 0 < bekensteinHawkingEntropy ℓ (L.radius 0) := by
  let q := 4 * ℓ ^ 2
  have hq : 0 < q := mul_pos (by norm_num) (sq_pos_of_pos hℓ)
  have decreasing (u) (hu : u ∈ Icc 0 T) :
      currentSlope u + (-(1 / L.d) * (L.θ u) ^ 2 - L.σSq u - L.Ric u) / q ≤ 0 := by
    calc
      _ ≤ L.Ric u / q + (-(1 / L.d) * (L.θ u) ^ 2 - L.σSq u - L.Ric u) / q :=
        add_le_add_left (matter u hu) _
      _ = (-(1 / L.d) * (L.θ u) ^ 2 - L.σSq u) / q := by rw [← add_div]; ring
      _ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by
        linarith [mul_nonneg (one_div_pos.mpr L.dimension_pos).le (sq_nonneg (L.θ u)), L.shear_nonneg u hu]) hq.le
  refine covariant_light_sheet_entropy_bound L hℓ S _ transport ?_ ht
  intro u hu
  have fall := slope_ceiling (fun z hz => (rate z hz).add ((L.equation z hz).div_const q)) decreasing hu
  change current u + L.θ u / q - (current 0 + L.θ 0 / q) ≤ 0 * u at fall
  change current 0 ≤ -(L.θ 0) / q at initial
  rw [neg_div] at initial
  have localBound : current u ≤ -(L.θ u / q) := by linarith only [initial, fall]
  exact (mul_le_mul_of_nonneg_right localBound (show 0 ≤ horizonArea (L.radius u) by
    unfold horizonArea; positivity)).trans_eq (by change _ = -(L.θ u * horizonArea (L.radius u)) / q; ring)

private theorem strict_fall {f v : ℝ → ℝ} (rate : ∀ u ∈ Icc 0 T, HasDerivAt f (v u) u)
    (negative : ∀ u ∈ Ioo 0 T, v u < 0) : StrictAntiOn f (Icc 0 T) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc 0 T) (fun u hu => (rate u hu).continuousAt.continuousWithinAt)
  intro u hu
  rw [(rate u (interior_subset hu)).deriv]
  exact negative u (by simpa only [interior_Icc] using hu)

/-- Positive null Ricci on the open interval forces strict slack in the
integrated FMW debit, even when the initial and matter inequalities are equalities. -/
theorem positive_ricci_strict_entropy_debit (L : CovariantLightSheet T) {ℓ : ℝ} (hℓ : 0 < ℓ)
    (hT : 0 < T) (positive : ∀ u ∈ Ioo 0 T, 0 < L.Ric u)
    (current currentSlope S : ℝ → ℝ) (rate : ∀ u ∈ Icc 0 T, HasDerivAt current (currentSlope u) u)
    (initial : current 0 ≤ -(L.θ 0) / (4 * ℓ ^ 2))
    (matter : ∀ u ∈ Icc 0 T, currentSlope u ≤ L.Ric u / (4 * ℓ ^ 2))
    (transport : ∀ u ∈ Icc 0 T, HasDerivAt S (current u * horizonArea (L.radius u)) u) :
    S T - S 0 < bekensteinHawkingEntropy ℓ (L.radius 0) - bekensteinHawkingEntropy ℓ (L.radius T) := by
  let q := 4 * ℓ ^ 2
  have hq : 0 < q := mul_pos (by norm_num) (sq_pos_of_pos hℓ)
  have origin : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT.le⟩
  have falling := strict_fall L.equation (fun u hu => by
    linarith [positive u hu, L.shear_nonneg u (Ioo_subset_Icc_self hu),
      mul_nonneg (one_div_pos.mpr L.dimension_pos).le (sq_nonneg (L.θ u))])
  have currentFall := strict_fall (fun u hu => (rate u hu).add ((L.equation u hu).div_const q)) (by
    intro u hu
    have negθ := (falling origin (Ioo_subset_Icc_self hu) hu.1).trans_le L.initiallyNonpositive
    have loss := mul_pos (one_div_pos.mpr L.dimension_pos) (sq_pos_of_ne_zero negθ.ne)
    have m := matter u (Ioo_subset_Icc_self hu)
    change currentSlope u ≤ L.Ric u / q at m
    have strict : (-(1 / L.d) * L.θ u ^ 2 - L.σSq u - L.Ric u) / q < -(L.Ric u / q) := by
      rw [← neg_div q (L.Ric u)]
      apply div_lt_div_of_pos_right _ hq
      linarith [L.shear_nonneg u (Ioo_subset_Icc_self hu)]
    linarith only [m, strict])
  have totalFall := strict_fall (fun u hu => (transport u hu).add ((L.area_transport u hu).div_const q)) (by
    intro u hu
    have localFall := currentFall origin (Ioo_subset_Icc_self hu) hu.1
    change current u + L.θ u / q < current 0 + L.θ 0 / q at localFall
    change current 0 ≤ -(L.θ 0) / q at initial
    rw [neg_div] at initial
    have localBudget : current u < -(L.θ u / q) := by linarith only [initial, localFall]
    have area : 0 < horizonArea (L.radius u) :=
      mul_pos (mul_pos (by norm_num) Real.pi_pos) (sq_pos_of_pos (L.radius_pos u (Ioo_subset_Icc_self hu)))
    have fluxGap : current u * horizonArea (L.radius u) < -(L.θ u * horizonArea (L.radius u) / q) :=
      (mul_lt_mul_of_pos_right localBudget area).trans_eq (by ring)
    linarith only [fluxGap])
  have spent := totalFall origin ⟨hT.le, le_rfl⟩ hT
  change S T + bekensteinHawkingEntropy ℓ (L.radius T) < S 0 + bekensteinHawkingEntropy ℓ (L.radius 0) at spent
  linarith only [spent]

/-! ## The reference law and the observation panel -/

open DDF.FrontierDiscovery.FifthHingePreHumanAnimalPainAndFullHiddenness (reservedForecast reservedForecast_mass)
open DDF.FrontierDiscovery.GoodhartPhaseTransitionsAndDistributionalShift (IsLaw)
open DDF.UnifiedReality.CombinatoricsAndGraphs.CausalDimensionHomologyAndGroundingGL (ModalFormula CreationPointedBisimilar)

/-- This pointwise condition bounds the likelihood ratio by the number of
states on the support of the numerator. It also allows nonuniform references. -/
def StateCountingReference {X : Type} [Fintype X] (p q : X → ℝ) : Prop :=
  ∀ x, (Fintype.card X : ℝ)⁻¹ * p x ≤ q x

theorem uniform_reference_counts_states {X : Type} [Fintype X] {p q : X → ℝ}
    (law : IsLaw p) (uniform : ∀ x, q x = 1 / (Fintype.card X : ℝ)) :
    StateCountingReference p q := by
  intro x
  have hx : p x ≤ 1 := law.2 ▸ Finset.single_le_sum (fun i _ => law.1 i) (Finset.mem_univ x)
  rw [uniform x, one_div]
  exact mul_le_of_le_one_right (by positivity) hx

/-- With a positive reference on the numerator support, bounding every
positive order is equivalent to pointwise state counting. A single atom
above the ceiling eventually dominates a sufficiently high moment. -/
theorem state_counting_reference_iff_all_orders {X : Type} [Fintype X] [Nonempty X]
    {p q : X → ℝ} (hp : IsLaw p) (hq : ∀ x, 0 ≤ q x)
    (support : ∀ x, 0 < p x → 0 < q x) :
    StateCountingReference p q ↔ ∀ a > 0, Reserve.divergence p q a ≤ Real.log (Fintype.card X : ℝ) := by
  let n : ℝ := Fintype.card X
  have hn : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  constructor
  · intro counts a ha
    simpa only [Real.log_inv, neg_neg] using
      (Reserve.dominated_orders hp (inv_pos.mpr hn) counts).1 a ha
  · intro ceiling x
    by_contra! bad
    change q x < n⁻¹ * p x at bad
    rw [← div_eq_inv_mul] at bad
    have px : 0 < p x := (mul_nonneg (hq x) hn.le).trans_lt ((lt_div_iff₀ hn).mp bad)
    have qx := support x px
    let r := p x / q x
    have above : n < r := (lt_div_iff₀ qx).2 (by simpa only [mul_comm] using (lt_div_iff₀ hn).mp bad)
    have gap := sub_pos.mpr (Real.log_lt_log hn above)
    let s := (|Real.log (p x)| + 1) / (Real.log r - Real.log n)
    have hs : 0 < s := div_pos (by positivity) gap
    have term : p x * r ^ s ≤ Reserve.momentAt p q s := Finset.single_le_sum
      (fun y _ => mul_nonneg (hp.1 y) (Real.rpow_nonneg (div_nonneg (hp.1 y) (hq y)) _))
      (Finset.mem_univ x)
    have atom := Real.log_le_log (mul_pos px (Real.rpow_pos_of_pos (hn.trans above) s)) term
    rw [Real.log_mul px.ne' (Real.rpow_pos_of_pos (hn.trans above) s).ne',
      Real.log_rpow (hn.trans above)] at atom
    have bound := ceiling (s + 1) (by linarith)
    simp only [Reserve.divergence, show s + 1 ≠ 1 by linarith, ↓reduceIte, add_sub_cancel_right] at bound
    have upper := (div_le_iff₀ hs).mp bound
    have scale : s * (Real.log r - Real.log n) = |Real.log (p x)| + 1 := div_mul_cancel₀ _ gap.ne'
    change Real.log (Reserve.momentAt p q s) ≤ Real.log n * s at upper
    nlinarith only [atom, upper, scale, neg_abs_le (Real.log (p x))]

/-- The probability mass of each atom under the uniform panel reference. -/
def uniformPanelLaw (X : Type) [Fintype X] : X → ℝ := fun _ => 1 / (Fintype.card X : ℝ)

private theorem observed_probability_law {Ω X : Type} [MeasurableSpace Ω] [Fintype X]
    [MeasurableSpace X] [MeasurableSingletonClass X] (P : Measure Ω) [IsProbabilityMeasure P]
    {obs : Ω → X} (hm : Measurable obs) : IsLaw (Reserve.panelLaw P obs) := by
  refine ⟨fun _ => measureReal_nonneg, ?_⟩
  unfold Reserve.panelLaw
  rw [sum_measureReal_preimage_singleton _ (fun x _ => hm (measurableSet_singleton x))]
  simp

/-- The same pair of panel laws enters both comparisons, including at order
one. Only the source of pointwise domination changes. -/
theorem finite_reserved_panel_information_ceiling {Ω X : Type} [MeasurableSpace Ω] [Fintype X]
    [Nonempty X] [MeasurableSpace X] [MeasurableSingletonClass X]
    (P R : Measure Ω) [IsProbabilityMeasure P] [IsProbabilityMeasure R]
    (w : unitInterval) (hw : 0 < (w : ℝ)) (obs : Ω → X) (hm : Measurable obs)
    (counts : StateCountingReference (Reserve.panelLaw P obs) (Reserve.panelLaw (reservedForecast P R w) obs))
    {capacity : ℝ} (fits : Real.log (Fintype.card X : ℝ) ≤ capacity) {a : ℝ} (ha : 0 < a) :
    Reserve.divergence (Reserve.panelLaw P obs) (Reserve.panelLaw (reservedForecast P R w) obs) a ≤
      min capacity (-Real.log (w : ℝ)) := by
  have card_pos : 0 < (Fintype.card X : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have byCount := (Reserve.dominated_orders (observed_probability_law P hm)
    (inv_pos.mpr card_pos) counts).1 a ha
  rw [Real.log_inv, neg_neg] at byCount
  exact le_min (byCount.trans fits)
    ((Reserve.reserved_panel_all_orders P R w hw (fun _ => obs) (fun _ => hm) 0).1 a ha)

/-- An observer reads the same finite list of formulas in two pointed models.
The common baseline is a law on the sample space, before either readout. -/
structure BisimilarPanel (W V Being A B Ω : Type) [MeasurableSpace Ω] (k : ℕ) where
  left : FourPillarCosmos W Being A Ω
  right : FourPillarCosmos V Being B Ω
  sharedLaw : left.lawfulMeasure = right.lawfulMeasure
  formulas : Fin k → ModalFormula Being
  sampleLeft : Ω → W
  sampleRight : Ω → V
  bisimilar : ∀ ω, CreationPointedBisimilar left.modal.creation (sampleLeft ω)
    right.modal.creation (sampleRight ω)
  measurable_readout : Measurable (fun ω => modalPanelEval left.modal.creation formulas (sampleLeft ω))

variable {W V Being A B Ω : Type} [MeasurableSpace Ω] {k : ℕ}

def BisimilarPanel.lawful (P : BisimilarPanel W V Being A B Ω k) :=
  Reserve.panelLaw P.left.lawfulMeasure (fun ω => modalPanelEval P.left.modal.creation P.formulas (P.sampleLeft ω))

def BisimilarPanel.forecast (P : BisimilarPanel W V Being A B Ω k) :=
  Reserve.panelLaw P.right.cosmosForecast (fun ω => modalPanelEval P.right.modal.creation P.formulas (P.sampleRight ω))

/-- Transport the numerator through the bisimulation curtain before applying
the two finite-panel estimates to the right-hand model's readout. -/
theorem bisimilar_panel_information_ceiling (P : BisimilarPanel W V Being A B Ω k)
    (hw : 0 < (P.right.reserve : ℝ)) (counts : StateCountingReference P.lawful P.forecast)
    {capacity : ℝ} (fits : Real.log (Fintype.card (Fin k → Bool) : ℝ) ≤ capacity)
    {a : ℝ} (ha : 0 < a) :
    Reserve.divergence P.lawful P.forecast a ≤ min capacity (-Real.log (P.right.reserve : ℝ)) := by
  let readL := fun ω => modalPanelEval P.left.modal.creation P.formulas (P.sampleLeft ω)
  let readR := fun ω => modalPanelEval P.right.modal.creation P.formulas (P.sampleRight ω)
  have lock := fourPillar_bisimulation_curtain_and_hiddenness_double_lock P.left P.right P.sharedLaw hw
    (fun _ => P.formulas) (fun _ => P.sampleLeft) (fun _ => P.sampleRight) (fun _ => P.bisimilar)
    (fun _ => P.measurable_readout) (fun _ => univ) (fun _ => by simp)
  have reads : readL = readR := (lock.2.1 0).1
  have law : P.lawful = Reserve.panelLaw P.right.lawfulMeasure readR := (lock.2.1 0).2.2
  have measurableR : Measurable readR := reads ▸ P.measurable_readout
  rw [law] at counts ⊢
  exact finite_reserved_panel_information_ceiling P.right.lawfulMeasure P.right.providentialMeasure
    P.right.reserve hw readR measurableR counts fits ha

/-- Without any restriction on the forecast reference, the uniform-reference
divergence fits the finite cut and the actual forecast divergence fits the
reserve. Both inequalities use the very same cross-model observation panel. -/
theorem bisimilar_panel_unconditional_ceiling (P : BisimilarPanel W V Being A B Ω k)
    (hw : 0 < (P.right.reserve : ℝ)) {ℓ : ℝ} (L : CovariantLightSheet T)
    (fits : Real.log (Fintype.card (Fin k → Bool) : ℝ) ≤ bekensteinHawkingEntropy ℓ (L.radius T))
    {a : ℝ} (ha : 0 < a) :
    Reserve.divergence P.lawful (uniformPanelLaw (Fin k → Bool)) a ≤
      Real.log (Fintype.card (Fin k → Bool) : ℝ) ∧
    Real.log (Fintype.card (Fin k → Bool) : ℝ) ≤ bekensteinHawkingEntropy ℓ (L.radius T) ∧
    Reserve.divergence P.lawful P.forecast a ≤ -Real.log (P.right.reserve : ℝ) := by
  have law : IsLaw P.lawful := observed_probability_law _ P.measurable_readout
  have pos (x : Fin k → Bool) : 0 < uniformPanelLaw _ x := one_div_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
  have uniform := (state_counting_reference_iff_all_orders law (fun x => (pos x).le) (fun x _ => pos x)).mp
    (uniform_reference_counts_states law fun _ => rfl)
  have lock := fourPillar_bisimulation_curtain_and_hiddenness_double_lock P.left P.right P.sharedLaw hw
    (fun _ => P.formulas) (fun _ => P.sampleLeft) (fun _ => P.sampleRight) (fun _ => P.bisimilar)
    (fun _ => P.measurable_readout) (fun _ => univ) (fun _ => by simp)
  exact ⟨uniform a ha, fits, (lock.2.2.1 0).1 a ha⟩

/-- Area in Planck units of the sphere at the integrated optical horizon
of the three-dimensional flat spatial slicing. -/
def opticalHorizonEntropy (H ℓ t₀ : ℝ) : ℝ :=
  let g := deSitter (EuclideanSpace ℝ (Fin 3)) H
  bekensteinHawkingEntropy ℓ (g.scale t₀ * ∫ u in Ioi t₀, 1 / g.scale u)

theorem optical_horizon_entropy_eq {H ℓ : ℝ} (hH : 0 < H) (hℓ : 0 < ℓ) (t₀ : ℝ) :
    opticalHorizonEntropy H ℓ t₀ = deSitterEntropy H ℓ := by
  have h := deSitter_horizon_entropy_and_silence_coupling (EuclideanSpace ℝ (Fin 3)) hH hℓ t₀
  dsimp only [opticalHorizonEntropy]
  rw [h.1]
  exact h.2.1

/-- Both ceilings constrain one cross-model divergence. The hypothesis on
the state count uses the area of the observer's integrated optical horizon. -/
theorem curved_horizon_and_reserve_joint_information_ceiling (P : BisimilarPanel W V Being A B Ω k)
    {H ℓ : ℝ} (hH : 0 < H) (hℓ : 0 < ℓ) (t₀ : ℝ) (hw : 0 < (P.right.reserve : ℝ))
    (counts : StateCountingReference P.lawful P.forecast)
    (fits : Real.log (Fintype.card (Fin k → Bool) : ℝ) ≤ opticalHorizonEntropy H ℓ t₀)
    {a : ℝ} (ha : 0 < a) :
    Reserve.divergence P.lawful P.forecast a ≤ min (deSitterEntropy H ℓ) (-Real.log (P.right.reserve : ℝ)) := by
  rw [optical_horizon_entropy_eq hH hℓ] at fits
  exact bisimilar_panel_information_ceiling P hw counts fits ha

/-- The equality case locates the common boundary of the two strict regimes. -/
theorem horizon_vs_reserve_binding_crossover_iff (H ℓ : ℝ) {w : ℝ} (hw : 0 < w) :
    (deSitterEntropy H ℓ < -Real.log w ↔ w < Real.exp (-Real.pi / (H * ℓ) ^ 2)) ∧
    (-Real.log w < deSitterEntropy H ℓ ↔ Real.exp (-Real.pi / (H * ℓ) ^ 2) < w) ∧
    (deSitterEntropy H ℓ = -Real.log w ↔ w = Real.exp (-Real.pi / (H * ℓ) ^ 2)) := by
  rw [neg_div, ← deSitterEntropy]
  have ex := Real.exp_log hw
  constructor
  · rw [← ex, Real.exp_lt_exp, ex]
    constructor <;> intro h <;> linarith
  · constructor
    · rw [← ex, Real.exp_lt_exp, ex]
      constructor <;> intro h <;> linarith
    · rw [← ex, Real.exp_eq_exp, ex]
      constructor <;> intro eq <;> linarith

/-- Two honest reserve weights in the open unit interval, one on each side
of the threshold for the very same Hubble rate and Planck length. -/
theorem crossover_witnesses {H ℓ : ℝ} (hH : 0 < H) (hℓ : 0 < ℓ) :
    let S := deSitterEntropy H ℓ
    Real.exp (-2 * S) ∈ Ioo (0 : ℝ) 1 ∧ S < -Real.log (Real.exp (-2 * S)) ∧
    Real.exp (-S / 2) ∈ Ioo (0 : ℝ) 1 ∧ -Real.log (Real.exp (-S / 2)) < S := by
  intro S
  have pos : 0 < S := div_pos Real.pi_pos (sq_pos_of_pos (mul_pos hH hℓ))
  have threshold : -Real.pi / (H * ℓ) ^ 2 = -S := neg_div _ _
  have lo := (horizon_vs_reserve_binding_crossover_iff H ℓ (Real.exp_pos (-2 * S))).1
  have hi := (horizon_vs_reserve_binding_crossover_iff H ℓ (Real.exp_pos (-S / 2))).2.1
  rw [threshold] at lo hi
  exact ⟨⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (by linarith)⟩,
    lo.mpr (Real.exp_lt_exp.mpr (by linarith)), ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (by linarith)⟩,
    hi.mpr (Real.exp_lt_exp.mpr (by linarith))⟩

/-- A petition at a separation with this much spherical entropy capacity is
outside optical reach. The area comparison is converted back to a distance
before applying the causal law to the individual response. -/
theorem entropy_threshold_excludes_individual_response {E : Type*} [PseudoMetricSpace E]
    {H ℓ t₀ t s : ℝ} (hH : 0 < H) (hℓ : 0 < ℓ) (ht : t₀ ≤ t)
    {P : ResponsePlan (ℝ × E)} (locality : CausalOpenPlan (deSitter E H) P) {x y : E}
    (size : deSitterEntropy H ℓ ≤ bekensteinHawkingEntropy ℓ ((deSitter E H).scale t₀ * dist x y)) :
    ¬ Influences P (t, x) (s, y) := by
  have geom := deSitter_horizon_entropy_and_silence_coupling E hH hℓ t₀
  have far := (geom.2.2.2.2 x y).1.mpr size
  exact fun hit => curved_event_horizon_silence hH ht far s (individual_response_requires_edge locality hit).1

/-- The same emission epoch bounds the past affine length of a normalized null
ray and the future reach of a causal response plan. -/
theorem deSitter_affine_and_response_horizons (E : Type*) [PseudoMetricSpace E]
    {H ℓ : ℝ} (hH : 0 < H) (hℓ : 0 < ℓ) (t₀ : ℝ) :
    ((∀ s < t₀, nullLength (deSitter ℝ H).scale s t₀ < 1 / H) ∧
      ¬ PastComplete (Iio t₀) (fun s => nullLength (deSitter ℝ H).scale s t₀)) ∧
    ∀ (Pplan : ResponsePlan (ℝ × E)), CausalOpenPlan (deSitter E H) Pplan →
      ∀ t ≥ t₀, ∀ s (x y : E), opticalHorizonEntropy H ℓ t₀ ≤
        bekensteinHawkingEntropy ℓ ((deSitter E H).scale t₀ * dist x y) →
        ¬ Influences Pplan (t, x) (s, y) := by
  have short (s) (hs : s < t₀) : nullLength (deSitter ℝ H).scale s t₀ < 1 / H := by
    have avg := deSitter_null_average H hs
    have havg : 0 < nullAverage (deSitter ℝ H).scale s t₀ := avg.trans_gt hH
    have bound := normalized_null_bound (deSitter_regular H (uIcc s t₀)) hs havg
    rwa [avg] at bound
  refine ⟨⟨short, ?_⟩, ?_⟩
  · intro complete
    obtain ⟨s, hs, long⟩ := complete (1 / H)
    exact (short s hs).not_gt long
  · intro plan locality t ht s x y size
    rw [optical_horizon_entropy_eq hH hℓ] at size
    exact entropy_threshold_excludes_individual_response hH hℓ ht locality size

/-- In d + 1 dimensions timelike Ricci convergence forces the caustic wall.
With the cosmological constant included in the effective stress tensor,
the negative timelike Ricci contraction violates the strong energy condition
(SEC). The contracting congruence survives the comparison wall.
The four-dimensional null energy condition (NEC) is saturated on every
null direction. The expanding flat patch has a finite past affine budget. -/
theorem energy_condition_bifurcation_vs_deSitter {d H : ℝ} (hd : 0 < d) (hH : 0 < H) :
    (∀ {U : ℝ} (C : CongruenceEvolution U), C.d = d → C.θ 0 = -(d * H) →
      ConvergentRicci C → U < 1 / H) ∧
    ((∀ t : ℝ, d * riemannXtxt (deSitter ℝ H) (t, 0) = -d * H ^ 2 ∧
      d * riemannXtxt (deSitter ℝ H) (t, 0) < 0 ∧
      HasDerivAt (fun _ : ℝ => d * H)
        (-(1 / d) * (d * H) ^ 2 - d * riemannXtxt (deSitter ℝ H) (t, 0)) t) ∧
     (∀ U > 1 / H, ∃ C : CongruenceEvolution U, C.d = d ∧ C.θ = (fun _ => -(d * H)) ∧
       C.σSq = (fun _ => 0) ∧ C.Ric = (fun _ => -d * H ^ 2) ∧ ¬ ConvergentRicci C) ∧
     (∀ p v, intervalForm (deSitter (EuclideanSpace ℝ (Fin 3)) H) p v = 0 →
       deSitterRicci4 H p v = 0 ∧ 0 ≤ deSitterRicci4 H p v)) ∧
    ∀ t : ℝ, (∀ s < t, nullLength (deSitter ℝ H).scale s t < 1 / H) ∧
      ¬ PastComplete (Iio t) (fun s => nullLength (deSitter ℝ H).scale s t) := by
  refine ⟨?_, ⟨?_, ?_, ?_⟩, fun t => (deSitter_affine_and_response_horizons ℝ hH zero_lt_one t).1⟩
  · intro U C dim initial energy
    have bound := raychaudhuri_finite_time_caustic_wall C energy (initial ▸ neg_lt_zero.mpr (mul_pos hd hH))
    rwa [dim, initial, neg_div_neg_eq, show d / (d * H) = 1 / H by field_simp [hd.ne', hH.ne']] at bound
  · intro t
    rw [expanding_riemann]
    refine ⟨by ring, mul_neg_of_pos_of_neg hd (neg_lt_zero.mpr (sq_pos_of_pos hH)), ?_⟩
    apply (hasDerivAt_const t (d * H)).congr_deriv
    field_simp [hd.ne']
    ring
  · intro U hU
    have hu := ((one_div_pos.mpr hH).trans hU).le
    refine ⟨contractingDeSitter hu hd H, rfl, rfl, rfl, rfl, fun energy => ?_⟩
    exact (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hd) (sq_pos_of_pos hH)).not_ge (energy 0 ⟨le_rfl, hu⟩)
  · intro p v null
    have einstein : deSitterRicci4 H p v =
        3 * H ^ 2 * intervalForm (deSitter (EuclideanSpace ℝ (Fin 3)) H) p v := by
      rw [deSitterRicci4, expanding_riemann, intervalForm]
      simp only [deSitter, one_mul]
      ring
    rw [einstein, null, mul_zero]
    exact ⟨rfl, le_rfl⟩

/-! ## Sharp model witnesses -/

/-- The outer reserve weight is w. The other component has mass u on the
baseline atom, so the actual reference mass there is w + (1 - w)u. -/
def binaryReserveForecast (w u : unitInterval) : Fin 2 → ℝ :=
  let baseline := Measure.dirac (0 : Fin 2)
  Reserve.panelLaw (reservedForecast baseline (reservedForecast baseline (Measure.dirac 1) u) w) id

private theorem binary_forecast_atoms (w u : unitInterval) :
    binaryReserveForecast w u =
      ![(w : ℝ) + (1 - w) * u, 1 - ((w : ℝ) + (1 - w) * u)] := by
  funext i
  dsimp only [binaryReserveForecast, Reserve.panelLaw, preimage_id]
  rw [reservedForecast_mass, reservedForecast_mass]
  fin_cases i
  · simp [Measure.real]
  · simp [Measure.real]
    ring

private theorem one_bit_horizon :
    deSitterEntropy 1 (Real.sqrt (Real.pi / Real.log 2)) = Real.log 2 := by
  have bit : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [deSitterEntropy, one_mul, Real.sq_sqrt (div_pos Real.pi_pos bit).le]
  field_simp [Real.pi_ne_zero, bit.ne']

/-- A disjoint intervention leaves only the quarter reserve on the lawful
atom. Its divergence is twice the entropy of this one-bit horizon. -/
theorem disjoint_quarter_reserve_exceeds_one_bit :
    let ℓ := Real.sqrt (Real.pi / Real.log 2)
    let w : unitInterval := ⟨1 / 4, by norm_num, by norm_num⟩
    let p := Reserve.panelLaw (Measure.dirac (0 : Fin 2)) id
    let q := Reserve.panelLaw (reservedForecast (Measure.dirac (0 : Fin 2)) (Measure.dirac 1) w) id
    (∀ x, 0 < p x → 0 < q x) ∧ ¬ StateCountingReference p q ∧
    deSitterEntropy 1 ℓ = Real.log 2 ∧
    ∀ a : ℝ, Reserve.divergence p q a = Real.log 4 ∧ deSitterEntropy 1 ℓ < Reserve.divergence p q a := by
  intro ℓ w p q
  have atoms : p = ![1, 0] := by
    funext i
    fin_cases i <;> simp [p, Reserve.panelLaw, Measure.real]
  have mix : q = ![(1 / 4 : ℝ), 1 - 1 / 4] := by
    funext i
    dsimp only [q, Reserve.panelLaw, preimage_id]
    rw [reservedForecast_mass]
    fin_cases i <;> norm_num [Measure.real, w]
  rw [atoms, mix]
  refine ⟨?_, ?_, one_bit_horizon, ?_⟩
  · intro x
    fin_cases x <;> norm_num
  · intro counts
    have fail := counts 0
    norm_num at fail
  · intro a
    have sat := (Reserve.disjoint_reserve_saturates (by norm_num : (0 : ℝ) < 1 / 4)
      (by norm_num)).2.1 a
    rw [show -Real.log (1 / 4) = Real.log 4 by rw [one_div, Real.log_inv, neg_neg]] at sat
    rw [sat, one_bit_horizon]
    exact ⟨rfl, Real.log_lt_log (by norm_num) (by norm_num)⟩

/-- Calibrate one horizon to one bit. At a one-quarter reserve the uniform
forecast attains the horizon capacity. At a three-quarter reserve the
disjoint intervention attains the strictly smaller reserve capacity.
Both forecasts are probability mixtures on the same two observed states. -/
theorem one_bit_panel_attains_both_binding_regimes :
    let ℓ := Real.sqrt (Real.pi / Real.log 2)
    let p := Reserve.panelLaw (Measure.dirac (0 : Fin 2)) id
    let low : unitInterval := ⟨1 / 4, by norm_num, by norm_num⟩
    let high : unitInterval := ⟨3 / 4, by norm_num, by norm_num⟩
    let q₁ := binaryReserveForecast low ⟨1 / 3, by norm_num, by norm_num⟩
    let q₂ := binaryReserveForecast high 0
    0 < ℓ ∧ Real.log (Fintype.card (Fin 2) : ℝ) = deSitterEntropy 1 ℓ ∧
    deSitterEntropy 1 ℓ < -Real.log (low : ℝ) ∧ -Real.log (high : ℝ) < deSitterEntropy 1 ℓ ∧
    StateCountingReference p q₁ ∧ StateCountingReference p q₂ ∧
    ∀ a : ℝ, Reserve.divergence p q₁ a = deSitterEntropy 1 ℓ ∧
      Reserve.divergence p q₂ a = -Real.log (high : ℝ) := by
  intro ℓ p low high q₁ q₂
  have bit : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have length_pos : 0 < ℓ := Real.sqrt_pos.2 (div_pos Real.pi_pos bit)
  have capacity : deSitterEntropy 1 ℓ = Real.log 2 := one_bit_horizon
  have numerator : p = ![1, 0] := by
    funext i
    fin_cases i <;> simp [p, Reserve.panelLaw, Measure.real]
  have uniform : q₁ = ![(1 / 2 : ℝ), 1 - 1 / 2] := by
    dsimp only [q₁]
    rw [binary_forecast_atoms]
    norm_num [low]
  have disjoint : q₂ = ![(high : ℝ), 1 - (high : ℝ)] := by
    dsimp only [q₂]
    rw [binary_forecast_atoms]
    simp
  have log_half : -Real.log (1 / 2) = Real.log 2 := by rw [one_div, Real.log_inv, neg_neg]
  have threshold : Real.exp (-Real.pi / (1 * ℓ) ^ 2) = 1 / 2 := by
    rw [neg_div, ← deSitterEntropy, capacity, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2), one_div]
  have lo := (horizon_vs_reserve_binding_crossover_iff 1 ℓ (by norm_num [low] : 0 < (low : ℝ))).1
  have hi := (horizon_vs_reserve_binding_crossover_iff 1 ℓ (by norm_num [high] : 0 < (high : ℝ))).2.1
  rw [threshold] at lo hi
  refine ⟨length_pos, by rw [capacity]; norm_num, lo.mpr (by norm_num [low]),
    hi.mpr (by norm_num [high]), ?_, ?_, ?_⟩
  · apply uniform_reference_counts_states (observed_probability_law _ measurable_id)
    intro i
    rw [uniform]
    fin_cases i <;> norm_num
  · intro i
    rw [numerator, disjoint]
    fin_cases i <;> norm_num [high]
  · intro a
    rw [numerator, uniform, disjoint, capacity]
    exact ⟨((Reserve.disjoint_reserve_saturates (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num)).2.1 a).trans log_half,
      (Reserve.disjoint_reserve_saturates (by norm_num [high] : 0 < (high : ℝ)) high.property.2).2.1 a⟩

private theorem tan_rate {x : ℝ} (hx : Real.cos x ≠ 0) :
    HasDerivAt Real.tan (1 + Real.tan x ^ 2) x := by
  apply (Real.hasDerivAt_tan hx).congr_deriv
  rw [one_div, ← Real.inv_one_add_tan_sq hx, inv_inv]

/-- Every smooth segment before b realizes the same cotangent solution.
Its constant positive shear makes the angular comparison pole exactly b. -/
theorem positive_shear_sharp_focusing {d σ₀ b : ℝ} (hd : 0 < d) (hσ : 0 < σ₀) (hb : 0 < b)
    (acute : Real.sqrt (d * σ₀) / d * b < Real.pi / 2) :
    let k := Real.sqrt (d * σ₀)
    ∀ T ∈ Ico 0 b, ∃ C : CongruenceEvolution T, C.d = d ∧
      C.θ = (fun t => -k / Real.tan (k / d * (b - t))) ∧ C.σSq = (fun _ => σ₀) ∧
      C.Ric = (fun _ => 0) ∧ C.θ 0 < 0 ∧
      d / k * Real.arctan (-k / C.θ 0) = b ∧ T < b ∧ b < -d / C.θ 0 := by
  intro k T hT
  have hk : 0 < k := Real.sqrt_pos.2 (mul_pos hd hσ)
  have k2 : k ^ 2 = d * σ₀ := Real.sq_sqrt (mul_pos hd hσ).le
  let φ := fun t : ℝ => k / d * (b - t)
  have window (t) (ht : t ∈ Icc 0 T) : 0 < φ t ∧ φ t < Real.pi / 2 :=
    ⟨mul_pos (div_pos hk hd) (sub_pos.mpr (ht.2.trans_lt hT.2)),
      (mul_le_mul_of_nonneg_left (sub_le_self b ht.1) (div_pos hk hd).le).trans_lt acute⟩
  let C : CongruenceEvolution T := {
    time_nonneg := hT.1, d := d, dimension_pos := hd
    θ := fun t => -k / Real.tan (φ t), σSq := fun _ => σ₀, Ric := fun _ => 0
    shear_nonneg := fun _ _ => hσ.le
    equation := by
      intro t ht
      obtain ⟨lo, hi⟩ := window t ht
      have ht₁ := Real.tan_pos_of_pos_of_lt_pi_div_two lo hi
      have ht₂ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hi⟩
      have derivφ := ((hasDerivAt_const t b).sub (hasDerivAt_id t)).const_mul (k / d)
      apply ((hasDerivAt_const t (-k)).fun_div ((tan_rate ht₂.ne').comp t derivφ) ht₁.ne').congr_deriv
      rw [show σ₀ = k ^ 2 / d by rw [k2]; field_simp]
      change (0 * Real.tan (φ t) - (-k) * ((1 + Real.tan (φ t) ^ 2) * (k / d * (0 - 1)))) /
        Real.tan (φ t) ^ 2 = _
      field_simp [ht₁.ne', hd.ne']
      ring }
  have phase : φ 0 = k / d * b := by simp [φ]
  have pos := mul_pos (div_pos hk hd) hb
  have tanPos := Real.tan_pos_of_pos_of_lt_pi_div_two pos acute
  have init : C.θ 0 < 0 := by
    change -k / Real.tan (φ 0) < 0
    rw [phase]
    exact div_neg_of_neg_of_pos (neg_lt_zero.mpr hk) tanPos
  have pole : d / k * Real.arctan (-k / C.θ 0) = b := by
    change d / k * Real.arctan (-k / (-k / Real.tan (φ 0))) = b
    rw [phase, div_div_eq_mul_div, mul_div_cancel_left₀ _ (neg_ne_zero.mpr hk.ne'),
      Real.arctan_tan (by linarith [Real.pi_pos]) acute]
    change d / k * (k / d * b) = b
    field_simp [hk.ne', hd.ne']
  have sharp := shear_strictly_accelerates_focusing C (fun _ _ => le_rfl) init hσ (fun _ _ => le_rfl)
  change T < d / k * Real.arctan (-k / C.θ 0) ∧ d / k * Real.arctan (-k / C.θ 0) < -d / C.θ 0 at sharp
  rw [pole] at sharp
  exact ⟨C, rfl, rfl, rfl, rfl, init, pole, sharp⟩

private theorem comparison_pole {d : ℝ} (hd : 0 < d) (b : ℝ) :
    Tendsto (fun t : ℝ => d / (t - b)) (𝓝[<] b) atBot := by
  have shift : Tendsto (fun t : ℝ => t - b) (𝓝[<] b) (𝓝[<] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · have hc : ContinuousAt (fun t : ℝ => t - b) b := continuousAt_id.sub continuousAt_const
      simpa only [sub_self] using hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio b))
    · filter_upwards [self_mem_nhdsWithin (a := b) (s := Iio b)] with t ht
      change t - b < 0
      exact sub_neg.mpr (show t < b from ht)
  simpa only [Function.comp_def, div_eq_mul_inv] using
    (tendsto_const_mul_atBot_of_pos hd).2 (tendsto_inv_nhdsLT_zero.comp shift)

/-- If the same expansion survives on every segment short of the comparison
deadline, its left limit at that deadline is negative infinity. -/
theorem raychaudhuri_blowup_at_comparison_deadline {d : ℝ} {θ : ℝ → ℝ}
    (hd : 0 < d) (initial : θ 0 < 0)
    (smooth : ∀ t ∈ Ico 0 (-d / θ 0), ∃ C : CongruenceEvolution t,
      C.d = d ∧ C.θ = θ ∧ ConvergentRicci C) :
    Tendsto θ (𝓝[<] (-d / θ 0)) atBot := by
  let b := -d / θ 0
  have pos : 0 < b := div_pos_of_neg_of_neg (neg_lt_zero.mpr hd) initial
  apply tendsto_atBot_mono' _ _ (comparison_pole hd b)
  have start : ∀ᶠ t in 𝓝[<] b, 0 < t := (eventually_gt_nhds pos).filter_mono nhdsWithin_le_nhds
  filter_upwards [start, self_mem_nhdsWithin (a := b) (s := Iio b)] with t ht hb
  obtain ⟨C, dim, same, energy⟩ := smooth t ⟨ht.le, hb⟩
  have comparison := raychaudhuri_reciprocal_bound C energy (by rwa [same])
    (show t ∈ Icc 0 t from ⟨ht.le, le_rfl⟩)
  rw [same, dim] at comparison
  apply comparison.2.2.trans_eq
  have diff : t - b ≠ 0 := (sub_neg.mpr (show t < b from hb)).ne
  have eq : (t - b) * θ 0 = d + θ 0 * t := by
    dsimp [b]
    field_simp [initial.ne]
    ring
  rw [← eq]
  field_simp [diff, initial.ne]

def vacuumExpansion (d t : ℝ) : ℝ := d / (t - d)

def vacuumCongruence {d T : ℝ} (hd : 0 < d) (hT : 0 ≤ T) (before : T < d) : CongruenceEvolution T where
  time_nonneg := hT
  d := d
  dimension_pos := hd
  θ := vacuumExpansion d
  σSq := fun _ => 0
  Ric := fun _ => 0
  shear_nonneg := fun _ _ => le_rfl
  equation t ht := by
    have hn : t - d ≠ 0 := (sub_neg.mpr (ht.2.trans_lt before)).ne
    apply ((hasDerivAt_const t d).fun_div ((hasDerivAt_id t).sub_const d) hn).congr_deriv
    dsimp [vacuumExpansion]
    field_simp [hd.ne', hn]
    ring

private theorem vacuum_initial {d : ℝ} (hd : 0 < d) : vacuumExpansion d 0 = -1 := by
  simp [vacuumExpansion, hd.ne']

theorem timelike_focusing_witness :
    (∀ T ∈ Ico (0 : ℝ) 3, ∃ C : CongruenceEvolution T,
      C.d = 3 ∧ C.θ 0 = -1 ∧ C.θ = vacuumExpansion 3 ∧ ConvergentRicci C ∧ -C.d / C.θ 0 = 3) ∧
    Tendsto (vacuumExpansion 3) (𝓝[<] (3 : ℝ)) atBot := by
  let segments (T : ℝ) (ht : T ∈ Ico (0 : ℝ) 3) := vacuumCongruence (by norm_num : (0 : ℝ) < 3) ht.1 ht.2
  have init := vacuum_initial (by norm_num : (0 : ℝ) < 3)
  have pole : -(3 : ℝ) / vacuumExpansion 3 0 = 3 := by rw [init]; norm_num
  refine ⟨fun T ht => ⟨segments T ht, rfl, init, rfl, fun _ _ => le_rfl, pole⟩, ?_⟩
  have blow := raychaudhuri_blowup_at_comparison_deadline (by norm_num : (0 : ℝ) < 3)
    (init.trans_lt (by norm_num : (-1 : ℝ) < 0)) (fun t ht =>
      ⟨segments t ⟨ht.1, ht.2.trans_eq pole⟩, rfl, rfl, fun _ _ => le_rfl⟩)
  rwa [pole] at blow

/-- Unit initial radius and affine normalization give the cut radius
1 minus half the affine parameter, and exact zero shear and null Ricci. -/
def vacuumLightSheet {T : ℝ} (hT : 0 ≤ T) (before : T < 2) : CovariantLightSheet T where
  toCongruenceEvolution := vacuumCongruence (by norm_num : (0 : ℝ) < 2) hT before
  screenDimension := rfl
  nullConvergence := fun _ _ => le_rfl
  initiallyNonpositive := (vacuum_initial (by norm_num : (0 : ℝ) < 2)).le.trans (by norm_num)
  radius t := 1 - t / 2
  radius_pos t ht := by linarith [ht.2]
  area_transport t ht := by
    have hn : t - 2 ≠ 0 := (sub_neg.mpr (ht.2.trans_lt before)).ne
    have dr := (hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_id t).div_const 2)
    apply ((dr.pow 2).const_mul (4 * Real.pi)).congr_deriv
    change _ = 2 / (t - 2) * (4 * Real.pi * (1 - t / 2) ^ 2)
    dsimp
    field_simp [hn]
    ring

/-- A stationary spherical Killing horizon has positive constant area and
zero expansion, shear and Ricci on segments of arbitrary length. -/
theorem stationary_killing_horizon_witness {r₀ ℓ : ℝ} (hr : 0 < r₀) (hℓ : 0 < ℓ) (hT : 0 ≤ T) :
    ∃ L : CovariantLightSheet T, L.θ = (fun _ => 0) ∧ L.σSq = (fun _ => 0) ∧
      L.Ric = (fun _ => 0) ∧ L.radius = (fun _ => r₀) ∧
      bekensteinHawkingEntropy ℓ (L.radius T) = bekensteinHawkingEntropy ℓ r₀ ∧
      bekensteinHawkingEntropy ℓ (L.radius T) ≤
        bekensteinHawkingEntropy ℓ (L.radius 0) * (1 + L.θ 0 * T / 2) ^ 2 := by
  let L : CovariantLightSheet T := {
    time_nonneg := hT, d := 2, dimension_pos := by norm_num
    θ := fun _ => 0, σSq := fun _ => 0, Ric := fun _ => 0
    shear_nonneg := fun _ _ => le_rfl
    equation := fun t _ => by simpa using hasDerivAt_const t (0 : ℝ)
    screenDimension := rfl, nullConvergence := fun _ _ => le_rfl, initiallyNonpositive := le_rfl
    radius := fun _ => r₀, radius_pos := fun _ _ => hr
    area_transport := fun t _ => by simpa using hasDerivAt_const t (horizonArea r₀) }
  exact ⟨L, rfl, rfl, rfl, rfl, rfl, light_sheet_focused_entropy_ceiling L hℓ ⟨hT, le_rfl⟩⟩

/-- For Ricci c = 2m² the radius is cos(mt). The current ct/(4ℓ²)
saturates the FMW matter inequality at each point of the sheet. -/
def positiveRicciLightSheet {m : ℝ} (hm : 0 < m) (hT : 0 ≤ T) (before : m * T < Real.pi / 2) :
    CovariantLightSheet T := by
  have cosPos (t) (ht : t ∈ Icc 0 T) : 0 < Real.cos (m * t) := Real.cos_pos_of_mem_Ioo
    ⟨(neg_lt_zero.mpr (half_pos Real.pi_pos)).trans_le (mul_nonneg hm.le ht.1),
      (mul_le_mul_of_nonneg_left ht.2 hm.le).trans_lt before⟩
  exact {
    time_nonneg := hT, d := 2, dimension_pos := by norm_num
    θ := fun t => -(2 * m) * Real.tan (m * t), σSq := fun _ => 0, Ric := fun _ => 2 * m ^ 2
    shear_nonneg := fun _ _ => le_rfl
    equation := by
      intro t ht
      apply (((tan_rate (cosPos t ht).ne').comp t ((hasDerivAt_id t).const_mul m)).const_mul (-(2 * m))).congr_deriv
      ring
    screenDimension := rfl
    nullConvergence := fun _ _ => mul_nonneg (by norm_num) (sq_nonneg m)
    initiallyNonpositive := by simp
    radius := fun t => Real.cos (m * t), radius_pos := cosPos
    area_transport := by
      intro t ht
      have dr := (Real.hasDerivAt_cos (m * t)).comp t ((hasDerivAt_id t).const_mul m)
      apply ((dr.pow 2).const_mul (4 * Real.pi)).congr_deriv
      change _ = -(2 * m) * Real.tan (m * t) * (4 * Real.pi * Real.cos (m * t) ^ 2)
      rw [Real.tan_eq_sin_div_cos]
      dsimp
      field_simp [(cosPos t ht).ne'] }

/-- On the positive-Ricci cosine sheet the ratio of transported entropy to
area debit tends to one as the final cut approaches the initial cut. -/
private theorem positive_ricci_debit_ratio {m ℓ : ℝ} (hm : 0 < m) (hℓ : 0 < ℓ)
    (hT : 0 < T) (before : m * T < Real.pi / 2) (S : ℝ → ℝ)
    (transport : ∀ t, HasDerivAt S (2 * m ^ 2 / (4 * ℓ ^ 2) * t *
      horizonArea ((positiveRicciLightSheet hm hT.le before).radius t)) t) :
    let L := positiveRicciLightSheet hm hT.le before
    Tendsto (fun t => (S t - S 0) /
      (bekensteinHawkingEntropy ℓ (L.radius 0) - bekensteinHawkingEntropy ℓ (L.radius t)))
      (𝓝[>] 0) (𝓝 1) := by
  intro L
  let A := fun t => horizonArea (L.radius t)
  let q := 4 * ℓ ^ 2
  have hq : 0 < q := mul_pos (by norm_num) (sq_pos_of_pos hℓ)
  let flux := fun t => 2 * m ^ 2 / q * t * A t
  let loss := fun t => -(L.θ t * A t / q)
  have fRate (t) : HasDerivAt (fun u => S u - S 0) (flux t) t := (transport t).sub_const _
  have gRate (t) (ht : t ∈ Icc 0 T) :
      HasDerivAt (fun u => bekensteinHawkingEntropy ℓ (L.radius 0) - bekensteinHawkingEntropy ℓ (L.radius u))
        (loss t) t := by
    exact ((L.area_transport t ht).div_const q).const_sub _
  have signs (t) (ht : t ∈ Ioo 0 T) : 0 < Real.tan (m * t) ∧ 0 < A t :=
    ⟨Real.tan_pos_of_pos_of_lt_pi_div_two (mul_pos hm ht.1)
        ((mul_lt_mul_of_pos_left ht.2 hm).trans before),
      mul_pos (mul_pos (by norm_num) Real.pi_pos) (sq_pos_of_pos (L.radius_pos t (Ioo_subset_Icc_self ht)))⟩
  refine HasDerivAt.lhopital_zero_right_on_Ico hT (fun t _ => fRate t)
    (fun t ht => gRate t (Ioo_subset_Icc_self ht)) (fun t _ => (fRate t).continuousAt.continuousWithinAt)
    (fun t ht => (gRate t (Ico_subset_Icc_self ht)).continuousAt.continuousWithinAt) ?_ (sub_self _) (sub_self _) ?_
  · intro t ht
    obtain ⟨tanPos, areaPos⟩ := signs t ht
    exact neg_ne_zero.mpr (div_ne_zero
      (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (mul_ne_zero (by norm_num) hm.ne')) tanPos.ne') areaPos.ne')
      hq.ne')
  · have scale : Tendsto (fun t : ℝ => m * t) (𝓝[>] 0) (𝓝[≠] 0) := by
      apply tendsto_nhdsWithin_iff.mpr
      constructor
      · have continuity : ContinuousAt (fun t : ℝ => m * t) 0 := continuousAt_const.mul continuousAt_id
        have near : Tendsto (fun t : ℝ => m * t) (𝓝 0) (𝓝 (m * 0)) := continuity.tendsto
        rw [mul_zero] at near
        exact near.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with t ht
        exact (mul_pos hm (show 0 < t from ht)).ne'
    have ratio := (Real.tendsto_tan_div_nhdsNE_zero.comp scale).inv₀ one_ne_zero
    rw [inv_one] at ratio
    apply ratio.congr'
    filter_upwards [Ioo_mem_nhdsGT hT] with t ht
    obtain ⟨tanPos, areaPos⟩ := signs t ht
    change (Real.tan (m * t) / (m * t))⁻¹ =
      (2 * m ^ 2 / q * t * A t) / (-(-(2 * m) * Real.tan (m * t) * A t / q))
    rw [inv_div]
    field_simp [hm.ne', hq.ne', tanPos.ne', areaPos.ne']

/-- Both local FMW inequalities are attained. The current is strictly
increasing. Its strict two-cut bound becomes sharp in the short-sheet limit. -/
theorem positive_ricci_fmw_witness {m ℓ : ℝ} (hm : 0 < m) (hℓ : 0 < ℓ)
    (hT : 0 < T) (before : m * T < Real.pi / 2) :
    let L := positiveRicciLightSheet hm hT.le before
    let c := 2 * m ^ 2
    let current := fun t : ℝ => c / (4 * ℓ ^ 2) * t
    let S := fun t : ℝ => ∫ u in 0..t, current u * horizonArea (L.radius u)
    L.Ric = (fun _ => c) ∧ 0 < c ∧ L.σSq = (fun _ => 0) ∧ StrictMono current ∧
    current 0 = -(L.θ 0) / (4 * ℓ ^ 2) ∧
    (∀ u ∈ Icc 0 T, HasDerivAt current (L.Ric u / (4 * ℓ ^ 2)) u ∧ 0 < L.Ric u / (4 * ℓ ^ 2)) ∧
    0 < S T - S 0 ∧
    S T - S 0 < bekensteinHawkingEntropy ℓ (L.radius 0) - bekensteinHawkingEntropy ℓ (L.radius T) ∧
    S T - S 0 < bekensteinHawkingEntropy ℓ (L.radius 0) ∧
    Tendsto (fun t => (S t - S 0) /
      (bekensteinHawkingEntropy ℓ (L.radius 0) - bekensteinHawkingEntropy ℓ (L.radius t)))
      (𝓝[>] 0) (𝓝 1) := by
  intro L c current S
  have hc : 0 < c := mul_pos (by norm_num) (sq_pos_of_pos hm)
  have slope := div_pos hc (mul_pos (by norm_num : (0 : ℝ) < 4) (sq_pos_of_pos hℓ))
  have rate (u : ℝ) : HasDerivAt current (c / (4 * ℓ ^ 2)) u := by
    simpa only [current, id_eq, mul_one] using (hasDerivAt_id u).const_mul (c / (4 * ℓ ^ 2))
  have init : current 0 = -(L.θ 0) / (4 * ℓ ^ 2) := by
    change c / (4 * ℓ ^ 2) * 0 = -(-(2 * m) * Real.tan (m * 0)) / (4 * ℓ ^ 2)
    simp
  have cont : Continuous (fun u => current u * horizonArea (L.radius u)) := by
    change Continuous (fun u : ℝ => c / (4 * ℓ ^ 2) * u * (4 * Real.pi * Real.cos (m * u) ^ 2))
    fun_prop
  have transport (u : ℝ) : HasDerivAt S (current u * horizonArea (L.radius u)) u :=
    intervalIntegral.integral_hasDerivAt_right (cont.intervalIntegrable 0 u)
      cont.aestronglyMeasurable.stronglyMeasurableAtFilter cont.continuousAt
  have spent : 0 < S T - S 0 := by
    simp only [S, intervalIntegral.integral_same, sub_zero]
    apply intervalIntegral.intervalIntegral_pos_of_pos_on (cont.intervalIntegrable 0 T) _ hT
    intro u hu
    exact mul_pos (mul_pos slope hu.1) (mul_pos (mul_pos (by norm_num) Real.pi_pos)
      (sq_pos_of_pos (L.radius_pos u (Ioo_subset_Icc_self hu))))
  exact ⟨rfl, hc, rfl, fun _ _ h => mul_lt_mul_of_pos_left h slope, init, fun u _ => ⟨rate u, slope⟩,
    spent, positive_ricci_strict_entropy_debit L hℓ hT (fun _ _ => hc) current _ S
      (fun u _ => rate u) init.le (fun _ _ => le_rfl) (fun u _ => transport u),
    (covariant_entropy_of_ricci_controlled_current L hℓ current _ S (fun u _ => rate u)
      init.le (fun _ _ => le_rfl) (fun u _ => transport u) ⟨hT.le, le_rfl⟩).2,
    positive_ricci_debit_ratio hm hℓ hT before S transport⟩

theorem null_focusing_witness :
    (∀ T ∈ Ico (0 : ℝ) 2, ∃ L : CovariantLightSheet T, L.θ 0 = -1 ∧
      L.θ = vacuumExpansion 2 ∧ L.radius T = 1 - T / 2 ∧ -2 / L.θ 0 = 2) ∧
    Tendsto (vacuumExpansion 2) (𝓝[<] (2 : ℝ)) atBot := by
  have init := vacuum_initial (by norm_num : (0 : ℝ) < 2)
  have pole : -(2 : ℝ) / vacuumExpansion 2 0 = 2 := by rw [init]; norm_num
  refine ⟨fun _ ht => ⟨vacuumLightSheet ht.1 ht.2, init, rfl, rfl, pole⟩, ?_⟩
  have blow := raychaudhuri_blowup_at_comparison_deadline (by norm_num : (0 : ℝ) < 2)
    (init.trans_lt (by norm_num : (-1 : ℝ) < 0)) (fun t ht =>
      ⟨(vacuumLightSheet ht.1 (ht.2.trans_eq pole)).toCongruenceEvolution, rfl, rfl,
        (vacuumLightSheet ht.1 (ht.2.trans_eq pole)).nullConvergence⟩)
  rwa [pole] at blow

theorem deSitter_unit_rate_witness (t : ℝ) :
    3 * riemannXtxt (deSitter ℝ 1) (t, 0) = -3 ∧
    HasDerivAt (fun _ : ℝ => (3 : ℝ))
      (-(1 / 3) * 3 ^ 2 - 3 * riemannXtxt (deSitter ℝ 1) (t, 0)) t ∧
    ¬ PastComplete (Iio t) (fun s => nullLength (deSitter ℝ 1).scale s t) := by
  have h := energy_condition_bifurcation_vs_deSitter (by norm_num : (0 : ℝ) < 3) (by norm_num : (0 : ℝ) < 1)
  exact ⟨by simpa only [one_pow, mul_one] using (h.2.1.1 t).1,
    by simpa only [mul_one] using (h.2.1.1 t).2.2, (h.2.2 t).2⟩

/-- The two forecasts use distinct assessed finalities with the same sampled
modal worlds. The one-bit panel observes contingent presence of person one. -/
def witnessPanel : BisimilarPanel Bool Bool (Fin 4) Unit Unit (Fin 2) 1 where
  left := restorativeJointFourPillarWitness
  right := jointFourPillarWitness
  sharedLaw := rfl
  formulas := fun _ => .var (jointFourPillarWitness.personOf false)
  sampleLeft := fun ω => decide (ω = 1)
  sampleRight := fun ω => decide (ω = 1)
  bisimilar := fun _ => ⟨Eq, fun _ _ eq => by
    subst eq
    exact ⟨fun _ => Iff.rfl, fun v hv => ⟨v, hv, rfl⟩, fun v hv => ⟨v, hv, rfl⟩⟩, rfl⟩
  measurable_readout := Measurable.of_discrete

private theorem witness_counts : StateCountingReference witnessPanel.lawful witnessPanel.forecast := by
  intro x
  let C := jointFourPillarWitness
  let read := fun ω => modalPanelEval C.modal.creation witnessPanel.formulas (witnessPanel.sampleRight ω)
  change (Fintype.card (Fin 1 → Bool) : ℝ)⁻¹ * C.lawfulMeasure.real (read ⁻¹' {x}) ≤
    (reservedForecast C.lawfulMeasure C.providentialMeasure C.reserve).real (read ⁻¹' {x})
  rw [reservedForecast_mass]
  have half : (C.reserve : ℝ) = 1 / 2 := rfl
  rw [half]
  simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, pow_one, Nat.cast_ofNat, one_div]
  exact le_add_of_nonneg_right (mul_nonneg (by norm_num) measureReal_nonneg)

private theorem witnessPanel_divergence (a : ℝ) :
    Reserve.divergence witnessPanel.lawful witnessPanel.forecast a = Real.log 2 :=
  fourPillar_constructive_joint_witness.2.2.2.2.2.1 a

/-- A smaller outer reserve and an overlapping intervention keep the forecast
of the two actual modal readouts unchanged. -/
def focusingPanel : BisimilarPanel Bool Bool (Fin 4) Unit Unit (Fin 2) 1 :=
  let C := jointFourPillarWitness
  let overlap : unitInterval := ⟨15 / 31, by norm_num, by norm_num⟩
  { witnessPanel with right := { C with
      reserve := ⟨1 / 32, by norm_num, by norm_num⟩
      providentialMeasure := reservedForecast C.lawfulMeasure C.providentialMeasure overlap
      providentialProb := inferInstance } }

private theorem focusingPanel_forecast : focusingPanel.forecast = witnessPanel.forecast := by
  funext x
  let C := jointFourPillarWitness
  let event := (fun ω => modalPanelEval C.modal.creation witnessPanel.formulas (witnessPanel.sampleRight ω)) ⁻¹' {x}
  let w : unitInterval := ⟨1 / 32, by norm_num, by norm_num⟩
  let u : unitInterval := ⟨15 / 31, by norm_num, by norm_num⟩
  change (reservedForecast C.lawfulMeasure (reservedForecast C.lawfulMeasure C.providentialMeasure u) w).real event =
    (reservedForecast C.lawfulMeasure C.providentialMeasure C.reserve).real event
  simp only [reservedForecast_mass]
  change 1 / 32 * _ + (1 - 1 / 32) * (15 / 31 * _ + (1 - 15 / 31) * _) = 1 / 2 * _ + (1 - 1 / 2) * _
  ring

private theorem focusingPanel_counts : StateCountingReference focusingPanel.lawful focusingPanel.forecast :=
  (congrArg (StateCountingReference witnessPanel.lawful) focusingPanel_forecast).mpr witness_counts

private theorem focusingPanel_divergence (a : ℝ) :
    Reserve.divergence focusingPanel.lawful focusingPanel.forecast a = Real.log 2 :=
  (congrArg (fun q => Reserve.divergence witnessPanel.lawful q a) focusingPanel_forecast).trans
    (witnessPanel_divergence a)

private theorem focusingPanel_reserve : -Real.log (focusingPanel.right.reserve : ℝ) = 5 * Real.log 2 := by
  change -Real.log (1 / 32) = 5 * Real.log 2
  calc -Real.log (1 / 32) = Real.log 32 := by rw [one_div, Real.log_inv, neg_neg]
       _ = Real.log ((2 : ℝ) ^ 5) := congrArg Real.log (by norm_num)
       _ = _ := Real.log_pow 2 5

private theorem half_planck_length_and_radius (s : ℝ) :
    deSitterEntropy 1 (s / 2) = 4 * deSitterEntropy 1 s ∧
    bekensteinHawkingEntropy (s / 2) (1 / 2) = deSitterEntropy 1 s := by
  simp only [deSitterEntropy, bekensteinHawkingEntropy_eq, one_mul, div_eq_mul_inv,
    mul_inv_rev, inv_inv, mul_pow, inv_pow]
  constructor <;> ring

/-- One concrete four-pillar panel attains the focusing ceiling. Its initial
horizon also lies below the reserve ceiling. In nats the three capacities
are respectively one, four and five times log 2. -/
theorem bisimilar_panel_attains_focusing_ceiling :
    let P := focusingPanel
    let L := vacuumLightSheet (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (1 : ℝ) < 2)
    let ℓ := Real.sqrt (Real.pi / Real.log 2) / 2
    0 < ℓ ∧ L.radius 0 = 1 ∧ L.θ 0 < 0 ∧ StateCountingReference P.lawful P.forecast ∧
    bekensteinHawkingEntropy ℓ (L.radius 1) = Real.log (Fintype.card (Fin 1 → Bool) : ℝ) ∧
    deSitterEntropy 1 ℓ < -Real.log (P.right.reserve : ℝ) ∧
    deSitterEntropy 1 ℓ * (1 + L.θ 0 * 1 / 2) ^ 2 < -Real.log (P.right.reserve : ℝ) ∧
    ∀ a > 0, Reserve.divergence P.lawful P.forecast a = bekensteinHawkingEntropy ℓ (L.radius 1) ∧
      Reserve.divergence P.lawful P.forecast a = deSitterEntropy 1 ℓ * (1 + L.θ 0 * 1 / 2) ^ 2 := by
  intro P L ℓ
  have bit : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have lengthPos : 0 < ℓ := half_pos (Real.sqrt_pos.2 (div_pos Real.pi_pos bit))
  have init : L.θ 0 = -1 := vacuum_initial (by norm_num)
  have sizes := half_planck_length_and_radius (Real.sqrt (Real.pi / Real.log 2))
  have initialSize : deSitterEntropy 1 ℓ = 4 * Real.log 2 :=
    sizes.1.trans (congrArg (4 * ·) one_bit_horizon)
  have cut : bekensteinHawkingEntropy ℓ (L.radius 1) = Real.log 2 := by
    change bekensteinHawkingEntropy ℓ (1 - 1 / 2) = Real.log 2
    exact (congrArg (bekensteinHawkingEntropy ℓ) (by norm_num : (1 : ℝ) - 1 / 2 = 1 / 2)).trans
      (sizes.2.trans one_bit_horizon)
  have focused : deSitterEntropy 1 ℓ * (1 + L.θ 0 * 1 / 2) ^ 2 = Real.log 2 := by
    rw [initialSize, init]
    ring
  refine ⟨lengthPos, by change 1 - (0 : ℝ) / 2 = 1; norm_num, init.trans_lt (by norm_num),
    focusingPanel_counts, cut.trans (by
      rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, pow_one, Nat.cast_ofNat]), ?_, ?_, ?_⟩
  · exact initialSize.trans_lt ((by linarith only [bit] : 4 * Real.log 2 < 5 * Real.log 2).trans_eq
      focusingPanel_reserve.symm)
  · exact focused.trans_lt ((by linarith only [bit] : Real.log 2 < 5 * Real.log 2).trans_eq
      focusingPanel_reserve.symm)
  · intro a _
    exact ⟨(focusingPanel_divergence a).trans cut.symm, (focusingPanel_divergence a).trans focused.symm⟩

/-- One emission epoch fixes the three-dimensional optical screen, the normalized
past null budget, and the future response horizon. Raychaudhuri controls both
the surviving cut and the FMW current. State counting adds a bound on the
actual forecast divergence to the unconditional two-reference panel bounds. -/
theorem wave9_raychaudhuri_focusing_and_horizon_entropy_master {E : Type} [PseudoMetricSpace E]
    (L : CovariantLightSheet T) (P : BisimilarPanel W V Being A B Ω k)
    {H ℓ : ℝ} (hH : 0 < H) (hℓ : 0 < ℓ) (t₀ : ℝ)
    (screen : L.radius 0 = (deSitter (EuclideanSpace ℝ (Fin 3)) H).scale t₀ * silenceRadius H t₀)
    (contracting : L.θ 0 < 0) (current currentSlope S : ℝ → ℝ)
    (rate : ∀ u ∈ Icc 0 T, HasDerivAt current (currentSlope u) u)
    (initial : current 0 ≤ -(L.θ 0) / (4 * ℓ ^ 2))
    (matter : ∀ u ∈ Icc 0 T, currentSlope u ≤ L.Ric u / (4 * ℓ ^ 2))
    (transport : ∀ u ∈ Icc 0 T, HasDerivAt S (current u * horizonArea (L.radius u)) u)
    (hw : 0 < (P.right.reserve : ℝ))
    (fits : Real.log (Fintype.card (Fin k → Bool) : ℝ) ≤ bekensteinHawkingEntropy ℓ (L.radius T))
    {a : ℝ} (ha : 0 < a) :
    let horizon := opticalHorizonEntropy H ℓ t₀
    let cut := bekensteinHawkingEntropy ℓ (L.radius T)
    let focused := horizon * (1 + L.θ 0 * T / 2) ^ 2
    let debit := S T - S 0
    let D := Reserve.divergence P.lawful P.forecast a
    T < -2 / L.θ 0 ∧
    (cut ≤ focused ∧ debit ≤ horizon - cut ∧ debit < horizon) ∧
    (Reserve.divergence P.lawful (uniformPanelLaw (Fin k → Bool)) a ≤ Real.log (Fintype.card (Fin k → Bool) : ℝ) ∧
      Real.log (Fintype.card (Fin k → Bool) : ℝ) ≤ cut ∧ D ≤ -Real.log (P.right.reserve : ℝ)) ∧
    (StateCountingReference P.lawful P.forecast →
      D ≤ min (deSitterEntropy H ℓ) (-Real.log (P.right.reserve : ℝ)) ∧
      D ≤ min focused (min (horizon - debit) (-Real.log (P.right.reserve : ℝ)))) ∧
    ((∀ s < t₀, nullLength (deSitter ℝ H).scale s t₀ < 1 / H) ∧
      ¬ PastComplete (Iio t₀) (fun s => nullLength (deSitter ℝ H).scale s t₀)) ∧
    ∀ (Pplan : ResponsePlan (ℝ × E)), CausalOpenPlan (deSitter E H) Pplan →
      ∀ t ≥ t₀, ∀ s (x y : E), horizon ≤ bekensteinHawkingEntropy ℓ ((deSitter E H).scale t₀ * dist x y) →
        ¬ Influences Pplan (t, x) (s, y) := by
  intro horizon cut focused debit D
  have endpt : T ∈ Icc 0 T := ⟨L.time_nonneg, le_rfl⟩
  have start : bekensteinHawkingEntropy ℓ (L.radius 0) = horizon := by
    dsimp only [horizon, opticalHorizonEntropy]
    rw [deSitter_horizon_integral hH t₀, screen]
    rfl
  have focus := light_sheet_focused_entropy_ceiling L hℓ endpt
  obtain ⟨charged, strict⟩ := covariant_entropy_of_ricci_controlled_current L hℓ
    current currentSlope S rate initial matter transport endpt
  rw [start] at focus charged strict
  obtain ⟨past, silence⟩ := deSitter_affine_and_response_horizons E hH hℓ t₀
  refine ⟨(light_sheet_remains_nonpositive_until_caustic L).2 contracting, ⟨focus, charged, strict⟩,
    bisimilar_panel_unconditional_ceiling P hw L fits ha, ?_, past, silence⟩
  intro counts
  have shrinks : cut ≤ horizon := by
    rw [← start]
    exact div_le_div_of_nonneg_right (light_sheet_area_antitone L ⟨le_rfl, L.time_nonneg⟩ endpt L.time_nonneg)
      (mul_nonneg (by norm_num) (sq_nonneg ℓ))
  have whole := curved_horizon_and_reserve_joint_information_ceiling P hH hℓ t₀ hw counts (fits.trans shrinks) ha
  have space := (le_min_iff.mp (bisimilar_panel_information_ceiling P hw counts fits ha)).1
  exact ⟨whole, le_min (space.trans focus)
    (le_min (space.trans (by linarith only [charged])) (le_min_iff.mp whole).2)⟩

/- A unit affine interval transports 7π/12 in a constant FMW current. At the
same epoch the one-bit modal panel fits the surviving π/4 cut, every past
null segment is shorter than one, and a unit spatial separation is silent. -/
#ddf_witness wave9_raychaudhuri_focusing_and_horizon_entropy_master :
    ∀ a : ℝ, 0 < a →
    let L := vacuumLightSheet (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (1 : ℝ) < 2)
    let S := fun t : ℝ => Real.pi * (t - t ^ 2 / 2 + t ^ 3 / 12)
    let horizon := opticalHorizonEntropy 1 1 0
    let cut := bekensteinHawkingEntropy 1 (L.radius 1)
    let D := Reserve.divergence witnessPanel.lawful witnessPanel.forecast a
    (1 < -2 / L.θ 0 ∧ -2 / L.θ 0 = 2) ∧
    (cut = Real.pi / 4 ∧ cut ≤ horizon * (1 + L.θ 0 * 1 / 2) ^ 2) ∧
    (S 1 - S 0 = 7 * Real.pi / 12 ∧ S 1 - S 0 ≤ horizon - cut ∧ S 1 - S 0 < horizon) ∧
    (D = Real.log 2 ∧ D ≤ -Real.log (witnessPanel.right.reserve : ℝ) ∧
      D ≤ min (horizon * (1 + L.θ 0 * 1 / 2) ^ 2)
        (min (horizon - (S 1 - S 0)) (-Real.log (witnessPanel.right.reserve : ℝ)))) ∧
    ((∀ s < 0, nullLength (deSitter ℝ 1).scale s 0 < 1) ∧
      ¬ PastComplete (Iio 0) (fun s => nullLength (deSitter ℝ 1).scale s 0)) ∧
    ∀ plan : ResponsePlan (ℝ × ℝ), CausalOpenPlan (deSitter ℝ 1) plan →
      ∀ t ≥ 0, ∀ s, ¬ Influences plan (t, 0) (s, 1) := by
  intro a ha L S horizon cut D
  have init : L.θ 0 = -1 := vacuum_initial (by norm_num)
  have finish : cut = Real.pi / 4 := by
    change bekensteinHawkingEntropy 1 (1 - 1 / 2) = Real.pi / 4
    rw [bekensteinHawkingEntropy_eq]
    ring
  have fits : Real.log (Fintype.card (Fin 1 → Bool) : ℝ) ≤ cut := by
    rw [finish]
    simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, pow_one, Nat.cast_ofNat]
    linarith [Real.log_two_lt_d9, Real.pi_gt_three]
  have flux (u : ℝ) : HasDerivAt S ((1 / 4) * horizonArea (L.radius u)) u := by
    have du := hasDerivAt_id u
    apply (((du.sub ((du.pow 2).div_const 2)).add ((du.pow 3).div_const 12)).const_mul Real.pi).congr_deriv
    change _ = 1 / 4 * (4 * Real.pi * (1 - u / 2) ^ 2)
    dsimp
    ring
  have bound := wave9_raychaudhuri_focusing_and_horizon_entropy_master (E := ℝ) L witnessPanel
      (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 1) 0
      (by change 1 - (0 : ℝ) / 2 = Real.exp (1 * 0) * (Real.exp (-1 * 0) / 1); norm_num)
      (init.trans_lt (by norm_num)) (fun _ => 1 / 4) (fun _ => 0) S
      (fun u _ => hasDerivAt_const u _) (by rw [init]; norm_num) (fun _ _ => by change 0 ≤ 0 / _; norm_num)
      (fun u _ => flux u) (by change (0 : ℝ) < 1 / 2; norm_num) fits ha
  refine ⟨⟨bound.1, by rw [init]; norm_num⟩, ⟨finish, bound.2.1.1⟩,
    ⟨by dsimp [S]; ring, bound.2.1.2⟩,
    ⟨witnessPanel_divergence a, bound.2.2.1.2.2, (bound.2.2.2.1 witness_counts).2⟩,
    ⟨by simpa only [div_one] using bound.2.2.2.2.1.1, bound.2.2.2.2.1.2⟩, ?_⟩
  intro plan locality t ht s
  apply bound.2.2.2.2.2 plan locality t ht s 0 1
  have radius : (deSitter ℝ 1).scale 0 * dist (0 : ℝ) 1 = 1 / 1 := by
    change Real.exp (1 * 0) * dist (0 : ℝ) 1 = 1 / 1
    rw [mul_zero, Real.exp_zero, one_mul, dist_zero_left, norm_one, div_one]
  exact ((optical_horizon_entropy_eq zero_lt_one zero_lt_one 0).trans
    ((deSitter_entropy_of_radius 1 1).symm.trans (congrArg (bekensteinHawkingEntropy 1) radius.symm))).le

/-! ## Typed constraint transfers and kernel checks -/

def wave9RaychaudhuriEntropyTransfers : List ConstraintTransfer :=
  [ { bridgeId := "XFER.W9GRH.FOCUSING"
      sourceNode := .r1_disposition
      targetNode := .informationalQuantumSubstrate
      sourceLawName := (``raychaudhuri_reciprocal_bound).toString
      targetConsequenceName := (``light_sheet_focused_entropy_ceiling).toString
      kind := .forbids
      eliminates := ["Surviving entropy capacity above the quadratic focusing profile"]
      pricesOrShapes := "Initial contraction fixes the maximum area left at each smooth affine time."
      leavesOpen := "Stronger focusing can leave less area for the observer."
      regime := "A contracting spherical null sheet under null convergence." }
  , { bridgeId := "XFER.W9GRH.SILENCE"
      sourceNode := .r2_causalRole
      targetNode := .r9_ultimateTelos
      sourceLawName := (``normalized_null_bound).toString
      targetConsequenceName := (``deSitter_affine_and_response_horizons).toString
      kind := .forbids
      eliminates := ["Unlimited past affine length", "An individually causal response across the optical horizon"]
      pricesOrShapes := "One Hubble rate fixes the past affine ceiling and the future entropy threshold."
      leavesOpen := "Petitions inside the horizon can participate in a causal response."
      regime := "Positive Hubble rate in the flat de Sitter slicing." }
  , { bridgeId := "XFER.W9GRH.RESERVE"
      sourceNode := .r9_ultimateTelos
      targetNode := .informationalQuantumSubstrate
      sourceLawName := (``Reserve.reserved_panel_all_orders).toString
      targetConsequenceName := (``finite_reserved_panel_information_ceiling).toString
      kind := .prices
      eliminates := ["A divergence above the smaller of the two capacities on the observed panel"]
      pricesOrShapes := "The lawful weight bounds the same likelihood ratios as the state count."
      leavesOpen := "Either ceiling can be tighter."
      regime := "Positive reserve and a state-counting reference on a finite panel." }
  , { bridgeId := "XFER.W9GRH.CURTAIN"
      sourceNode := .layer0Ground
      targetNode := .informationalQuantumSubstrate
      sourceLawName := (``fourPillar_bisimulation_curtain_and_hiddenness_double_lock).toString
      targetConsequenceName := (``bisimilar_panel_information_ceiling).toString
      kind := .shapes
      eliminates := ["A change in the lawful panel distribution caused by pointed bisimulation"]
      pricesOrShapes := "Transport of the actual numerator law preserves the joint ceiling."
      leavesOpen := "Different finality assessments can share the same modal readouts."
      regime := "Two four-pillar models, a shared baseline and bisimilar samples." }
  , { bridgeId := "XFER.W9GRH.CROSSOVER"
      sourceNode := .r1_disposition
      targetNode := .r9_ultimateTelos
      sourceLawName := (``horizon_vs_reserve_binding_crossover_iff).toString
      targetConsequenceName := (``one_bit_panel_attains_both_binding_regimes).toString
      kind := .leavesOpen
      eliminates := ["A single universally binding ceiling for one fixed horizon"]
      pricesOrShapes := "The horizon entropy sets the exact exponential threshold for the reserve."
      leavesOpen := "Strictly interior reserve weights realize both orderings."
      regime := "Positive Planck length and Hubble rate." }
  , { bridgeId := "XFER.W9GRH.LIGHTSHEET"
      sourceNode := .r2_causalRole
      targetNode := .informationalQuantumSubstrate
      sourceLawName := (``covariant_entropy_of_ricci_controlled_current).toString
      targetConsequenceName := (``wave9_raychaudhuri_focusing_and_horizon_entropy_master).toString
      kind := .prices
      eliminates := ["Double counting transported entropy and the information on the surviving cut"]
      pricesOrShapes := "Entropy crossing the null sheet debits the initial horizon capacity."
      leavesOpen := "The reserve can still bind on the remaining observation panel."
      regime := "Smooth contracting null cuts with an initial current bound and a Ricci-controlled current slope." } ]

theorem wave9RaychaudhuriEntropyTransfers_verified :
    wave9RaychaudhuriEntropyTransfers.length = 6 ∧
    (wave9RaychaudhuriEntropyTransfers.map ConstraintTransfer.bridgeId).Nodup ∧
    (∀ tr ∈ wave9RaychaudhuriEntropyTransfers, tr.bridgeId.toList.take "XFER.W9GRH.".length = "XFER.W9GRH.".toList) ∧
    ∀ kind : TransferKind, kind ∈ wave9RaychaudhuriEntropyTransfers.map ConstraintTransfer.kind := by
  refine ⟨rfl, by decide, by decide, ?_⟩
  intro kind
  cases kind <;> decide

open DDF.Meta.KernelHygieneAndVacuityAudit in
#ddf_audit_frontier_module {
  label := "Raychaudhuri Focusing and Covariant Horizon Entropy"
  master := some ``wave9_raychaudhuri_focusing_and_horizon_entropy_master
  requireMasterWitness := true
  auditNonVacuous := true
  checkAllLocalStructures := true
  checkStructureFieldsLive := [``CongruenceEvolution, ``CovariantLightSheet, ``BisimilarPanel]
  transfers := AuditTransfer.ofList wave9RaychaudhuriEntropyTransfers
  reachabilityMode := .directPruned
  bridgeIdPrefix := "XFER.W9GRH."
  -- Standalone ODE target `light_sheet_focused_entropy_ceiling` (`XFER.W9GRH.FOCUSING`) invokes zero imported DDF theorems.
  requireImportedSources := false
  requireAllFourKinds := true
  expectedTransferCount := some 6
}

end

end DDF.UnifiedReality.QuantumAndRelativity.RaychaudhuriFocusingAndCovariantHorizonEntropy
