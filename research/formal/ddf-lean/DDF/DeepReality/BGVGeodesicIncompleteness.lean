import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Analysis.SpecialFunctions.Artanh
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Average expansion and past geodesic length

Time increases from the past endpoint `s` to the observation event `t`.
The proper-time calculation uses the first integral of a spatially flat
Robertson-Walker timelike geodesic. The momentum parameter is per unit rest
mass. For a null geodesic the affine parameter is normalized at observation.

The proper-parameter result also applies to a general BGV observer once its
relative Lorentz factor satisfies the geodesic evolution equation. The
development concerns the parameter length of the specified trajectory.
-/

namespace DDF.DeepReality.BGVGeodesicIncompleteness

noncomputable section

open Set MeasureTheory
open scoped Topology

/-- The endpoint function for a non-comoving timelike observer. -/
def timelikeF (g : ℝ) : ℝ := (Real.log (g + 1) - Real.log (g - 1)) / 2

theorem timelikeF_eq_log {g : ℝ} (hg : 1 < g) :
    timelikeF g = Real.log ((g + 1) / (g - 1)) / 2 := by
  rw [Real.log_div (by linarith) (by linarith), timelikeF]

theorem timelikeF_pos {g : ℝ} (hg : 1 < g) : 0 < timelikeF g := by
  unfold timelikeF
  have h := Real.log_lt_log (by linarith : 0 < g - 1) (by linarith : g - 1 < g + 1)
  linarith

/-- The differential identity underlying the timelike endpoint estimate. -/
theorem hasDerivAt_timelikeF {g : ℝ} (hg : 1 < g) :
    HasDerivAt timelikeF (-(1 / (g ^ 2 - 1))) g := by
  have hd := ((((hasDerivAt_id g).add_const 1).log (by dsimp; linarith)).sub
    (((hasDerivAt_id g).sub_const 1).log (by dsimp; linarith))).div_const 2
  refine hd.congr_deriv ?_
  dsimp
  field_simp [show g - 1 ≠ 0 by linarith, show g + 1 ≠ 0 by linarith,
    show g ^ 2 - 1 ≠ 0 by nlinarith [sq_nonneg (g - 1)]]
  ring

/-- Kinematic form in proper time. The input is the BGV relative-motion law
`γ' = -(γ² - 1)H` along one geodesic. -/
theorem properParameter_identity {γ H : ℝ → ℝ} {s t : ℝ}
    (hg : ∀ u ∈ uIcc s t, 1 < γ u)
    (motion : ∀ u ∈ uIcc s t, HasDerivAt γ (-(γ u ^ 2 - 1) * H u) u)
    (hH : IntervalIntegrable H volume s t) :
    (∫ u in s..t, H u) = timelikeF (γ t) - timelikeF (γ s) := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt _ hH
  intro u hu
  have h := hg u hu
  refine ((hasDerivAt_timelikeF h).comp u (motion u hu)).congr_deriv ?_
  field_simp [show γ u ^ 2 - 1 ≠ 0 by nlinarith [sq_nonneg (γ u - 1)]]

theorem properParameter_bound {γ H : ℝ → ℝ} {s t h : ℝ} (hst : s < t) (hh : 0 < h)
    (hg : ∀ u ∈ uIcc s t, 1 < γ u)
    (motion : ∀ u ∈ uIcc s t, HasDerivAt γ (-(γ u ^ 2 - 1) * H u) u)
    (hH : IntervalIntegrable H volume s t) (havg : h ≤ (∫ u in s..t, H u) / (t - s)) :
    t - s < timelikeF (γ t) / h := by
  apply (lt_div_iff₀ hh).2
  have hm := (le_div_iff₀ (sub_pos.mpr hst)).mp havg
  rw [properParameter_identity hg motion hH] at hm
  linarith [timelikeF_pos (hg s left_mem_uIcc)]

/-- Local regularity allows a scale factor to be specified on just the region
occupied by a segment. -/
structure RegularOn (a : ℝ → ℝ) (I : Set ℝ) : Prop where
  pos : ∀ x ∈ I, 0 < a x
  diff : ∀ x ∈ I, DifferentiableAt ℝ a x
  continuousDeriv : ContinuousOn (deriv a) I

def hubble (a : ℝ → ℝ) (t : ℝ) : ℝ := deriv a t / a t

def lorentz (a : ℝ → ℝ) (p t : ℝ) : ℝ := √(1 + (p / a t) ^ 2)

def properDensity (a : ℝ → ℝ) (p t : ℝ) : ℝ := 1 / lorentz a p t

def properTime (a : ℝ → ℝ) (p s t : ℝ) : ℝ := ∫ x in s..t, properDensity a p x

def expansionIntegral (a : ℝ → ℝ) (p s t : ℝ) : ℝ :=
  ∫ x in s..t, hubble a x * properDensity a p x

def averageExpansion (a : ℝ → ℝ) (p s t : ℝ) : ℝ :=
  expansionIntegral a p s t / properTime a p s t

/-- Positive conserved momentum magnitude from signed initial spatial
four-velocity in a comoving orthonormal frame. -/
def momentum (a : ℝ → ℝ) (v₀ t₀ : ℝ) : ℝ := |v₀ * a t₀|

theorem momentum_pos {a : ℝ → ℝ} {v₀ t₀ : ℝ} (hv : v₀ ≠ 0) (ha : 0 < a t₀) :
    0 < momentum a v₀ t₀ := abs_pos.mpr (mul_ne_zero hv ha.ne')

theorem lorentz_from_initial (a : ℝ → ℝ) (v₀ t₀ t : ℝ) :
    lorentz a (momentum a v₀ t₀) t = √(1 + (v₀ * a t₀ / a t) ^ 2) := by
  simp only [lorentz, momentum, div_pow, sq_abs]

theorem lorentz_pos (a : ℝ → ℝ) (p t : ℝ) : 0 < lorentz a p t := by
  unfold lorentz
  positivity

theorem one_lt_lorentz {a : ℝ → ℝ} {p t : ℝ} (hp : 0 < p) (ha : 0 < a t) :
    1 < lorentz a p t := by
  apply Real.lt_sqrt_of_sq_lt
  nlinarith [sq_pos_of_pos (div_pos hp ha)]

/-- The time and physical spatial components form a unit timelike tangent. -/
theorem unit_timelike (a : ℝ → ℝ) (p t : ℝ) :
    -(lorentz a p t) ^ 2 + (p / a t) ^ 2 = -1 := by
  rw [lorentz, Real.sq_sqrt (by positivity)]
  ring

/-- Radial coordinate component of the four-velocity, with cosmic time as
the argument. The orthonormal spatial component is `a * radialVelocity`. -/
def radialVelocity (a : ℝ → ℝ) (p t : ℝ) : ℝ := p / a t ^ 2

/-- The two radial geodesic equations for the metric
`-dt² + a(t)² dx²`. Acting on a function of cosmic time, the proper-time
derivative is `γ * d/dt`. The Christoffel terms use the coordinate velocity. -/
theorem radial_geodesic_equations {a : ℝ → ℝ} {p t : ℝ} (ha : 0 < a t)
    (hd : DifferentiableAt ℝ a t) :
    lorentz a p t * deriv (lorentz a p) t + a t * deriv a t * radialVelocity a p t ^ 2 = 0 ∧
    lorentz a p t * deriv (radialVelocity a p) t +
      2 * hubble a t * lorentz a p t * radialVelocity a p t = 0 := by
  have hv := (hasDerivAt_const t p).fun_div hd.hasDerivAt ha.ne'
  have hg := (((hv.pow 2).const_add 1).sqrt (by dsimp; positivity)).deriv
  have hw := ((hasDerivAt_const t p).fun_div (hd.hasDerivAt.pow 2) (pow_ne_zero 2 ha.ne')).deriv
  simp only [Pi.pow_apply] at hg hw
  have hn : √(1 + (p / a t) ^ 2) ≠ 0 := (lorentz_pos a p t).ne'
  constructor
  · unfold lorentz radialVelocity
    rw [hg]
    dsimp
    field_simp [hn, ha.ne']
    ring
  · unfold radialVelocity hubble
    rw [hw]
    dsimp
    field_simp [ha.ne']
    ring

private theorem sqrt_ratio {x y : ℝ} (hx : 0 < x) :
    √(1 + (y / x) ^ 2) = √(x ^ 2 + y ^ 2) / x := by
  rw [show 1 + (y / x) ^ 2 = (x ^ 2 + y ^ 2) / x ^ 2 by field_simp,
    Real.sqrt_div' _ (sq_nonneg x), Real.sqrt_sq hx.le]

theorem properDensity_eq {a : ℝ → ℝ} {p t : ℝ} (ha : 0 < a t) :
    properDensity a p t = a t / √(a t ^ 2 + p ^ 2) := by
  simp [properDensity, lorentz, sqrt_ratio ha]

/-- Slowness in scale-factor coordinates. -/
def slowness (a : ℝ → ℝ) (p t : ℝ) : ℝ := Real.arsinh (a t / p)

theorem slowness_eq_timelikeF {a : ℝ → ℝ} {p t : ℝ} (hp : 0 < p) (ha : 0 < a t) :
    slowness a p t = timelikeF (lorentz a p t) := by
  set g := lorentz a p t
  have hg : 1 < g := one_lt_lorentz hp ha
  have hi : 0 < 1 / g := one_div_pos.mpr (by linarith)
  have hj : 1 / g < 1 := (div_lt_one (by linarith)).mpr hg
  have ht : Real.tanh (slowness a p t) = 1 / g := by
    change Real.tanh (slowness a p t) = properDensity a p t
    rw [slowness, Real.tanh_arsinh, sqrt_ratio hp, add_comm (p ^ 2), properDensity_eq ha]
    field_simp [hp.ne']
  rw [← Real.artanh_tanh (slowness a p t), ht,
    Real.artanh_eq_half_log (show 1 / g ∈ Icc (-1) 1 from ⟨by linarith, hj.le⟩),
    timelikeF_eq_log hg]
  have he : (1 + 1 / g) / (1 - 1 / g) = (g + 1) / (g - 1) := by
    field_simp
  rw [he]
  ring

theorem hasDerivAt_slowness {a : ℝ → ℝ} {p t : ℝ} (hp : 0 < p) (ha : 0 < a t)
    (hd : DifferentiableAt ℝ a t) :
    HasDerivAt (slowness a p) (hubble a t * properDensity a p t) t := by
  refine (hd.hasDerivAt.div_const p).arsinh.congr_deriv ?_
  simp only [smul_eq_mul, sqrt_ratio hp, properDensity_eq ha, hubble, add_comm (p ^ 2)]
  field_simp [hp.ne', ha.ne']

variable {a : ℝ → ℝ} {p s t : ℝ}

theorem RegularOn.continuousScale {I : Set ℝ} (ha : RegularOn a I) : ContinuousOn a I :=
  fun x hx => (ha.diff x hx).continuousAt.continuousWithinAt

theorem RegularOn.continuousDensity {I : Set ℝ} (ha : RegularOn a I) (p : ℝ) :
    ContinuousOn (properDensity a p) I := by
  apply continuousOn_const.div _ (fun x _ => (lorentz_pos a p x).ne')
  exact (continuousOn_const.add ((continuousOn_const.div ha.continuousScale
    (fun x hx => (ha.pos x hx).ne')).pow 2)).sqrt

theorem RegularOn.continuousHubble {I : Set ℝ} (ha : RegularOn a I) :
    ContinuousOn (hubble a) I := ha.continuousDeriv.div ha.continuousScale
      (fun x hx => (ha.pos x hx).ne')

/-- An observer's accumulated proper time has the inverse Lorentz factor as
its cosmic-time derivative. -/
theorem hasDerivAt_properTime (ha : RegularOn a univ) (p s t : ℝ) :
    HasDerivAt (properTime a p s) (1 / lorentz a p t) t := by
  have hc := continuousOn_univ.mp (ha.continuousDensity p)
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable s t)
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

theorem properTime_pos (ha : RegularOn a (uIcc s t)) (hst : s < t) :
    0 < properTime a p s t :=
  intervalIntegral.intervalIntegral_pos_of_pos_on
    ((ha.continuousDensity p).intervalIntegrable)
    (fun u _ => one_div_pos.mpr (lorentz_pos a p u)) hst

/-- Fundamental theorem of calculus with the physical proper-time weight. -/
theorem expansionIntegral_eq (ha : RegularOn a (uIcc s t)) (hp : 0 < p) :
    expansionIntegral a p s t = slowness a p t - slowness a p s :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u hu => hasDerivAt_slowness hp (ha.pos u hu) (ha.diff u hu))
    ((ha.continuousHubble.mul (ha.continuousDensity p)).intervalIntegrable)

theorem expansionIntegral_lt (ha : RegularOn a (uIcc s t)) (hp : 0 < p) :
    expansionIntegral a p s t < timelikeF (lorentz a p t) := by
  rw [expansionIntegral_eq ha hp, slowness_eq_timelikeF hp (ha.pos t right_mem_uIcc)]
  exact sub_lt_self _ (Real.arsinh_pos_iff.mpr (div_pos (ha.pos s left_mem_uIcc) hp))

/-- A positive lower bound on the segment average bounds its proper length. -/
theorem timelike_length_bound (ha : RegularOn a (uIcc s t)) (hp : 0 < p)
    (hst : s < t) {h : ℝ} (hh : 0 < h) (havg : h ≤ averageExpansion a p s t) :
    properTime a p s t < timelikeF (lorentz a p t) / h := by
  have hm := (le_div_iff₀ (properTime_pos ha hst)).mp havg
  rw [mul_comm] at hm
  exact (lt_div_iff₀ hh).mpr (hm.trans_lt (expansionIntegral_lt ha hp))

theorem timelike_average_bound (ha : RegularOn a (uIcc s t)) (hp : 0 < p)
    (hst : s < t) (havg : 0 < averageExpansion a p s t) :
    properTime a p s t < timelikeF (lorentz a p t) / averageExpansion a p s t :=
  timelike_length_bound ha hp hst havg le_rfl

theorem timelike_unit_bound_of_endpoint (ha : RegularOn a (uIcc s t)) (hp : 0 < p)
    (hst : s < t) (havg : 0 < averageExpansion a p s t) (hF : timelikeF (lorentz a p t) ≤ 1) :
    properTime a p s t < 1 / averageExpansion a p s t :=
  (timelike_average_bound ha hp hst havg).trans_le (div_le_div_of_nonneg_right hF havg.le)

/-- A past-complete trajectory admits segments of arbitrarily large parameter
length ending at the same event. The set of admissible starts is explicit. -/
def PastComplete (starts : Set ℝ) (length : ℝ → ℝ) : Prop :=
  ∀ L : ℝ, ∃ s ∈ starts, L < length s

/-- It suffices to control the averages only on sufficiently long segments.
This applies also to a patch with a finite cosmic-time boundary. -/
theorem finite_past_of_sustained_average {starts : Set ℝ} {h L₀ : ℝ}
    (hp : 0 < p) (hh : 0 < h) (past : ∀ s ∈ starts, s < t)
    (regular : ∀ s ∈ starts, RegularOn a (uIcc s t))
    (sustained : ∀ s ∈ starts, L₀ < properTime a p s t → h ≤ averageExpansion a p s t) :
    (∀ s ∈ starts, properTime a p s t ≤ max L₀ (timelikeF (lorentz a p t) / h)) ∧
      ¬ PastComplete starts (fun s => properTime a p s t) := by
  have bound (s) (hs : s ∈ starts) :
      properTime a p s t ≤ max L₀ (timelikeF (lorentz a p t) / h) := by
    rcases le_or_gt (properTime a p s t) L₀ with hshort | hlong
    · exact hshort.trans (le_max_left _ _)
    · exact (timelike_length_bound (regular s hs) hp (past s hs) hh
        (sustained s hs hlong)).le.trans (le_max_right _ _)
  refine ⟨bound, fun hc => ?_⟩
  obtain ⟨s, hs, hlarge⟩ := hc (max L₀ (timelikeF (lorentz a p t) / h))
  exact (bound s hs).not_gt hlarge

/-- In proper-time coordinates a complete past ray cannot have a strictly
positive limiting average under the relative-motion law. -/
theorem complete_ray_limit_nonpos {γ H : ℝ → ℝ} {h t : ℝ}
    (hg : ∀ u ≤ t, 1 < γ u)
    (motion : ∀ u ≤ t, HasDerivAt γ (-(γ u ^ 2 - 1) * H u) u)
    (hH : ∀ s < t, IntervalIntegrable H volume s t)
    (hlim : Filter.Tendsto (fun s => (∫ u in s..t, H u) / (t - s)) Filter.atBot (𝓝 h)) :
    h ≤ 0 := by
  by_contra! hh
  have hh' : 0 < h / 2 := by linarith
  obtain ⟨c, hc⟩ := Filter.eventually_atBot.mp
    (hlim.eventually (lt_mem_nhds (show h / 2 < h by linarith)))
  let B := timelikeF (γ t) / (h / 2)
  have hB : 0 < B := div_pos (timelikeF_pos (hg t le_rfl)) hh'
  let s := min c (t - B - 1)
  have hs : s ≤ t - B - 1 := min_le_right _ _
  have hst : s < t := by linarith
  have hmem (u : ℝ) (hu : u ∈ uIcc s t) : u ≤ t := (uIcc_of_le hst.le ▸ hu).2
  have hb : t - s < B := properParameter_bound hst hh'
    (fun u hu => hg u (hmem u hu)) (fun u hu => motion u (hmem u hu))
    (hH s hst) (hc s (min_le_left _ _)).le
  linarith

/-- Affine length of the null ray with unit affine density at observation. -/
def nullLength (a : ℝ → ℝ) (s t : ℝ) : ℝ := ∫ x in s..t, a x / a t

def nullExpansion (a : ℝ → ℝ) (s t : ℝ) : ℝ :=
  ∫ x in s..t, hubble a x * (a x / a t)

def nullAverage (a : ℝ → ℝ) (s t : ℝ) : ℝ := nullExpansion a s t / nullLength a s t

theorem nullExpansion_eq (ha : RegularOn a (uIcc s t)) :
    nullExpansion a s t = 1 - a s / a t := by
  have ht := ha.pos t right_mem_uIcc
  rw [← div_self ht.ne']
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun x => a x / a t)
  · intro x hx
    refine ((ha.diff x hx).hasDerivAt.div_const _).congr_deriv ?_
    unfold hubble
    field_simp [(ha.pos x hx).ne']
  · exact (ha.continuousHubble.mul (ha.continuousScale.div_const _)).intervalIntegrable

theorem normalized_null_bound (ha : RegularOn a (uIcc s t)) (hst : s < t)
    (havg : 0 < nullAverage a s t) : nullLength a s t < 1 / nullAverage a s t := by
  have hlen : 0 < nullLength a s t := intervalIntegral.intervalIntegral_pos_of_pos_on
    (ha.continuousScale.div_const _).intervalIntegrable
    (fun u hu => div_pos (ha.pos u (uIcc_of_le hst.le ▸ ⟨hu.1.le, hu.2.le⟩))
      (ha.pos t right_mem_uIcc)) hst
  apply (lt_div_iff₀ havg).mpr
  rw [nullAverage, mul_div_cancel₀ _ hlen.ne', nullExpansion_eq ha]
  exact sub_lt_self _ (div_pos (ha.pos s left_mem_uIcc) (ha.pos t right_mem_uIcc))

section Exponential

theorem exponential_regular (I : Set ℝ) : RegularOn Real.exp I where
  pos x _ := Real.exp_pos x
  diff x _ := Real.differentiableAt_exp
  continuousDeriv := by simpa only [Real.deriv_exp] using Real.continuous_exp.continuousOn

theorem exponential_hubble (x : ℝ) : hubble Real.exp x = 1 := by
  simp [hubble, (Real.exp_pos x).ne']

theorem exponential_length (p s t : ℝ) (hp : 0 < p) :
    properTime Real.exp p s t = slowness Real.exp p t - slowness Real.exp p s := by
  simpa only [expansionIntegral, exponential_hubble, one_mul, properTime] using
    (expansionIntegral_eq (s := s) (t := t) (exponential_regular _) hp)

theorem exponential_average (p : ℝ) (hst : s < t) : averageExpansion Real.exp p s t = 1 := by
  have h := properTime_pos (p := p) (exponential_regular _) hst
  simpa only [averageExpansion, expansionIntegral, exponential_hubble, one_mul, properTime]
    using div_self h.ne'

/-- The endpoint factor is sharp. In the exponential patch the clock
approaches exactly this finite reading as cosmic time goes to minus infinity. -/
theorem exponential_past_length_limit (t : ℝ) (hp : 0 < p) :
    Filter.Tendsto (fun s => properTime Real.exp p s t) Filter.atBot
      (𝓝 (timelikeF (lorentz Real.exp p t))) := by
  simp_rw [exponential_length p _ t hp, ← slowness_eq_timelikeF hp (Real.exp_pos t)]
  have h := ((Real.tendsto_exp_atBot.div_const p).arsinh).const_sub (slowness Real.exp p t)
  simpa only [slowness, zero_div, Real.arsinh_zero, sub_zero] using h

/-- With constant Hubble rate one, every prescribed positive proper length
occurs on an explicit segment as the observation time varies. -/
theorem exponential_segment (L : ℝ) (hL : 0 < L) :
    ∃ s t, s < t ∧ averageExpansion Real.exp 1 s t = 1 ∧ properTime Real.exp 1 s t = L := by
  let s := Real.log (Real.sinh 1)
  let t := Real.log (Real.sinh (1 + L))
  have h₁ : 0 < Real.sinh 1 := Real.sinh_pos_iff.mpr (by norm_num)
  have h₂ : 0 < Real.sinh (1 + L) := Real.sinh_pos_iff.mpr (by linarith)
  have hst : s < t := Real.log_lt_log h₁ (Real.sinh_lt_sinh.mpr (by linarith))
  refine ⟨s, t, hst, exponential_average _ hst, ?_⟩
  rw [exponential_length _ _ _ zero_lt_one]
  simp [slowness, s, t, Real.exp_log h₁, Real.exp_log h₂]

theorem timelike_unit_bound_counterexample :
    ∃ s t, s < t ∧ 0 < averageExpansion Real.exp 1 s t ∧
      1 / averageExpansion Real.exp 1 s t < properTime Real.exp 1 s t := by
  obtain ⟨s, t, hst, hH, hτ⟩ := exponential_segment 2 (by norm_num)
  exact ⟨s, t, hst, by rw [hH]; norm_num, by rw [hH, hτ]; norm_num⟩

end Exponential

section Extensions

/-- All observables in the finite-interval estimate are insensitive to the
scale factor outside that interval, including its past extension. -/
theorem segment_agrees_on_extensions {b : ℝ → ℝ} (ha : RegularOn a (uIcc s t))
    (hb : RegularOn b (uIcc s t)) (hp : 0 < p) (agree : EqOn a b (uIcc s t)) :
    properTime a p s t = properTime b p s t ∧
      averageExpansion a p s t = averageExpansion b p s t := by
  have hlen : properTime a p s t = properTime b p s t := by
    apply intervalIntegral.integral_congr
    intro x hx
    simp only [properDensity, lorentz, agree hx]
  refine ⟨hlen, ?_⟩
  rw [averageExpansion, averageExpansion, hlen, expansionIntegral_eq ha hp,
    expansionIntegral_eq hb hp]
  simp only [slowness, agree left_mem_uIcc, agree right_mem_uIcc]

/-- For unit conserved momentum and scale at least one, the observer's clock
advances by at least half a unit per unit of cosmic time. -/
theorem properTime_lower_of_one_le (ha : RegularOn a (uIcc s t)) (hst : s ≤ t)
    (hscale : ∀ x ∈ Icc s t, 1 ≤ a x) : (t - s) / 2 ≤ properTime a 1 s t := by
  have hpoint (x : ℝ) (hx : x ∈ Icc s t) : 1 / 2 ≤ properDensity a 1 x := by
    have hx' := hscale x hx
    have hpos : 0 < a x := by linarith
    have hu : 1 / a x ≤ 1 := (div_le_one hpos).mpr hx'
    have hg : lorentz a 1 x ≤ 2 := by
      apply Real.sqrt_le_iff.mpr
      constructor
      · norm_num
      · nlinarith [sq_le_sq' (by linarith [one_div_pos.mpr hpos] : -1 ≤ 1 / a x) hu]
    exact one_div_le_one_div_of_le (lorentz_pos a 1 x) hg
  have hi := intervalIntegral.integral_mono_on (μ := volume) hst (f := fun _ : ℝ => (1 : ℝ) / 2)
    (intervalIntegrable_const) (ha.continuousDensity 1).intervalIntegrable hpoint
  simpa only [intervalIntegral.integral_const, smul_eq_mul, mul_one_div, properTime] using hi

theorem pastComplete_of_one_le (regular : ∀ s < t, RegularOn a (uIcc s t))
    (floorScale : ∀ x ≤ t, 1 ≤ a x) : PastComplete (Iio t) (fun s => properTime a 1 s t) := by
  intro L
  let s := t - 2 * (|L| + 1)
  have hs : s < t := by dsimp [s]; linarith [abs_nonneg L]
  refine ⟨s, hs, lt_of_lt_of_le ?_ (properTime_lower_of_one_le (regular s hs) hs.le
    (fun x hx => floorScale x hx.2))⟩
  dsimp [s]
  linarith [le_abs_self L]

/-- A smooth bounce with a positive minimum. -/
def bounce (x : ℝ) : ℝ := 1 + x ^ 2 / 2

theorem bounce_hasDerivAt (x : ℝ) : HasDerivAt bounce x x := by
  refine ((((hasDerivAt_id x).pow 2).div_const 2).const_add 1).congr_deriv ?_
  dsimp
  ring

theorem bounce_regular (I : Set ℝ) : RegularOn bounce I where
  pos x _ := by unfold bounce; positivity
  diff x _ := (bounce_hasDerivAt x).differentiableAt
  continuousDeriv := by
    have hd : deriv bounce = id := funext fun x => (bounce_hasDerivAt x).deriv
    rw [hd]
    fun_prop

theorem bounce_contracts_then_expands :
    (∀ x < 0, hubble bounce x < 0) ∧ hubble bounce 0 = 0 ∧
      (∀ x > 0, 0 < hubble bounce x) := by
  simp only [hubble, (bounce_hasDerivAt _).deriv, zero_div, true_and]
  constructor
  · intro x hx
    exact div_neg_of_neg_of_pos (by linarith) (by unfold bounce; positivity)
  · intro x hx
    exact div_pos (by linarith) (by unfold bounce; positivity)

theorem bounce_symmetric_average (t : ℝ) : averageExpansion bounce 1 (-t) t = 0 := by
  simp [averageExpansion, expansionIntegral_eq (bounce_regular _) zero_lt_one, slowness, bounce]

theorem bounce_long_average_nonpos (ht : 0 ≤ t) (hs : s ≤ -t) :
    averageExpansion bounce 1 s t ≤ 0 := by
  have hst : s ≤ t := by linarith
  have he : slowness bounce 1 t ≤ slowness bounce 1 s := by
    apply Real.arsinh_le_arsinh.mpr
    simp only [div_one, bounce]
    nlinarith [mul_nonneg (show 0 ≤ -s - t by linarith) (show 0 ≤ -s + t by linarith)]
  apply div_nonpos_of_nonpos_of_nonneg _ (intervalIntegral.integral_nonneg hst
    (fun x _ => (one_div_pos.mpr (lorentz_pos bounce 1 x)).le))
  rw [expansionIntegral_eq (bounce_regular _) zero_lt_one]
  exact sub_nonpos.mpr he

theorem bounce_pastComplete (t : ℝ) : PastComplete (Iio t) (fun s => properTime bounce 1 s t) :=
  pastComplete_of_one_le (fun _ _ => bounce_regular _) (fun x _ => by
    unfold bounce; linarith [sq_nonneg x])

/-- A static past joined differentiably to an expanding future. Its scale
velocity is the continuous function `max t 0`. -/
def staticThenExpanding (t : ℝ) : ℝ := 1 + ∫ x in 0..t, max x 0

private theorem continuous_ramp : Continuous (fun x : ℝ => max x 0) :=
  continuous_id.max continuous_const

theorem staticThenExpanding_hasDerivAt (t : ℝ) :
    HasDerivAt staticThenExpanding (max t 0) t :=
  (intervalIntegral.integral_hasDerivAt_right (continuous_ramp.intervalIntegrable 0 t)
    continuous_ramp.aestronglyMeasurable.stronglyMeasurableAtFilter
    continuous_ramp.continuousAt).const_add 1

theorem static_past_scale (ht : t ≤ 0) : staticThenExpanding t = 1 := by
  have he : (∫ x in 0..t, max x 0) = ∫ _ : ℝ in 0..t, (0 : ℝ) := by
    apply intervalIntegral.integral_congr
    intro x hx
    exact max_eq_right ((uIcc_of_ge ht ▸ hx).2)
  simp [staticThenExpanding, he]

theorem staticThenExpanding_one_le (t : ℝ) : 1 ≤ staticThenExpanding t := by
  rcases le_total t 0 with ht | ht
  · rw [static_past_scale ht]
  · exact le_add_of_nonneg_right (intervalIntegral.integral_nonneg ht (fun x _ => le_max_right x 0))

theorem same_expanding_future (ht : 0 ≤ t) : staticThenExpanding t = bounce t := by
  have hi : (∫ x in 0..t, max x 0) = bounce t - bounce 0 := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt _ (continuous_ramp.intervalIntegrable _ _)
    intro x hx
    rw [max_eq_left ((uIcc_of_le ht ▸ hx).1)]
    exact bounce_hasDerivAt x
  rw [staticThenExpanding, hi]
  simp [bounce]

theorem staticThenExpanding_regular (I : Set ℝ) : RegularOn staticThenExpanding I where
  pos x _ := zero_lt_one.trans_le (staticThenExpanding_one_le x)
  diff x _ := (staticThenExpanding_hasDerivAt x).differentiableAt
  continuousDeriv := by
    have hd := funext fun x => (staticThenExpanding_hasDerivAt x).deriv
    rw [hd]
    exact continuous_ramp.continuousOn

theorem staticThenExpanding_hubble :
    (∀ x ≤ 0, hubble staticThenExpanding x = 0) ∧
      (∀ x > 0, 0 < hubble staticThenExpanding x) := by
  simp only [hubble, (staticThenExpanding_hasDerivAt _).deriv]
  exact ⟨fun x hx => by rw [max_eq_right hx, zero_div], fun x hx =>
    div_pos (hx.trans_le (le_max_left _ _)) (zero_lt_one.trans_le (staticThenExpanding_one_le x))⟩

/-- The two explicit histories give identical clocks and expansion averages
on every common future segment, although their past Hubble rates differ. -/
theorem indistinguishable_expanding_segments (hs : 0 ≤ s) (hst : s ≤ t) (hp : 0 < p) :
    properTime staticThenExpanding p s t = properTime bounce p s t ∧
      averageExpansion staticThenExpanding p s t = averageExpansion bounce p s t :=
  segment_agrees_on_extensions (staticThenExpanding_regular _) (bounce_regular _) hp
    (fun _ hx => same_expanding_future (hs.trans ((uIcc_of_le hst ▸ hx).1)))

/-- Positive averages on segments reaching arbitrarily far into a static
past coexist with unbounded proper time at the same observation event. -/
theorem static_extension_counterexample (ht : 0 < t) :
    PastComplete (Iio t) (fun s => properTime staticThenExpanding 1 s t) ∧
      ∀ s ≤ 0, 0 < averageExpansion staticThenExpanding 1 s t := by
  refine ⟨pastComplete_of_one_le (fun _ _ => staticThenExpanding_regular _)
    (fun x _ => staticThenExpanding_one_le x), ?_⟩
  intro s hs
  apply div_pos _ (properTime_pos (staticThenExpanding_regular _) (hs.trans_lt ht))
  rw [expansionIntegral_eq (staticThenExpanding_regular _) zero_lt_one]
  apply sub_pos.mpr
  apply Real.arsinh_lt_arsinh.mpr
  simp only [div_one, static_past_scale hs]
  have hi : 0 < ∫ x in 0..t, max x 0 :=
    intervalIntegral.intervalIntegral_pos_of_pos_on (continuous_ramp.intervalIntegrable _ _)
      (fun x hx => hx.1.trans_le (le_max_left x 0)) ht
  exact lt_add_of_pos_right 1 hi

theorem static_extension_average_limit (t : ℝ) :
    Filter.Tendsto (fun s => averageExpansion staticThenExpanding 1 s t) Filter.atBot (𝓝 0) := by
  have hlen : Filter.Tendsto (fun s => properTime staticThenExpanding 1 s t)
      Filter.atBot Filter.atTop := by
    apply Filter.tendsto_atTop.mpr
    intro L
    apply Filter.eventually_atBot.mpr
    refine ⟨min t (t - 2 * L), fun s hs => ?_⟩
    have hst := hs.trans (min_le_left _ _)
    have hs' := hs.trans (min_le_right _ _)
    exact le_trans (by linarith : L ≤ (t - s) / 2) (properTime_lower_of_one_le
      (staticThenExpanding_regular _) hst (fun x _ => staticThenExpanding_one_le x))
  have hnum : Filter.Tendsto (fun s => expansionIntegral staticThenExpanding 1 s t)
      Filter.atBot (𝓝 (slowness staticThenExpanding 1 t - Real.arsinh 1)) := by
    apply Filter.Tendsto.congr' _ tendsto_const_nhds
    filter_upwards [Filter.eventually_le_atBot (0 : ℝ)] with s hs
    simp [expansionIntegral_eq (staticThenExpanding_regular _) zero_lt_one,
      slowness, static_past_scale hs]
  exact hnum.div_atTop hlen

end Extensions

end

end DDF.DeepReality.BGVGeodesicIncompleteness
