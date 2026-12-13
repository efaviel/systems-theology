import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.ODE.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Order.Filter.Extr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Decay, energy landscapes, and optimization under a proxy loss

The continuous-time results use real derivatives and filter limits. The discrete
results also apply to rational step probabilities. The optimization results
distinguish convergence of a state from convergence of its objective value.
-/

namespace DDF.Foundations.DynamicalSystemsAndControl

open Filter Set
open scoped Topology

noncomputable section

/-! ## First-order linear decay -/

/-- A scalar with initial value `c₀` and constant fractional removal rate `k`. -/
def decay (c₀ k t : ℝ) : ℝ := c₀ * Real.exp (-k * t)

@[simp] theorem decay_zero (c₀ k : ℝ) : decay c₀ k 0 = c₀ := by simp [decay]

theorem hasDerivAt_decay (c₀ k t : ℝ) :
    HasDerivAt (decay c₀ k) (-k * decay c₀ k t) t := by
  apply (((hasDerivAt_const_mul (x := t) (-k)).exp).const_mul c₀).congr_deriv
  unfold decay
  ring

theorem decay_pos {c₀ : ℝ} (hc : 0 < c₀) (k t : ℝ) : 0 < decay c₀ k t :=
  mul_pos hc (Real.exp_pos _)

theorem strictAnti_decay {c₀ k : ℝ} (hc : 0 < c₀) (hk : 0 < k) :
    StrictAnti (decay c₀ k) := by
  intro s t hst
  exact mul_lt_mul_of_pos_left
    (Real.exp_lt_exp.mpr (mul_lt_mul_of_neg_left hst (neg_lt_zero.mpr hk))) hc

theorem tendsto_decay_atTop (c₀ : ℝ) {k : ℝ} (hk : 0 < k) :
    Tendsto (decay c₀ k) atTop (𝓝 0) := by
  have h : Tendsto (fun t : ℝ => -k * t) atTop atBot :=
    tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hk)
  unfold decay
  simpa only [Function.comp_def, mul_zero] using (Real.tendsto_exp_atBot.comp h).const_mul c₀

/-- The characteristic time is the reciprocal rate. -/
theorem decay_at_inv_rate (c₀ : ℝ) {k : ℝ} (hk : k ≠ 0) :
    decay c₀ k k⁻¹ = c₀ / Real.exp 1 := by
  simp [decay, neg_mul, hk, Real.exp_neg, div_eq_mul_inv]

theorem isIntegralCurve_decay (c₀ k : ℝ) :
    IsIntegralCurve (decay c₀ k) (fun _ x => -k * x) := hasDerivAt_decay c₀ k

/-- The integrating factor is constant on any time interval containing zero. -/
theorem decay_unique_on_convex {s : Set ℝ} (hs : Convex ℝ s) (h₀ : 0 ∈ s)
    {x : ℝ → ℝ} {k : ℝ} (hx : ∀ t ∈ s, HasDerivWithinAt x (-k * x t) s t) :
    EqOn x (decay (x 0) k) s := by
  let F t := x t * Real.exp (k * t)
  have hF (t : ℝ) (ht : t ∈ s) : HasDerivWithinAt F 0 s t := by
    apply ((hx t ht).mul ((hasDerivAt_const_mul (x := t) k).exp.hasDerivWithinAt)).congr_deriv
    ring
  intro t ht
  have bound := hs.norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0) hF (by simp) h₀ ht
  have heq : F t = F 0 := by simpa [sub_eq_zero] using bound
  have hprod : x t * Real.exp (k * t) = x 0 := by simpa [F] using heq
  rw [decay, ← hprod, mul_assoc, ← Real.exp_add]
  simp [neg_mul]

theorem decay_unique_on {x : ℝ → ℝ} {k : ℝ}
    (hx : ∀ t ∈ Ici 0, HasDerivWithinAt x (-k * x t) (Ici 0) t) :
    EqOn x (decay (x 0) k) (Ici 0) :=
  decay_unique_on_convex (convex_Ici 0) (by simp) hx

/-- Affine relaxation toward equilibrium `z` from initial state `x₀`. -/
def relax (k z x₀ t : ℝ) : ℝ := z + decay (x₀ - z) k t

@[simp] theorem relax_zero (k z x₀ : ℝ) : relax k z x₀ 0 = x₀ := by simp [relax]

theorem hasDerivAt_relax (k z x₀ t : ℝ) :
    HasDerivAt (relax k z x₀) (-k * (relax k z x₀ t - z)) t := by
  apply ((hasDerivAt_decay (x₀ - z) k t).const_add z).congr_deriv
  simp [relax]

theorem relax_unique_on {x : ℝ → ℝ} {k z : ℝ}
    (hx : ∀ t ∈ Ici 0, HasDerivWithinAt x (-k * (x t - z)) (Ici 0) t) :
    EqOn x (relax k z (x 0)) (Ici 0) := by
  have h := decay_unique_on (x := fun t => x t - z) (fun t ht => (hx t ht).sub_const z)
  intro t ht
  exact sub_eq_iff_eq_add'.mp (h ht)

/-- Equally spaced observations of relaxation have a geometric residual. -/
theorem relax_sample (k z x₀ Δ : ℝ) (n : ℕ) :
    relax k z x₀ ((n : ℝ) * Δ) = z + Real.exp (-k * Δ) ^ n * (x₀ - z) := by
  rw [relax, decay, ← Real.exp_nat_mul]
  ring_nf

/-- With constant input, the deviation from the equilibrium obeys the homogeneous ODE. -/
theorem hasDerivAt_turnover (input initial t : ℝ) {k : ℝ} (hk : k ≠ 0) :
    HasDerivAt (fun s => input / k + decay (initial - input / k) k s)
      (input - k * (input / k + decay (initial - input / k) k t)) t := by
  change HasDerivAt (relax k (input / k) initial) (input - k * relax k (input / k) initial t) t
  apply (hasDerivAt_relax k (input / k) initial t).congr_deriv
  rw [neg_mul, mul_sub, mul_div_cancel₀ input hk, neg_sub]

theorem tendsto_relax_atTop (z x₀ : ℝ) {k : ℝ} (hk : 0 < k) :
    Tendsto (relax k z x₀) atTop (𝓝 z) := by
  unfold relax
  simpa only [add_zero] using (tendsto_decay_atTop (x₀ - z) hk).const_add z

theorem tendsto_turnover_atTop (input initial : ℝ) {k : ℝ} (hk : 0 < k) :
    Tendsto (fun t => input / k + decay (initial - input / k) k t) atTop (𝓝 (input / k)) :=
  tendsto_relax_atTop (input / k) initial hk

/-! ## Turnover with labeled and unlabeled stocks -/

/-- Unlabeled input enters at rate `I`. The combined outflow is proportional to
total stock. The two outflows can select the stocks in different proportions. -/
structure PoolFlux (I k : ℝ) where
  Q : ℝ → ℝ
  U : ℝ → ℝ
  outQ : ℝ → ℝ
  outU : ℝ → ℝ
  labeled : ∀ t ∈ Ici 0, HasDerivWithinAt Q (-outQ t) (Ici 0) t
  unlabeled : ∀ t ∈ Ici 0, HasDerivWithinAt U (I - outU t) (Ici 0) t
  removal : ∀ t ∈ Ici 0, outQ t + outU t = k * (Q t + U t)

/-- The labeled share of outflow equals the labeled share of stock, expressed
without division so that zero outflow is allowed. -/
def PoolFlux.WellMixed {I k : ℝ} (f : PoolFlux I k) : Prop :=
  ∀ t ∈ Ici 0, f.outQ t * (f.Q t + f.U t) = (f.outQ t + f.outU t) * f.Q t

def PoolFlux.Nonnegative {I k : ℝ} (f : PoolFlux I k) : Prop :=
  0 ≤ I ∧ 0 ≤ k ∧ ∀ t ∈ Ici 0, 0 ≤ f.Q t ∧ 0 ≤ f.U t ∧ 0 ≤ f.outQ t ∧ 0 ≤ f.outU t

/-- The aggregate balance determines total stock for every allocation of outflow. -/
theorem PoolFlux.total_eq_relax {I k : ℝ} (f : PoolFlux I k) (hk : k ≠ 0) :
    EqOn (fun t => f.Q t + f.U t) (relax k (I / k) (f.Q 0 + f.U 0)) (Ici 0) := by
  apply relax_unique_on
  intro t ht
  apply ((f.labeled t ht).add (f.unlabeled t ht)).congr_deriv
  rw [neg_mul, mul_sub, mul_div_cancel₀ I hk, ← f.removal t ht]
  ring

/-- Mixing and positive total stock give per-capita removal for the tracer. -/
theorem tracer_of_wellMixed {I k : ℝ} (f : PoolFlux I k) (hm : f.WellMixed)
    (hM : ∀ t ∈ Ici 0, 0 < f.Q t + f.U t) :
    EqOn f.Q (decay (f.Q 0) k) (Ici 0) := by
  apply decay_unique_on
  intro t ht
  have h := hm t ht
  rw [f.removal t ht, mul_right_comm] at h
  have hq := mul_right_cancel₀ (hM t ht).ne' h
  simpa only [hq, neg_mul] using f.labeled t ht

private def selectivePool : PoolFlux 1 1 where
  Q _ := 1 / 2
  U _ := 1 / 2
  outQ _ := 0
  outU _ := 1
  labeled t _ := by simpa using (hasDerivAt_const t (1 / 2 : ℝ)).hasDerivWithinAt
  unlabeled t _ := by simpa using (hasDerivAt_const t (1 / 2 : ℝ)).hasDerivWithinAt
  removal _ _ := by norm_num

private def mixedPool : PoolFlux 1 1 where
  Q := decay (1 / 2) 1
  U t := 1 - decay (1 / 2) 1 t
  outQ := decay (1 / 2) 1
  outU t := 1 - decay (1 / 2) 1 t
  labeled t _ := by simpa using (hasDerivAt_decay (1 / 2) 1 t).hasDerivWithinAt
  unlabeled t _ := by simpa using ((hasDerivAt_decay (1 / 2) 1 t).const_sub 1).hasDerivWithinAt
  removal _ _ := by simp

/-- At unit input and removal, two nonnegative pools have identical total stock
and initial label. Selective outflow preserves all label, whereas mixing loses
label by time one. -/
theorem selective_vs_wellMixed :
    ∃ s m : PoolFlux 1 1, s.Nonnegative ∧ m.Nonnegative ∧ ¬ s.WellMixed ∧ m.WellMixed ∧
      (∀ t ∈ Ici 0, s.Q t + s.U t = 1 ∧ m.Q t + m.U t = 1 ∧ s.Q t = 1 / 2) ∧
      m.Q 0 = s.Q 0 ∧ m.Q 1 < s.Q 1 := by
  have anti := strictAnti_decay (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1)
  refine ⟨selectivePool, mixedPool, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · norm_num [PoolFlux.Nonnegative, selectivePool]
  · refine ⟨zero_le_one, zero_le_one, fun t ht => ?_⟩
    have hq := (decay_pos (by norm_num : (0 : ℝ) < 1 / 2) 1 t).le
    have hbound : decay (1 / 2) 1 t ≤ 1 / 2 := by simpa using anti.antitone ht
    have hu : 0 ≤ 1 - decay (1 / 2) 1 t := by linarith
    exact ⟨hq, hu, hq, hu⟩
  · intro hm
    have h := hm 0 (by simp)
    norm_num [selectivePool] at h
  · intro t _
    simp [mixedPool]
  · intro t _
    norm_num [selectivePool, mixedPool]
  · simp [selectivePool, mixedPool]
  · simpa [mixedPool, selectivePool] using anti (show (0 : ℝ) < 1 by norm_num)

/-! ## The quartic Landau potential -/

/-- Quartic free energy with quadratic coefficient `r`, quartic coefficient
`u`, and applied field `h`. -/
def freeEnergy (r u h x : ℝ) : ℝ := r * x ^ 2 / 2 + u * x ^ 4 / 4 - h * x

/-- Differentiation along a path includes the work term from a changing field. -/
theorem landau_path_derivative {x h : ℝ → ℝ} {t dx dh : ℝ} (r u : ℝ)
    (hx : HasDerivAt x dx t) (hh : HasDerivAt h dh t) :
    HasDerivAt (fun s => freeEnergy r u (h s) (x s))
      ((r * x t + u * x t ^ 3 - h t) * dx - x t * dh) t := by
  apply (((((hx.pow 2).const_mul r).div_const 2).add
    (((hx.pow 4).const_mul u).div_const 4)).sub (hh.mul hx)).congr_deriv
  ring

/-- When the quadratic coefficient is negative and the quartic coefficient
is positive, the squared gap gives both zero-field wells exactly. -/
theorem landau_double_well {r u : ℝ} (hr : r < 0) (hu : 0 < u) (x : ℝ) :
    let q := Real.sqrt (-r / u)
    freeEnergy r u 0 q ≤ freeEnergy r u 0 x ∧
      (freeEnergy r u 0 x = freeEnergy r u 0 q ↔ x = q ∨ x = -q) := by
  let q := Real.sqrt (-r / u)
  have hq : q ^ 2 * u = -r :=
    (eq_div_iff hu.ne').mp (Real.sq_sqrt (div_nonneg (neg_nonneg.mpr hr.le) hu.le))
  have gap : freeEnergy r u 0 x - freeEnergy r u 0 q = u / 4 * (x ^ 2 - q ^ 2) ^ 2 := by
    unfold freeEnergy
    rw [show r = -(q ^ 2 * u) by linarith]
    ring
  change freeEnergy r u 0 q ≤ freeEnergy r u 0 x ∧ _
  constructor
  · linarith [mul_nonneg (by positivity : 0 ≤ u / 4) (sq_nonneg (x ^ 2 - q ^ 2))]
  · change freeEnergy r u 0 x = freeEnergy r u 0 q ↔ x = q ∨ x = -q
    rw [← sub_eq_zero, gap, mul_eq_zero, or_iff_right (by positivity : u / 4 ≠ 0),
      sq_eq_zero_iff, sub_eq_zero, sq_eq_sq_iff_eq_or_eq_neg]

/-- The scalar Landau potential with quadratic parameter `r = -1`, quartic
parameter `u = 1`, and applied field `h`. -/
def V : ℝ → ℝ → ℝ := freeEnergy (-1) 1

theorem hasDerivAt_V (h x : ℝ) : HasDerivAt (V h) (x ^ 3 - x - h) x := by
  apply (landau_path_derivative (-1) 1 (hasDerivAt_id' x) (hasDerivAt_const x h)).congr_deriv
  ring

theorem landau_curvature (h x : ℝ) : HasDerivAt (deriv (V h)) (3 * x ^ 2 - 1) x := by
  rw [show deriv (V h) = fun y => y ^ 3 - y - h from funext fun y => (hasDerivAt_V h y).deriv]
  simpa using (((hasDerivAt_pow 3 x).sub (hasDerivAt_id' x)).sub_const h)

/-- A stationary point with zero curvature determines the squared fold field. -/
theorem fold_field_squared {h x : ℝ} (hs : deriv (V h) x = 0)
    (hc : deriv (deriv (V h)) x = 0) : 27 * h ^ 2 = 4 := by
  rw [(hasDerivAt_V h x).deriv] at hs
  rw [(landau_curvature h x).deriv] at hc
  apply sub_eq_zero.mp
  calc
    27 * h ^ 2 - 4 = (3 * x ^ 2 - 1) ^ 2 * (3 * x ^ 2 - 4) := by
      rw [← sub_eq_zero.mp hs]
      ring
    _ = 0 := by rw [hc]; norm_num

theorem negative_fold_field {h x : ℝ} (hx : x < 0) (hs : deriv (V h) x = 0)
    (hc : deriv (deriv (V h)) x = 0) : h = 2 / (3 * Real.sqrt 3) := by
  rw [(hasDerivAt_V h x).deriv] at hs
  rw [(landau_curvature h x).deriv] at hc
  have hsqrt := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have hsquare : (x * Real.sqrt 3) ^ 2 = 1 ^ 2 := by rw [mul_pow, hsqrt]; linarith
  have hneg : x * Real.sqrt 3 < 0 := mul_neg_of_neg_of_pos hx (by positivity)
  have hroot := (sq_eq_sq_iff_eq_or_eq_neg.mp hsquare).resolve_left (by linarith)
  have hcubic : x ^ 3 = x / 3 := by linear_combination x / 3 * hc
  rw [show h = -2 * x / 3 by linarith]
  exact (eq_div_iff (by positivity)).mpr (by linarith only [hroot])

/-- Along a negative-gradient trajectory at fixed field the energy derivative
is minus mobility times squared slope. -/
theorem hasDerivAt_gradient_energy {x : ℝ → ℝ} {h Γ t : ℝ}
    (hx : HasDerivAt x (-Γ * deriv (V h) (x t)) t) :
    HasDerivAt (fun s => V h (x s)) (-Γ * (deriv (V h) (x t)) ^ 2) t := by
  have hd := hasDerivAt_V h (x t)
  apply (hd.comp t hx).congr_deriv
  rw [hd.deriv]
  ring

theorem critical_zero_field_iff (x : ℝ) :
    deriv (V 0) x = 0 ↔ x = -1 ∨ x = 0 ∨ x = 1 := by
  rw [(hasDerivAt_V 0 x).deriv, sub_zero,
    show x ^ 3 - x = (x + 1) * x * (x - 1) by ring]
  simp only [mul_eq_zero, sub_eq_zero, add_eq_zero_iff_eq_neg]
  tauto

/-- Completing the square gives the exact energy above the zero-field ground state. -/
theorem zero_field_energy_gap (x : ℝ) :
    V 0 x + 1 / 4 = (x ^ 2 - 1) ^ 2 / 4 := by
  unfold V freeEnergy
  ring

theorem zero_field_global_minima :
    V 0 (-1) = -1 / 4 ∧ V 0 1 = -1 / 4 ∧ ∀ x, -1 / 4 ≤ V 0 x := by
  refine ⟨by norm_num [V, freeEnergy], by norm_num [V, freeEnergy], fun x => ?_⟩
  linarith [zero_field_energy_gap x, sq_nonneg (x ^ 2 - 1)]

theorem zero_field_minimizer_iff (x : ℝ) :
    IsMinOn (V 0) univ x ↔ x = -1 ∨ x = 1 := by
  obtain ⟨hneg, hpos, hbound⟩ := zero_field_global_minima
  rw [isMinOn_univ_iff]
  constructor
  · intro hx
    have hsq : (x ^ 2 - 1) ^ 2 = 0 := by
      linarith [zero_field_energy_gap x, hx 1, hbound x]
    have hfac : (x + 1) * (x - 1) = 0 := by
      rw [show (x + 1) * (x - 1) = x ^ 2 - 1 by ring]
      exact sq_eq_zero_iff.mp hsq
    simpa [add_eq_zero_iff_eq_neg, sub_eq_zero] using hfac
  · rintro (rfl | rfl) <;> simpa only [hneg, hpos] using hbound

/-- The field determines the energy ordering of every reflected pair. -/
theorem reflected_energy_gap (h x : ℝ) : V h (-x) - V h x = 2 * h * x := by
  unfold V freeEnergy
  ring

theorem field_bias_iff {x : ℝ} (hx : 0 < x) (h : ℝ) :
    V h x < V h (-x) ↔ 0 < h := by
  rw [← sub_pos, reflected_energy_gap, mul_pos_iff_of_pos_right hx, mul_pos_iff_of_pos_left (by norm_num)]

theorem field_breaks_symmetry {h : ℝ} (hh : 0 < h) : V h 1 < V h (-1) := by
  exact (field_bias_iff zero_lt_one h).2 hh

/-- Both zero-field wells acquire slope `-h` in an applied field. -/
theorem slope_at_zero_field_wells (h : ℝ) :
    deriv (V h) (-1) = -h ∧ deriv (V h) 1 = -h := by
  rw [(hasDerivAt_V h (-1)).deriv, (hasDerivAt_V h 1).deriv]
  norm_num

/-- Every field admits a global minimizer since the quartic eventually dominates
the field term in both tails. -/
theorem exists_isMinOn_V (h : ℝ) : ∃ x, IsMinOn (V h) univ x := by
  have hcont : Continuous (V h) := continuous_iff_continuousAt.mpr fun x =>
    (hasDerivAt_V h x).continuousAt
  have hsq : Tendsto (fun x : ℝ => x ^ 2) (cocompact ℝ) atTop := by
    simpa [Function.comp_def, Real.norm_eq_abs] using
      (tendsto_pow_atTop (α := ℝ) two_ne_zero).comp (tendsto_norm_cocompact_atTop (E := ℝ))
  obtain ⟨x, hx⟩ := hcont.exists_forall_le' 0 (by
    filter_upwards [hsq.eventually_ge_atTop (4 + h ^ 2 / 2)] with y hy
    dsimp [V, freeEnergy]
    nlinarith only [hy, sq_nonneg (y ^ 2 - 4), sq_nonneg (y - h)])
  exact ⟨x, isMinOn_univ_iff.mpr hx⟩

/-- At positive field a global minimizer must lie on the positive side. -/
theorem pos_of_isMinOn_V {h x : ℝ} (hh : 0 < h) (hx : IsMinOn (V h) univ x) : 0 < x := by
  have hmin := isMinOn_univ_iff.mp hx
  rcases lt_trichotomy x 0 with hneg | rfl | hpos
  · have : 2 * h * x < 0 := mul_neg_of_pos_of_neg (by linarith) hneg
    linarith [reflected_energy_gap h x, hmin (-x)]
  · have := hmin 1
    norm_num [V, freeEnergy] at this
    linarith
  · exact hpos

/-- A positive field can still support a stationary negative trajectory. -/
theorem negative_stationary_at_positive_field :
    IsIntegralCurve (fun _ : ℝ => (-3 / 4 : ℝ)) (fun _ x => -deriv (V (21 / 64)) x) := by
  intro t
  dsimp only
  rw [(hasDerivAt_V _ _).deriv]
  convert hasDerivAt_const t (-3 / 4 : ℝ) using 1
  norm_num

/-! ## Multiplicative reliability -/

section Reliability

/-- Joint survival through the first `n` conditional factors. The empty prefix
has unit weight. -/
def «prefix» {K : Type*} [CommMonoid K] (p : ℕ → K) (n : ℕ) : K :=
  ∏ i ∈ Finset.range n, p i

@[simp] theorem prefix_zero {K : Type*} [CommMonoid K] (p : ℕ → K) : «prefix» p 0 = 1 := by
  simp [«prefix»]

theorem prefix_succ {K : Type*} [CommMonoid K] (p : ℕ → K) (n : ℕ) :
    «prefix» p (n + 1) = «prefix» p n * p n := Finset.prod_range_succ p n

/-- A recurrence through a finite horizon determines the product at that horizon. -/
theorem eq_prefix_of_recurrence {K : Type*} [CommMonoid K] {j p : ℕ → K} (n : ℕ)
    (h₀ : j 0 = 1) (hs : ∀ i < n, j (i + 1) = j i * p i) : j n = «prefix» p n := by
  induction n with
  | zero => simpa using h₀
  | succ n ih =>
    rw [hs n (Nat.lt_succ_self n), prefix_succ, ih (fun i hi => hs i (Nat.lt_succ_of_lt hi))]

theorem prefix_eq_pow {K : Type*} [CommMonoid K] {j : ℕ → K} {p : K} (n : ℕ)
    (h₀ : j 0 = 1) (hs : ∀ i < n, j (i + 1) = j i * p) : j n = p ^ n := by
  simpa [«prefix»] using eq_prefix_of_recurrence (p := fun _ => p) n h₀ hs

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Nonnegative multiplicative step bounds propagate to geometric bounds.
The upper factor may exceed one. -/
theorem geometric_prefix_bounds {joint : ℕ → K} {a b : K} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hzero : joint 0 = 1)
    (hstep : ∀ n, a * joint n ≤ joint (n + 1) ∧ joint (n + 1) ≤ b * joint n)
    (n : ℕ) : a ^ n ≤ joint n ∧ joint n ≤ b ^ n := by
  induction n with
  | zero => simp [hzero]
  | succ n ih =>
    rw [pow_succ', pow_succ']
    exact ⟨(mul_le_mul_of_nonneg_left ih.1 ha).trans (hstep n).1,
      (hstep n).2.trans (mul_le_mul_of_nonneg_left ih.2 hb)⟩

/-- Conditional factors in a common interval bound their product geometrically. -/
theorem prefix_product_bounds {p : ℕ → K} {a b : K} (ha : 0 ≤ a)
    (hp : ∀ i, p i ∈ Icc a b) (n : ℕ) : «prefix» p n ∈ Icc (a ^ n) (b ^ n) := by
  apply geometric_prefix_bounds ha ((ha.trans (hp 0).1).trans (hp 0).2) (prefix_zero p) _ n
  intro i
  have hnonneg : 0 ≤ «prefix» p i := Finset.prod_nonneg fun j _ => ha.trans (hp j).1
  rw [prefix_succ, mul_comm («prefix» p i)]
  exact ⟨mul_le_mul_of_nonneg_right (hp i).1 hnonneg, mul_le_mul_of_nonneg_right (hp i).2 hnonneg⟩

/-- A stepwise upper factor of at most one makes prefix success nonincreasing
and confines every prefix probability to the unit interval. -/
theorem probability_prefix_bounds {joint : ℕ → K} {a b : K} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hb₁ : b ≤ 1) (hzero : joint 0 = 1)
    (hstep : ∀ n, a * joint n ≤ joint (n + 1) ∧ joint (n + 1) ≤ b * joint n) :
    Antitone joint ∧ ∀ n, joint n ∈ Icc 0 1 := by
  have hnonneg (n : ℕ) : 0 ≤ joint n :=
    (pow_nonneg ha n).trans (geometric_prefix_bounds ha hb hzero hstep n).1
  have hanti : Antitone joint := antitone_nat_of_succ_le fun n =>
    (hstep n).2.trans (mul_le_of_le_one_left (hnonneg n) hb₁)
  exact ⟨hanti, fun n => ⟨hnonneg n, hzero ▸ hanti (Nat.zero_le n)⟩⟩

/-- Reliability alias for Mathlib's `tendsto_pow_atTop_nhds_zero_of_lt_one`. -/
theorem tendsto_reliability_zero [Archimedean K] [TopologicalSpace K] [OrderTopology K]
    {p : K} (hp : 0 ≤ p) (hp' : p < 1) :
    Tendsto (fun n : ℕ => p ^ n) atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one hp hp'

/-- A uniform upper step factor strictly below one forces joint success to zero,
even when the conditional factors vary and a prefix can have zero weight. -/
theorem tendsto_prefix_zero [Archimedean K] [TopologicalSpace K] [OrderTopology K]
    {joint : ℕ → K} {a b : K} (ha : 0 ≤ a) (hb : 0 ≤ b) (hb₁ : b < 1)
    (hzero : joint 0 = 1)
    (hstep : ∀ n, a * joint n ≤ joint (n + 1) ∧ joint (n + 1) ≤ b * joint n) :
    Tendsto joint atTop (𝓝 0) := by
  have bounds := geometric_prefix_bounds ha hb hzero hstep
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_reliability_zero hb hb₁) (fun n => (pow_nonneg ha n).trans (bounds n).1)
    (fun n => (bounds n).2)

theorem tendsto_any_error_one {p : ℝ} (hp : 0 ≤ p) (hp' : p < 1) :
    Tendsto (fun n : ℕ => 1 - p ^ n) atTop (𝓝 1) := by
  simpa using (tendsto_reliability_zero hp hp').const_sub 1

theorem reliability_lt_iff_rate {p q : K} (hp : 0 ≤ p) (hq : 0 ≤ q) (n : ℕ) :
    p ^ n < q ^ n ↔ p < q ∧ n ≠ 0 := by
  by_cases hn : n = 0
  · simp [hn]
  · simp [pow_lt_pow_iff_left₀ hp hq hn, hn]

/-- At zero step reliability only the first step causes a strict drop. At unit
reliability no length causes a strict drop. -/
theorem reliability_lt_iff_length {p : K} (hp : 0 ≤ p) (hp' : p ≤ 1) (m n : ℕ) :
    p ^ n < p ^ m ↔ m < n ∧ p < 1 ∧ (0 < p ∨ m = 0) := by
  rcases hp.eq_or_lt with heq | hpos
  · subst p
    cases m <;> cases n <;> simp
  rcases hp'.lt_or_eq with hlt | rfl
  · simp [pow_lt_pow_iff_right_of_lt_one₀ hpos hlt, hpos, hlt]
  · simp

end Reliability

/-- Open rational rounding intervals for ten independent components, in the order
70%, 80%, 90%, 95%. Endpoints are probabilities. -/
theorem ten_component_rounding :
    (0.70 : ℚ) ^ 10 ∈ Ioo 0.0275 0.0285 ∧
    (0.80 : ℚ) ^ 10 ∈ Ioo 0.1065 0.1075 ∧
    (0.90 : ℚ) ^ 10 ∈ Ioo 0.3485 0.3495 ∧
    (0.95 : ℚ) ^ 10 ∈ Ioo 0.5985 0.5995 := by
  norm_num [mem_Ioo]

/-- For ten components the two success probabilities straddle one half. -/
theorem ten_component_threshold :
    (0.90 : ℚ) ^ 10 < 1 / 2 ∧ 1 / 2 < (0.95 : ℚ) ^ 10 := by norm_num

theorem hundred_trials_rounding : (0.99 : ℚ) ^ 100 ∈ Ioo 0.3655 0.3665 := by
  norm_num [mem_Ioo]

set_option exponentiation.threshold 300 in
theorem any_error_three_hundred :
    1 - (1 - 0.0001 : ℚ) ^ 300 ∈ Ioo 0.0295 0.0296 := by
  norm_num [mem_Ioo]

/-! ## Optimizing a proxy -/

/-- Uniform error `ε` and proxy optimization error `δ` give a true excess loss
of at most `δ + 2 * ε` relative to any feasible competitor. -/
theorem true_loss_le_of_proxy_error {α : Type*} {proxy truth : α → ℝ} {s : Set α}
    {x : α} {ε δ : ℝ} (hx : x ∈ s) (hfit : ∀ y ∈ s, |proxy y - truth y| ≤ ε)
    (hopt : ∀ y ∈ s, proxy x ≤ proxy y + δ) (y : α) (hy : y ∈ s) :
    truth x ≤ truth y + δ + 2 * ε := by
  linarith [(abs_le.mp (hfit x hx)).1, (abs_le.mp (hfit y hy)).2, hopt y hy]

/-- Negating scores gives the maximization form of the calibrated loss bound. -/
theorem score_regret_le_of_proxy_error {α : Type*} {proxy truth : α → ℝ} {s : Set α}
    {x : α} {ε δ : ℝ} (hx : x ∈ s) (hfit : ∀ y ∈ s, |proxy y - truth y| ≤ ε)
    (hopt : ∀ y ∈ s, proxy y ≤ proxy x + δ) (y : α) (hy : y ∈ s) :
    truth y - truth x ≤ δ + 2 * ε := by
  have h := true_loss_le_of_proxy_error (ε := ε) (δ := δ)
    (proxy := fun z => -proxy z) (truth := fun z => -truth z)
    hx (fun z hz => by simpa only [neg_sub_neg, abs_sub_comm (truth z)] using hfit z hz)
    (fun z hz => by linarith [hopt z hz]) y hy
  linarith

/-- The regret bound is attained for any nonnegative calibration and optimization
errors on a two-element feasible set, including exact optimization. -/
theorem proxy_error_bound_attained {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ) :
    ∃ proxy truth : Bool → ℝ, (∀ b, |proxy b - truth b| ≤ ε) ∧
      (∀ b, proxy true ≤ proxy b + δ) ∧ truth true - truth false = δ + 2 * ε := by
  let proxy (b : Bool) := if b then δ + ε else ε
  let truth (b : Bool) := if b then δ + 2 * ε else 0
  refine ⟨proxy, truth, ?_, ?_, by simp [truth]⟩
  · intro b
    rw [abs_le]
    cases b <;> constructor <;> dsimp [proxy, truth] <;> linarith
  · intro b
    cases b <;> simp [proxy] <;> linarith

/-- Gradient flow from the origin for the quadratic proxy `(x - a)²`. -/
def proxyFlow (a t : ℝ) : ℝ := a - decay a 2 t

theorem proxyFlow_eq_relax (a : ℝ) : proxyFlow a = relax 2 a 0 := by
  funext t
  simp [proxyFlow, relax, decay, sub_eq_add_neg]

theorem hasDerivAt_proxyFlow (a t : ℝ) :
    HasDerivAt (proxyFlow a) (-(deriv (fun x : ℝ => (x - a) ^ 2) (proxyFlow a t))) t := by
  have hd := ((hasDerivAt_id' (proxyFlow a t)).sub_const a).fun_pow 2
  rw [hd.deriv]
  apply ((hasDerivAt_decay a 2 t).const_sub a).congr_deriv
  simp [proxyFlow]

theorem isIntegralCurve_proxyFlow (a : ℝ) :
    IsIntegralCurve (proxyFlow a) (fun _ x => -deriv (fun y : ℝ => (y - a) ^ 2) x) :=
  hasDerivAt_proxyFlow a

theorem tendsto_proxyFlow (a : ℝ) : Tendsto (proxyFlow a) atTop (𝓝 a) := by
  unfold proxyFlow
  simpa only [sub_zero] using (tendsto_decay_atTop a (by norm_num : (0 : ℝ) < 2)).const_sub a

/-- For positive target the true loss increases from zero on the forward trajectory. -/
theorem strictMonoOn_proxyFlow_true_loss {a : ℝ} (ha : 0 < a) :
    StrictMonoOn (fun t => (proxyFlow a t) ^ 2) (Ici 0) := by
  have hdec := strictAnti_decay ha (by norm_num : (0 : ℝ) < 2)
  intro s hs t _ hst
  have hnonneg : 0 ≤ proxyFlow a s := by
    simpa [proxyFlow] using sub_nonneg.mpr (hdec.antitone hs)
  exact pow_lt_pow_left₀ (sub_lt_sub_left (hdec hst) a) hnonneg two_ne_zero

theorem tendsto_proxyFlow_proxy_loss (a : ℝ) :
    Tendsto (fun t => (proxyFlow a t - a) ^ 2) atTop (𝓝 0) := by
  simpa using ((tendsto_proxyFlow a).sub_const a).pow 2

/-- For every proposed loss budget, a continuous quadratic proxy drives a state
from the true optimum `0` to its own strict global minimizer. The fixed true loss
`x ↦ x²` there exceeds the budget. -/
theorem goodhart_quadratic_flow (budget : ℝ) :
    ∃ a : ℝ, Continuous (fun x : ℝ => (x - a) ^ 2) ∧
      proxyFlow a 0 = 0 ∧ (∀ x ≠ a, (a - a) ^ 2 < (x - a) ^ 2) ∧
      StrictAnti (fun t => (proxyFlow a t - a) ^ 2) ∧
      Tendsto (proxyFlow a) atTop (𝓝 a) ∧
      Tendsto (fun t => (proxyFlow a t) ^ 2) atTop (𝓝 (a ^ 2)) ∧ budget < a ^ 2 := by
  let a := max 1 budget + 1
  have ha : 0 < a := by
    dsimp [a]
    linarith [le_max_left (1 : ℝ) budget]
  refine ⟨a, (continuous_id.sub continuous_const).pow 2, by simp [proxyFlow],
    fun x hxa => ?_, ?_, tendsto_proxyFlow a, (tendsto_proxyFlow a).pow 2, ?_⟩
  · simpa using sq_pos_of_ne_zero (sub_ne_zero.mpr hxa)
  · intro s t hst
    simpa [proxyFlow] using pow_lt_pow_left₀
      (strictAnti_decay ha (by norm_num : (0 : ℝ) < 2) hst) (decay_pos ha 2 t).le two_ne_zero
  · dsimp [a]
    nlinarith [le_max_right (1 : ℝ) budget, le_max_left (1 : ℝ) budget,
      sq_nonneg (max 1 budget)]

/-- A continuous proxy with a strict global minimum at the true optimum can have
a minimizing path along which true loss tends to infinity. -/
theorem goodhart_escaping_minimizing_path :
    ∃ proxy : ℝ → ℝ, Continuous proxy ∧ (∀ x ≠ 0, proxy 0 < proxy x) ∧
      Tendsto proxy atTop (𝓝 (proxy 0)) ∧
      Tendsto (fun x : ℝ => x ^ 2) atTop atTop := by
  let proxy (x : ℝ) := min (x ^ 2) (Real.exp (-x))
  have hzero : proxy 0 = 0 := by norm_num [proxy]
  refine ⟨proxy, (continuous_id.pow 2).min (Real.continuous_exp.comp continuous_neg),
    fun x hx => ?_, ?_, tendsto_pow_atTop two_ne_zero⟩
  · rw [hzero]
    exact lt_min (sq_pos_of_ne_zero hx) (Real.exp_pos _)
  · rw [hzero]
    exact squeeze_zero (fun x => le_min (sq_nonneg x) (Real.exp_pos _).le)
      (fun x => min_le_right _ _) (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot)

end

end DDF.Foundations.DynamicalSystemsAndControl
