import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Algebra.BigOperators.Field

/-!
# Fisher information and the finite-sample Cramér–Rao inequality

On a finite outcome space the derivative passes through the expectation sum.
The score is the logarithmic derivative of the probability of the observed atom.
Independent coordinates can have different laws and different outcome spaces.
-/

namespace DDF.FrontierDiscovery.InformationGeometryFisherMetricAndCramerRao

open Filter Finset
open scoped Topology

noncomputable section

variable {Ω : Type*} [Fintype Ω]

/-- A positive differentiable finite model at an interior parameter.
Normalization is required only in a neighborhood of the parameter. -/
structure RegularAt (p : ℝ → Ω → ℝ) (θ : ℝ) : Prop where
  positive : ∀ x, 0 < p θ x
  differentiable : ∀ x, DifferentiableAt ℝ (fun t ↦ p t x) θ
  normalized : ∀ᶠ t in 𝓝 θ, ∑ x, p t x = 1

def expectation (w T : Ω → ℝ) : ℝ := ∑ x, w x * T x

def variance (w T : Ω → ℝ) : ℝ :=
  expectation w (fun x ↦ (T x - expectation w T) ^ 2)

def covariance (w T U : Ω → ℝ) : ℝ :=
  expectation w (fun x ↦ (T x - expectation w T) * (U x - expectation w U))

def score (p : ℝ → Ω → ℝ) (θ : ℝ) (x : Ω) : ℝ :=
  logDeriv (fun t ↦ p t x) θ

def fisherInformation (p : ℝ → Ω → ℝ) (θ : ℝ) : ℝ :=
  expectation (p θ) (fun x ↦ score p θ x ^ 2)

variable {p : ℝ → Ω → ℝ} {θ : ℝ}

theorem score_eq_deriv_log (h : RegularAt p θ) (x : Ω) :
    score p θ x = deriv (fun t ↦ Real.log (p t x)) θ :=
  (Real.deriv_log_comp_eq_logDeriv (h.differentiable x) (h.positive x).ne').symm

private theorem mass_mul_score (h : RegularAt p θ) (x : Ω) :
    p θ x * score p θ x = deriv (fun t ↦ p t x) θ := by
  unfold score
  rw [logDeriv_apply, ← mul_div_assoc, mul_div_cancel_left₀ _ (h.positive x).ne']

/-- Differentiation of a finite expectation with a parameter-independent statistic. -/
theorem hasDerivAt_expectation (h : RegularAt p θ) (T : Ω → ℝ) :
    HasDerivAt (fun t ↦ expectation (p t) T)
      (expectation (p θ) (fun x ↦ T x * score p θ x)) θ := by
  unfold expectation
  apply HasDerivAt.fun_sum
  intro x _
  rw [mul_left_comm, mass_mul_score h, mul_comm]
  exact (h.differentiable x).hasDerivAt.mul_const (T x)

/-- The locally constant total mass has derivative zero. -/
theorem expected_score_eq_zero (h : RegularAt p θ) :
    expectation (p θ) (score p θ) = 0 := by
  have hd := (hasDerivAt_expectation h (fun _ ↦ 1)).deriv
  have hn : (fun t ↦ ∑ x, p t x) =ᶠ[𝓝 θ] (fun _ ↦ (1 : ℝ)) := h.normalized
  simpa [expectation, hn.deriv_eq] using hd.symm

theorem cov_estimator_score_eq_deriv (h : RegularAt p θ) (T : Ω → ℝ) :
    covariance (p θ) T (score p θ) = deriv (fun t ↦ expectation (p t) T) θ := by
  rw [covariance, expected_score_eq_zero h, (hasDerivAt_expectation h T).deriv]
  simp only [sub_zero, expectation, sub_mul, mul_sub, sum_sub_distrib]
  have hz := expected_score_eq_zero h
  unfold expectation at hz
  simp_rw [mul_left_comm (p θ _) (∑ x, p θ x * T x)]
  rw [← mul_sum, hz, mul_zero, sub_zero]

theorem fisherInformation_nonneg (hw : ∀ x, 0 ≤ p θ x) : 0 ≤ fisherInformation p θ :=
  sum_nonneg fun x _ ↦ mul_nonneg (hw x) (sq_nonneg _)

/-- At a regular point information vanishes exactly when every atom is stationary. -/
theorem fisherInformation_eq_zero_iff (h : RegularAt p θ) :
    fisherInformation p θ = 0 ↔ ∀ x, deriv (fun t ↦ p t x) θ = 0 := by
  constructor
  · intro hz x
    have hx := (sum_eq_zero_iff_of_nonneg (s := univ)
      (fun y _ ↦ mul_nonneg (h.positive y).le (sq_nonneg (score p θ y)))).mp hz x (mem_univ x)
    have hs := sq_eq_zero_iff.mp ((mul_eq_zero.mp hx).resolve_left (h.positive x).ne')
    rw [← mass_mul_score h x, hs, mul_zero]
  · intro hz
    simp [fisherInformation, expectation, score, logDeriv_apply, hz]

/-- Weighted discrete Cauchy-Schwarz applied to the centered estimator and the score. -/
theorem cramer_rao_inequality (h : RegularAt p θ) (T : Ω → ℝ) :
    (deriv (fun t ↦ expectation (p t) T) θ) ^ 2 ≤
      variance (p θ) T * fisherInformation p θ := by
  rw [← cov_estimator_score_eq_deriv h, covariance, expected_score_eq_zero h]
  simp only [sub_zero, expectation, variance, fisherInformation]
  apply sum_sq_le_sum_mul_sum_of_sq_le_mul
  · exact fun x _ ↦ mul_nonneg (h.positive x).le (sq_nonneg _)
  · exact fun x _ ↦ mul_nonneg (h.positive x).le (sq_nonneg _)
  · intro x _
    exact le_of_eq (by ring)

section Independent

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {X : ι → Type*} [∀ i, Fintype (X i)]

/-- Joint atom mass for independent coordinates sharing a scalar parameter. -/
def independentMass (q : ∀ i, ℝ → X i → ℝ) (t : ℝ) (x : ∀ i, X i) : ℝ :=
  ∏ i, q i t (x i)

variable {q : ∀ i, ℝ → X i → ℝ}

theorem regularAt_independent (h : ∀ i, RegularAt (q i) θ) :
    RegularAt (independentMass q) θ where
  positive x := prod_pos fun i _ ↦ (h i).positive (x i)
  differentiable x := DifferentiableAt.fun_finsetProd fun i _ ↦ (h i).differentiable (x i)
  normalized := by
    filter_upwards [eventually_all.2 fun i ↦ (h i).normalized] with t ht
    simp [independentMass, ← Fintype.prod_sum, ht]

omit [DecidableEq ι] in
theorem score_independent (h : ∀ i, RegularAt (q i) θ) (x : ∀ i, X i) :
    score (independentMass q) θ x = ∑ i, score (q i) θ (x i) :=
  logDeriv_fun_prod (fun i _ ↦ ((h i).positive (x i)).ne')
    (fun i _ ↦ (h i).differentiable (x i))

/-- A sum of coordinate statistics has the sum of the marginal means. -/
theorem expectation_independent_sum (t : ℝ) (hn : ∀ i, ∑ a, q i t a = 1)
    (T : ∀ i, X i → ℝ) :
    expectation (independentMass q t) (fun x ↦ ∑ i, T i (x i)) =
      ∑ i, expectation (q i t) (T i) := by
  unfold expectation
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  let f (j : ι) (a : X j) := if j = i then T j a else 1
  calc
    ∑ x, independentMass q t x * T i (x i) =
        ∑ x : ∀ j, X j, ∏ j, (q j t (x j) * f j (x j)) := by
      apply sum_congr rfl
      intro x _
      rw [prod_mul_distrib]
      exact congrArg (independentMass q t x * ·) (Fintype.prod_ite_eq' i (fun j ↦ T j (x j))).symm
    _ = ∏ j, ∑ a, q j t a * f j a := (Fintype.prod_sum (fun j a ↦ q j t a * f j a)).symm
    _ = ∏ j, (if j = i then ∑ a, q j t a * T j a else 1) := by
      apply prod_congr rfl
      intro j _
      by_cases he : j = i <;> simp [f, he, hn]
    _ = ∑ a, q i t a * T i a := Fintype.prod_ite_eq' _ _

private theorem hasDerivAt_expected_fixed_score (h : RegularAt p θ) :
    HasDerivAt (fun t ↦ expectation (p t) (score p θ)) (fisherInformation p θ) θ := by
  simpa only [fisherInformation, sq] using hasDerivAt_expectation h (score p θ)

/-- Freeze the joint score at the evaluation point, then differentiate its mean.
Each marginal contributes its own information. -/
theorem fisherInformation_independent (h : ∀ i, RegularAt (q i) θ) :
    fisherInformation (independentMass q) θ = ∑ i, fisherInformation (q i) θ := by
  have joint := hasDerivAt_expected_fixed_score (regularAt_independent h)
  have marginals := HasDerivAt.fun_sum (u := univ) fun i _ ↦
    hasDerivAt_expected_fixed_score (h i)
  apply joint.unique (marginals.congr_of_eventuallyEq ?_)
  filter_upwards [eventually_all.2 fun i ↦ (h i).normalized] with t ht
  simpa only [funext (score_independent h)] using
    expectation_independent_sum t ht (fun i ↦ score (q i) θ)

end Independent

section Bernoulli

/-- The two atom probabilities, extended affinely in the parameter. -/
def bernoulliMass (t : ℝ) (b : Bool) : ℝ := if b then t else 1 - t

private theorem bernoulli_normalized (t : ℝ) : ∑ b, bernoulliMass t b = 1 := by
  simp [bernoulliMass]

theorem regularAt_bernoulli (h₀ : 0 < θ) (h₁ : θ < 1) : RegularAt bernoulliMass θ where
  positive b := by cases b <;> simp [bernoulliMass, h₀, h₁]
  differentiable b := by cases b <;> dsimp [bernoulliMass] <;> fun_prop
  normalized := Eventually.of_forall bernoulli_normalized

/-- Numeric observation of the success indicator. -/
def success (b : Bool) : ℝ := if b then 1 else 0

theorem score_bernoulli (h₀ : 0 < θ) (h₁ : θ < 1) (b : Bool) :
    score bernoulliMass θ b = (success b - θ) / (θ * (1 - θ)) := by
  cases b <;> simp [score, logDeriv_apply, bernoulliMass, success, deriv_const_sub_id] <;>
    field_simp [h₀.ne', (sub_pos.mpr h₁).ne']

theorem fisherInformation_bernoulli (h₀ : 0 < θ) (h₁ : θ < 1) :
    fisherInformation bernoulliMass θ = 1 / (θ * (1 - θ)) := by
  simp only [fisherInformation, expectation, Fintype.sum_bool, score_bernoulli h₀ h₁]
  simp [bernoulliMass, success]
  field_simp [h₀.ne', (sub_pos.mpr h₁).ne']
  ring

/-- The joint mass on ordered samples of independent Bernoulli observations. -/
def bernoulliSample (n : ℕ) : ℝ → (Fin n → Bool) → ℝ :=
  independentMass (fun _ : Fin n ↦ bernoulliMass)

/-- The observed proportion of successes. -/
def sampleMean {n : ℕ} (x : Fin n → Bool) : ℝ := (∑ i, success (x i)) / n

theorem fisherInformation_bernoulliSample (n : ℕ) (h₀ : 0 < θ) (h₁ : θ < 1) :
    fisherInformation (bernoulliSample n) θ = n / (θ * (1 - θ)) := by
  unfold bernoulliSample
  rw [fisherInformation_independent (fun _ ↦ regularAt_bernoulli h₀ h₁)]
  simp [fisherInformation_bernoulli h₀ h₁, div_eq_mul_inv]

theorem sampleMean_unbiased {n : ℕ} (hn : 0 < n) (t : ℝ) :
    expectation (bernoulliSample n t) sampleMean = t := by
  have hs := expectation_independent_sum (ι := Fin n) (q := fun _ ↦ bernoulliMass)
    t (fun _ ↦ bernoulli_normalized t) (fun _ ↦ success)
  have hsum : expectation (bernoulliSample n t) (fun x ↦ ∑ i, success (x i)) = n * t := by
    simpa [expectation, Fintype.sum_bool, bernoulliMass, success, bernoulliSample] using hs
  have hne : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  unfold expectation at hsum ⊢
  simp only [sampleMean, ← mul_div_assoc, ← sum_div, hsum]
  field_simp

/-- The centered sample mean is pointwise proportional to the joint score. -/
theorem sampleMean_centered_eq_scaled_score {n : ℕ} (hn : 0 < n)
    (h₀ : 0 < θ) (h₁ : θ < 1) (x : Fin n → Bool) :
    sampleMean x - θ = (θ * (1 - θ) / n) * score (bernoulliSample n) θ x := by
  have hne : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  unfold bernoulliSample
  rw [score_independent (fun _ ↦ regularAt_bernoulli h₀ h₁)]
  simp only [score_bernoulli h₀ h₁, ← sum_div, sum_sub_distrib, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul, sampleMean]
  field_simp [hne, h₀.ne', (sub_pos.mpr h₁).ne']

theorem variance_sampleMean {n : ℕ} (hn : 0 < n) (h₀ : 0 < θ) (h₁ : θ < 1) :
    variance (bernoulliSample n θ) sampleMean = θ * (1 - θ) / n := by
  let c := θ * (1 - θ) / n
  calc
    variance (bernoulliSample n θ) sampleMean =
        c ^ 2 * fisherInformation (bernoulliSample n) θ := by
      rw [variance, sampleMean_unbiased hn]
      simp only [expectation, fisherInformation, sampleMean_centered_eq_scaled_score hn h₀ h₁,
        mul_pow, mul_sum, c]
      apply sum_congr rfl
      intro x _
      ring
    _ = θ * (1 - θ) / n := by
      rw [fisherInformation_bernoulliSample n h₀ h₁]
      have hne : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
      dsimp [c]
      field_simp [hne, h₀.ne', (sub_pos.mpr h₁).ne']

/-- At every positive sample size the observed proportion attains Cramér–Rao equality. -/
theorem sampleMean_attains_cramer_rao {n : ℕ} (hn : 0 < n) (h₀ : 0 < θ) (h₁ : θ < 1) :
    (deriv (fun t ↦ expectation (bernoulliSample n t) sampleMean) θ) ^ 2 =
      variance (bernoulliSample n θ) sampleMean * fisherInformation (bernoulliSample n) θ := by
  simp only [sampleMean_unbiased hn, deriv_id'', one_pow, variance_sampleMean hn h₀ h₁,
    fisherInformation_bernoulliSample n h₀ h₁]
  have hne : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp [hne, h₀.ne', (sub_pos.mpr h₁).ne']

end Bernoulli

end

end DDF.FrontierDiscovery.InformationGeometryFisherMetricAndCramerRao
