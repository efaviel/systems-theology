import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Moments.Variance
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Statistical power and evidence

Variance inflation for a finite cluster, family-wise error for independent rejection
events, and the effect of changing an outcome or a denominator in a finite cohort.
-/

namespace DDF.Foundations.StatisticalPowerAndEvidence

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ProbabilityTheory Topology

noncomputable section

/-- Variance multiplier for an equally weighted cluster of size `m`. When the common
marginal variance is positive, `ρ` is the common pairwise intraclass correlation. -/
def designEffect (m ρ : ℝ) : ℝ := 1 + (m - 1) * ρ

/-- The variance of the cluster sum equals its uncorrelated variance times the design
effect. The pairwise covariance hypothesis is stated directly so no division by the
common variance is needed. -/
theorem variance_sum_eq_designEffect {Ω ι : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {s : Finset ι} {X : ι → Ω → ℝ} {v ρ : ℝ}
    (hX : ∀ i ∈ s, MemLp (X i) 2 μ) (hv : ∀ i ∈ s, Var[X i; μ] = v)
    (hcov : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → cov[X i, X j; μ] = ρ * v) :
    Var[fun ω ↦ ∑ i ∈ s, X i ω; μ] = (s.card * v) * designEffect s.card ρ := by
  classical
  have hrow (i : ι) (hi : i ∈ s) :
      ∑ j ∈ s, cov[X i, X j; μ] = v * designEffect s.card ρ := by
    calc
      _ = ∑ j ∈ s, (ρ * v + if i = j then v - ρ * v else 0) := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        by_cases hij : i = j
        · subst j
          simp [covariance_self (hX i hi).aemeasurable, hv i hi]
        · simp [hij, hcov i hi j hj hij]
      _ = _ := by simp [Finset.sum_add_distrib, hi, designEffect]; ring
  rw [variance_fun_sum' hX, Finset.sum_congr rfl hrow]
  simp [mul_assoc]

/-- The equally weighted cluster mean has variance `v / m` times the design effect. -/
theorem variance_mean_eq_designEffect {Ω ι : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {s : Finset ι} {X : ι → Ω → ℝ} {v ρ : ℝ}
    (hs : s.Nonempty) (hX : ∀ i ∈ s, MemLp (X i) 2 μ) (hv : ∀ i ∈ s, Var[X i; μ] = v)
    (hcov : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → cov[X i, X j; μ] = ρ * v) :
    Var[fun ω ↦ (∑ i ∈ s, X i ω) / s.card; μ] = (v / s.card) * designEffect s.card ρ := by
  have hcard : (s.card : ℝ) ≠ 0 := by exact_mod_cast hs.card_pos.ne'
  simp_rw [div_eq_mul_inv]
  rw [variance_mul_const, variance_sum_eq_designEffect hX hv hcov]
  field_simp [hcard]

/-- The design multiplier exceeds one when the cluster size exceeds one and `ρ` is positive. -/
theorem one_lt_designEffect {m ρ : ℝ} (hm : 1 < m) (hρ : 0 < ρ) :
    1 < designEffect m ρ :=
  lt_add_of_pos_right _ (mul_pos (sub_pos.mpr hm) hρ)

/-- With positive marginal variance, at least two members, and positive pairwise
intraclass correlation, the cluster mean has strictly greater variance than its
uncorrelated baseline. -/
theorem variance_mean_gt_of_pos_corr {Ω ι : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {s : Finset ι} {X : ι → Ω → ℝ} {v ρ : ℝ}
    (hm : 1 < s.card) (hv : 0 < v) (hρ : 0 < ρ)
    (hX : ∀ i ∈ s, MemLp (X i) 2 μ) (hvar : ∀ i ∈ s, Var[X i; μ] = v)
    (hcov : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → cov[X i, X j; μ] = ρ * v) :
    v / s.card < Var[fun ω ↦ (∑ i ∈ s, X i ω) / s.card; μ] := by
  have hs : 0 < s.card := Nat.zero_lt_one.trans hm
  rw [variance_mean_eq_designEffect (Finset.card_pos.mp hs) hX hvar hcov]
  exact lt_mul_of_one_lt_right (div_pos hv (by exact_mod_cast hs))
    (one_lt_designEffect (by exact_mod_cast hm) hρ)

/-- Multiplying a positive baseline sample size by the design effect increases the
planned sample size. Power also depends on the rejection rule and its probability
under the alternative. -/
theorem lt_clusteredSampleSize {m ρ n₀ : ℝ} (hm : 1 < m) (hρ : 0 < ρ) (hn : 0 < n₀) :
    n₀ < designEffect m ρ * n₀ := by
  simpa only [one_mul] using mul_lt_mul_of_pos_right (one_lt_designEffect hm hρ) hn

/-- Dividing a positive headcount by the design effect gives a smaller effective size. -/
theorem effectiveSampleSize_lt {m ρ N : ℝ} (hm : 1 < m) (hρ : 0 < ρ) (hN : 0 < N) :
    N / designEffect m ρ < N :=
  div_lt_self hN (one_lt_designEffect hm hρ)

/-- Closed form for the probability of at least one rejection among `k` mutually
independent true-null tests when `α` is their common exact rejection probability. -/
def familyWiseError (α : ℝ) (k : ℕ) : ℝ := 1 - (1 - α) ^ k

/-- For possibly unequal test sizes, the probability of any rejection is one minus
the product of the acceptance probabilities. -/
theorem prob_any_rejection_eq_one_sub_prod {Ω ι : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {reject : ι → Set Ω} (s : Finset ι)
    (hind : iIndepSet reject μ) (hm : ∀ i ∈ s, MeasurableSet (reject i)) :
    μ.real (⋃ i ∈ s, reject i) = 1 - ∏ i ∈ s, (1 - μ.real (reject i)) := by
  have hprod := (iIndepSet_iff _ _).mp hind s (f := fun i ↦ (reject i)ᶜ)
    (fun i _ ↦ (MeasurableSpace.measurableSet_generateFrom (Set.mem_singleton (reject i))).compl)
  have hcompl := probReal_compl_eq_one_sub (μ := μ) (s.measurableSet_biUnion hm)
  rw [Set.compl_iUnion₂, measureReal_def, hprod, ENNReal.toReal_prod] at hcompl
  have hterm (i) (hi : i ∈ s) : (μ (reject i)ᶜ).toReal = 1 - μ.real (reject i) :=
    probReal_compl_eq_one_sub (hm i hi)
  rw [Finset.prod_congr rfl hterm] at hcompl
  linarith

/-- The real-valued closed form computes the family-wise error for an actual family
of measurable, mutually independent events of equal probability. -/
theorem prob_any_rejection_eq_familyWiseError {Ω ι : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {reject : ι → Set Ω} (s : Finset ι)
    (hind : iIndepSet reject μ) (hm : ∀ i ∈ s, MeasurableSet (reject i))
    {α : ℝ} (hα : ∀ i ∈ s, μ.real (reject i) = α) :
    μ.real (⋃ i ∈ s, reject i) = familyWiseError α s.card := by
  rw [prob_any_rejection_eq_one_sub_prod s hind hm, familyWiseError]
  congr 1
  calc
    _ = ∏ _i ∈ s, (1 - α) := Finset.prod_congr rfl fun i hi ↦ congrArg (1 - ·) (hα i hi)
    _ = _ := Finset.prod_const _

/-- At least two independent exact-size null tests exceed the single-test error rate. -/
theorem lt_familyWiseError {α : ℝ} (h₀ : 0 < α) (h₁ : α < 1) {k : ℕ} (hk : 2 ≤ k) :
    α < familyWiseError α k := by
  have h := pow_lt_pow_right_of_lt_one₀ (sub_pos.mpr h₁)
    (sub_lt_self (1 : ℝ) h₀) (show 1 < k from hk)
  rw [pow_one] at h
  unfold familyWiseError
  linarith

/-- For at least two measurable, mutually independent rejection events with the same
probability strictly between zero and one, their union has strictly larger probability. -/
theorem lt_prob_any_rejection {Ω ι : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {reject : ι → Set Ω} {s : Finset ι}
    (hind : iIndepSet reject μ) (hm : ∀ i ∈ s, MeasurableSet (reject i))
    {α : ℝ} (hα : ∀ i ∈ s, μ.real (reject i) = α)
    (h₀ : 0 < α) (h₁ : α < 1) (hs : 2 ≤ s.card) :
    α < μ.real (⋃ i ∈ s, reject i) := by
  rw [prob_any_rejection_eq_familyWiseError s hind hm hα]
  exact lt_familyWiseError h₀ h₁ hs

/-- At fixed nontrivial size, the probability of a false rejection tends to one. -/
theorem tendsto_familyWiseError {α : ℝ} (h₀ : 0 < α) (h₁ : α < 1) :
    Tendsto (familyWiseError α) atTop (𝓝 1) := by
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr h₁.le)
    (sub_lt_self (1 : ℝ) h₀)
  change Tendsto (fun k : ℕ ↦ 1 - (1 - α) ^ k) atTop (𝓝 1)
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h

/-- Bonferroni control permits dependent tests and conservative rejection probabilities. -/
theorem prob_any_rejection_le_of_sum_le {Ω ι : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {reject : ι → Set Ω} {budget : ι → ℝ}
    (s : Finset ι) {α : ℝ} (hb : ∀ i ∈ s, μ.real (reject i) ≤ budget i)
    (hs : ∑ i ∈ s, budget i ≤ α) : μ.real (⋃ i ∈ s, reject i) ≤ α :=
  (measureReal_biUnion_finset_le s reject).trans ((Finset.sum_le_sum hb).trans hs)

/-- Joint counts of binary proxy and target indicators in a single cohort. -/
structure OutcomeTable where
  both : ℕ
  proxyOnly : ℕ
  targetOnly : ℕ
  neither : ℕ

namespace OutcomeTable

/-- Number positive for the proxy. -/
def proxy (a : OutcomeTable) : ℕ := a.both + a.proxyOnly

/-- Number positive for the target. -/
def target (a : OutcomeTable) : ℕ := a.both + a.targetOnly

/-- Number of observations across all four cells. -/
def total (a : OutcomeTable) : ℕ := a.both + a.proxyOnly + a.targetOnly + a.neither

/-- Any feasible pair of marginal counts can occur in the same cohort. A proxy
observation alone thus leaves the whole feasible range of target counts open. -/
theorem exists_of_marginals {N p t : ℕ} (hp : p ≤ N) (ht : t ≤ N) :
    ∃ a : OutcomeTable, a.total = N ∧ a.proxy = p ∧ a.target = t := by
  refine ⟨⟨min p t, p - min p t, t - min p t, N - max p t⟩, ?_⟩
  simp only [total, proxy, target]
  omega

/-- The signed change in target count equals the change in proxy count plus the
increase in target-only cases and the decrease in proxy-only cases. -/
theorem target_change_eq (a b : OutcomeTable) :
    (b.target : ℤ) - a.target = ((b.proxy : ℤ) - a.proxy) +
      (((b.targetOnly : ℤ) - a.targetOnly) + ((a.proxyOnly : ℤ) - b.proxyOnly)) := by
  unfold target proxy
  omega

/-- The nonnegative case of the signed count identity. The target count is
nondecreasing exactly when changes in the discordant cells cover the proxy loss. -/
theorem target_le_iff_compensation (a b : OutcomeTable) :
    a.target ≤ b.target ↔ (a.proxy : ℤ) - b.proxy ≤
      ((b.targetOnly : ℤ) - a.targetOnly) + ((a.proxyOnly : ℤ) - b.proxyOnly) := by
  have h := target_change_eq a b
  omega

/-- The zero case of the signed count identity characterizes an unchanged target count. -/
theorem target_eq_iff_compensation (a b : OutcomeTable) :
    a.target = b.target ↔ (a.proxy : ℤ) - b.proxy =
      ((b.targetOnly : ℤ) - a.targetOnly) + ((a.proxyOnly : ℤ) - b.proxyOnly) := by
  have h := target_change_eq a b
  omega

/-- The positive case of the signed count identity characterizes a strict target gain. -/
theorem target_lt_iff_compensation (a b : OutcomeTable) :
    a.target < b.target ↔ (a.proxy : ℤ) - b.proxy <
      ((b.targetOnly : ℤ) - a.targetOnly) + ((a.proxyOnly : ℤ) - b.proxyOnly) := by
  have h := target_change_eq a b
  omega

/-- At equal population sizes, even a proxy contained in the target can lose any
positive number of cases while the target gains any prescribed number, including zero. -/
theorem exists_proxy_drop_target_gain (loss gain : ℕ) (hloss : 0 < loss) :
    ∃ a b : OutcomeTable, a.total = b.total ∧
      a.proxyOnly = 0 ∧ b.proxyOnly = 0 ∧ b.proxy < a.proxy ∧
      a.proxy = b.proxy + loss ∧ b.target = a.target + gain := by
  refine ⟨⟨loss, 0, 0, gain⟩, ⟨0, 0, loss + gain, 0⟩, ?_⟩
  simp [total, proxy, target, hloss]

end OutcomeTable

/-- Arithmetic quotient of two counts. A prevalence requires a positive denominator
and an event count at most that denominator. -/
def countRate (k n : ℕ) : ℝ := (k : ℝ) / n

/-- A feasible event count in a nonempty cohort gives a rate in the unit interval. -/
theorem countRate_mem_unitInterval {k n : ℕ} (hk : k ≤ n) (hn : 0 < n) :
    countRate k n ∈ Set.Icc (0 : ℝ) 1 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  exact ⟨div_nonneg (Nat.cast_nonneg k) hn'.le, (div_le_one hn').mpr (by exact_mod_cast hk)⟩

/-- Holding the observed numerator fixed, the change of denominator multiplies its
baseline contribution by the inverse fraction sampled. The identity includes zero events. -/
theorem countRate_eq_mul_denominatorRatio (k n N : ℕ) (_hk : k ≤ n) (hn : 0 < n) (hs : n ≤ N) :
    countRate k n = countRate k N * ((N : ℝ) / n) := by
  have h : (N : ℝ) ≠ 0 := by exact_mod_cast (hn.trans_le hs).ne'
  simp [countRate, div_mul_div_cancel₀, h]

/-- The denominator multiplier exceeds one for a nonempty proper subgroup. -/
theorem one_lt_denominatorRatio {n N : ℕ} (hn : 0 < n) (hlt : n < N) :
    1 < (N : ℝ) / n := by
  apply (one_lt_div (by exact_mod_cast hn : (0 : ℝ) < n)).mpr
  exact_mod_cast hlt

/-- For a nonempty event count in a proper subgroup, using the subgroup denominator
strictly increases the rate assigned to those same observed events. -/
theorem countRate_lt_of_smaller_denominator {k n N : ℕ}
    (hk : 0 < k) (hkn : k ≤ n) (hlt : n < N) :
    countRate k N < countRate k n := by
  exact div_lt_div_of_pos_left (by exact_mod_cast hk) (by exact_mod_cast hk.trans_le hkn)
    (by exact_mod_cast hlt)

/-- In a nonempty cohort, any feasible completion of the missing outcomes has
prevalence between the all-negative and all-positive completions. Both bounds lie
in the unit interval, even when the observed subgroup is empty. -/
theorem countRate_bounds_of_missing {k n N outside : ℕ}
    (hk : k ≤ n) (hn : n ≤ N) (hN : 0 < N) (ho : outside ≤ N - n) :
    0 ≤ countRate k N ∧
    countRate k N ≤ countRate (k + outside) N ∧
    countRate (k + outside) N ≤ countRate (k + (N - n)) N ∧
    countRate (k + (N - n)) N ≤ 1 := by
  have hupper : k + (N - n) ≤ N := by omega
  refine ⟨(countRate_mem_unitInterval (hk.trans hn) hN).1, ?_, ?_,
    (countRate_mem_unitInterval hupper hN).2⟩
  · apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg N)
    exact_mod_cast Nat.le_add_right k outside
  · apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg N)
    exact_mod_cast Nat.add_le_add_left ho k

/-- The least feasible full-cohort prevalence is attained by zero events outside the
subgroup, and the greatest is attained by an event for every unobserved individual. -/
theorem countRate_missing_extrema {k n N : ℕ} (hk : k ≤ n) (hn : n ≤ N) (hN : 0 < N) :
    let rates := (fun outside : ℕ ↦ countRate (k + outside) N) '' Set.Iic (N - n)
    IsLeast rates (countRate k N) ∧ IsGreatest rates (countRate (k + (N - n)) N) := by
  constructor
  · refine ⟨⟨0, Nat.zero_le _, by simp⟩, ?_⟩
    rintro _ ⟨outside, ho, rfl⟩
    exact (countRate_bounds_of_missing hk hn hN ho).2.1
  · refine ⟨⟨N - n, Set.mem_Iic.mpr le_rfl, rfl⟩, ?_⟩
    rintro _ ⟨outside, ho, rfl⟩
    exact (countRate_bounds_of_missing hk hn hN ho).2.2.1

end

end DDF.Foundations.StatisticalPowerAndEvidence
