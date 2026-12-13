import DDF.Foundations.FrechetCouplingAndCommonShock
import DDF.History.HistoricalInferenceAndBayesianTestimony

/-!
# Unanimous testimony with uncertain dependence

A single draw chooses the sampling protocol for an entire dossier. The observable
record forgets this choice. With two binary observations and only their marginals
specified, a four-cell table describes all the possible dependence instead.
-/

namespace DDF.FrontierDiscovery.LatentCopyNonMonotoneUnanimityTestimony

open DDF.Foundations
open DDF.History.HistoricalInferenceAndBayesianTestimony
open MeasureTheory Filter Set
open scoped Topology

noncomputable section

/-- Draw a common source with weight `c`, or independently interview the whole panel. -/
def latentCopyLaw (c p : unitInterval) (n : ℕ) : Measure (Fin n → Bool) :=
  unitInterval.toNNReal c • literaryLaw p n +
    unitInterval.toNNReal (unitInterval.symm c) • interviewLaw p n

instance latentCopyLaw_isProbabilityMeasure (c p : unitInterval) (n : ℕ) : IsProbabilityMeasure (latentCopyLaw c p n) := by
  have : IsProbabilityMeasure (literaryLaw p n) := by unfold literaryLaw; infer_instance
  have : IsProbabilityMeasure (interviewLaw p n) := (interviewLaw_spec p n).1
  rw [isProbabilityMeasure_iff]
  simp [latentCopyLaw, add_apply, smul_apply, ← ENNReal.coe_add]

/-- Observable probability of a completely affirmative record, after mixing protocols. -/
def unanimityMass (c p : unitInterval) (n : ℕ) : ℝ :=
  (latentCopyLaw c p n).real (allAffirm n)

private theorem copy_mass_eq (p : unitInterval) {n : ℕ} (hn : 0 < n) :
    (literaryLaw p n).real (allAffirm n) = p.val :=
  (literary_likelihood p Finset.univ).trans (ite_eq_left ⟨⟨0, hn⟩, Finset.mem_univ _⟩)

theorem unanimity_mass_eq (c p : unitInterval) {n : ℕ} (hn : 0 < n) :
    unanimityMass c p n = c.val * p.val + (1 - c.val) * p.val ^ n := by
  have : IsProbabilityMeasure (literaryLaw p n) := by unfold literaryLaw; infer_instance
  have : IsProbabilityMeasure (interviewLaw p n) := (interviewLaw_spec p n).1
  rw [unanimityMass, latentCopyLaw, measureReal_add_apply]
  simp only [measureReal_nnreal_smul_apply, unitInterval.coe_toNNReal, unitInterval.coe_symm_eq,
    copy_mass_eq p hn, interview_likelihood]

/-- Likelihood ratio of the same affirmative event under the two dossier laws. -/
def unanimityFactor (c t f : unitInterval) (n : ℕ) : ℝ :=
  unanimityMass c t n / unanimityMass c f n

theorem unanimity_factor_eq (c t f : unitInterval) {n : ℕ} (hn : 0 < n) :
    unanimityFactor c t f n =
      (c.val * t.val + (1 - c.val) * t.val ^ n) /
      (c.val * f.val + (1 - c.val) * f.val ^ n) := by
  rw [unanimityFactor, unanimity_mass_eq c t hn, unanimity_mass_eq c f hn]

private theorem unanimity_factor_eq_correlatedFailureLR (c t f : unitInterval) {n : ℕ}
    (hn : 0 < n) :
    unanimityFactor c t f n =
      FrechetCouplingAndCommonShock.correlatedFailureRisk c.val t.val n /
        FrechetCouplingAndCommonShock.correlatedFailureRisk c.val f.val n :=
  unanimity_factor_eq c t f hn

theorem unanimity_factor_one (c t f : unitInterval) :
    unanimityFactor c t f 1 = t.val / f.val := by
  rw [unanimity_factor_eq_correlatedFailureLR c t f (by decide),
    FrechetCouplingAndCommonShock.correlatedFailureRisk_one c.val t.val,
    FrechetCouplingAndCommonShock.correlatedFailureRisk_one c.val f.val]

/-- Even a very large finite panel retains a strict premium over one witness. -/
theorem unanimity_factor_exceeds_single (c t f : unitInterval) (hc : c.val < 1)
    (hf : 0 < f.val) (hft : f.val < t.val) {n : ℕ} (hn : 2 ≤ n) :
    t.val / f.val < unanimityFactor c t f n := by
  rw [unanimity_factor_eq_correlatedFailureLR c t f (by omega)]
  exact FrechetCouplingAndCommonShock.correlatedFailureLR_gt_single c.property.1 hc hf hft hn

private theorem unanimity_mass_tendsto (c p : unitInterval) (hp : p.val < 1) :
    Tendsto (unanimityMass c p) atTop (𝓝 (c.val * p.val)) := by
  apply (FrechetCouplingAndCommonShock.correlatedFailureRisk_tendsto
    (c := c.val) p.property.1 hp).congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn using (unanimity_mass_eq c p hn).symm

/-- The positive common copying weight cancels from the limiting likelihood ratio. -/
theorem latent_copy_unanimity_factor_returns_to_single (c t f : unitInterval)
    (hc : 0 < c.val) (ht : t.val < 1) (hf : 0 < f.val) (hf' : f.val < 1) :
    Tendsto (unanimityFactor c t f) atTop (𝓝 (t.val / f.val)) := by
  apply (FrechetCouplingAndCommonShock.correlatedFailureLR_tendsto
    hc t.property.1 ht hf hf').congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn using
    (unanimity_factor_eq_correlatedFailureLR c t f hn).symm

/-- Conditional on an affirmative record, the posterior weight of copying tends to one. -/
theorem copying_given_unanimity_tendsto_one (c p : unitInterval)
    (hc : 0 < c.val) (hp : 0 < p.val) (hp' : p.val < 1) :
    Tendsto (fun n => c.val * (literaryLaw p n).real (allAffirm n) / unanimityMass c p n)
      atTop (𝓝 1) := by
  have h := (tendsto_const_nhds (x := c.val * p.val)).div (unanimity_mass_tendsto c p hp')
    (mul_pos hc hp).ne'
  rw [div_self (mul_pos hc hp).ne'] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  simp only [Pi.div_apply, copy_mass_eq p hn]

/-- From a finite threshold onward, every additional affirmative report lowers the factor. -/
theorem exists_unanimity_decrease (c t f : unitInterval) (hc : 0 < c.val) (hc' : c.val < 1)
    (hf : 0 < f.val) (hft : f.val < t.val) (ht : t.val < 1) :
    ∃ N : ℕ, 2 ≤ N ∧ ∀ n ≥ N, unanimityFactor c t f (n + 1) < unanimityFactor c t f n := by
  obtain ⟨N, hN2, hanti⟩ :=
    FrechetCouplingAndCommonShock.correlatedFailureLR_eventually_strictAnti hc hc' hf hft ht
  refine ⟨N, hN2, fun n hn => ?_⟩
  have hnpos : 0 < n := by omega
  rw [unanimity_factor_eq_correlatedFailureLR c t f (Nat.succ_pos n),
    unanimity_factor_eq_correlatedFailureLR c t f hnpos]
  exact hanti n hn

/-! ## Sharp joint probabilities for two binary observations -/

def frechetLower (t v : ℝ) : ℝ :=
  FrechetCouplingAndCommonShock.frechetLower t v

def frechetUpper (t v : ℝ) : ℝ :=
  FrechetCouplingAndCommonShock.frechetUpper t v

/-- Inclusion-exclusion gives the bounds in any probability space. -/
theorem frechet_bounds_of_events {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (A B : Set Ω) (hB : MeasurableSet B) :
    μ.real (A ∩ B) ∈ Icc (frechetLower (μ.real A) (μ.real B))
      (frechetUpper (μ.real A) (μ.real B)) := by
  refine ⟨max_le ENNReal.toReal_nonneg ?_,
    le_min (measureReal_mono inter_subset_left) (measureReal_mono inter_subset_right)⟩
  linarith only [measureReal_union_add_inter (μ := μ) (s := A) hB,
    measureReal_le_one (μ := μ) (s := A ∪ B)]

/-- The entries are indexed by the two affirmative answers, in row-major order. -/
structure JointTable (t v : unitInterval) where
  both : ℝ
  firstOnly : ℝ
  secondOnly : ℝ
  neither : ℝ
  both_nonneg : 0 ≤ both
  firstOnly_nonneg : 0 ≤ firstOnly
  secondOnly_nonneg : 0 ≤ secondOnly
  neither_nonneg : 0 ≤ neither
  total : both + firstOnly + secondOnly + neither = 1
  first_marginal : both + firstOnly = t.val
  second_marginal : both + secondOnly = v.val

private def JointTable.toJointTable2x2 {t v : unitInterval} (T : JointTable t v) :
    FrechetCouplingAndCommonShock.JointTable2x2 ℝ where
  p11 := T.both
  p10 := T.firstOnly
  p01 := T.secondOnly
  p00 := T.neither
  p11_nonneg := T.both_nonneg
  p10_nonneg := T.firstOnly_nonneg
  p01_nonneg := T.secondOnly_nonneg
  p00_nonneg := T.neither_nonneg
  sum_one := T.total

private def JointTable.ofJointTable2x2 {t v : unitInterval}
    (T : FrechetCouplingAndCommonShock.JointTable2x2 ℝ)
    (h1 : T.marg1 = t.val) (h2 : T.marg2 = v.val) : JointTable t v where
  both := T.p11
  firstOnly := T.p10
  secondOnly := T.p01
  neither := T.p00
  both_nonneg := T.p11_nonneg
  firstOnly_nonneg := T.p10_nonneg
  secondOnly_nonneg := T.p01_nonneg
  neither_nonneg := T.p00_nonneg
  total := T.sum_one
  first_marginal := h1
  second_marginal := h2

theorem JointTable.bounds {t v : unitInterval} (T : JointTable t v) :
    T.both ∈ Icc (frechetLower t v) (frechetUpper t v) := by
  have hb := T.toJointTable2x2.bounds
  have h1 : T.toJointTable2x2.marg1 = t.val := T.first_marginal
  have h2 : T.toJointTable2x2.marg2 = v.val := T.second_marginal
  rw [h1, h2] at hb
  exact hb

/-- Fill the other three cells by subtracting from the marginals and from total mass. -/
def tableAt (t v : unitInterval) (x : ℝ)
    (hx : x ∈ Icc (frechetLower t v) (frechetUpper t v)) : JointTable t v :=
  JointTable.ofJointTable2x2
    (FrechetCouplingAndCommonShock.JointTable2x2.ofJoint t.val v.val x hx.1 hx.2)
    (FrechetCouplingAndCommonShock.JointTable2x2.ofJoint_marg1 t.val v.val x hx.1 hx.2)
    (FrechetCouplingAndCommonShock.JointTable2x2.ofJoint_marg2 t.val v.val x hx.1 hx.2)

theorem joint_probability_attainable_iff (t v : unitInterval) (x : ℝ) :
    (∃ T : JointTable t v, T.both = x) ↔ x ∈ Icc (frechetLower t v) (frechetUpper t v) := by
  change (∃ T : JointTable t v, T.both = x) ↔
    FrechetCouplingAndCommonShock.frechetLower t.val v.val ≤ x ∧
      x ≤ FrechetCouplingAndCommonShock.frechetUpper t.val v.val
  rw [← FrechetCouplingAndCommonShock.joint_probability_attainable_iff t.val v.val x]
  constructor
  · rintro ⟨T, rfl⟩
    exact ⟨T.toJointTable2x2, T.first_marginal, T.second_marginal, rfl⟩
  · rintro ⟨T, h1, h2, h11⟩
    exact ⟨JointTable.ofJointTable2x2 T h1 h2, h11⟩

private theorem frechet_order (t v : unitInterval) : frechetLower t v ≤ frechetUpper t v :=
  FrechetCouplingAndCommonShock.frechetLower_le_frechetUpper
    t.property.1 t.property.2 v.property.1 v.property.2

/-- The coupling with the least joint affirmative mass. -/
def lowerTable (t v : unitInterval) : JointTable t v :=
  tableAt t v _ ⟨le_rfl, frechet_order t v⟩

/-- The coupling with the greatest joint affirmative mass. -/
def upperTable (t v : unitInterval) : JointTable t v :=
  tableAt t v _ ⟨frechet_order t v, le_rfl⟩

/-! ## Attainable factors across two independently specified couplings -/

/-- Factors for which some pair of compatible tables gives positive rival support. -/
def attainableFactors (tC vC tI vI : unitInterval) : Set ℝ :=
  {r | ∃ (C : JointTable tC vC) (I : JointTable tI vI), 0 < I.both ∧ C.both / I.both = r}

variable (tC vC tI vI : unitInterval)

local notation "L_C" => frechetLower tC vC
local notation "U_C" => frechetUpper tC vC
local notation "L_I" => frechetLower tI vI
local notation "U_I" => frechetUpper tI vI

private theorem mem_attainableFactors_iff_attainableCouplingRatio (r : ℝ) :
    r ∈ attainableFactors tC vC tI vI ↔
      FrechetCouplingAndCommonShock.AttainableCouplingRatio tC.val vC.val tI.val vI.val r := by
  constructor
  · rintro ⟨C, I, hi, hratio⟩
    exact ⟨C.toJointTable2x2, I.toJointTable2x2,
      C.first_marginal, C.second_marginal, I.first_marginal, I.second_marginal, hi, hratio⟩
  · rintro ⟨TC, TI, hmC1, hmC2, hmI1, hmI2, hTIpos, hratio⟩
    exact ⟨JointTable.ofJointTable2x2 TC hmC1 hmC2, JointTable.ofJointTable2x2 TI hmI1 hmI2,
      hTIpos, hratio⟩

/-- Intersect the line of slope `r` with the rectangle of joint probabilities.
Use the right edge if it fits, and otherwise intersect the top edge. -/
theorem attainable_factor_iff (r : ℝ) :
    r ∈ attainableFactors tC vC tI vI ↔
      0 ≤ r ∧ 0 < U_I ∧ (r = 0 ∨ 0 < U_C) ∧ L_C ≤ r * U_I ∧ r * L_I ≤ U_C := by
  rw [mem_attainableFactors_iff_attainableCouplingRatio]
  exact FrechetCouplingAndCommonShock.attainableCouplingRatio_iff
    tC.property.1 tC.property.2 vC.property.1 vC.property.2
    tI.property.1 tI.property.2 vI.property.1 vI.property.2 r

/-- The least numerator table paired with the greatest rival table minimizes the factor. -/
theorem least_attained_factor (support : 0 < U_I) :
    IsLeast (attainableFactors tC vC tI vI)
      ((lowerTable tC vC).both / (upperTable tI vI).both) := by
  refine ⟨⟨lowerTable tC vC, upperTable tI vI, support, rfl⟩, ?_⟩
  intro r hr
  have bounds := (attainable_factor_iff tC vC tI vI r).1 hr
  exact (div_le_iff₀ support).2 bounds.2.2.2.1

/-- Reversing the extremal tables maximizes the factor when all rival tables have support. -/
theorem greatest_attained_factor (support : 0 < L_I) :
    IsGreatest (attainableFactors tC vC tI vI)
      ((upperTable tC vC).both / (lowerTable tI vI).both) := by
  refine ⟨⟨upperTable tC vC, lowerTable tI vI, support, rfl⟩, ?_⟩
  intro r hr
  have bounds := (attainable_factor_iff tC vC tI vI r).1 hr
  exact (le_div_iff₀ support).2 bounds.2.2.2.2

/-- Positive lower rival mass gives a closed finite interval, including every interior value. -/
theorem sharp_frechet_factor_interval (support : 0 < L_I) :
    attainableFactors tC vC tI vI = Icc (L_C / U_I) (U_C / L_I) := by
  ext r
  rw [mem_attainableFactors_iff_attainableCouplingRatio, Set.mem_Icc]
  exact FrechetCouplingAndCommonShock.sharp_frechet_ratio_interval
    tC.property.1 tC.property.2 vC.property.1 vC.property.2
    tI.property.1 tI.property.2 vI.property.1 vI.property.2 support r

/-- At zero lower rival mass, positive upper masses give an unbounded ray of finite factors. -/
theorem sharp_frechet_factor_ray (hzero : L_I = 0) (hui : 0 < U_I) (huc : 0 < U_C) :
    attainableFactors tC vC tI vI = Ici (L_C / U_I) := by
  ext r
  rw [mem_attainableFactors_iff_attainableCouplingRatio, Set.mem_Ici]
  exact FrechetCouplingAndCommonShock.sharp_frechet_ratio_ray
    tC.property.1 tC.property.2 vC.property.1 vC.property.2
    tI.property.1 tI.property.2 vI.property.1 vI.property.2 hzero hui huc r

/-- The extremal tables also realize an infinite extended factor at zero rival likelihood. -/
theorem zero_rival_endpoint (hzero : L_I = 0) (huc : 0 < U_C) :
    ENNReal.ofReal (upperTable tC vC).both / ENNReal.ofReal (lowerTable tI vI).both = ⊤ := by
  change ENNReal.ofReal U_C / ENNReal.ofReal L_I = ⊤
  rw [hzero, ENNReal.ofReal_zero, ENNReal.div_zero (ENNReal.ofReal_pos.mpr huc).ne']

theorem factor_range_of_no_rival_support (hui : U_I = 0) :
    attainableFactors tC vC tI vI = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro r hr
  exact FrechetCouplingAndCommonShock.frechet_ratio_empty_of_zero_upper_denom hui r
    ((mem_attainableFactors_iff_attainableCouplingRatio tC vC tI vI r).mp hr)

theorem factor_range_of_zero_numerator (huc : U_C = 0) (hui : 0 < U_I) :
    attainableFactors tC vC tI vI = {0} := by
  ext r
  rw [mem_attainableFactors_iff_attainableCouplingRatio, Set.mem_singleton_iff]
  exact FrechetCouplingAndCommonShock.frechet_ratio_eq_zero_of_zero_upper_num
    tC.property.1 tC.property.2 vC.property.1 vC.property.2
    tI.property.1 tI.property.2 vI.property.1 vI.property.2 huc hui r

/-- The least numerator and greatest denominator tables decide a strict reporting margin. -/
theorem all_couplings_clear_margin_iff (hui : 0 < U_I) (margin : ℝ) :
    (∀ r ∈ attainableFactors tC vC tI vI, margin < r) ↔ margin < L_C / U_I := by
  simp_rw [mem_attainableFactors_iff_attainableCouplingRatio]
  exact FrechetCouplingAndCommonShock.all_couplings_exceed_margin_iff
    tC.property.1 tC.property.2 vC.property.1 vC.property.2
    tI.property.1 tI.property.2 vI.property.1 vI.property.2 hui margin

end

end DDF.FrontierDiscovery.LatentCopyNonMonotoneUnanimityTestimony
