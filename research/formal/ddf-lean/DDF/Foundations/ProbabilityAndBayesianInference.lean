import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Group.Defs
import Mathlib.MeasureTheory.MeasurableSpace.Instances
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.Basic
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Probability.ConditionalProbability
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Countable priors and Bayesian comparison

Equal singleton weights determine the total mass on a countable discrete space.
For two hypotheses, the support of each joint measure determines whether evidence
has a positive finite factor, decides for either side, or is impossible under both.
Prefix-conditional likelihoods give exact joint odds for a finite history. The
sensitivity bounds describe independently variable scalar log weights. Their
interpretation for events uses a joint measure realizing the full history.
-/

namespace DDF.Foundations.ProbabilityAndBayesianInference

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

noncomputable section

section CountablePriors

variable {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α] [Countable α] [Infinite α]

/-- A measure with constant singleton mass on a countably infinite space has total mass
zero or infinity, according as the common mass vanishes or is positive. -/
theorem measure_univ_of_constant_singletons (μ : Measure α) {c : ℝ≥0∞}
    (hc : ∀ x : α, μ {x} = c) : μ univ = if c = 0 then 0 else ∞ := by
  calc
    μ univ = ∑' x : α, μ {x} := by
      rw [← iUnion_of_singleton α, measure_iUnion (by simp [Pairwise]) (fun x ↦ .singleton x)]
    _ = ∑' _ : α, c := tsum_congr hc
    _ = _ := by
      by_cases h : c = 0
      · simp [h]
      · simp [h, ENNReal.tsum_const_eq_top_of_ne_zero h]

/-- Finite total mass forces both the common atom and the whole measure to vanish. -/
theorem finite_eq_zero_of_constant_singletons (μ : Measure α) [IsFiniteMeasure μ] {c : ℝ≥0∞}
    (hc : ∀ x : α, μ {x} = c) : c = 0 ∧ μ = 0 := by
  have total := measure_univ_of_constant_singletons μ hc
  have hz : c = 0 := by
    by_contra hn
    rw [ite_eq_right hn] at total
    exact measure_ne_top μ univ total
  exact ⟨hz, Measure.measure_univ_eq_zero.mp (by simpa [hz] using total)⟩

/-- No probability on this space assigns all singletons a specified common mass. -/
theorem not_constant_singletons (μ : Measure α) [IsProbabilityMeasure μ] (c : ℝ≥0∞) :
    ¬ ∀ x : α, μ {x} = c := by
  intro h
  have hm := measure_univ_of_constant_singletons μ h
  rw [measure_univ] at hm
  split at hm <;> simp_all

/-- Integer specialization of the countable probability obstruction. -/
theorem not_uniform_int (μ : Measure ℤ) [IsProbabilityMeasure μ] :
    ¬ ∀ k : ℤ, μ {k} = μ {0} :=
  not_constant_singletons μ (μ {0})

/-- Natural number specialization of the countable probability obstruction. -/
theorem not_uniform_nat (μ : Measure ℕ) [IsProbabilityMeasure μ] :
    ¬ ∀ k : ℕ, μ {k} = μ {0} :=
  not_constant_singletons μ (μ {0})

/-- Pushforward invariance under every left translation forces equal singleton masses.
Left cancellation suffices, so this also covers the natural numbers. -/
theorem not_isAddLeftInvariant [AddLeftCancelMonoid α] (μ : Measure α) [IsProbabilityMeasure μ] :
    ¬ Measure.IsAddLeftInvariant μ := by
  intro hinv
  apply not_constant_singletons μ (μ {0})
  intro k
  have hpre : (k + ·) ⁻¹' ({k} : Set α) = {0} := by ext x; simp
  calc
    μ {k} = (μ.map (k + ·)) {k} := by rw [hinv.map_add_left_eq_self]
    _ = μ ((k + ·) ⁻¹' {k}) :=
      Measure.map_apply (measurable_of_countable _) (measurableSet_singleton k)
    _ = μ {0} := by rw [hpre]

end CountablePriors

/-- With one possible point inside the target and one outside, every probability in
the unit interval is attainable by an explicit mixture of their point masses. -/
theorem exists_probability_apply_eq {α : Type*} [MeasurableSpace α] {s : Set α}
    (hs : MeasurableSet s) {x y : α} (hx : x ∈ s) (hy : y ∉ s) {p : ℝ≥0∞} (hp : p ≤ 1) :
    ∃ μ : Measure α, IsProbabilityMeasure μ ∧ μ s = p := by
  refine ⟨p • Measure.dirac x + (1 - p) • Measure.dirac y, ⟨?_⟩, ?_⟩
  · simpa [smul_eq_mul] using add_tsub_cancel_of_le hp
  · simp [smul_eq_mul, Measure.dirac_apply' _ hs, hx, hy]

/-- Normalizing a density gives a probability measure and bounds every target mass. -/
theorem density_target {α : Type*} [MeasurableSpace α] (base : Measure α)
    (density : α → ℝ≥0∞) (normalized : ∫⁻ x, density x ∂base = 1)
    (s : Set α) (hs : MeasurableSet s) :
    IsProbabilityMeasure (base.withDensity density) ∧ (∫⁻ x in s, density x ∂base) ≤ 1 := by
  have total : (base.withDensity density) univ = 1 := by
    simpa [withDensity_apply] using normalized
  refine ⟨⟨total⟩, ?_⟩
  rw [← withDensity_apply density hs, ← total]
  exact measure_mono (subset_univ s)

/-- A measurable change of coordinates preserves the measure of the transported target. -/
theorem reparameterized_likelihood {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (e : α ≃ᵐ β) (s : Set α) (hs : MeasurableSet s) :
    μ.map e (e '' s) = μ s := by
  rw [Measure.map_apply e.measurable (e.measurableEmbedding.measurableSet_image' hs),
    Set.preimage_image_eq _ e.injective]

/-- Finite positive total weight turns weighted target masses into probabilities. -/
theorem normalized_selection {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (w : α → ℝ≥0∞) (h₀ : (∫⁻ x, w x ∂μ) ≠ 0) (hfin : (∫⁻ x, w x ∂μ) ≠ ∞)
    (s : Set α) (hs : MeasurableSet s) :
    let Z := ∫⁻ x, w x ∂μ
    let ν := Z⁻¹ • μ.withDensity w
    IsProbabilityMeasure ν ∧ ν s = (∫⁻ x in s, w x ∂μ) / Z := by
  dsimp only
  constructor
  · constructor
    simpa [smul_apply, withDensity_apply] using ENNReal.inv_mul_cancel h₀ hfin
  · rw [smul_apply, withDensity_apply w hs]
    exact (ENNReal.div_eq_inv_mul ..).symm

/-- For complementary hypotheses and observable evidence, the first posterior
exceeds its interior prior exactly when its likelihood is greater. -/
theorem viability_evidence_favors_iff (prior a b : unitInterval)
    (hp : 0 < prior.val) (hq : prior.val < 1)
    (he : 0 < prior.val * a.val + (1 - prior.val) * b.val) :
    (prior.val < prior.val * a.val / (prior.val * a.val + (1 - prior.val) * b.val)) ↔
      b.val < a.val := by
  rw [lt_div_iff₀ he]
  have weight : 0 < prior.val * (1 - prior.val) := mul_pos hp (sub_pos.mpr hq)
  constructor
  · intro improves
    by_contra! opposite
    nlinarith [mul_nonpos_of_nonneg_of_nonpos weight.le (sub_nonpos.mpr opposite)]
  · intro improves
    nlinarith [mul_pos weight (sub_pos.mpr improves)]

/-- Positive finite odds or a positive finite likelihood ratio. -/
abbrev PositiveOdds := {x : ℝ // 0 < x}

/-- A likelihood for an outcome of positive probability, including certainty. -/
abbrev Likelihood := Set.Ioc (0 : ℝ) 1

/-- Finite likelihood ratio, including zero when the first likelihood vanishes. -/
def BayesFactor (a b : ℝ) (_ha : 0 ≤ a) (_hb : 0 < b) : ℝ := a / b

/-- The finite real log weight is defined only for positive factors. -/
def LLR (factor : PositiveOdds) : ℝ := Real.log factor.val

/-- Complementary interior probabilities can realize every strictly positive ratio. -/
theorem positive_ratio_realizable (r : PositiveOdds) :
    ∃ p q : Likelihood, p.val < 1 ∧ q.val < 1 ∧ p.val + q.val = 1 ∧
      BayesFactor p q p.property.1.le q.property.1 = r.val := by
  have hr : 0 < r.val := r.property
  have hd : 0 < 1 + r.val := by linarith
  have hp : r.val / (1 + r.val) < 1 := (div_lt_one hd).2 (by linarith)
  have hq : 1 / (1 + r.val) < 1 := (div_lt_one hd).2 (by linarith)
  refine ⟨⟨_, div_pos hr hd, hp.le⟩, ⟨_, div_pos zero_lt_one hd, hq.le⟩, hp, hq, ?_, ?_⟩
  · change r.val / (1 + r.val) + 1 / (1 + r.val) = 1
    rw [← add_div, add_comm r.val, div_self hd.ne']
  · change (r.val / (1 + r.val)) / (1 / (1 + r.val)) = r.val
    field_simp

/-- Odds after a finite list of likelihood ratios conditional on the preceding evidence. -/
def PosteriorOdds (prior : ℝ) (factors : List ℝ) : ℝ := prior * factors.prod

theorem llr_bayesFactor {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    LLR ⟨BayesFactor a b ha.le hb, div_pos ha hb⟩ = Real.log a - Real.log b :=
  Real.log_div ha.ne' hb.ne'

/-- Updating in batches gives the same odds as updating on the concatenated list. -/
theorem posteriorOdds_append (prior : ℝ) (xs ys : List ℝ) :
    PosteriorOdds prior (xs ++ ys) = PosteriorOdds (PosteriorOdds prior xs) ys := by
  simp [PosteriorOdds, mul_assoc]

/-- Sequential left-to-right updating computes the closed product formula. -/
theorem foldl_mul_eq_posteriorOdds (prior : ℝ) (xs : List ℝ) :
    xs.foldl (· * ·) prior = PosteriorOdds prior xs := by
  induction xs generalizing prior with
  | nil => simp [PosteriorOdds]
  | cons x xs ih => simp [ih, PosteriorOdds, mul_assoc]

theorem posteriorOdds_pos {prior : ℝ} {xs : List ℝ} (hp : 0 < prior)
    (hx : ∀ x ∈ xs, 0 < x) : 0 < PosteriorOdds prior xs :=
  mul_pos hp (List.prod_pos hx)

theorem log_posteriorOdds {prior : ℝ} {xs : List ℝ} (hp : 0 < prior)
    (hx : ∀ x ∈ xs, 0 < x) :
    Real.log (PosteriorOdds prior xs) = Real.log prior + (xs.map Real.log).sum := by
  rw [PosteriorOdds, Real.log_mul hp.ne' (List.prod_pos hx).ne',
    Real.log_list_prod (fun x h ↦ (hx x h).ne')]

theorem one_lt_posteriorOdds_iff {prior : ℝ} {xs : List ℝ} (hp : 0 < prior)
    (hx : ∀ x ∈ xs, 0 < x) :
    1 < PosteriorOdds prior xs ↔ 0 < Real.log prior + (xs.map Real.log).sum := by
  rw [← log_posteriorOdds hp hx, Real.log_pos_iff (posteriorOdds_pos hp hx).le]

/-- Product over a finite register of factors, each used once. -/
def oddsOn {ι : Type*} (prior : ℝ) (s : Finset ι) (factor : ι → ℝ) : ℝ :=
  prior * ∏ i ∈ s, factor i

theorem oddsOn_eq_posteriorOdds {ι : Type*} [DecidableEq ι] (prior : ℝ)
    {s : Finset ι} {xs : List ι} (factor : ι → ℝ) (hn : xs.Nodup) (hs : xs.toFinset = s) :
    oddsOn prior s factor = PosteriorOdds prior (xs.map factor) := by
  rw [oddsOn, ← hs, List.prod_toFinset factor hn, PosteriorOdds]

/-- Positive evidence weights preserve and reflect strict comparisons between priors. -/
theorem posteriorOdds_lt_iff_prior_lt {p q : ℝ} {xs : List ℝ} (hx : ∀ x ∈ xs, 0 < x) :
    PosteriorOdds p xs < PosteriorOdds q xs ↔ p < q :=
  mul_lt_mul_iff_left₀ (List.prod_pos hx)

/-- The extra factor increases the current odds exactly when it exceeds one. -/
theorem posteriorOdds_lt_append_singleton_iff {prior b : ℝ} {xs : List ℝ}
    (hp : 0 < prior) (hx : ∀ x ∈ xs, 0 < x) :
    PosteriorOdds prior xs < PosteriorOdds prior (xs ++ [b]) ↔ 1 < b := by
  rw [posteriorOdds_append]
  simpa [PosteriorOdds] using
    (mul_lt_mul_iff_right₀ (posteriorOdds_pos hp hx) (b := 1) (c := b))

/-- Positive odds and a positive factor make equality of the single and duplicate
updates equivalent to a neutral factor. -/
theorem duplicate_posteriorOdds_eq_iff {prior b : ℝ} (hp : 0 < prior) (hb : 0 < b) :
    PosteriorOdds prior [b, b] = PosteriorOdds prior [b] ↔ b = 1 := by
  simpa [PosteriorOdds, ← mul_assoc] using
    (mul_eq_left₀ (b := b) (mul_pos hp hb).ne')

/-- All exceptional cases, including evidence eliminating the first hypothesis. -/
theorem duplicate_posteriorOdds_eq_iff_degenerate (prior b : ℝ) :
    PosteriorOdds prior [b, b] = PosteriorOdds prior [b] ↔ prior = 0 ∨ b = 0 ∨ b = 1 := by
  by_cases hp : prior = 0
  · simp [hp, PosteriorOdds]
  by_cases hb : b = 0
  · simp [hb, PosteriorOdds]
  simp [PosteriorOdds, ← mul_assoc, hp, hb]

/-- A positive ratio has a finite log weight. The other constructors record which
hypotheses assign zero probability to the observation. -/
inductive EvidenceFactor where
  | positive (factor : PositiveOdds)
  | leftOnly
  | rightOnly
  | impossible
  deriving DecidableEq

/-- Strict leads outside a closed tolerance band. -/
inductive PointFit where
  | leftWins
  | competitive
  | rightWins
  deriving DecidableEq

/-- Compare an additive gap with both endpoints of a symmetric band. -/
def rateGap {Γ : Type*} [AddCommGroup Γ] [LinearOrder Γ]
    (gap : Γ) (width : Set.Ici (0 : Γ)) : PointFit :=
  if width.val < gap then .leftWins else if gap < -width.val then .rightWins else .competitive

theorem rateGap_spec {Γ : Type*} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
    (gap : Γ) (width : Set.Ici (0 : Γ)) :
    (rateGap gap width = .leftWins ↔ width.val < gap) ∧
    (rateGap gap width = .competitive ↔ -width.val ≤ gap ∧ gap ≤ width.val) ∧
    (rateGap gap width = .rightWins ↔ gap < -width.val) := by
  have hw : -width.val ≤ width.val := (neg_nonpos.mpr width.property).trans width.property
  unfold rateGap
  split <;> first | split <;> grind | grind

/-- Multiplicative tolerance, with exact parity when the margin is one. -/
abbrev Margin := Set.Ici (1 : ℝ)

def rateOdds (odds : PositiveOdds) (margin : Margin) : PointFit :=
  rateGap (LLR odds) ⟨Real.log margin.val, Real.log_nonneg margin.property⟩

/-- The log band corresponds exactly to the closed odds interval from the
reciprocal margin to the margin. Both endpoints are competitive. -/
theorem rateOdds_spec (odds : PositiveOdds) (m : Margin) :
    (rateOdds odds m = .leftWins ↔ m.val < odds.val) ∧
    (rateOdds odds m = .competitive ↔ m.val⁻¹ ≤ odds.val ∧ odds.val ≤ m.val) ∧
    (rateOdds odds m = .rightWins ↔ odds.val < m.val⁻¹) := by
  have hm : 0 < m.val := zero_lt_one.trans_le m.property
  have h := rateGap_spec (Real.log odds.val) (⟨Real.log m.val, Real.log_nonneg m.property⟩ :
    Set.Ici (0 : ℝ))
  unfold rateOdds LLR
  simpa only [← Real.log_inv, Real.log_lt_log_iff hm odds.property,
    Real.log_le_log_iff (inv_pos.mpr hm) odds.property, Real.log_le_log_iff odds.property hm,
    Real.log_lt_log_iff odds.property (inv_pos.mpr hm)] using h

/-- Solving the three verdicts for a single varying factor keeps the full positive
product of the other inputs in the denominator of each threshold. -/
theorem rateOdds_mul_thresholds (base factor : PositiveOdds) (m : Margin) :
    let verdict := rateOdds ⟨base.val * factor.val, mul_pos base.property factor.property⟩ m
    (verdict = .leftWins ↔ m.val / base.val < factor.val) ∧
    (verdict = .competitive ↔ 1 / (m.val * base.val) ≤ factor.val ∧
      factor.val ≤ m.val / base.val) ∧
    (verdict = .rightWins ↔ factor.val < 1 / (m.val * base.val)) := by
  have hb : 0 < base.val := base.property
  have h := rateOdds_spec (⟨base.val * factor.val, mul_pos hb factor.property⟩ : PositiveOdds) m
  dsimp only at h ⊢
  rw [← div_div, one_div]
  simpa only [div_lt_iff₀ hb, div_le_iff₀ hb, le_div_iff₀ hb,
    lt_div_iff₀ hb, mul_comm factor.val base.val] using h

section Conditioning

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    {H K E : Set Ω}

private theorem likelihood_pos (hH : MeasurableSet H) (hc : μ (H ∩ E) ≠ 0) :
    0 < (μ[E | H]).toReal :=
  ENNReal.toReal_pos (cond_pos_of_inter_ne_zero hH hc).ne' (measure_ne_top _ _)

/-- Finite factor for measurable evidence with a positive rival joint mass.
The first hypothesis may assign the observation probability zero. -/
def finiteEventBayesFactor (_hH : MeasurableSet H) (hK : MeasurableSet K)
    (_hE : MeasurableSet E) (_hcH : μ H ≠ 0) (hcKE : μ (K ∩ E) ≠ 0) : ℝ :=
  BayesFactor (μ[E | H]).toReal (μ[E | K]).toReal ENNReal.toReal_nonneg (likelihood_pos μ hK hcKE)

/-- With both joint masses positive, the finite factor lies in the domain of the real log. -/
def positiveEventBayesFactor (hH : MeasurableSet H) (hK : MeasurableSet K)
    (hE : MeasurableSet E) (hcHE : μ (H ∩ E) ≠ 0) (hcKE : μ (K ∩ E) ≠ 0) : PositiveOdds :=
  ⟨finiteEventBayesFactor μ hH hK hE (measure_pos_of_superset inter_subset_left hcHE).ne' hcKE,
    div_pos (likelihood_pos μ hH hcHE) (likelihood_pos μ hK hcKE)⟩

/-- Classify an observation under two positive finite conditioning masses.
The joint masses decide support before any likelihood division is performed. -/
def eventBayesFactor (hH : MeasurableSet H) (hK : MeasurableSet K) (hE : MeasurableSet E)
    (_hcH : μ H ≠ 0) (_hcK : μ K ≠ 0) : EvidenceFactor :=
  if hk : μ (K ∩ E) = 0 then
    if μ (H ∩ E) = 0 then .impossible else .leftOnly
  else if hh : μ (H ∩ E) = 0 then .rightOnly
  else .positive (positiveEventBayesFactor μ hH hK hE hh hk)

/-- The support of the two joint measures determines all three boundary outcomes. -/
theorem eventBayesFactor_boundary_iff (hH : MeasurableSet H) (hK : MeasurableSet K)
    (hE : MeasurableSet E) (hcH : μ H ≠ 0) (hcK : μ K ≠ 0) :
    let f := eventBayesFactor μ hH hK hE hcH hcK
    (f = .leftOnly ↔ μ (H ∩ E) ≠ 0 ∧ μ (K ∩ E) = 0) ∧
    (f = .rightOnly ↔ μ (H ∩ E) = 0 ∧ μ (K ∩ E) ≠ 0) ∧
    (f = .impossible ↔ μ (H ∩ E) = 0 ∧ μ (K ∩ E) = 0) := by
  by_cases hh : μ (H ∩ E) = 0 <;> by_cases hk : μ (K ∩ E) = 0 <;>
    simp [eventBayesFactor, hh, hk]

theorem eventBayesFactor_of_positive_joints (hH : MeasurableSet H) (hK : MeasurableSet K)
    (hE : MeasurableSet E) (hcHE : μ (H ∩ E) ≠ 0) (hcKE : μ (K ∩ E) ≠ 0) :
    eventBayesFactor μ hH hK hE (measure_pos_of_superset inter_subset_left hcHE).ne'
      (measure_pos_of_superset inter_subset_left hcKE).ne' =
      .positive (positiveEventBayesFactor μ hH hK hE hcHE hcKE) := by
  simp [eventBayesFactor, hcHE, hcKE]

/-- The joint odds include the case where the observation eliminates the first hypothesis. -/
theorem joint_odds_eq_mul_eventBayesFactor (hH : MeasurableSet H) (hK : MeasurableSet K)
    (hE : MeasurableSet E) (hcH : μ H ≠ 0) (hcKE : μ (K ∩ E) ≠ 0) :
    (μ (H ∩ E)).toReal / (μ (K ∩ E)).toReal =
      ((μ H).toReal / (μ K).toReal) * finiteEventBayesFactor μ hH hK hE hcH hcKE := by
  have real_ne {s : Set Ω} (h : μ s ≠ 0) := (ENNReal.toReal_pos h (measure_ne_top μ s)).ne'
  have hcK := (measure_pos_of_superset inter_subset_left hcKE).ne'
  simp only [finiteEventBayesFactor, BayesFactor, cond_apply hH, cond_apply hK,
    ENNReal.toReal_mul, ENNReal.toReal_inv]
  field_simp [real_ne hcH, real_ne hcK, real_ne hcKE]

private theorem conditional_odds_eq_joint_odds (hE : MeasurableSet E) (hcE : μ E ≠ 0) :
    (μ[H | E]).toReal / (μ[K | E]).toReal =
      (μ (H ∩ E)).toReal / (μ (K ∩ E)).toReal := by
  simp only [cond_apply hE, ENNReal.toReal_mul, ENNReal.toReal_inv, inter_comm E H, inter_comm E K]
  exact mul_div_mul_left _ _ (inv_ne_zero (ENNReal.toReal_pos hcE (measure_ne_top μ E)).ne')

/-- Exact conditional odds for two hypotheses, which may overlap. -/
theorem conditional_odds_eq_posteriorOdds (hH : MeasurableSet H) (hK : MeasurableSet K)
    (hE : MeasurableSet E) (hcH : μ H ≠ 0) (hcKE : μ (K ∩ E) ≠ 0) :
    (μ[H | E]).toReal / (μ[K | E]).toReal =
      PosteriorOdds ((μ H).toReal / (μ K).toReal) [finiteEventBayesFactor μ hH hK hE hcH hcKE] := by
  rw [conditional_odds_eq_joint_odds μ hE (measure_pos_of_superset inter_subset_right hcKE).ne']
  simpa [PosteriorOdds] using joint_odds_eq_mul_eventBayesFactor μ hH hK hE hcH hcKE

/-- Intersection of an ordered history of observations, with no restriction for an empty history. -/
abbrev jointEvidence (es : List (Set Ω)) : Set Ω := es.foldr (· ∩ ·) univ

private theorem measurable_jointEvidence {es : List (Set Ω)} (h : ∀ E ∈ es, MeasurableSet E) :
    MeasurableSet (jointEvidence es) := by
  induction es with
  | nil => exact MeasurableSet.univ
  | cons E es ih =>
    obtain ⟨hE, hes⟩ := List.forall_mem_cons.mp h
    exact hE.inter (ih hes)

/-- Positive final joint masses suffice for finite log factors at every prefix. -/
structure SupportedHistory (μ : Measure Ω) (H K : Set Ω) (es : List (Set Ω)) : Prop where
  left_measurable : MeasurableSet H
  right_measurable : MeasurableSet K
  measurable : ∀ E ∈ es, MeasurableSet E
  left_joint : μ (H ∩ jointEvidence es) ≠ 0
  right_joint : μ (K ∩ jointEvidence es) ≠ 0

namespace SupportedHistory

variable {μ} {es : List (Set Ω)}

omit [IsFiniteMeasure μ] in
theorem tail (h : SupportedHistory μ H K (E :: es)) : SupportedHistory μ (H ∩ E) (K ∩ E) es :=
  let hm := List.forall_mem_cons.mp h.measurable
  ⟨h.left_measurable.inter hm.1, h.right_measurable.inter hm.1, hm.2,
    by simpa [jointEvidence, inter_assoc] using h.left_joint,
    by simpa [jointEvidence, inter_assoc] using h.right_joint⟩

def headFactor (h : SupportedHistory μ H K (E :: es)) : PositiveOdds :=
  positiveEventBayesFactor μ h.left_measurable h.right_measurable (h.measurable E (by simp))
    (measure_pos_of_superset inter_subset_left h.tail.left_joint).ne'
    (measure_pos_of_superset inter_subset_left h.tail.right_joint).ne'

end SupportedHistory

/-- Each positive factor uses the two hypotheses restricted by every preceding observation. -/
def sequentialBayesFactors (μ : Measure Ω) [IsFiniteMeasure μ] {H K : Set Ω} :
    (es : List (Set Ω)) → SupportedHistory μ H K es → List PositiveOdds
  | [], _ => []
  | _ :: es, h => h.headFactor :: sequentialBayesFactors μ es h.tail

theorem posteriorOdds_sequentialBayesFactors (es : List (Set Ω)) (h : SupportedHistory μ H K es) :
    PosteriorOdds ((μ H).toReal / (μ K).toReal) ((sequentialBayesFactors μ es h).map Subtype.val) =
      (μ (H ∩ jointEvidence es)).toReal / (μ (K ∩ jointEvidence es)).toReal := by
  induction es generalizing H K with
  | nil => simp [sequentialBayesFactors, PosteriorOdds, jointEvidence]
  | cons E es ih =>
    have hcHE := (measure_pos_of_superset inter_subset_left h.tail.left_joint).ne'
    have hcKE := (measure_pos_of_superset inter_subset_left h.tail.right_joint).ne'
    have step := joint_odds_eq_mul_eventBayesFactor μ h.left_measurable h.right_measurable
      (h.measurable E (by simp)) (measure_pos_of_superset inter_subset_left hcHE).ne' hcKE
    simpa only [sequentialBayesFactors, List.map_cons, PosteriorOdds, List.prod_cons, ← mul_assoc,
      SupportedHistory.headFactor, positiveEventBayesFactor, ← step, jointEvidence, List.foldr_cons,
      ← inter_assoc] using ih h.tail

/-- The finite product is the odds under the measure conditioned on the entire history. -/
theorem sequentialBayesFactors_eq_conditional_odds (es : List (Set Ω))
    (h : SupportedHistory μ H K es) :
    PosteriorOdds ((μ H).toReal / (μ K).toReal) ((sequentialBayesFactors μ es h).map Subtype.val) =
      (μ[H | jointEvidence es]).toReal / (μ[K | jointEvidence es]).toReal := by
  rw [posteriorOdds_sequentialBayesFactors, conditional_odds_eq_joint_odds μ
    (measurable_jointEvidence h.measurable) (measure_pos_of_superset inter_subset_right h.right_joint).ne']

/-- Finite log odds for a supported history decompose into the log prior odds and
the sum of the log factors conditioned on their respective prefixes. -/
theorem log_conditional_odds_eq_sum (es : List (Set Ω)) (h : SupportedHistory μ H K es) :
    Real.log ((μ[H | jointEvidence es]).toReal / (μ[K | jointEvidence es]).toReal) =
      Real.log ((μ H).toReal / (μ K).toReal) + ((sequentialBayesFactors μ es h).map LLR).sum := by
  have pos {s : Set Ω} (hs : μ (s ∩ jointEvidence es) ≠ 0) : 0 < (μ s).toReal :=
    ENNReal.toReal_pos (measure_pos_of_superset inter_subset_left hs).ne' (measure_ne_top _ _)
  rw [← sequentialBayesFactors_eq_conditional_odds μ es h,
    log_posteriorOdds (div_pos (pos h.left_joint) (pos h.right_joint))
      (List.forall_mem_map.mpr fun r _ ↦ r.property), List.map_map]
  rfl

/-- A duplicate-free register has a conditional-measure interpretation when its
enumerated factors agree with the prefix likelihood ratios of the same joint model. -/
theorem oddsOn_eq_conditional_odds {ι : Type*} [DecidableEq ι] {s : Finset ι} {xs : List ι}
    (event : ι → Set Ω) (weight : ι → ℝ) (hn : xs.Nodup) (hs : xs.toFinset = s)
    (h : SupportedHistory μ H K (xs.map event))
    (hsteps : xs.map weight = (sequentialBayesFactors μ (xs.map event) h).map Subtype.val) :
    oddsOn ((μ H).toReal / (μ K).toReal) s weight =
      (μ[H | jointEvidence (xs.map event)]).toReal / (μ[K | jointEvidence (xs.map event)]).toReal := by
  rw [oddsOn_eq_posteriorOdds _ weight hn hs, hsteps, sequentialBayesFactors_eq_conditional_odds]

omit [MeasurableSpace Ω] in
private theorem mem_jointEvidence_iff (x : Ω) (es : List (Set Ω)) :
    x ∈ jointEvidence es ↔ ∀ E ∈ es, x ∈ E := by
  induction es with
  | nil => simp [jointEvidence]
  | cons E es ih => simpa only [jointEvidence, List.foldr_cons, mem_inter_iff, List.forall_mem_cons]
      using and_congr_right (fun _ : x ∈ E ↦ ih)

/-- Reordering or repeating events preserves posterior odds when all prefix
likelihoods are recomputed. Support of the first history supplies support of the second. -/
theorem posteriorOdds_of_same_events (xs ys : List (Set Ω)) (hx : SupportedHistory μ H K xs)
    (same : ∀ E, E ∈ xs ↔ E ∈ ys) :
    ∃ hy : SupportedHistory μ H K ys,
      PosteriorOdds ((μ H).toReal / (μ K).toReal) ((sequentialBayesFactors μ xs hx).map Subtype.val) =
      PosteriorOdds ((μ H).toReal / (μ K).toReal) ((sequentialBayesFactors μ ys hy).map Subtype.val) := by
  have eqn : jointEvidence xs = jointEvidence ys := by
    ext x
    simp only [mem_jointEvidence_iff, ← same]
  refine ⟨⟨hx.left_measurable, hx.right_measurable, fun E he ↦ hx.measurable E ((same E).mpr he),
    eqn ▸ hx.left_joint, eqn ▸ hx.right_joint⟩, ?_⟩
  rw [posteriorOdds_sequentialBayesFactors, posteriorOdds_sequentialBayesFactors, eqn]

/-- An event containing the conditioning set has conditional probability one. -/
theorem cond_eq_one_of_subset {s t : Set Ω} (ht : MeasurableSet t)
    (hst : s ⊆ t) (hcs : μ s ≠ 0) : μ[t | s] = 1 := by
  rw [cond_apply' ht, inter_eq_left.mpr hst, ENNReal.inv_mul_cancel hcs (measure_ne_top μ s)]

/-- The certain event has neutral weight in every admissible model. -/
theorem eventBayesFactor_univ (hH : MeasurableSet H) (hK : MeasurableSet K)
    (hcH : μ H ≠ 0) (hcK : μ K ≠ 0) :
    eventBayesFactor μ hH hK MeasurableSet.univ hcH hcK = .positive ⟨1, zero_lt_one⟩ := by
  simp [eventBayesFactor, hcH, hcK, positiveEventBayesFactor, finiteEventBayesFactor,
    BayesFactor, cond_eq_one_of_subset μ MeasurableSet.univ (subset_univ H) hcH,
    cond_eq_one_of_subset μ MeasurableSet.univ (subset_univ K) hcK]

theorem cond_evidence_given_inter (hE : MeasurableSet E) (hc : μ (H ∩ E) ≠ 0) :
    μ[E | H ∩ E] = 1 :=
  cond_eq_one_of_subset μ hE inter_subset_right hc

/-- Reconditioning the entire conditional measure on the same event is idempotent. -/
theorem cond_idempotent (hE : MeasurableSet E) : μ[|E][|E] = μ[|E] := by
  rw [cond_cond_eq_cond_inter hE hE, inter_self]

/-- Repeating an observation has factor one on every supported history. -/
theorem eventBayesFactor_repeat (hH : MeasurableSet H) (hK : MeasurableSet K) (hE : MeasurableSet E)
    (hcH : μ (H ∩ E) ≠ 0) (hcK : μ (K ∩ E) ≠ 0) :
    eventBayesFactor (E := E) μ (hH.inter hE) (hK.inter hE) hE hcH hcK =
      .positive ⟨1, zero_lt_one⟩ := by
  simp [eventBayesFactor, hcH, hcK, positiveEventBayesFactor, finiteEventBayesFactor,
    BayesFactor, cond_evidence_given_inter μ hE hcH, cond_evidence_given_inter μ hE hcK]

/-- On a supported repeat, the two unit conditional likelihoods give zero log weight. -/
theorem llr_repeat (hE : MeasurableSet E) (hcH : μ (H ∩ E) ≠ 0) (hcK : μ (K ∩ E) ≠ 0) :
    Real.log ((μ[E | H ∩ E]).toReal / (μ[E | K ∩ E]).toReal) = 0 := by
  simp [cond_evidence_given_inter μ hE hcH, cond_evidence_given_inter μ hE hcK]

/-- Scalar odds specialization of the unit conditional likelihoods on a repeat. -/
theorem posteriorOdds_repeat (prior : ℝ) (xs : List ℝ) (hE : MeasurableSet E)
    (hcH : μ (H ∩ E) ≠ 0) (hcK : μ (K ∩ E) ≠ 0) :
    PosteriorOdds prior (xs ++ [(μ[E | H ∩ E]).toReal / (μ[E | K ∩ E]).toReal]) =
      PosteriorOdds prior xs := by
  simp [PosteriorOdds, cond_evidence_given_inter μ hE hcH, cond_evidence_given_inter μ hE hcK]

/-- Under equal priors on two points, either singleton is decisive in its own
direction, the empty event is impossible, and the full space is neutral. -/
theorem fair_coin_evidence_cases :
    ∃ (ν : Measure Bool) (_ : IsProbabilityMeasure ν),
      ∃ (ht : ν {true} ≠ 0) (hf : ν {false} ≠ 0),
        ν.real {true} = 1 / 2 ∧ ν.real {false} = 1 / 2 ∧
        let score := fun (E : Set Bool) (hm : MeasurableSet E) ↦
          eventBayesFactor ν (measurableSet_singleton true) (measurableSet_singleton false) hm ht hf
        score {true} (measurableSet_singleton _) = .leftOnly ∧
        score {false} (measurableSet_singleton _) = .rightOnly ∧
        score ∅ MeasurableSet.empty = .impossible ∧
        score univ MeasurableSet.univ = .positive ⟨1, zero_lt_one⟩ := by
  let p : unitInterval := ⟨1 / 2, by constructor <;> norm_num⟩
  let ν := bernoulliMeasure true false p
  have left : ν.real {true} = 1 / 2 :=
    bernoulliMeasure_real_apply_of_mem_of_notMem p (measurableSet_singleton _) rfl (by decide)
  have right : ν.real {false} = 1 / 2 := by
    rw [show ν.real {false} = 1 - p.val from
      bernoulliMeasure_real_apply_of_notMem_of_mem p (measurableSet_singleton _) (by decide) rfl]
    norm_num [p]
  have nz (b : Bool) (hb : ν.real {b} = 1 / 2) : ν {b} ≠ 0 := by
    intro hz
    simp [measureReal_def, hz] at hb
  have ht := nz true left
  have hf := nz false right
  refine ⟨ν, inferInstance, ht, hf, left, right, ?_, ?_, ?_, eventBayesFactor_univ ν _ _ ht hf⟩
  all_goals simp [eventBayesFactor, ht, hf, Set.inter_comm ({false} : Set Bool) {true}]

end Conditioning

section Sensitivity

variable {ι : Type*}

/-- Separate multiplicative perturbations of the two likelihoods subtract in
log space. Their difference is the input shift for an evidence item. -/
theorem bayesFactor_mul_exp (a b u v : ℝ) (ha : 0 ≤ a) (hb : 0 < b) :
    BayesFactor (a * Real.exp u) (b * Real.exp v) (mul_nonneg ha (Real.exp_pos u).le)
      (mul_pos hb (Real.exp_pos v)) = BayesFactor a b ha hb * Real.exp (u - v) := by
  rw [BayesFactor, BayesFactor, Real.exp_sub, mul_div_mul_comm]

/-- Perturb the prior and each likelihood ratio multiplicatively. The parameters
are signed changes in their natural logs. An index may occur several times. -/
def perturbedPosteriorOdds (prior : ℝ) (evidence : List ι) (factor : ι → ℝ)
    (priorShift : ℝ) (shift : ι → ℝ) : ℝ :=
  PosteriorOdds (prior * Real.exp priorShift)
    (evidence.map fun i ↦ factor i * Real.exp (shift i))

theorem perturbedPosteriorOdds_eq_mul_exp (prior : ℝ) (evidence : List ι) (factor : ι → ℝ)
    (priorShift : ℝ) (shift : ι → ℝ) :
    perturbedPosteriorOdds prior evidence factor priorShift shift =
      PosteriorOdds prior (evidence.map factor) * Real.exp (priorShift + (evidence.map shift).sum) := by
  have he : (evidence.map fun i ↦ Real.exp (shift i)).prod = Real.exp (evidence.map shift).sum := by
    rw [Real.exp_list_sum, List.map_map]
    rfl
  simp only [perturbedPosteriorOdds, PosteriorOdds, List.prod_map_mul, he, Real.exp_add]
  ac_rfl

variable {prior : ℝ} {evidence : List ι} {factor : ι → ℝ}

/-- The perturbed odds are the exponential of the original log odds plus the
total signed shift. This identity also identifies the shift producing a tie. -/
theorem perturbedPosteriorOdds_eq_exp (hbase : 0 < PosteriorOdds prior (evidence.map factor))
    (priorShift : ℝ) (shift : ι → ℝ) :
    perturbedPosteriorOdds prior evidence factor priorShift shift =
      Real.exp (Real.log (PosteriorOdds prior (evidence.map factor)) +
        (priorShift + (evidence.map shift).sum)) := by
  rw [perturbedPosteriorOdds_eq_mul_exp, Real.exp_add (Real.log _), Real.exp_log hbase]

/-- A scalar perturbation favors the rival exactly below the negative baseline log odds. -/
theorem perturbedPosteriorOdds_lt_one_iff (hbase : 0 < PosteriorOdds prior (evidence.map factor))
    (priorShift : ℝ) (shift : ι → ℝ) :
    perturbedPosteriorOdds prior evidence factor priorShift shift < 1 ↔
      priorShift + (evidence.map shift).sum < -Real.log (PosteriorOdds prior (evidence.map factor)) := by
  rw [perturbedPosteriorOdds_eq_exp hbase, Real.exp_lt_one_iff]
  constructor <;> intro h <;> linarith

private theorem abs_sum_shifts_le (evidence : List ι) {shift radius : ι → ℝ}
    (h : ∀ i ∈ evidence, |shift i| ≤ radius i) :
    |(evidence.map shift).sum| ≤ (evidence.map radius).sum := by
  induction evidence with
  | nil => simp
  | cons i rest ih =>
    simp only [List.forall_mem_cons] at h
    exact (abs_add_le ..).trans (add_le_add h.1 (ih h.2))

private theorem abs_total_shift_le {priorShift priorRadius : ℝ} {shift radius : ι → ℝ}
    (hp : |priorShift| ≤ priorRadius) (hs : ∀ i ∈ evidence, |shift i| ≤ radius i) :
    |priorShift + (evidence.map shift).sum| ≤ priorRadius + (evidence.map radius).sum :=
  (abs_add_le ..).trans (add_le_add hp (abs_sum_shifts_le evidence hs))

/-- Independent absolute bounds on the inputs add to an absolute log-odds bound. -/
theorem abs_log_posteriorOdds_change_le (hbase : 0 < PosteriorOdds prior (evidence.map factor))
    {priorShift priorRadius : ℝ} {shift radius : ι → ℝ}
    (hp : |priorShift| ≤ priorRadius) (hs : ∀ i ∈ evidence, |shift i| ≤ radius i) :
    |Real.log (perturbedPosteriorOdds prior evidence factor priorShift shift) -
      Real.log (PosteriorOdds prior (evidence.map factor))| ≤
        priorRadius + (evidence.map radius).sum := by
  rw [perturbedPosteriorOdds_eq_exp hbase, Real.log_exp, add_sub_cancel_left]
  exact abs_total_shift_le hp hs

/-- For independent scalar inputs, the simultaneous negative-radius shifts are
admissible and attain the lower endpoint of the odds. -/
theorem perturbedPosteriorOdds_at_lower_endpoint
    (hbase : 0 < PosteriorOdds prior (evidence.map factor)) {priorRadius : ℝ} {radius : ι → ℝ}
    (hp : 0 ≤ priorRadius) (hr : ∀ i ∈ evidence, 0 ≤ radius i) :
    |-priorRadius| ≤ priorRadius ∧ (∀ i ∈ evidence, |-radius i| ≤ radius i) ∧
    perturbedPosteriorOdds prior evidence factor (-priorRadius) (fun i ↦ -radius i) =
      Real.exp (Real.log (PosteriorOdds prior (evidence.map factor)) -
        (priorRadius + (evidence.map radius).sum)) := by
  have hneg : (evidence.map fun i ↦ -radius i).sum = -(evidence.map radius).sum := by
    simpa only [List.map_map, Function.comp_def] using (List.sum_neg (evidence.map radius)).symm
  refine ⟨by simp [abs_of_nonneg hp], fun i hi ↦ by simp [abs_of_nonneg (hr i hi)], ?_⟩
  rw [perturbedPosteriorOdds_eq_exp hbase, hneg, sub_eq_add_neg, neg_add]

/-- Sharp robustness criterion for independently variable bounded log weights.
The lower endpoint is attained by taking every shift equal to its negative radius. -/
theorem scalar_robust_dominance_iff (hbase : 0 < PosteriorOdds prior (evidence.map factor))
    {priorRadius : ℝ} {radius : ι → ℝ} (hp : 0 ≤ priorRadius)
    (hr : ∀ i ∈ evidence, 0 ≤ radius i) :
    (∀ (priorShift : ℝ) (shift : ι → ℝ), |priorShift| ≤ priorRadius →
      (∀ i ∈ evidence, |shift i| ≤ radius i) →
      1 < perturbedPosteriorOdds prior evidence factor priorShift shift) ↔
      priorRadius + (evidence.map radius).sum < Real.log (PosteriorOdds prior (evidence.map factor)) := by
  obtain ⟨hprior, hweights, endpoint⟩ := perturbedPosteriorOdds_at_lower_endpoint hbase hp hr
  constructor
  · intro h
    have worst := h (-priorRadius) (fun i ↦ -radius i) hprior hweights
    rwa [endpoint, Real.one_lt_exp_iff, sub_pos] at worst
  · intro h priorShift shift hprior hshift
    rw [perturbedPosteriorOdds_eq_exp hbase, Real.one_lt_exp_iff]
    have lower := (abs_le.mp (abs_total_shift_le hprior hshift)).1
    linarith

/-- Some admissible change makes the rival strictly dominant exactly when the
total radius exceeds the baseline log odds. Equality can produce a tie. -/
theorem exists_scalar_rival_dominance_iff (hbase : 0 < PosteriorOdds prior (evidence.map factor))
    {priorRadius : ℝ} {radius : ι → ℝ} (hp : 0 ≤ priorRadius)
    (hr : ∀ i ∈ evidence, 0 ≤ radius i) :
    (∃ (priorShift : ℝ) (shift : ι → ℝ), |priorShift| ≤ priorRadius ∧
      (∀ i ∈ evidence, |shift i| ≤ radius i) ∧
      perturbedPosteriorOdds prior evidence factor priorShift shift < 1) ↔
      Real.log (PosteriorOdds prior (evidence.map factor)) < priorRadius + (evidence.map radius).sum := by
  constructor
  · rintro ⟨priorShift, shift, hprior, hshift, hrev⟩
    rw [perturbedPosteriorOdds_lt_one_iff hbase] at hrev
    have lower := (abs_le.mp (abs_total_shift_le hprior hshift)).1
    linarith
  · intro h
    obtain ⟨hprior, hweights, endpoint⟩ := perturbedPosteriorOdds_at_lower_endpoint hbase hp hr
    refine ⟨-priorRadius, (fun i ↦ -radius i), hprior, hweights, ?_⟩
    rwa [endpoint, Real.exp_lt_one_iff, sub_neg]

/-- Robust dominance for a positive prior and positive likelihood factors. -/
theorem robust_dominance_iff (hpriorPos : 0 < prior) (hfactor : ∀ i ∈ evidence, 0 < factor i)
    {priorRadius : ℝ} {radius : ι → ℝ} (hp : 0 ≤ priorRadius)
    (hr : ∀ i ∈ evidence, 0 ≤ radius i) :
    (∀ (priorShift : ℝ) (shift : ι → ℝ), |priorShift| ≤ priorRadius →
      (∀ i ∈ evidence, |shift i| ≤ radius i) →
      1 < perturbedPosteriorOdds prior evidence factor priorShift shift) ↔
      priorRadius + (evidence.map radius).sum < Real.log (PosteriorOdds prior (evidence.map factor)) :=
  scalar_robust_dominance_iff (posteriorOdds_pos hpriorPos (List.forall_mem_map.mpr hfactor)) hp hr

/-- Attainable rival dominance for a positive prior and positive likelihood factors. -/
theorem exists_rival_dominance_iff (hpriorPos : 0 < prior) (hfactor : ∀ i ∈ evidence, 0 < factor i)
    {priorRadius : ℝ} {radius : ι → ℝ} (hp : 0 ≤ priorRadius)
    (hr : ∀ i ∈ evidence, 0 ≤ radius i) :
    (∃ (priorShift : ℝ) (shift : ι → ℝ), |priorShift| ≤ priorRadius ∧
      (∀ i ∈ evidence, |shift i| ≤ radius i) ∧
      perturbedPosteriorOdds prior evidence factor priorShift shift < 1) ↔
      Real.log (PosteriorOdds prior (evidence.map factor)) < priorRadius + (evidence.map radius).sum :=
  exists_scalar_rival_dominance_iff (posteriorOdds_pos hpriorPos (List.forall_mem_map.mpr hfactor)) hp hr

/-- From a strict initial lead, an admissible scalar perturbation reverses the ordering
exactly when the total radius strictly exceeds the initial log odds. -/
theorem exists_strict_reversal_iff (hfactor : ∀ i ∈ evidence, 0 < factor i)
    (hlead : 1 < PosteriorOdds prior (evidence.map factor))
    {priorRadius : ℝ} {radius : ι → ℝ} (hp : 0 ≤ priorRadius)
    (hr : ∀ i ∈ evidence, 0 ≤ radius i) :
    (∃ (priorShift : ℝ) (shift : ι → ℝ), |priorShift| ≤ priorRadius ∧
      (∀ i ∈ evidence, |shift i| ≤ radius i) ∧
      perturbedPosteriorOdds prior evidence factor priorShift shift < 1) ↔
      Real.log (PosteriorOdds prior (evidence.map factor)) < priorRadius + (evidence.map radius).sum := by
  have hp₀ : 0 < prior := pos_of_mul_pos_left (zero_lt_one.trans hlead)
    (List.prod_pos (List.forall_mem_map.mpr hfactor)).le
  exact exists_rival_dominance_iff hp₀ hfactor hp hr

/-- A joint model realizes a perturbed history when its prior odds and every
prefix-conditional factor match the specified inputs. Its conditional odds then
equal the scalar prediction for those shifts. -/
theorem conditional_odds_of_realized_shifts {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] {H K : Set Ω} (event : ι → Set Ω)
    (h : SupportedHistory μ H K (evidence.map event))
    (base : PositiveOdds) (weight : ι → PositiveOdds) (priorShift : ℝ) (shift : ι → ℝ)
    (hprior : (μ H).toReal / (μ K).toReal = base.val * Real.exp priorShift)
    (hsteps : ((sequentialBayesFactors μ (evidence.map event) h).map Subtype.val) =
      evidence.map fun i ↦ (weight i).val * Real.exp (shift i)) :
    (μ[H | jointEvidence (evidence.map event)]).toReal /
      (μ[K | jointEvidence (evidence.map event)]).toReal =
      perturbedPosteriorOdds base evidence (fun i ↦ (weight i).val) priorShift shift := by
  rw [← sequentialBayesFactors_eq_conditional_odds μ _ h, hprior, hsteps, perturbedPosteriorOdds]

end Sensitivity

end

end DDF.Foundations.ProbabilityAndBayesianInference
