import DDF.Foundations.ProbabilityAndBayesianInference
import DDF.Interop.AlgorithmicInformationAndMDL
import Mathlib.Probability.Independence.Basic

/-!
# Consilience and inference to the best explanation

A single description pays its model cost once. A patchwork supplies one
description per distinct domain, with additive lengths in a fixed coding scheme.
The costs include any information needed to identify and assemble the pieces.
Independence concerns the observations under each candidate law.

Use `posteriorComparisonOdds` for posterior odds. Positive shared fit against
a zero rival fit gives infinite odds. If both fits vanish, the pair has no
odds. The real quotient `comparisonOdds` gives finite odds on positive rival fit.

For fixed hypotheses, coding weights enter the prior odds. For families with a
uniform latent binary description, they can instead enter the marginal
likelihood through the fraction of descriptions that predict the observation.
These are two experiments with different likelihoods.
-/

namespace DDF.Epistemics.InferenceToBestExplanationAndConsilience

open MeasureTheory ProbabilityTheory
open DDF.Foundations.InformationAndCoding
open DDF.Foundations.ProbabilityAndBayesianInference
open DDF.Interop.AlgorithmicInformationAndMDL
open scoped BigOperators NNReal ENNReal

noncomputable section

variable {ι α Ω : Type*}

/-- Description length of the conjunction of the selected local hypotheses. -/
def patchBits (s : Finset ι) (bits : ι → ℕ) : ℕ := ∑ i ∈ s, bits i

/-- A signed saving in bits, including ties and losses for the common model. -/
def bitSaving (s : Finset ι) (bits : ι → ℕ) (shared : ℕ) : ℤ :=
  (patchBits s bits : ℤ) - shared

/-- Totalized real quotient of the two joint weights. At zero rival fit real
division returns zero. Its finite posterior-odds interpretation requires positive rival fit. -/
def comparisonOdds (shared patch : ℕ) (p q : ℝ) : ℝ :=
  (codingPrior shared * p) / (codingPrior patch * q)

/-- Odds of the shared model against the patchwork. A pair with no mass on
either side has no ratio. Extended division handles a one-sided zero. -/
def posteriorComparisonOdds (shared patch : ℕ) (p q : ℝ≥0) : Option ℝ≥0∞ :=
  if p = 0 ∧ q = 0 then none else
    some (ENNReal.ofReal (codingPrior shared * p) / ENNReal.ofReal (codingPrior patch * q))

/-- Positive rival fit gives the finite real quotient, including zero when
only the rival supports the observation. -/
theorem posteriorComparisonOdds_of_rival_pos (shared patch : ℕ) (p : ℝ≥0) {q : ℝ≥0}
    (hq : 0 < q) : posteriorComparisonOdds shared patch p q =
      some (ENNReal.ofReal (comparisonOdds shared patch p q)) := by
  have hden : 0 < codingPrior patch * (q : ℝ) := mul_pos (codingPrior_pos _) hq
  simp [posteriorComparisonOdds, hq.ne', comparisonOdds, ENNReal.ofReal_div_of_pos hden]

@[simp] theorem posteriorComparisonOdds_of_rival_zero (shared patch : ℕ) {p : ℝ≥0}
    (hp : 0 < p) : posteriorComparisonOdds shared patch p 0 = some ⊤ := by
  have hnum : 0 < codingPrior shared * (p : ℝ) := mul_pos (codingPrior_pos _) hp
  simp [posteriorComparisonOdds, hp.ne', ENNReal.div_zero (ENNReal.ofReal_pos.mpr hnum).ne']

@[simp] theorem posteriorComparisonOdds_zero_zero (shared patch : ℕ) :
    posteriorComparisonOdds shared patch 0 0 = none := by simp [posteriorComparisonOdds]

/-- Strict preference compares joint weights directly, including on a zero rival fit. -/
def prefersShared (shared patch : ℕ) (p q : ℝ) : Prop :=
  codingPrior patch * q < codingPrior shared * p

theorem prefersShared_iff_one_lt_comparisonOdds (shared patch : ℕ) (p : ℝ) {q : ℝ}
    (hq : 0 < q) : prefersShared shared patch p q ↔ 1 < comparisonOdds shared patch p q := by
  simp [prefersShared, comparisonOdds, lt_div_iff₀ (mul_pos (codingPrior_pos patch) hq)]

@[simp] theorem prefersShared_zero_rival_iff (shared patch : ℕ) (p : ℝ) :
    prefersShared shared patch p 0 ↔ 0 < p := by
  simp [prefersShared, codingPrior_pos]

/-- The product of the local coding weights is precisely the weight of the
concatenated description. -/
theorem patch_coding_weight (s : Finset ι) (bits : ι → ℕ) :
    codingPrior (patchBits s bits) = ∏ i ∈ s, codingPrior (bits i) := by
  exact (Finset.prod_pow_eq_pow_sum s bits (1 / 2 : ℝ)).symm

/-- Conditioning a finite register of candidates cancels the common marginal,
even when other candidates also assign positive weight to the observation. -/
theorem posterior_ratio_eq_comparisonOdds {M D : Type*} [Fintype M]
    (length : M → ℕ) (law : M → D → ℝ) (u a : M) (d : D)
    (hn : ∀ m, 0 ≤ law m d) (ha : 0 < law a d) :
    posteriorMass (codingJoint length law) u d / posteriorMass (codingJoint length law) a d =
      comparisonOdds (length u) (length a) (law u d) (law a d) := by
  have hz := codingEvidence_pos (length := length) hn ha
  unfold posteriorMass comparisonOdds
  rw [div_div_div_cancel_right₀ hz.ne']
  rfl

/-- On supported evidence the joint-weight comparison orders the posterior
masses even if one or both of the selected candidates have mass zero. -/
theorem posterior_preference_iff {M D : Type*} [Fintype M]
    (length : M → ℕ) (law : M → D → ℝ) (u a : M) (d : D)
    (hd : 0 < secondMarginal (codingJoint length law) d) :
    posteriorMass (codingJoint length law) a d < posteriorMass (codingJoint length law) u d ↔
      prefersShared (length u) (length a) (law u d) (law a d) :=
  div_lt_div_iff_of_pos_right hd

/-- Algebraic factorization of the totalized real quotient. The finite
posterior-odds interpretation requires positive rival fit. -/
theorem comparisonOdds_factorization (shared patch : ℕ) (p q : ℝ) :
    comparisonOdds shared patch p q =
      (2 : ℝ) ^ ((patch : ℤ) - shared) * (p / q) := by
  have prior (n : ℕ) : codingPrior n = ((2 : ℝ) ^ n)⁻¹ := by simp [codingPrior]
  rw [comparisonOdds, mul_div_mul_comm, prior, prior, inv_div_inv,
    zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast, zpow_natCast]

/-- The logarithm of the odds in bits is the patchwork's excess two-part
description length. This accounts for unequal fits as well as unequal codes. -/
theorem log_odds_eq_mdl_gap (shared patch : ℕ) {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    Real.logb 2 (comparisonOdds shared patch p q) =
      mdl patch (idealLength q) - mdl shared (idealLength p) := by
  rw [mdl_eq_neg_log_joint _ hp, mdl_eq_neg_log_joint _ hq, comparisonOdds,
    Real.logb_div (mul_pos (codingPrior_pos _) hp).ne' (mul_pos (codingPrior_pos _) hq).ne']
  ring

/-- Strict Bayesian preference and strict two-part description preference
agree for arbitrary positive fits. -/
theorem prefers_unification_iff_shorter_description (shared patch : ℕ) {p q : ℝ}
    (hp : 0 < p) (hq : 0 < q) :
    1 < comparisonOdds shared patch p q ↔ mdl shared (idealLength p) < mdl patch (idealLength q) := by
  have ho : 0 < comparisonOdds shared patch p q :=
    div_pos (mul_pos (codingPrior_pos _) hp) (mul_pos (codingPrior_pos _) hq)
  rw [← Real.logb_pos_iff (by norm_num : (1 : ℝ) < 2) ho, log_odds_eq_mdl_gap _ _ hp hq, sub_pos]

/-- Consilience complexity advantage. Equal positive joint fit cancels the
entire data term. The ordinary likelihood Bayes factor is one. -/
theorem consilience_complexity_advantage (s : Finset ι) (bits : ι → ℕ) (shared : ℕ)
    {p q : ℝ} (hp : 0 < p) (hfit : p = q) :
    comparisonOdds shared (patchBits s bits) p q = (2 : ℝ) ^ bitSaving s bits shared ∧
      BayesFactor p q hp.le (hfit ▸ hp) = 1 := by
  subst q
  simp [comparisonOdds_factorization, bitSaving, BayesFactor, hp.ne']

/-- At equal fit the shorter model wins strictly, with an exact tie at equal
lengths, including when the same fit is very unlikely under both candidates. -/
theorem equal_fit_preference (s : Finset ι) (bits : ι → ℕ) (shared : ℕ)
    {p : ℝ} (hp : 0 < p) :
    (1 < comparisonOdds shared (patchBits s bits) p p ↔ shared < patchBits s bits) ∧
    (comparisonOdds shared (patchBits s bits) p p = 1 ↔ shared = patchBits s bits) := by
  rw [(consilience_complexity_advantage s bits shared hp rfl).1]
  have htwo : (1 : ℝ) < 2 := by norm_num
  constructor
  · rw [one_lt_zpow_iff_right₀ htwo]
    unfold bitSaving
    omega
  · rw [show (1 : ℝ) = 2 ^ (0 : ℤ) by simp,
      (zpow_right_strictMono₀ htwo).injective.eq_iff]
    unfold bitSaving
    omega

/-! ## Independent observations -/

/-- All of the requested observations occur. The empty register gives the
whole sample space. -/
def observed (s : Finset ι) (event : ι → Set Ω) : Set Ω := ⋂ i ∈ s, event i

variable [MeasurableSpace Ω]

/-- Independence under a candidate law turns simultaneous fit into a product. -/
theorem independent_fit {μ : Measure Ω} {event : ι → Set Ω}
    (h : iIndepSet event μ) (s : Finset ι) :
    μ.real (observed s event) = ∏ i ∈ s, μ.real (event i) := by
  simp only [observed, measureReal_def, h.meas_biInter s, ENNReal.toReal_prod]

/-- Product identity for the totalized real quotient under independent laws. -/
theorem independent_domain_odds {μ ν : Measure Ω} {event : ι → Set Ω}
    (hu : iIndepSet event μ) (ha : iIndepSet event ν)
    (s : Finset ι) (bits : ι → ℕ) (shared : ℕ) :
    comparisonOdds shared (patchBits s bits) (μ.real (observed s event))
        (ν.real (observed s event)) =
      (2 : ℝ) ^ bitSaving s bits shared * ∏ i ∈ s, (μ.real (event i) / ν.real (event i)) := by
  rw [comparisonOdds_factorization, independent_fit hu, independent_fit ha,
    Finset.prod_div_distrib, bitSaving]

/-- Positive rival joint fit makes the product of domain ratios finite.
Independence is required separately under each law. -/
theorem independent_domain_posteriorOdds {μ ν : Measure Ω} {event : ι → Set Ω}
    (hu : iIndepSet event μ) (ha : iIndepSet event ν)
    (s : Finset ι) (bits : ι → ℕ) (shared : ℕ) (hq : 0 < ν.real (observed s event)) :
    posteriorComparisonOdds shared (patchBits s bits)
        (μ (observed s event)).toNNReal (ν (observed s event)).toNNReal =
      some (ENNReal.ofReal ((2 : ℝ) ^ bitSaving s bits shared *
        ∏ i ∈ s, (μ.real (event i) / ν.real (event i)))) := by
  rw [posteriorComparisonOdds_of_rival_pos _ _ _ (q := (ν (observed s event)).toNNReal) hq]
  exact congrArg (fun r : ℝ ↦ some (ENNReal.ofReal r)) (independent_domain_odds hu ha s bits shared)

/-- Equal positive fits in each independent domain imply the joint advantage
without assuming joint fit equality separately. -/
theorem independent_consilience_advantage {μ ν : Measure Ω} {event : ι → Set Ω}
    (hu : iIndepSet event μ) (ha : iIndepSet event ν)
    (s : Finset ι) (bits : ι → ℕ) (shared : ℕ)
    (hfit : ∀ i ∈ s, μ.real (event i) = ν.real (event i))
    (hs : ∀ i ∈ s, 0 < ν.real (event i)) :
    comparisonOdds shared (patchBits s bits) (μ.real (observed s event))
        (ν.real (observed s event)) = (2 : ℝ) ^ bitSaving s bits shared := by
  rw [independent_domain_odds hu ha, Finset.prod_eq_one, mul_one]
  intro i hi
  rw [hfit i hi, div_self (hs i hi).ne']

/-- A fixed lower bound on every local cost gives an exponential lower bound
in the number of domains for a fixed unifying description. -/
theorem exponential_lower_bound (s : Finset ι) (bits : ι → ℕ) (shared floor : ℕ)
    (hcost : ∀ i ∈ s, floor ≤ bits i) {p : ℝ} (hp : 0 < p) :
    (2 : ℝ) ^ ((s.card : ℤ) * floor - shared) ≤
      comparisonOdds shared (patchBits s bits) p p := by
  rw [(consilience_complexity_advantage s bits shared hp rfl).1]
  have hsum : s.card * floor ≤ patchBits s bits := by
    simpa [patchBits] using Finset.sum_le_sum hcost
  apply zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
  exact sub_le_sub_right (by exact_mod_cast hsum) _

/-- With equal positive joint fit before and after adding a new domain, the
odds multiply by exactly two to the power of its local cost. -/
theorem fresh_domain_multiplier [DecidableEq ι] (s : Finset ι) (bits : ι → ℕ)
    (shared : ℕ) {i : ι} (hi : i ∉ s) {p r : ℝ} (hp : 0 < p) (hr : 0 < r) :
    comparisonOdds shared (patchBits (insert i s) bits) r r =
      (2 : ℝ) ^ bits i * comparisonOdds shared (patchBits s bits) p p := by
  rw [(consilience_complexity_advantage _ bits shared hr rfl).1,
    (consilience_complexity_advantage _ bits shared hp rfl).1]
  have hgap : bitSaving (insert i s) bits shared = (bits i : ℤ) + bitSaving s bits shared := by
    simp [bitSaving, patchBits, hi, add_sub_assoc]
  rw [hgap, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast]

/-! ## Marginal likelihood over descriptions -/

/-- A family draws a binary word uniformly. The target word predicts the datum
with the given fit and every other word assigns the datum probability zero. -/
def familyLikelihood {n : ℕ} (target : Fin n → Bool) (fit : ℝ) : ℝ :=
  (∑ word : Fin n → Bool, if word = target then fit else 0) /
    Fintype.card (Fin n → Bool)

/-- Summing out the hidden description supplies exactly its coding weight. -/
theorem familyLikelihood_eq {n : ℕ} (target : Fin n → Bool) (p : ℝ) :
    familyLikelihood target p = codingPrior n * p := by
  simp [familyLikelihood, codingPrior, div_eq_inv_mul]

/-- With one compatible word in each family, equally good selected
descriptions yield a genuine marginal likelihood Bayes factor. -/
theorem consilience_marginal_bayes_factor (s : Finset ι) (bits : ι → ℕ) (shared : ℕ)
    (u : Fin shared → Bool) (a : Fin (patchBits s bits) → Bool) (p : Likelihood) :
    BayesFactor (familyLikelihood u p) (familyLikelihood a p)
      (by rw [familyLikelihood_eq]; exact mul_nonneg (codingPrior_pos _).le p.property.1.le)
      (by rw [familyLikelihood_eq]; exact mul_pos (codingPrior_pos _) p.property.1) =
        (2 : ℝ) ^ bitSaving s bits shared := by
  simpa only [BayesFactor, familyLikelihood_eq, comparisonOdds] using
    (consilience_complexity_advantage s bits shared p.property.1 rfl).1

/-! ## Restatements of evidence -/

omit [MeasurableSpace Ω] in
/-- Reindexing the reports by their underlying domains preserves the actual
event even when many reports name the same domain. -/
theorem observed_image [DecidableEq ι] (reports : Finset α) (domain : α → ι)
    (event : ι → Set Ω) :
    observed reports (event ∘ domain) = observed (reports.image domain) event := by
  ext ω
  simp [observed]

/-- Totalized real quotient for reports, charging each domain key once.
Its finite odds interpretation requires positive rival mass on their conjunction. -/
def reportedOdds [DecidableEq ι] (μ ν : Measure Ω) (event : ι → Set Ω)
    (domain : α → ι) (bits : ι → ℕ) (shared : ℕ) (reports : Finset α) : ℝ :=
  comparisonOdds shared (patchBits (reports.image domain) bits)
    (μ.real (observed reports (event ∘ domain))) (ν.real (observed reports (event ∘ domain)))

/-- Posterior odds for reports under two probability laws, including reports
whose conjunction has zero probability under either law. -/
def reportedPosteriorOdds [DecidableEq ι] (μ ν : Measure Ω) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (event : ι → Set Ω) (domain : α → ι)
    (bits : ι → ℕ) (shared : ℕ) (reports : Finset α) : Option ℝ≥0∞ :=
  let e := observed reports (event ∘ domain)
  posteriorComparisonOdds shared (patchBits (reports.image domain) bits)
    (μ e).toNNReal (ν e).toNNReal

/-- On positive rival mass the finite value agrees with the original report quotient. -/
theorem reportedPosteriorOdds_of_rival_pos [DecidableEq ι] (μ ν : Measure Ω)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (event : ι → Set Ω)
    (domain : α → ι) (bits : ι → ℕ) (shared : ℕ) (reports : Finset α)
    (hq : 0 < ν.real (observed reports (event ∘ domain))) :
    reportedPosteriorOdds μ ν event domain bits shared reports =
      some (ENNReal.ofReal (reportedOdds μ ν event domain bits shared reports)) :=
  posteriorComparisonOdds_of_rival_pos _ _ _ hq

/-- Two collections covering the same domains have identical totalized
quotients under arbitrary laws, including dependent laws. -/
theorem non_double_counting_consilience [DecidableEq ι] {β : Type*}
    (μ ν : Measure Ω) (event : ι → Set Ω) (bits : ι → ℕ) (shared : ℕ)
    (left : Finset α) (right : Finset β) (f : α → ι) (g : β → ι)
    (h : left.image f = right.image g) :
    reportedOdds μ ν event f bits shared left = reportedOdds μ ν event g bits shared right := by
  simp only [reportedOdds, observed_image, h]

/-- Any nonempty collection of differently named copies of one observation
uses exactly one local code, at any multiplicity and at any fit. -/
theorem repeated_observation_odds [DecidableEq ι] (μ ν : Measure Ω) (event : ι → Set Ω)
    (bits : ι → ℕ) (shared : ℕ) (i : ι) (reports : Finset α) (hr : reports.Nonempty) :
    reportedOdds μ ν event (fun _ ↦ i) bits shared reports =
      comparisonOdds shared (bits i) (μ.real (event i)) (ν.real (event i)) := by
  rw [reportedOdds, observed_image, Finset.image_const hr]
  simp [patchBits, observed]

/-- After conditioning on supported evidence, any entailed restatement has
conditional probability one under each law. Its incremental factor is one. -/
theorem entailed_report_neutral (μ ν : Measure Ω) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {e r : Set Ω} (he : MeasurableSet e) (h : e ⊆ r)
    (hu : μ e ≠ 0) (ha : ν e ≠ 0) :
    (μ[r | e]).toReal / (ν[r | e]).toReal = 1 := by
  simp [cond_apply he, Set.inter_eq_left.mpr h,
    ENNReal.inv_mul_cancel hu (measure_ne_top μ e), ENNReal.inv_mul_cancel ha (measure_ne_top ν e)]

/-- An event of strictly interior probability cannot serve as two independent
domains by being paired with itself. -/
theorem interior_event_dependent {μ : Measure Ω} {e : Set Ω}
    (hp : 0 < μ.real e) (hlt : μ.real e < 1) : ¬ IndepSet e e μ := by
  intro h
  have heq := congrArg ENNReal.toReal h.measure_inter_eq_mul
  simp only [Set.inter_self, ENNReal.toReal_mul, ← measureReal_def] at heq
  nlinarith [mul_pos hp (sub_pos.mpr hlt)]

/-! ## Finite experiments -/

/-- With equal one-bit priors and deterministic Boolean predictions, the
matching model has posterior mass one and infinite odds over its rival. -/
theorem deterministic_posterior_odds :
    let law (m d : Bool) : ℝ := if m = d then 1 else 0
    let joint := codingJoint (fun _ : Bool ↦ 1) law
    posteriorMass joint true true = 1 ∧ posteriorMass joint false true = 0 ∧
      posteriorComparisonOdds 1 1 (law true true).toNNReal (law false true).toNNReal = some ⊤ ∧
      prefersShared 1 1 (law true true) (law false true) := by
  norm_num [posteriorMass, secondMarginal, codingJoint, codingPrior, Fintype.sum_bool]

/-- A product of normalized Bernoulli laws on an actual sample of binary outcomes. -/
abbrev trialLaw (k : ℕ) (p : unitInterval) : Measure (Fin k → Bool) :=
  Measure.pi fun _ ↦ bernoulliMeasure true false p

/-- A positive result in the indicated coordinate. -/
def hit {k : ℕ} (i : Fin k) : Set (Fin k → Bool) := Function.eval i ⁻¹' {true}

private theorem hit_measurable {k : ℕ} (i : Fin k) : MeasurableSet (hit i) :=
  (measurable_pi_apply i) (measurableSet_singleton true)

private theorem hit_mass {k : ℕ} (p : unitInterval) (i : Fin k) :
    trialLaw k p (hit i) = bernoulliMeasure true false p {true} :=
  (measurePreserving_eval (fun _ : Fin k ↦ bernoulliMeasure true false p) i).measure_preimage
    (measurableSet_singleton true).nullMeasurableSet

/-- Simultaneous hits on any finite set of coordinates have the factorization
required by mutual independence, including the empty intersection. -/
theorem trial_independent (k : ℕ) (p : unitInterval) : iIndepSet hit (trialLaw k p) := by
  apply (iIndepSet_iff_meas_biInter hit_measurable).2
  intro s
  have hset : (⋂ i ∈ s, hit i) = (s : Set (Fin k)).pi (fun _ ↦ ({true} : Set Bool)) := by
    ext ω
    simp [Set.mem_pi, hit]
  simp only [hset, trialLaw, Measure.pi_pi_finset]
  exact Finset.prod_congr rfl fun i _ ↦ (hit_mass p i).symm

/-- Every selected coordinate contributes the same hit probability. -/
theorem trial_joint_fit {k : ℕ} (p : unitInterval) (s : Finset (Fin k)) :
    (trialLaw k p).real (observed s hit) = (p : ℝ) ^ s.card := by
  have single (i : Fin k) : (trialLaw k p).real (hit i) = (p : ℝ) := by
    rw [measureReal_def, hit_mass, ← measureReal_def]
    exact bernoulliMeasure_real_apply_of_mem_of_notMem p
      (measurableSet_singleton true) rfl (by decide)
  rw [independent_fit (trial_independent k p)]
  simp [single]

/-- One reported hit can give decisive support for either candidate. If both
trial laws exclude the hit, their posterior odds are undefined. -/
theorem deterministic_trial_odds :
    let odds (p q : unitInterval) := reportedPosteriorOdds (trialLaw 1 p) (trialLaw 1 q)
      hit (id : Fin 1 → Fin 1) (fun _ ↦ 1) 1 {0}
    odds 1 0 = some ⊤ ∧ odds 0 1 = some 0 ∧ odds 0 0 = none := by
  have mass (p : unitInterval) :
      ((trialLaw 1 p) (observed ({0} : Finset (Fin 1)) hit)).toNNReal =
        unitInterval.toNNReal p := by
    apply NNReal.eq
    change (trialLaw 1 p).real (observed {0} hit) = (p : ℝ)
    simpa using trial_joint_fit p ({0} : Finset (Fin 1))
  dsimp only
  simp only [reportedPosteriorOdds, Function.comp_id, Finset.image_id, mass]
  simp [posteriorComparisonOdds_of_rival_pos, comparisonOdds]

/-- On any positive number of fair trials the full evidence has interior mass.
One shared bit versus one bit per coordinate gives one doubling per additional
trial, starting from parity for the first trial. -/
theorem fair_trials_witness (k : ℕ) :
    let p : unitInterval := ⟨1 / 2, by constructor <;> norm_num⟩
    let s : Finset (Fin (k + 1)) := Finset.univ
    let mass := (trialLaw (k + 1) p).real (observed s hit)
    iIndepSet hit (trialLaw (k + 1) p) ∧
      (0 < mass ∧ mass < 1) ∧
      comparisonOdds 1 (patchBits s (fun _ ↦ 1)) mass mass = (2 : ℝ) ^ k := by
  dsimp only
  refine ⟨trial_independent _ _, ?_⟩
  rw [trial_joint_fit]
  simp only [Finset.card_univ, Fintype.card_fin]
  have hp : 0 < (1 / 2 : ℝ) ^ (k + 1) := by positivity
  refine ⟨⟨hp, pow_lt_one₀ (by norm_num) (by norm_num) (by omega)⟩, ?_⟩
  rw [(consilience_complexity_advantage _ _ 1 hp rfl).1]
  simp [bitSaving, patchBits]

/-- Two genuinely different coordinates and two reports of the first one can
have the same individual fits. For hit probabilities one half versus one
quarter and two bits per local model, the former odds are 32 and the latter 4. -/
theorem two_reports_countermodel :
    let u : unitInterval := ⟨1 / 2, by constructor <;> norm_num⟩
    let a : unitInterval := ⟨1 / 4, by constructor <;> norm_num⟩
    let s : Finset (Fin 2) := Finset.univ
    let odds := reportedOdds (trialLaw 2 u) (trialLaw 2 a) hit
    odds id (fun _ ↦ 2) 1 s = 32 ∧ odds (fun _ ↦ 0) (fun _ ↦ 2) 1 s = 4 := by
  dsimp only
  constructor
  · simp only [reportedOdds, Function.comp_id, Finset.image_id, trial_joint_fit]
    norm_num [comparisonOdds, patchBits, codingPrior]
  · rw [repeated_observation_odds _ _ _ _ _ _ _ Finset.univ_nonempty]
    have single (p : unitInterval) : (trialLaw 2 p).real (hit 0) = (p : ℝ) := by
      simpa [observed] using trial_joint_fit p ({0} : Finset (Fin 2))
    rw [single, single]
    norm_num [comparisonOdds, codingPrior]

/-- A genuine fit deficit can overturn the saving, even on independent trials.
The shared model saves one bit on two domains but each hit is half as likely. -/
theorem worse_fit_reverses_preference :
    let u : unitInterval := ⟨1 / 4, by constructor <;> norm_num⟩
    let a : unitInterval := ⟨1 / 2, by constructor <;> norm_num⟩
    let s : Finset (Fin 2) := Finset.univ
    comparisonOdds 1 (patchBits s (fun _ ↦ 1))
      ((trialLaw 2 u).real (observed s hit)) ((trialLaw 2 a).real (observed s hit)) = 1 / 2 := by
  dsimp only
  rw [trial_joint_fit, trial_joint_fit]
  norm_num [comparisonOdds, patchBits, codingPrior]

open Lean in
run_cmd do
  let root := `DDF.Epistemics.InferenceToBestExplanationAndConsilience
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let owned := (← getEnv).constants.map₂.toList.filter fun (name, _) =>
    root.isPrefixOf (privateToUserName name)
  unless owned.any (fun (name, _) => name == ``deterministic_trial_odds) do
    throwError "Missing trial theorem in dependency check"
  for (name, _) in owned do
    let extra := (← collectAxioms name).filter fun dep => !allowed.contains dep
    unless extra.isEmpty do throwError "{name} depends on {extra}"

end

end DDF.Epistemics.InferenceToBestExplanationAndConsilience
