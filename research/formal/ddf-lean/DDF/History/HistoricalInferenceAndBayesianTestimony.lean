import DDF.Foundations.ProbabilityAndBayesianInference
import DDF.Extensions.HistoricalTestimonyAndChainOfWitness
import DDF.History.HistoricalSystemsEngine
import Mathlib.Probability.Independence.Basic

/-!
# Historical inference from testimony

An affirmative report is a measurable event in a probability space. The two laws
describe the observable record under the historical hypothesis and its rival.
Independence must hold within each law. A literary source, a transcript of separate
interviews, and a transmitter describing those interviews have different sampling laws.
The prior enters only when the likelihoods are converted into a posterior probability.
-/

namespace DDF.History.HistoricalInferenceAndBayesianTestimony

open MeasureTheory ProbabilityTheory Filter Set
open DDF.Foundations.ProbabilityAndBayesianInference
open DDF.Extensions.HistoricalTestimonyAndChainOfWitness
open DDF.History.HistoricalSystemsEngine (base_gt_one reportLaw reportAffirms reportLaw_cylinder
  reportLaw_marginal reportLaw_spec)
open scoped ENNReal Topology

noncomputable section

section Interviews

variable {Ω ι : Type*} [MeasurableSpace Ω]

/-- The set of records in which every selected interview returned an affirmative answer. -/
def unanimous (s : Finset ι) (report : ι → Set Ω) : Set Ω := ⋂ i ∈ s, report i

theorem measurableSet_unanimous (s : Finset ι) {report : ι → Set Ω}
    (meas : ∀ i ∈ s, MeasurableSet (report i)) : MeasurableSet (unanimous s report) :=
  s.measurableSet_biInter meas

/-- The two observable answers to a binary question under a given law. -/
structure BinaryObservation (μ : Measure Ω) (event : Set Ω) (p : ℝ) : Prop where
  measurable : MeasurableSet event
  affirmative : μ.real event = p
  negative : μ.real eventᶜ = 1 - p

/-- Outer-mass product identity for arbitrary sets, retained for algebraic callers.
For the probabilities of both observable outcomes use `unanimous_probability`. -/
theorem unanimous_mass (μ : Measure Ω) {report : ι → Set Ω}
    (ind : iIndepSet report μ) (s : Finset ι) :
    μ.real (unanimous s report) = ∏ i ∈ s, μ.real (report i) := by
  simp only [measureReal_def, unanimous, ind.meas_biInter, ENNReal.toReal_prod]

/-- With measurable reports the product gives the probability of unanimity and
its complement gives the probability of at least one negative answer. -/
theorem unanimous_probability (μ : Measure Ω) {report : ι → Set Ω}
    (ind : iIndepSet report μ) (s : Finset ι) (meas : ∀ i ∈ s, MeasurableSet (report i)) :
    BinaryObservation μ (unanimous s report) (∏ i ∈ s, μ.real (report i)) := by
  have := ind.isProbabilityMeasure
  have hm := measurableSet_unanimous s meas
  have mass := unanimous_mass μ ind s
  exact ⟨hm, mass, by rw [probReal_compl_eq_one_sub hm, mass]⟩

/-- Ratio of outer masses for arbitrary sets with positive denominator marginals.
The measurable version is `observable_register_factor`. -/
theorem independent_register_factor (T F : Measure Ω) {report : ι → Set Ω}
    (indT : iIndepSet report T) (indF : iIndepSet report F) (s : Finset ι)
    (supported : ∀ i ∈ s, 0 < F.real (report i)) :
    ∃ support : 0 < F.real (unanimous s report),
      BayesFactor (T.real (unanimous s report)) (F.real (unanimous s report))
        ENNReal.toReal_nonneg support =
        ∏ i ∈ s, T.real (report i) / F.real (report i) := by
  have hF := unanimous_mass F indF s
  refine ⟨hF ▸ Finset.prod_pos supported, ?_⟩
  simp only [BayesFactor, unanimous_mass T indT, hF, Finset.prod_div_distrib]

/-- For measurable reports, both laws assign complementary probabilities to unanimity
and dissent. The affirmative factor multiplies the individual likelihood ratios. -/
theorem observable_register_factor (T F : Measure Ω) {report : ι → Set Ω}
    (indT : iIndepSet report T) (indF : iIndepSet report F) (s : Finset ι)
    (meas : ∀ i ∈ s, MeasurableSet (report i)) (supported : ∀ i ∈ s, 0 < F.real (report i)) :
    let E := unanimous s report
    BinaryObservation T E (∏ i ∈ s, T.real (report i)) ∧
      BinaryObservation F E (∏ i ∈ s, F.real (report i)) ∧
      ∃ support : 0 < F.real E, BayesFactor (T.real E) (F.real E) ENNReal.toReal_nonneg support =
        ∏ i ∈ s, T.real (report i) / F.real (report i) :=
  ⟨unanimous_probability T indT s meas, unanimous_probability F indF s meas,
    independent_register_factor T F indT indF s supported⟩

theorem homogeneous_unanimous_mass (μ : Measure Ω) {report : ι → Set Ω}
    (ind : iIndepSet report μ) (s : Finset ι) {p : ℝ}
    (meas : ∀ i ∈ s, MeasurableSet (report i))
    (marginal : ∀ i ∈ s, μ.real (report i) = p) :
    BinaryObservation μ (unanimous s report) (p ^ s.card) := by
  have law := unanimous_probability μ ind s meas
  simpa only [Finset.prod_congr (s₂ := s) rfl marginal, Finset.prod_const] using law

/-- A single likelihood calculation applies also to conditional measures obtained
by conditioning a common joint law on each of two historical hypotheses. -/
theorem independent_corroboration (T F : Measure Ω) {report : ι → Set Ω}
    (indT : iIndepSet report T) (indF : iIndepSet report F) (s : Finset ι)
    (meas : ∀ i ∈ s, MeasurableSet (report i))
    {p : ℝ} (fallible : p < 1)
    (sens : ∀ i ∈ s, T.real (report i) = p)
    (err : ∀ i ∈ s, F.real (report i) = 1 - p) :
    let E := unanimous s report
    BinaryObservation T E (p ^ s.card) ∧ BinaryObservation F E ((1 - p) ^ s.card) ∧
      ∃ support : 0 < F.real E, BayesFactor (T.real E) (F.real E)
        ENNReal.toReal_nonneg support = (p / (1 - p)) ^ s.card := by
  have hT := homogeneous_unanimous_mass T indT s meas sens
  have hF := homogeneous_unanimous_mass F indF s meas err
  refine ⟨hT, hF, hF.affirmative ▸ pow_pos (sub_pos.mpr fallible) _, ?_⟩
  change T.real _ / F.real _ = _
  rw [hT.affirmative, hF.affirmative, div_pow]

/-- With a common affirmative marginal below one, perpetual unanimity has
probability zero. Its probability is bounded by every finite prefix probability. -/
theorem perpetual_unanimity_null (μ : Measure Ω) {report : ℕ → Set Ω}
    (ind : iIndepSet report μ) (meas : ∀ i, MeasurableSet (report i)) {p : ℝ}
    (hp : p < 1) (marginal : ∀ i, μ.real (report i) = p) :
    μ (⋂ i, report i) = 0 := by
  have := ind.isProbabilityMeasure
  have nonneg : 0 ≤ p := marginal 0 ▸ measureReal_nonneg
  apply (measureReal_eq_zero_iff (measure_ne_top μ _)).mp
  refine le_antisymm (ge_of_tendsto' (tendsto_pow_atTop_nhds_zero_of_lt_one nonneg hp) ?_)
    measureReal_nonneg
  intro k
  have prefixLaw := homogeneous_unanimous_mass μ ind (Finset.range k)
    (fun i _ => meas i) (fun i _ => marginal i)
  rw [← Finset.card_range k, ← prefixLaw.affirmative]
  exact measureReal_mono (fun x hx => Set.mem_iInter₂.mpr fun i _ => Set.mem_iInter.mp hx i)

/-- The factors of the unanimous prefixes diverge. The event of observing such a
prefix at every length has probability zero under both hypothesis laws. -/
theorem independent_prefix_limit (T F : Measure Ω) {report : ℕ → Set Ω}
    (indT : iIndepSet report T) (indF : iIndepSet report F)
    (meas : ∀ i, MeasurableSet (report i)) {p : ℝ}
    (better : 1 / 2 < p) (hp : p < 1) (sens : ∀ i, T.real (report i) = p)
    (err : ∀ i, F.real (report i) = 1 - p) :
    Tendsto (fun k => T.real (unanimous (Finset.range k) report) /
      F.real (unanimous (Finset.range k) report)) atTop atTop ∧
      T (⋂ i, report i) = 0 ∧ F (⋂ i, report i) = 0 := by
  refine ⟨?_, perpetual_unanimity_null T indT meas hp sens,
    perpetual_unanimity_null F indF meas (by linarith : 1 - p < 1) err⟩
  have joint (k : ℕ) := (independent_corroboration T F indT indF (Finset.range k)
    (fun i _ => meas i) hp (fun i _ => sens i) (fun i _ => err i)).2.2.choose_spec
  simp only [BayesFactor, Finset.card_range] at joint
  simp only [joint]
  exact tendsto_pow_atTop_atTop_of_one_lt (base_gt_one better hp)

omit [MeasurableSpace Ω] in
private theorem unanimous_source_image {Source : Type*} [DecidableEq Source]
    (s : Finset ι) (source : ι → Source) (report : Source → Set Ω) :
    unanimous s (fun i => report (source i)) = unanimous (s.image source) report := by
  ext x
  simp [unanimous]

/-- Outer-mass ratio for documents that repeat source sets. The exponent counts
distinct sources, and the document count gives an upper bound. For measurable
source reports use `observable_factor_by_distinct_sources`. -/
theorem factor_by_distinct_sources {Source : Type*} [DecidableEq Source]
    (T F : Measure Ω) {report : Source → Set Ω} (indT : iIndepSet report T)
    (indF : iIndepSet report F) (s : Finset ι) (source : ι → Source)
    {p : ℝ} (better : 1 / 2 < p) (hp : p < 1)
    (sens : ∀ j ∈ s.image source, T.real (report j) = p)
    (err : ∀ j ∈ s.image source, F.real (report j) = 1 - p) :
    let evidence := unanimous s (fun i => report (source i))
    let base := p / (1 - p)
    ∃ support : 0 < F.real evidence,
      let score := BayesFactor (T.real evidence) (F.real evidence) ENNReal.toReal_nonneg support
      score = base ^ (s.image source).card ∧ score ≤ base ^ s.card ∧
        (score = base ^ s.card ↔ Set.InjOn source s) := by
  dsimp only
  rw [unanimous_source_image]
  obtain ⟨support, product⟩ := independent_register_factor T F indT indF (s.image source)
    (fun j hj => err j hj ▸ sub_pos.mpr hp)
  have formula := product.trans (Finset.prod_congr rfl fun j hj =>
    congrArg₂ (· / ·) (sens j hj) (err j hj))
  rw [Finset.prod_const] at formula
  have grows := pow_right_strictMono₀ (base_gt_one better hp)
  refine ⟨support, formula, ?_⟩
  rw [formula]
  exact ⟨grows.monotone Finset.card_image_le, grows.injective.eq_iff.trans Finset.card_image_iff⟩

/-- Repeated documents preserve the binary observation of the distinct sources.
The affirmative factor reaches the document-count bound exactly when their
source map is injective on the selected documents. -/
theorem observable_factor_by_distinct_sources {Source : Type*} [DecidableEq Source]
    (T F : Measure Ω) {report : Source → Set Ω} (indT : iIndepSet report T)
    (indF : iIndepSet report F) (s : Finset ι) (source : ι → Source)
    (meas : ∀ j ∈ s.image source, MeasurableSet (report j))
    {p : ℝ} (better : 1 / 2 < p) (hp : p < 1)
    (sens : ∀ j ∈ s.image source, T.real (report j) = p)
    (err : ∀ j ∈ s.image source, F.real (report j) = 1 - p) :
    let E := unanimous s (fun i => report (source i))
    let n := (s.image source).card
    let b := p / (1 - p)
    BinaryObservation T E (p ^ n) ∧ BinaryObservation F E ((1 - p) ^ n) ∧
      ∃ support : 0 < F.real E,
        let score := BayesFactor (T.real E) (F.real E) ENNReal.toReal_nonneg support
        score = b ^ n ∧ score ≤ b ^ s.card ∧ (score = b ^ s.card ↔ Set.InjOn source s) := by
  have factors := factor_by_distinct_sources T F indT indF s source better hp sens err
  refine ⟨?_, ?_, factors⟩ <;> rw [unanimous_source_image]
  · exact homogeneous_unanimous_mass T indT _ meas sens
  · exact homogeneous_unanimous_mass F indF _ meas err

end Interviews

/-! ## Probability laws realizing the two sampling protocols -/

/-- Independently interviewed witnesses return the coordinates of a Bernoulli product. -/
def interviewLaw (p : unitInterval) (k : ℕ) : Measure (Fin k → Bool) :=
  Measure.pi (fun _ => bernoulliMeasure true false p)

/-- A faithful literary tradition draws one source bit and repeats it at every site. -/
def literaryLaw (p : unitInterval) (k : ℕ) : Measure (Fin k → Bool) :=
  bernoulliMeasure (fun _ => true) (fun _ => false) p

def affirms {k : ℕ} (i : Fin k) : Set (Fin k → Bool) :=
  {record | record i = true}

theorem measurableSet_affirms {k : ℕ} (i : Fin k) : MeasurableSet (affirms i) :=
  (measurableSet_singleton true).preimage (measurable_pi_apply i)

private theorem interview_cylinder (p : unitInterval) {k : ℕ} (s : Finset (Fin k)) :
    interviewLaw p k (unanimous s affirms) = (unitInterval.toNNReal p : ℝ≥0∞) ^ s.card :=
  reportLaw_cylinder p s

/-- The explicit product realizes both joint independence and the prescribed marginals
even when the register is empty or the Bernoulli parameter is an endpoint. -/
theorem interviewLaw_spec (p : unitInterval) (k : ℕ) :
    IsProbabilityMeasure (interviewLaw p k) ∧ iIndepSet affirms (interviewLaw p k) ∧
      ∀ i : Fin k, (interviewLaw p k).real (affirms i) = p.val := by
  obtain ⟨hprob, hind, _, hmarg⟩ := reportLaw_spec (Fin k) p
  exact ⟨hprob, hind, hmarg⟩

def allAffirm (k : ℕ) : Set (Fin k → Bool) := unanimous Finset.univ affirms

/-- Under independent sampling the affirmative likelihood decays as a power. -/
theorem interview_likelihood (p : unitInterval) (k : ℕ) :
    (interviewLaw p k).real (allAffirm k) = p.val ^ k := by
  obtain ⟨_, ind, marg⟩ := interviewLaw_spec p k
  simpa [allAffirm] using (homogeneous_unanimous_mass _ ind Finset.univ
    (fun i _ => measurableSet_affirms i) (fun i _ => marg i)).affirmative

/-- For any affirmative marginal below one, the probability of sampling an
all-affirmative record tends to zero as the finite interview panel grows. -/
theorem interview_likelihood_tendsto_zero (p : unitInterval) (hp : p.val < 1) :
    Tendsto (fun k => (interviewLaw p k).real (allAffirm k)) atTop (𝓝 0) := by
  simpa only [interview_likelihood] using tendsto_pow_atTop_nhds_zero_of_lt_one p.property.1 hp

/-- A nonempty selection from a literary tradition sees exactly the source's bit.
An empty selection sees a certain event, even when the source cannot affirm. -/
theorem literary_likelihood (p : unitInterval) {k : ℕ} (s : Finset (Fin k)) :
    (literaryLaw p k).real (unanimous s affirms) = if s.Nonempty then p.val else 1 := by
  classical
  by_cases h : s.Nonempty
  · rw [ite_eq_left h]
    apply bernoulliMeasure_real_apply_of_mem_of_notMem
    · exact measurableSet_unanimous s fun i _ => measurableSet_affirms i
    · simp [unanimous, affirms]
    · obtain ⟨i, hi⟩ := h
      intro allYes
      have absurdBit : (false : Bool) = true := Set.mem_iInter₂.mp allYes i hi
      cases absurdBit
  · simp [Finset.not_nonempty_iff_eq_empty.mp h, unanimous, literaryLaw]

private theorem literary_nonempty (p : unitInterval) {k : ℕ} (hk : 0 < k) :
    (literaryLaw p k).real (allAffirm k) = p.val := by
  exact (literary_likelihood p Finset.univ).trans
    (ite_eq_left ⟨⟨0, hk⟩, Finset.mem_univ _⟩)

/-- Compare mechanisms under the same source propensity. At least two unanimous
affirmations are strictly likelier under faithful copying than under fresh interviews. -/
theorem literary_vs_eyewitness (p : unitInterval) (hp : 0 < p.val) (hq : p.val < 1)
    {k : ℕ} (hk : 1 < k) :
    (interviewLaw p k).real (allAffirm k) < (literaryLaw p k).real (allAffirm k) ∧
    (interviewLaw p k).real (allAffirm k) / (literaryLaw p k).real (allAffirm k) =
      p.val ^ (k - 1) := by
  rw [interview_likelihood, literary_nonempty p (by omega)]
  refine ⟨pow_lt_self_of_lt_one₀ hp hq hk, ?_⟩
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
  simp [pow_succ, hp.ne']

/-- Any transcript containing both answers rules out faithful copying. Each such
transcript has strictly positive mass under the independent interior Bernoulli law. -/
theorem mixed_transcript (p : unitInterval) (hp : 0 < p.val) (hq : p.val < 1)
    {k : ℕ} (x : Fin k → Bool) (yes : ∃ i, x i = true) (no : ∃ j, x j = false) :
    literaryLaw p k {x} = 0 ∧ 0 < (interviewLaw p k).real {x} := by
  obtain ⟨i, hi⟩ := yes
  obtain ⟨j, hj⟩ := no
  constructor
  · apply bernoulliMeasure_apply_of_notMem_of_notMem _ (measurableSet_singleton x)
    · intro eq
      have clash := congrFun (Set.mem_singleton_iff.mp eq) j
      simp [hj] at clash
    · intro eq
      have clash := congrFun (Set.mem_singleton_iff.mp eq) i
      simp [hi] at clash
  · rw [measureReal_def, interviewLaw, Measure.pi_singleton, ENNReal.toReal_prod]
    apply Finset.prod_pos
    intro n _
    change 0 < (bernoulliMeasure true false p).real {x n}
    cases x n <;> simp [hp, sub_pos.mpr hq]

/-- The same affirmative observation can be scored under either sampling law. -/
def protocolFactor (law : unitInterval → (k : ℕ) → Measure (Fin k → Bool))
    (p : unitInterval) (k : ℕ)
    (support : 0 < (law (unitInterval.symm p) k).real (allAffirm k)) : ℝ :=
  BayesFactor ((law p k).real (allAffirm k)) ((law (unitInterval.symm p) k).real (allAffirm k))
    ENNReal.toReal_nonneg support

theorem interview_support (p : unitInterval) (hp : p.val < 1) (k : ℕ) :
    0 < (interviewLaw (unitInterval.symm p) k).real (allAffirm k) := by
  rw [interview_likelihood]
  exact pow_pos (sub_pos.mpr hp) _

/-- The base of exponential growth is the likelihood ratio of one affirmative report. -/
theorem interview_factor (p : unitInterval) (hp : p.val < 1) (k : ℕ) :
    protocolFactor interviewLaw p k (interview_support p hp k) =
      (p.val / (1 - p.val)) ^ k := by
  simp [protocolFactor, BayesFactor, interview_likelihood, div_pow, unitInterval.coe_symm_eq]

/-- Across finite Bernoulli panels, the log factor for an all-affirmative record grows
linearly with panel size. The sampling qualification for an infinite panel with
these marginals is proved in `independent_prefix_limit`. -/
theorem corroboration_growth (p : unitInterval) (better : 1 / 2 < p.val) (hp : p.val < 1) :
    (∀ k, Real.log (protocolFactor interviewLaw p k (interview_support p hp k)) =
      k * Real.log (p.val / (1 - p.val))) ∧
    Tendsto (fun k => protocolFactor interviewLaw p k (interview_support p hp k)) atTop atTop := by
  constructor
  · intro k
    rw [interview_factor p hp, Real.log_pow]
  · simpa only [interview_factor p hp] using tendsto_pow_atTop_atTop_of_one_lt (base_gt_one better hp)

/-- Exact sample-size threshold for a posterior majority. An integer count equal to
the logarithmic cutoff gives even odds, so the comparison is strict. -/
theorem interview_count_cutoff (q p : unitInterval) (hq : 0 < q.val) (hq' : q.val < 1)
    (better : 1 / 2 < p.val) (hp : p.val < 1) (k : ℕ) :
    1 < PosteriorOdds (q.val / (1 - q.val))
        [protocolFactor interviewLaw p k (interview_support p hp k)] ↔
      Real.log ((1 - q.val) / q.val) / Real.log (p.val / (1 - p.val)) < k := by
  have base := base_gt_one better hp
  have pos := zero_lt_one.trans base
  have priorCompl := sub_pos.mpr hq'
  rw [interview_factor p hp, PosteriorOdds, List.prod_cons, List.prod_nil, mul_one,
    div_mul_eq_mul_div, lt_div_iff₀ priorCompl, one_mul,
    div_lt_iff₀ (Real.log_pos base), ← Real.log_pow]
  rw [Real.log_lt_log_iff (div_pos priorCompl hq) (pow_pos pos _), div_lt_iff₀ hq, mul_comm q.val]

/-- A single writer may name arbitrarily many observers. Faithful repetition of that
statement has one factor. Separate interviews with the same calibration have a larger
factor precisely when the nonempty panel contains more than one person. -/
theorem group_claim_vs_interviews (p : unitInterval) (better : 1 / 2 < p.val)
    (hp : p.val < 1) {k : ℕ} (hk : 0 < k) :
    ∃ support : 0 < (literaryLaw (unitInterval.symm p) k).real (allAffirm k),
      protocolFactor literaryLaw p k support = p.val / (1 - p.val) ∧
      (protocolFactor literaryLaw p k support <
        protocolFactor interviewLaw p k (interview_support p hp k) ↔ 1 < k) := by
  have hF := literary_nonempty (unitInterval.symm p) hk
  refine ⟨hF ▸ sub_pos.mpr hp, ?_⟩
  have single : ∀ support, protocolFactor literaryLaw p k support = p.val / (1 - p.val) := by
    intro support
    change (literaryLaw p k).real _ / (literaryLaw (unitInterval.symm p) k).real _ = _
    rw [literary_nonempty p hk, hF, unitInterval.coe_symm_eq]
  refine ⟨single _, ?_⟩
  rw [single, interview_factor p hp]
  simpa only [pow_one] using
    (pow_right_strictMono₀ (base_gt_one better hp)).lt_iff_lt (a := 1) (b := k)

/-- A perfect witness makes even one affirmative answer decisive. Extended
nonnegative likelihood ratios also assign the empty observation its neutral factor. -/
theorem perfect_witness (k : ℕ) :
    interviewLaw 1 k (allAffirm k) / interviewLaw 0 k (allAffirm k) =
      if k = 0 then 1 else ∞ := by
  cases k <;> simp [allAffirm, interview_cylinder]

/-! ## A transmitter describing a group -/

/-- If a common transmitter can either omit an affirmation or introduce one, at
least one of two distinct group likelihoods changes strictly in the indicated
direction. The two input likelihoods identify a faithful channel uniquely. -/
theorem group_likelihoods_change (c : Channel) (t f : unitInterval) (lead : f.val < t.val)
    (error : 0 < (1 - c.onYes.val) + c.onNo.val) :
    (c.transmit t).val < t.val ∨ f.val < (c.transmit f).val := by
  have slope : c.slope < 1 := by unfold Channel.slope; linarith
  have contracts := mul_lt_mul_of_pos_right slope (sub_pos.mpr lead)
  rw [← c.transmit_sub, one_mul] at contracts
  by_contra! neither
  linarith

/-- The group is unanimous with probabilities given by the two powers. A common
transmitter describes that binary outcome. Any positive error changes the likelihood
pair, and a positive false-positive rate strictly reduces the Bayes factor. -/
theorem transmitted_group_comparison (c : Channel) (p : unitInterval)
    (better : 1 / 2 < p.val) (hp : p.val < 1) {k : ℕ} (hk : 0 < k)
    (error : 0 < (1 - c.onYes.val) + c.onNo.val)
    (seen : 0 < (c.transmit (unitInterval.symm p ^ k)).val) :
    ((c.transmit (p ^ k)).val < (interviewLaw p k).real (allAffirm k) ∨
      (interviewLaw (unitInterval.symm p) k).real (allAffirm k) <
        (c.transmit (unitInterval.symm p ^ k)).val) ∧
    factor (c.transmit (p ^ k)) (c.transmit (unitInterval.symm p ^ k)) seen ≤
      protocolFactor interviewLaw p k (interview_support p hp k) ∧
    (factor (c.transmit (p ^ k)) (c.transmit (unitInterval.symm p ^ k)) seen <
      protocolFactor interviewLaw p k (interview_support p hp k) ↔ 0 < c.onNo.val) := by
  have support : 0 < (unitInterval.symm p ^ k).val := pow_pos (sub_pos.mpr hp) k
  have lead : (unitInterval.symm p ^ k).val < (p ^ k).val :=
    pow_lt_pow_left₀ (show 1 - p.val < p.val by linarith) (sub_pos.mpr hp).le hk.ne'
  have ⟨bound, tie⟩ := readout_ceiling c (p ^ k) (unitInterval.symm p ^ k) support lead seen
  have direct : factor (p ^ k) (unitInterval.symm p ^ k) support =
      protocolFactor interviewLaw p k (interview_support p hp k) := by
    rw [interview_factor p hp, div_pow]
    rfl
  rw [← direct, interview_likelihood, interview_likelihood]
  refine ⟨group_likelihoods_change c _ _ lead error, bound, ?_⟩
  constructor
  · intro strict
    exact lt_of_le_of_ne c.onNo.property.1 (fun h => strict.ne (tie.mpr h.symm))
  · intro noise
    exact lt_of_le_of_ne bound (fun h => noise.ne' (tie.mp h))

/-! ## Costly disclosure and the prior -/

/-- On positive rival support, a costly publication increases the odds precisely
when fabrication yields it less often. To win a posterior majority its factor must
exceed the reciprocal prior odds, which can be arbitrarily larger than one. -/
theorem costly_report_threshold (q : unitInterval) (t f : Disclosure) (hq : 0 < q.val)
    (support : 0 < f.printed.val) (seen : 0 < publicationMass q t f) :
    (1 < factor t.printed f.printed support ↔ f.printed.val < t.printed.val) ∧
    (1 / 2 < (publicationPosterior q t f seen).val ↔
      (1 - q.val) / q.val < factor t.printed f.printed support) := by
  constructor
  · exact one_lt_div support
  · change 1 / 2 < q.val * t.printed.val / publicationMass q t f ↔
      (1 - q.val) / q.val < t.printed.val / f.printed.val
    rw [lt_div_iff₀ seen, div_lt_div_iff₀ hq support]
    unfold publicationMass
    constructor <;> intro h <;> linarith only [h]

/-- Solve Bayes' rule for the prior at an arbitrary target posterior confidence.
The positive authentic likelihood makes the threshold well defined even if a
fabricated account could never include the detail. -/
theorem costly_report_prior_cutoff (q target : unitInterval) (t f : Disclosure)
    (targetInterior : target.val < 1) (authentic : 0 < t.printed.val)
    (seen : 0 < publicationMass q t f) :
    target.val < (publicationPosterior q t f seen).val ↔
      target.val * f.printed.val /
        ((1 - target.val) * t.printed.val + target.val * f.printed.val) < q.val := by
  have denom := add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr targetInterior) authentic)
    (mul_nonneg target.property.1 f.printed.property.1)
  change target.val < q.val * t.printed.val / publicationMass q t f ↔ _
  rw [lt_div_iff₀ seen, div_lt_iff₀ denom]
  unfold publicationMass
  constructor <;> intro h <;> linarith only [h]

/-- In the majority case the prior cutoff simplifies to the fabrication likelihood
divided by the sum of the likelihoods. Equality at the cutoff gives an exact tie. -/
theorem costly_report_majority_boundary (q : unitInterval) (t f : Disclosure)
    (authentic : 0 < t.printed.val) (seen : 0 < publicationMass q t f) :
    let cutoff := f.printed.val / (t.printed.val + f.printed.val)
    (1 / 2 < (publicationPosterior q t f seen).val ↔ cutoff < q.val) ∧
    ((publicationPosterior q t f seen).val = 1 / 2 ↔ q.val = cutoff) := by
  have denom := add_pos_of_pos_of_nonneg authentic f.printed.property.1
  dsimp only [publicationPosterior]
  rw [lt_div_iff₀ seen, div_lt_iff₀ denom, div_eq_iff seen.ne', eq_div_iff denom.ne']
  unfold publicationMass
  constructor <;> constructor <;> intro h <;> linarith only [h]

/-- At zero fabrication likelihood the report has an infinite extended factor
and raises every positive prior to certainty. -/
theorem fabrication_impossible (q : unitInterval) (t f : Disclosure)
    (hq : 0 < q.val) (authentic : 0 < t.printed.val) (impossible : f.printed.val = 0) :
    ∃ seen : 0 < publicationMass q t f,
      (publicationPosterior q t f seen).val = 1 ∧
      ENNReal.ofReal t.printed.val / ENNReal.ofReal f.printed.val = ∞ := by
  have pos := mul_pos hq authentic
  have mass : publicationMass q t f = q.val * t.printed.val := by
    simp [publicationMass, impossible]
  refine ⟨mass ▸ pos, ?_, ?_⟩
  · change q.val * t.printed.val / publicationMass q t f = 1
    rw [mass, div_self pos.ne']
  · rw [impossible, ENNReal.ofReal_zero, ENNReal.div_zero (ENNReal.ofReal_pos.mpr authentic).ne']

/-! ## Calibrated examples and countermodels -/

local notation "quarter" => (⟨1 / 4, by norm_num⟩ : unitInterval)
local notation "threeQuarters" => (⟨3 / 4, by norm_num⟩ : unitInterval)

/-- A report triples the odds at a prior of one tenth, yet its posterior is just
one quarter. A prior of one quarter is exactly the majority boundary. -/
theorem costly_but_still_unlikely :
    ∃ (q : unitInterval) (t f : Disclosure) (s : 0 < f.printed.val)
      (seen : 0 < publicationMass q t f) (tie : 0 < publicationMass quarter t f),
      q.val = 1 / 10 ∧ t.suppression.val < f.suppression.val ∧
      factor t.printed f.printed s = 3 ∧ (publicationPosterior q t f seen).val = 1 / 4 ∧
      (publicationPosterior quarter t f tie).val = 1 / 2 := by
  refine ⟨⟨1 / 10, by norm_num⟩, ⟨1, quarter⟩, ⟨1, threeQuarters⟩, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [publicationMass, publicationPosterior, Disclosure.printed, factor, BayesFactor,
      Set.Icc.coe_mul, unitInterval.coe_symm_eq]

/-- Omitting half the affirmations changes both likelihoods while their ratio stays
fixed. An unrelated single author can even match the two raw likelihoods of two
independent witnesses despite a positive chance of a fabricated affirmation. -/
theorem transmitter_countermodels :
    ∃ (omitter author : Channel) (s : 0 < (omitter.transmit quarter).val),
      omitter.onYes.val = 1 / 2 ∧ omitter.onNo.val = 0 ∧
      (omitter.transmit threeQuarters).val = 3 / 8 ∧
      (omitter.transmit quarter).val = 1 / 8 ∧
      factor (omitter.transmit threeQuarters) (omitter.transmit quarter) s = 3 ∧
      0 < author.onNo.val ∧
      author.onYes.val = (interviewLaw threeQuarters 2).real (allAffirm 2) ∧
      author.onNo.val = (interviewLaw quarter 2).real (allAffirm 2) := by
  refine ⟨⟨⟨1 / 2, by norm_num⟩, 0⟩, ⟨⟨9 / 16, by norm_num⟩, ⟨1 / 16, by norm_num⟩⟩, ?_, ?_⟩ <;>
    norm_num [Channel.transmit, factor, BayesFactor, interview_likelihood]

end

end DDF.History.HistoricalInferenceAndBayesianTestimony
