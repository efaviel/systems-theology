import DDF.History
import DDF.Interop.StochasticMartingaleEpistemics
import DDF.Interop.AlgorithmicInformationAndMDL
import DDF.Meta.WorldviewParetoFrontier
import DDF.Reality.WorldviewComparisonEngine

/-!
# Historical evidence and comparative selection

The observation is specified before comparing accounts. Citations resolve to source
keys, mandatory adverse observations stay in the register, and multiplication requires
independence under each rival law. Code lengths price the prior odds in bits.
The historical coordinate in a weighted evaluation counts fitted sources at a stated
threshold. Its units and its decision boundary differ from those of a likelihood ratio.
-/

namespace DDF.UnifiedReality.CrossLayerSpine.HistoryTestimonyAndWorldviewSelection

open MeasureTheory ProbabilityTheory Filter
open DDF.History.HistoricalInferenceAndBayesianTestimony
open DDF.History.ArchaeologyChronologyAndStratigraphy
open DDF.History.CanonFormationAndTextualTransmission
open DDF.History.GenealogyDemographyAndHumanOrigins.ThresholdPedigree
open DDF.Extensions.HistoricalTestimonyAndChainOfWitness
open DDF.Foundations.CausalGraphsAndProvenance (RankedDAG)
open DDF.Foundations.ResourceAllocationAndFairness (Pipeline weightedTotal)
open DDF.Interop.StochasticMartingaleEpistemics
open DDF.Interop.AlgorithmicInformationAndMDL
open DDF.Reality.WorldviewComparisonEngine
open DDF.Meta.WorldviewParetoFrontier
open Criterion (historicalEvidenceFit)
open scoped Topology BigOperators

noncomputable section

private theorem unanimous_subtype {I X : Type*} (s : Finset I) (event : I → Set X) :
    unanimous s event = unanimous Finset.univ (fun i : s => event i.val) := by
  ext x
  simp [unanimous]

section Register

variable {Domain Source Outcome Commitment Test Ω : Type*}
variable [DecidableEq Source] [MeasurableSpace Ω]
variable {R : EvidenceRegister Domain Source Outcome}
local notation "Account" => WorldviewAccount Commitment Test R

/-- Each registered source reads one outcome in each history. The law of these
readings realizes every forecast at that source, and the registered events are
exactly the fibers of the recorded outcomes. Those events are jointly independent. -/
structure IndependentRecord (A : Account) (μ : Measure Ω) (event : Source → Set Ω) : Prop where
  independent : iIndepSet (fun i : R.sources => event i.val) μ
  outcomes : ∃ reading : Source → Ω → Outcome, ∀ i ∈ R.sources,
    event i = R.event (fun j o => reading j ⁻¹' {o}) i ∧
      ∀ o, MeasurableSet (reading i ⁻¹' {o}) ∧ μ.real (reading i ⁻¹' {o}) = (A.forecast i o).val

theorem IndependentRecord.measurable {A : Account} {μ : Measure Ω} {event : Source → Set Ω}
    (h : IndependentRecord A μ event) (i : Source) (hi : i ∈ R.sources) :
    MeasurableSet (event i) := by
  obtain ⟨_, realizes⟩ := h.outcomes
  rw [(realizes i hi).1]
  exact ((realizes i hi).2 (R.observed i)).1

theorem IndependentRecord.calibrated {A : Account} {μ : Measure Ω} {event : Source → Set Ω}
    (h : IndependentRecord A μ event) (i : Source) (hi : i ∈ R.sources) :
    μ.real (event i) = (A.likelihood i).val := by
  obtain ⟨_, realizes⟩ := h.outcomes
  rw [(realizes i hi).1]
  exact ((realizes i hi).2 (R.observed i)).2

/-- A registered forecast on a finite outcome space sums to one, including
outcomes other than the one that was recorded. -/
theorem IndependentRecord.forecast_sum [Fintype Outcome] {A : Account} {μ : Measure Ω}
    {event : Source → Set Ω} (h : IndependentRecord A μ event)
    (i : Source) (hi : i ∈ R.sources) : ∑ o, (A.forecast i o).val = 1 := by
  have := h.independent.isProbabilityMeasure
  obtain ⟨reading, realizes⟩ := h.outcomes
  have law := (realizes i hi).2
  calc
    ∑ o, (A.forecast i o).val = ∑ o, μ.real (reading i ⁻¹' {o}) :=
      Finset.sum_congr rfl fun o _ => (law o).2.symm
    _ = μ.real (⋃ o, reading i ⁻¹' {o}) :=
      (measureReal_iUnion_fintype (fun _ _ hne => Disjoint.preimage (reading i)
        (Set.disjoint_singleton.mpr hne)) (fun o => (law o).1)).symm
    _ = 1 := by rw [← Set.preimage_iUnion, Set.iUnion_of_singleton, Set.preimage_univ, probReal_univ]

/-- For binary records the observed-event calibration suffices when the account
assigns the complementary probability to the other outcome. -/
theorem IndependentRecord.of_binary {R : EvidenceRegister Domain Source Bool}
    {A : WorldviewAccount Commitment Test R} {μ : Measure Ω} {event : Source → Set Ω}
    (meas : ∀ i ∈ R.sources, MeasurableSet (event i))
    (ind : iIndepSet (fun i : R.sources => event i.val) μ)
    (cal : ∀ i ∈ R.sources, μ.real (event i) = (A.likelihood i).val)
    (other : ∀ i ∈ R.sources, (A.forecast i (!(R.observed i))).val = 1 - (A.likelihood i).val) :
    IndependentRecord A μ event := by
  classical
  have := ind.isProbabilityMeasure
  let reading (i : Source) (ω : Ω) := if ω ∈ event i then R.observed i else !(R.observed i)
  have recorded (i : Source) : reading i ⁻¹' {R.observed i} = event i := by
    ext ω
    by_cases h : ω ∈ event i <;> simp [reading, h]
  have opposite (i : Source) : reading i ⁻¹' {!(R.observed i)} = (event i)ᶜ := by
    ext ω
    by_cases h : ω ∈ event i <;> simp [reading, h]
  refine ⟨ind, reading, fun i hi => ⟨(recorded i).symm, fun o => ?_⟩⟩
  by_cases eq : o = R.observed i
  · rw [eq, recorded]
    exact ⟨meas i hi, cal i hi⟩
  · have eqOther := (show ∀ x y : Bool, x ≠ y → x = !y by decide) o (R.observed i) eq
    rw [eqOther, opposite, probReal_compl_eq_one_sub (meas i hi), cal i hi, other i hi]
    exact ⟨(meas i hi).compl, rfl⟩

/-- The engine's positive weight equals the prior times the probability of the
actual intersection, even if an adverse source appeared in the citation list. -/
theorem record_mass_and_weight {A : Account} {μ : Measure Ω} {event : Source → Set Ω}
    (h : IndependentRecord A μ event) :
    0 < μ.real (unanimous R.sources event) ∧
      posteriorWeight A = A.priorWeight * μ.real (unanimous R.sources event) := by
  have mass : μ.real (unanimous R.sources event) = ∏ i ∈ R.sources, (A.likelihood i).val := by
    rw [unanimous_subtype R.sources event, unanimous_mass μ h.independent,
      Finset.prod_coe_sort R.sources (fun i => μ.real (event i))]
    exact Finset.prod_congr rfl h.calibrated
  rw [mass]
  exact ⟨Finset.prod_pos fun i _ => (A.likelihood i).property.1, rfl⟩

omit [MeasurableSpace Ω] in
/-- Repeating a registered source preserves the observed event under every law. -/
theorem recitation_preserves_record (event : Source → Set Ω) {i : Source} (hi : i ∈ R.sources) :
    unanimous ({R with citations := i :: R.citations}).sources event =
      unanimous R.sources event := by
  rw [recitation_preserves_sources R hi]

/-- If a positive registered observation commits to dates for a finite site, then
every stratigraphic path must fit between its endpoint bounds. A single impossible
path excludes any independent, positively calibrated realization of that account. -/
theorem supported_record_requires_chronology {A : Account} {μ : Measure Ω}
    {event : Source → Set Ω} (h : IndependentRecord A μ event)
    {Deposit : Type*} [Finite Deposit] (H : HarrisMatrix Deposit) (window : Deposit → DateWindow)
    (date : Ω → Deposit → ℝ) (dated : ∀ ω ∈ unanimous R.sources event,
      Chronology H (date ω) ∧ ∀ x, date ω x ∈ (window x).dates) :
    (∀ x, (window x).tpq ≤ (window x).taq) ∧
      ∀ a b, H.Pos a b → (window a).tpq < (window b).taq := by
  have pos := (record_mass_and_weight h).1
  have inhabited : (unanimous R.sources event).Nonempty := by
    by_contra he
    rw [Set.not_nonempty_iff_eq_empty.mp he] at pos
    simp at pos
  obtain ⟨ω, hω⟩ := inhabited
  exact (finite_chronology_iff H window).mp ⟨date ω, dated ω hω⟩

end Register

/-- An unsuccessful search divides the required factor by the miss probability.
Coverage and detection are measured conditional on the record under
the presence model. The absence model predicts a miss with certainty. -/
theorem archaeological_miss_mdl_threshold {Ω : Type*} [MeasurableSpace Ω]
    (T F : Measure Ω) [IsProbabilityMeasure T] [IsProbabilityMeasure F]
    {history covered found : Set Ω} (meas : MeasurableSet history)
    (ht : 0 < T.real history) (hf : 0 < F.real history)
    (hc : MeasurableSet covered) (hr : MeasurableSet found) (within : found ⊆ covered)
    (c d : unitInterval) (coverage : T[|history].real covered = c.val)
    (detection : (T[|history][found | covered]).toReal = d.val)
    (incomplete : c.val * d.val < 1) (absentMiss : F[|history].real foundᶜ = 1)
    (k extra : ℕ) :
    let J := history ∩ foundᶜ
    let before := T.real history / F.real history
    let miss := 1 - c.val * d.val
    T.real J / F.real J = before * miss ∧
      (mdl (k + extra) (idealLength (T.real J)) < mdl k (idealLength (F.real J)) ↔
        (2 : ℝ) ^ extra / miss < before) := by
  have : IsProbabilityMeasure T[|history] := cond_isProbabilityMeasure (fun hz => by
    simp [measureReal_def, hz] at ht)
  have missed := miss_likelihood T[|history] hc hr within coverage detection
  have joint (μ : Measure Ω) [IsProbabilityMeasure μ] :
      μ.real (history ∩ foundᶜ) = μ[|history].real foundᶜ * μ.real history := by
    simpa only [measureReal_def, ENNReal.toReal_mul] using
      congrArg ENNReal.toReal (cond_mul_eq_inter meas foundᶜ μ).symm
  have left := (joint T).trans (congrArg (· * T.real history) missed)
  have right : F.real (history ∩ foundᶜ) = F.real history := by rw [joint F, absentMiss, one_mul]
  have remains := sub_pos.mpr incomplete
  have after : T.real (history ∩ foundᶜ) / F.real (history ∩ foundᶜ) =
      (T.real history / F.real history) * (1 - c.val * d.val) := by
    rw [left, right]
    ring
  have posT : 0 < T.real (history ∩ foundᶜ) := left ▸ mul_pos remains ht
  have posF : 0 < F.real (history ∩ foundᶜ) := right ▸ hf
  refine ⟨after, ?_⟩
  rw [exact_bit_penalty_threshold k extra posT posF, after, div_lt_iff₀ remains]

/-- The hurdle rises strictly exactly when the search had a positive chance of
finding the evidence. Zero effective detection preserves the original hurdle. -/
theorem archaeological_miss_hurdle (c d : unitInterval) (extra : ℕ)
    (incomplete : c.val * d.val < 1) :
    let hurdle := (2 : ℝ) ^ extra
    let adjusted := hurdle / (1 - c.val * d.val)
    (hurdle < adjusted ↔ 0 < c.val * d.val) ∧
      (adjusted = hurdle ↔ c.val * d.val = 0) := by
  dsimp only
  have hpos : 0 < (2 : ℝ) ^ extra := by positivity
  rw [lt_div_iff₀ (sub_pos.mpr incomplete), div_eq_iff (sub_pos.mpr incomplete).ne', mul_sub, mul_one]
  constructor
  · simp only [sub_lt_self_iff, mul_pos_iff_of_pos_left hpos]
  · simp [eq_sub_iff_add_eq, hpos.ne']

section Provenance

/-- If one source cannot pay a given bit surcharge, neither can any nonempty
collection of its faithful copies. Eventually the same number of independent
interviews clears that very surcharge, with the same per-source calibration. -/
theorem copying_and_interview_thresholds_all_copies (p : unitInterval) (better : 1 / 2 < p.val)
    (fallible : p.val < 1) (extra : ℕ) (single : p.val / (1 - p.val) ≤ (2 : ℝ) ^ extra) :
    (∀ n : ℕ, 0 < n → ∃ h : 0 < (literaryLaw (unitInterval.symm p) n).real (allAffirm n),
      protocolFactor literaryLaw p n h ≤ (2 : ℝ) ^ extra) ∧
    ∀ᶠ n in atTop, (2 : ℝ) ^ extra < protocolFactor interviewLaw p n (interview_support p fallible n) := by
  refine ⟨?_, (corroboration_growth p better fallible).2.eventually_gt_atTop _⟩
  intro n hn
  obtain ⟨h, once, _⟩ := group_claim_vs_interviews p better fallible hn
  exact ⟨h, once.trans_le single⟩

/-- For sufficiently large panels the two bounds hold at the same panel size. -/
theorem copying_and_interview_thresholds (p : unitInterval) (better : 1 / 2 < p.val)
    (fallible : p.val < 1) (extra : ℕ) (single : p.val / (1 - p.val) ≤ (2 : ℝ) ^ extra) :
    ∀ᶠ n in atTop, ∃ h : 0 < (literaryLaw (unitInterval.symm p) n).real (allAffirm n),
      protocolFactor literaryLaw p n h ≤ (2 : ℝ) ^ extra ∧
        (2 : ℝ) ^ extra < protocolFactor interviewLaw p n (interview_support p fallible n) := by
  obtain ⟨copies, crossing⟩ := copying_and_interview_thresholds_all_copies p better fallible extra single
  filter_upwards [eventually_gt_atTop (0 : ℕ), crossing] with n hn beyond
  obtain ⟨h, bound⟩ := copies n hn
  exact ⟨h, bound, beyond⟩

/-- The distinct carrier sets count the independent, measurable origin reports.
Their count determines both binary outcome probabilities under each law and
the likelihood ratio for unanimity. -/
theorem stemmatic_corroboration {Witness Tip Mark Ω : Type*}
    [DecidableEq Witness] [Fintype Tip] [DecidableEq Tip] [MeasurableSpace Ω]
    {G : RankedDAG Witness} {tip : Tip → Witness} (tree : Stemma G) (resolved : Resolved G tip)
    (err : Mark → ConjunctiveError G) (marks : Finset Mark) (T F : Measure Ω)
    {report : Witness → Set Ω} (indT : iIndepSet report T) (indF : iIndepSet report F)
    (meas : ∀ j ∈ marks.image (fun m => (err m).origin), MeasurableSet (report j))
    {p : ℝ} (advantage : 1 / 2 < p) (fallible : p < 1)
    (sens : ∀ j ∈ marks.image (fun m => (err m).origin), T.real (report j) = p)
    (noise : ∀ j ∈ marks.image (fun m => (err m).origin), F.real (report j) = 1 - p) :
    let record := unanimous marks (fun m => report (err m).origin)
    let carriers := fun m => Finset.univ.filter (fun i => collation tip err m i = true)
    let n := (marks.image carriers).card
    BinaryObservation T record (p ^ n) ∧ BinaryObservation F record ((1 - p) ^ n) ∧
      0 < F.real record ∧ T.real record / F.real record = (p / (1 - p)) ^ n ∧
      (T.real record / F.real record = (p / (1 - p)) ^ marks.card ↔
        Set.InjOn (fun m => (err m).origin) marks) := by
  obtain ⟨obsT, obsF, support, hfactor, _, heq⟩ := observable_factor_by_distinct_sources
    T F indT indF marks (fun m => (err m).origin) meas advantage fallible sens noise
  dsimp only
  rw [show (marks.image (fun m => Finset.univ.filter (fun i => collation tip err m i = true))) =
    (marks.image (fun m => (err m).origin)).image (clade G tip) by
      rw [Finset.image_image]
      exact Finset.image_congr fun m _ => (error_clade tip err m).symm]
  rw [Finset.card_image_of_injective _ (resolved.injective tree)]
  exact ⟨obsT, obsF, support, hfactor, heq⟩

/-- Two completions with opposite attestations agree on contents and use.
Any single scoring function of those observables takes the same value on both. -/
theorem contents_leave_recognition_odds_fixed {Work Agent : Type} (w : Work) (a : Agent)
    (volume : List Work) (usage : Agent → ReadingUse → Finset Work)
    (likelihood : List Work → (Agent → ReadingUse → Finset Work) → ℝ)
    (support : 0 < likelihood volume usage) :
    ∃ yes no : CodexRecord Work Agent,
      yes.contents = volume ∧ no.contents = volume ∧ yes.readings = usage ∧ no.readings = usage ∧
      w ∈ yes.listed a ∧ w ∉ no.listed a ∧
      likelihood yes.contents yes.readings / likelihood no.contents no.readings = 1 := by
  classical
  let fill := (CodexRecord.completions volume usage).symm
  let yes := fill (fun _ => {w})
  let no := fill (fun _ => ∅)
  refine ⟨yes.val, no.val, yes.property.1, no.property.1, yes.property.2, no.property.2,
    Finset.mem_singleton_self _, Finset.notMem_empty _, ?_⟩
  rw [yes.property.1, no.property.1, yes.property.2, no.property.2, div_self support.ne']

/-- Forget the explicit lists while retaining the contents and every recorded use. -/
def contentsAndUse {Work Agent : Type} (record : CodexRecord Work Agent) :=
  (record.contents, record.readings)

/-- Two recognition hypotheses with the same projected law give a unit Bayes
factor for every supported measurable observation of contents and use. -/
theorem recognition_factor_of_equal_observable_laws {Work Agent : Type}
    [MeasurableSpace (CodexRecord Work Agent)]
    [MeasurableSpace (List Work × (Agent → ReadingUse → Finset Work))]
    (T F : Measure (CodexRecord Work Agent)) [IsProbabilityMeasure T] [IsProbabilityMeasure F]
    (project : Measurable (contentsAndUse (Work := Work) (Agent := Agent)))
    (same : T.map contentsAndUse = F.map contentsAndUse)
    {observed : Set (List Work × (Agent → ReadingUse → Finset Work))} (hm : MeasurableSet observed)
    (support : 0 < F.real (contentsAndUse ⁻¹' observed)) :
    T.real (contentsAndUse ⁻¹' observed) / F.real (contentsAndUse ⁻¹' observed) = 1 := by
  have equal := congrArg (fun μ => Measure.real μ observed) same
  rw [map_measureReal_apply project hm, map_measureReal_apply project hm] at equal
  rw [equal, div_self support.ne']

/-- In the linked-marker pedigree law, the same observable is universal descent
with no recovered founder block anywhere in the cohort. -/
def silentAncestryMass (L : Type*) [Fintype L] (r : unitInterval) (g : ℕ) : ℝ :=
  (law r).real {ω | (pedigree L r ω).UniversalAncestor (n := 0) (g + 1) true ∧
    ∀ x, (pedigree L r ω).inheritedBlocks (n := 0) (g + 1) x true = ∅}

/-- At large depths a silent finite panel distinguishes two subunit retention
rates by a factor tending to one. Every fixed positive surcharge eventually loses. -/
theorem silent_ancestry_mdl_limit (L : Type*) [Fintype L] [Nonempty L]
    (r s : unitInterval) (hr : r.val < 1) (hs : s.val < 1) (k extra : ℕ) (paid : 0 < extra) :
    Tendsto (fun g => silentAncestryMass L r g / silentAncestryMass L s g) atTop (𝓝 1) ∧
      ∀ᶠ g in atTop, mdl k (idealLength (silentAncestryMass L s g)) <
        mdl (k + extra) (idealLength (silentAncestryMass L r g)) := by
  have tr : Tendsto (silentAncestryMass L r) atTop (𝓝 1) := universal_ghost_limit L r hr
  have ts : Tendsto (silentAncestryMass L s) atTop (𝓝 1) := universal_ghost_limit L s hs
  have ratio : Tendsto (fun g => silentAncestryMass L r g / silentAncestryMass L s g)
      atTop (𝓝 1) := (tendsto_div_nhds_one_iff_eq₀ tr ts one_ne_zero).2 rfl
  refine ⟨ratio, ?_⟩
  have hurdle : (1 : ℝ) < 2 ^ extra := one_lt_pow₀ (by norm_num) paid.ne'
  filter_upwards [tr.eventually_const_lt zero_lt_one, ts.eventually_const_lt zero_lt_one,
    ratio.eventually_lt_const hurdle] with g pr ps below
  exact (exact_bit_penalty_loss k extra pr ps).2 below

end Provenance

section Forecasts

/-- Both possible outcomes of an observed binary event, under each hypothesis. -/
private def outcomeChance (p : unitInterval) (seen : Bool) : ℝ :=
  if seen then p.val else 1 - p.val

private theorem outcomeChance_nonneg (p : unitInterval) (seen : Bool) :
    0 ≤ outcomeChance p seen := by
  cases seen
  · exact sub_nonneg.mpr p.2.2
  · exact p.2.1

/-- Mixing the two hypothesis laws and retaining both outcomes gives a finite
experiment on which every reporting rule has an unconditional Brier risk. -/
def recordExperiment (q t f : unitInterval) : Experiment Bool where
  mass e := q.val * outcomeChance t e + (1 - q.val) * outcomeChance f e
  hit e := q.val * outcomeChance t e
  hit_nonneg e := mul_nonneg q.2.1 (outcomeChance_nonneg t e)
  hit_le_mass e := le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr q.2.2) (outcomeChance_nonneg f e))
  mass_sum := by
    simp [outcomeChance]
    ring

theorem recordExperiment_fair (q t f : unitInterval) :
    (recordExperiment q t f).mean (recordExperiment q t f).posterior = q.val := by
  rw [Experiment.mean_posterior]
  simp [Experiment.prior, recordExperiment, outcomeChance]
  ring

/-- The supported published report has the costly-disclosure posterior. Across
both outcomes the forecast averages to the prior, and any misreport at publication
incurs strictly higher expected Brier loss. -/
theorem costly_publication_forecasts (q : unitInterval) (t f : Disclosure) (prior : 0 < q.val)
    (support : 0 < f.printed.val) (seen : 0 < publicationMass q t f) :
    let X := recordExperiment q t.printed f.printed
    X.mean X.posterior = q.val ∧
      X.posterior true = (publicationPosterior q t f seen).val ∧
      (1 / 2 < X.posterior true ↔ (1 - q.val) / q.val < factor t.printed f.printed support) ∧
      (1 < factor t.printed f.printed support ↔ f.printed.val < t.printed.val) ∧
      ∀ report : Bool → ℝ, report true ≠ X.posterior true → X.risk X.posterior < X.risk report := by
  let X := recordExperiment q t.printed f.printed
  obtain ⟨shift, majority⟩ := costly_report_threshold q t f prior support seen
  exact ⟨recordExperiment_fair .., rfl, majority, shift, fun report h =>
    (X.posterior_strictly_better_iff report).2 ⟨true, seen, h⟩⟩

end Forecasts

section Weights

variable {Candidate : Type*}

/-- The rival's net advantage across the five criteria other than historical fit. -/
def otherDeficit (E : WorldviewEval Candidate Criterion) (w : Criterion → ℚ)
    (a b : Candidate) : ℚ :=
  ∑ i ∈ Finset.univ.erase historicalEvidenceFit, w i * (E.score b i - E.score a i)

/-- Isolating the historical coordinate gives a homogeneous linear inequality
in all six weights, valid even when the historical scores coincide. -/
theorem historical_margin (E : WorldviewEval Candidate Criterion) (w : Criterion → ℚ)
    (a b : Candidate) :
    E.total w a - E.total w b =
      w historicalEvidenceFit * (E.score a historicalEvidenceFit - E.score b historicalEvidenceFit) -
        otherDeficit E w a b := by
  let term (i : Criterion) := w i * (E.score b i - E.score a i)
  have split := Finset.sum_erase_add Finset.univ term (Finset.mem_univ historicalEvidenceFit)
  have total : ∑ i, term i = E.total w b - E.total w a := by
    simp [term, mul_sub, Finset.sum_sub_distrib, WorldviewEval.total, weightedTotal]
  rw [total] at split
  change otherDeficit E w a b + w historicalEvidenceFit *
    (E.score b historicalEvidenceFit - E.score a historicalEvidenceFit) = _ at split
  linarith only [split]

/-- The closed cone includes boundary ties. The open comparisons single out a
unique winner. Only the positive part of the closed cone certifies Pareto optimality. -/
theorem historical_weight_cones (E : WorldviewEval Candidate Criterion) (w : Criterion → ℚ)
    (a : Candidate) :
    let gain := fun b => w historicalEvidenceFit *
      (E.score a historicalEvidenceFit - E.score b historicalEvidenceFit)
    (E.Maximizes w a ↔ ∀ b, otherDeficit E w a b ≤ gain b) ∧
      (E.UniquelyMaximizes w a ↔ ∀ b, b ≠ a → otherDeficit E w a b < gain b) := by
  dsimp only
  constructor
  · apply forall_congr'
    intro b
    rw [← sub_nonneg, historical_margin, sub_nonneg]
  · apply forall_congr'
    intro b
    apply forall_congr'
    intro _
    rw [← sub_pos, historical_margin, sub_pos]

end Weights

section Selection

variable {Domain Source Outcome Commitment Test Candidate Ω : Type*}
variable [DecidableEq Source] [MeasurableSpace Ω]
variable {R : EvidenceRegister Domain Source Outcome}
local notation "Account" => WorldviewAccount Commitment Test R

/-- Restrict the official six-criterion evaluation to the candidates being compared. -/
def candidateEvaluation (family : Candidate → Account) (cut : unitInterval)
    (consistency moral : Account → ℚ) (repair : Account → Pipeline ℚ) :
    WorldviewEval Candidate Criterion where
  score i := (registeredEval cut consistency moral repair).score (family i)

/-- A difference between two dyadic weight exponents determines their ratio. -/
private theorem relative_coding_prior (k extra : ℕ) :
    codingPrior (k + extra) / codingPrior k = 1 / (2 : ℝ) ^ extra := by
  have nz : (1 / 2 : ℝ) ^ k ≠ 0 := (codingPrior_pos k).ne'
  rw [codingPrior, pow_add, codingPrior, mul_div_cancel_left₀ _ nz]
  simp

/-- A prefix code bounds the total prior mass of the indexed accounts. After
decisive findings, a survivor wins exactly when its evidence factor clears the
code-weight comparison against every other survivor. -/
theorem coded_survivor_preference {n : ℕ} (family : Fin n → Account) (word : Fin n → List Bool)
    (prefixFree : IsPrefixFree (List.ofFn word))
    (prior : ∀ i, (family i).priorWeight = codingPrior (word i).length)
    (observed : Finset Test) (a : Fin n) :
    (∑ i, (family i).priorWeight) ≤ 1 ∧
      (PreferredAmong family observed a ↔ Survives (family a) observed ∧
        ∀ b, b ≠ a → Survives (family b) observed →
          codingPrior (word b).length < codingPrior (word a).length * bayesFactor (family a) (family b)) := by
  refine ⟨by simpa only [prior] using indexed_kraft_inequality prefixFree, ?_⟩
  have comparison (b : Fin n) : Beats (family a) (family b) ↔
      codingPrior (word b).length < codingPrior (word a).length * bayesFactor (family a) (family b) := by
    calc
      _ ↔ posteriorWeight (family b) < posteriorWeight (family a) := beats_iff ..
      _ ↔ 1 < posteriorOdds (family a) (family b) := (one_lt_div (posteriorWeight_pos _)).symm
      _ ↔ _ := by
        rw [posteriorOdds_factorization, prior, prior, div_mul_eq_mul_div, one_lt_div (codingPrior_pos _)]
  simp only [PreferredAmong, comparison]

/-- A realized account comparison induces a binary experiment on whether the
whole register occurred. Its forecast on that event has exactly the engine's odds.
Before observation the martingale identity holds. Brier regret is the expected
squared error over both publication and nonpublication of the record. -/
theorem registered_forecast_odds {A B : Account} {T F : Measure Ω}
    [IsProbabilityMeasure T] [IsProbabilityMeasure F] {event : Source → Set Ω}
    (calT : IndependentRecord A T event) (calF : IndependentRecord B F event) :
    let evidence := unanimous R.sources event
    let prior := A.priorWeight / (A.priorWeight + B.priorWeight)
    ∃ X : Experiment Bool,
      X.mass true = prior * T.real evidence + (1 - prior) * F.real evidence ∧
      X.mass false = prior * T.real evidenceᶜ + (1 - prior) * F.real evidenceᶜ ∧
      X.mean X.posterior = prior ∧
      0 < X.mass true ∧ X.posterior true / (1 - X.posterior true) = posteriorOdds A B ∧
      ∀ forecast : Bool → ℝ, X.risk forecast - X.risk X.posterior =
        X.mean (fun e => (forecast e - X.posterior e) ^ 2) := by
  obtain ⟨pt, wt⟩ := record_mass_and_weight calT
  obtain ⟨pf, wf⟩ := record_mass_and_weight calF
  let s := unanimous R.sources event
  let z := A.priorWeight + B.priorWeight
  have hz : 0 < z := add_pos A.prior_pos B.prior_pos
  let q : unitInterval := ⟨A.priorWeight / z, div_nonneg A.prior_pos.le hz.le,
    (div_le_one hz).2 (le_add_of_nonneg_right B.prior_pos.le)⟩
  let t : unitInterval := ⟨T.real s, pt.le, measureReal_le_one⟩
  let f : unitInterval := ⟨F.real s, pf.le, measureReal_le_one⟩
  let X := recordExperiment q t f
  have complement : 1 - q.val = B.priorWeight / z := by
    change 1 - A.priorWeight / z = _
    field_simp [hz.ne']
    simp [z]
  have mass : X.mass true = (posteriorWeight A + posteriorWeight B) / z := by
    change q.val * T.real s + (1 - q.val) * F.real s = _
    rw [complement, wt, wf]
    change A.priorWeight / z * T.real s + B.priorWeight / z * F.real s = _
    ring
  have both := add_pos (posteriorWeight_pos A) (posteriorWeight_pos B)
  have hit : X.hit true = posteriorWeight A / z := by
    change A.priorWeight / z * T.real s = _
    rw [wt]
    dsimp only [s]
    ring
  have forecast : X.posterior true = posteriorWeight A / (posteriorWeight A + posteriorWeight B) := by
    rw [Experiment.posterior, mass, hit, div_div_div_cancel_right₀ hz.ne']
  have hm : MeasurableSet s := R.sources.measurableSet_biInter calT.measurable
  refine ⟨X, rfl, ?_, recordExperiment_fair q t f, mass ▸ div_pos both hz, ?_, X.risk_regret⟩
  · exact congrArg₂ (fun u v : ℝ => q.val * u + (1 - q.val) * v)
      (probReal_compl_eq_one_sub (μ := T) hm).symm (probReal_compl_eq_one_sub (μ := F) hm).symm
  · rw [forecast, posteriorOdds]
    have rest : 1 - posteriorWeight A / (posteriorWeight A + posteriorWeight B) =
        posteriorWeight B / (posteriorWeight A + posteriorWeight B) := by
      field_simp [both.ne']
      ring
    rw [rest, div_div_div_cancel_right₀ both.ne']

/-- After conditioning on a supported schedule, future posterior beliefs for each
hypothesis are martingales. At arbitrary forecast dates their separate expectations
still recover the current engine odds. Prefix calibration allows dependent sources. -/
theorem conditional_history_martingales {A B : Account} (S : Schedule R)
    (μ : Measure Ω) [IsProbabilityMeasure μ] (interpret : Source → Outcome → Set Ω)
    {H K : Set Ω} (ha : Realizes S μ interpret H A) (hb : Realizes S μ interpret K B)
    {n : ℕ} (ℱ : Filtration (Fin (n + 1)) ‹MeasurableSpace Ω›) :
    let J := DDF.Foundations.ProbabilityAndBayesianInference.jointEvidence (S.items.map (R.event interpret))
    let ν := μ[|J]
    Martingale (beliefProcess ν ℱ H) ℱ ν ∧ Martingale (beliefProcess ν ℱ K) ℱ ν ∧
      ∀ i j, (∫ ω, beliefProcess ν ℱ H i ω ∂ν) / (∫ ω, beliefProcess ν ℱ K j ω ∂ν) =
        posteriorOdds A B := by
  let J := DDF.Foundations.ProbabilityAndBayesianInference.jointEvidence (S.items.map (R.event interpret))
  let ν := μ[|J]
  have : IsProbabilityMeasure ν := cond_isProbabilityMeasure
    (measure_pos_of_superset Set.inter_subset_right ha.joint_pos).ne'
  obtain ⟨left, leftMean⟩ := finite_horizon_beliefs ν ℱ H ha.measurableH
  obtain ⟨right, rightMean⟩ := finite_horizon_beliefs ν ℱ K hb.measurableH
  refine ⟨left, right, fun i j => ?_⟩
  change (∫ ω, beliefProcess ν ℱ H i ω ∂ν) / (∫ ω, beliefProcess ν ℱ K j ω ∂ν) = _
  rw [leftMean, rightMean]
  exact (posteriorOdds_eq_conditional_odds S μ interpret ha hb).symm

/-- For a pair of accounts sharing a source register, independent calibration
identifies the actual record Bayes factor. A positive shift needs a factor above
one. For the stipulated dyadic priors, overtaking the rival needs a factor above
the bit surcharge. The same cutoff controls MDL, including equality. Within the
supplied candidate family and rubrics, a unique weighted maximizer requires the
fitted-source gain to clear every rival's other-criteria deficit. To compare
eligible accounts after decisive findings, index the family by the survivors. -/
theorem DisciplinedHistoricalWorldviewTheorem
    (family : Candidate → Account) (a b : Candidate) {T F : Measure Ω}
    [IsProbabilityMeasure T] [IsProbabilityMeasure F] {event : Source → Set Ω}
    (calT : IndependentRecord (family a) T event) (calF : IndependentRecord (family b) F event)
    (k extra : ℕ) (codeA : (family a).priorWeight = codingPrior (k + extra))
    (codeB : (family b).priorWeight = codingPrior k)
    (cut : unitInterval) (consistency moral : Account → ℚ) (repair : Account → Pipeline ℚ)
    (w : Criterion → ℚ) (positive : PositiveWeights w) :
    let evidence := unanimous R.sources event
    let lr := T.real evidence / F.real evidence
    let E := candidateEvaluation family cut consistency moral repair
    let fit := fun c => ((fittedSources cut (family c)).card : ℚ)
    let gain := fun c => w historicalEvidenceFit * (fit a - fit c)
    (∀ i ∈ R.sources, unanimous ({R with citations := i :: R.citations}).sources event = evidence) ∧
      lr = ∏ i ∈ R.sources, likelihoodRatio (family a) (family b) i ∧
      posteriorOdds (family a) (family b) = lr / 2 ^ extra ∧
      ((family a).priorWeight / (family b).priorWeight < posteriorOdds (family a) (family b) ↔
        1 < lr) ∧
      (Beats (family a) (family b) ↔ (2 : ℝ) ^ extra < lr) ∧
      (mdl (k + extra) (idealLength (T.real evidence)) < mdl k (idealLength (F.real evidence)) ↔
        (2 : ℝ) ^ extra < lr) ∧
      (mdl (k + extra) (idealLength (T.real evidence)) = mdl k (idealLength (F.real evidence)) ↔
        lr = (2 : ℝ) ^ extra) ∧
      (Beats (family a) (family b) ∧ E.UniquelyMaximizes w a ↔
        (2 : ℝ) ^ extra < lr ∧ ∀ c, c ≠ a → otherDeficit E w a c < gain c) ∧
      ((∀ c, otherDeficit E w a c ≤ gain c) → E.IsParetoOptimal a) := by
  let A := family a
  let B := family b
  let evidence := unanimous R.sources event
  let lr := T.real evidence / F.real evidence
  let E := candidateEvaluation family cut consistency moral repair
  obtain ⟨pt, _⟩ := record_mass_and_weight calT
  obtain ⟨pf, _⟩ := record_mass_and_weight calF
  have joint := (independent_register_factor T F calT.independent calF.independent Finset.univ
    (fun i _ => (calF.calibrated i.val i.property) ▸ (B.likelihood i.val).property.1)).choose_spec
  have factorization : lr = bayesFactor A B := by
    change T.real (unanimous R.sources event) / F.real (unanimous R.sources event) = _
    rw [unanimous_subtype R.sources event]
    refine joint.trans ((Finset.prod_coe_sort R.sources (fun i => T.real (event i) / F.real (event i))).trans ?_)
    apply Finset.prod_congr rfl
    intro i hi
    exact congrArg₂ (· / ·) (calT.calibrated i hi) (calF.calibrated i hi)
  have prior : A.priorWeight / B.priorWeight = 1 / (2 : ℝ) ^ extra := by
    rw [codeA, codeB, relative_coding_prior]
  have odds : posteriorOdds A B = lr / 2 ^ extra := by
    rw [posteriorOdds_factorization, ← factorization, prior]
    ring
  have hurdle : 0 < (2 : ℝ) ^ extra := by positivity
  have wins : Beats A B ↔ (2 : ℝ) ^ extra < lr := by
    calc
      Beats A B ↔ posteriorWeight B < posteriorWeight A := beats_iff A B
      _ ↔ 1 < posteriorOdds A B := (one_lt_div (posteriorWeight_pos B)).symm
      _ ↔ _ := by rw [odds, one_lt_div hurdle]
  obtain ⟨weak, strict⟩ := historical_weight_cones E w a
  refine ⟨fun _ hi => recitation_preserves_record event hi, factorization, odds, ?_, wins,
    exact_bit_penalty_threshold k extra pt pf, exact_bit_penalty_tie k extra pt pf,
    and_congr wins strict, fun h => E.isParetoOptimal_of_maximizes positive (weak.mpr h)⟩
  change A.priorWeight / B.priorWeight < posteriorOdds A B ↔ 1 < lr
  rw [prior, odds, div_lt_div_iff_of_pos_right hurdle]

end Selection

#print axioms unanimous_subtype
#print axioms IndependentRecord.measurable
#print axioms IndependentRecord.calibrated
#print axioms IndependentRecord.forecast_sum
#print axioms IndependentRecord.of_binary
#print axioms record_mass_and_weight
#print axioms recitation_preserves_record
#print axioms supported_record_requires_chronology
#print axioms archaeological_miss_mdl_threshold
#print axioms archaeological_miss_hurdle
#print axioms copying_and_interview_thresholds_all_copies
#print axioms copying_and_interview_thresholds
#print axioms stemmatic_corroboration
#print axioms contents_leave_recognition_odds_fixed
#print axioms recognition_factor_of_equal_observable_laws
#print axioms silent_ancestry_mdl_limit
#print axioms outcomeChance_nonneg
#print axioms recordExperiment_fair
#print axioms costly_publication_forecasts
#print axioms historical_margin
#print axioms historical_weight_cones
#print axioms relative_coding_prior
#print axioms coded_survivor_preference
#print axioms registered_forecast_odds
#print axioms conditional_history_martingales
#print axioms DisciplinedHistoricalWorldviewTheorem

end

end DDF.UnifiedReality.CrossLayerSpine.HistoryTestimonyAndWorldviewSelection
