import DDF.Foundations.ProbabilityAndBayesianInference
import DDF.Foundations.InformationAndCoding
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Probability.UniformOn

/-!
# Comparing accounts of a shared body of evidence

A register stores each observed outcome under its canonical observation key. All rivals
apply their forecasts to that same record, including mandatory adverse observations.
A schedule orders the observations. When its likelihoods are conditional on the successive
prefixes of one joint model, the computed odds equal the conditional odds in that model.

Posterior shares normalize weights within the stated pool. Decisive findings determine
eligibility separately from the finite likelihoods assigned to the scored observations.
-/

namespace DDF.Reality.WorldviewComparisonEngine

export DDF.Foundations.ProbabilityAndBayesianInference (Likelihood)
open DDF.Foundations.ProbabilityAndBayesianInference
open DDF.Foundations.InformationAndCoding (IsProbabilityOn SupportIncluded klDivergence
  klDivergence_nonneg klDivergence_eq_zero_iff)
open MeasureTheory ProbabilityTheory
open scoped BigOperators

noncomputable section

/-- Sources are canonical observation keys. Citations of the same observation must resolve
to the same key, including when the observation appears in several documents. Distinct
observations from one document may have distinct keys. The recorded value fixes what
counts as success for every rival. Establishing the identity of observations is an input
to the register. -/
structure EvidenceRegister (Domain Source Outcome : Type*) where
  domain : Source → Domain
  observed : Source → Outcome
  citations : List Source
  adverse : Finset Source

variable {Domain Source Outcome Commitment Test : Type*} [DecidableEq Source]

def EvidenceRegister.sources (R : EvidenceRegister Domain Source Outcome) : Finset Source :=
  R.citations.toFinset ∪ R.adverse

theorem adverse_included (R : EvidenceRegister Domain Source Outcome) : R.adverse ⊆ R.sources :=
  Finset.subset_union_right

theorem recitation_preserves_sources (R : EvidenceRegister Domain Source Outcome) {e : Source}
    (h : e ∈ R.sources) : ({R with citations := e :: R.citations}).sources = R.sources := by
  ext i
  simp only [EvidenceRegister.sources, List.toFinset_cons, Finset.mem_union,
    Finset.mem_insert] at *
  grind

/-- Resolve references, including mandatory adverse references, before deduplicating. -/
def EvidenceRegister.fromCitations {Ref : Type*} (key : Ref → Source) (domain : Source → Domain)
    (observed : Source → Outcome) (cited mandatory : List Ref) : EvidenceRegister Domain Source Outcome :=
  ⟨domain, observed, cited.map key, (mandatory.map key).toFinset⟩

theorem alias_preserves_sources {Ref : Type*} (key : Ref → Source) (domain : Source → Domain)
    (observed : Source → Outcome) (cited mandatory : List Ref) {r s : Ref}
    (same : key r = key s) (known : r ∈ cited ∨ r ∈ mandatory) :
    (EvidenceRegister.fromCitations key domain observed (s :: cited) mandatory).sources =
      (EvidenceRegister.fromCitations key domain observed cited mandatory).sources := by
  apply recitation_preserves_sources (EvidenceRegister.fromCitations key domain observed cited mandatory)
    (e := key s)
  rw [← same]
  rcases known with h | h
  · exact Finset.mem_union_left _ (List.mem_toFinset.mpr (List.mem_map_of_mem h))
  · exact Finset.mem_union_right _ (List.mem_toFinset.mpr (List.mem_map_of_mem h))

/-- Commitments, claimed explanatory scope and potential decisive observations are inspectable.
The register indexes the account by the actual outcomes used in every comparison.
The prior is an unnormalized positive simplicity weight. -/
structure WorldviewAccount (Commitment Test : Type*) {Domain Source Outcome : Type*}
    (register : EvidenceRegister Domain Source Outcome) where
  ontology : Finset Commitment
  priorWeight : ℝ
  prior_pos : 0 < priorWeight
  coverage : Finset Domain
  falsifiers : Finset Test
  forecast : Source → Outcome → Likelihood

variable {R : EvidenceRegister Domain Source Outcome}
local notation "Account" => WorldviewAccount Commitment Test R

def WorldviewAccount.likelihood (A : Account) (e : Source) : Likelihood :=
  A.forecast e (R.observed e)

def Survives (A : Account) (observed : Finset Test) : Prop := Disjoint observed A.falsifiers

omit [DecidableEq Source] in
theorem falsifier_excludes (A : Account) {observed : Finset Test} {t : Test}
    (seen : t ∈ observed) (decisive : t ∈ A.falsifiers) : ¬ Survives A observed :=
  fun h => Finset.disjoint_left.mp h seen decisive

/-- Unnormalized posterior mass for the entire common record, including adverse sources. -/
def posteriorWeight (A : Account) : ℝ :=
  oddsOn A.priorWeight R.sources fun e => (A.likelihood e).val

theorem posteriorWeight_pos (A : Account) : 0 < posteriorWeight A :=
  mul_pos A.prior_pos (Finset.prod_pos fun e _ => (A.likelihood e).property.1)

def likelihoodRatio (A B : Account) (e : Source) : ℝ :=
  BayesFactor (A.likelihood e).val (B.likelihood e).val (A.likelihood e).property.1.le (B.likelihood e).property.1

omit [DecidableEq Source] in
theorem likelihoodRatio_pos (A B : Account) (e : Source) : 0 < likelihoodRatio A B e :=
  div_pos (A.likelihood e).property.1 (B.likelihood e).property.1

def bayesFactor (A B : Account) : ℝ := ∏ e ∈ R.sources, likelihoodRatio A B e

def posteriorOdds (A B : Account) : ℝ := posteriorWeight A / posteriorWeight B

def logPosteriorOdds (A B : Account) : ℝ := Real.log (posteriorOdds A B)

def logPriorOdds (A B : Account) : ℝ := Real.log (A.priorWeight / B.priorWeight)

def logLR (A B : Account) (e : Source) : ℝ := LLR ⟨likelihoodRatio A B e, likelihoodRatio_pos A B e⟩

theorem posteriorOdds_factorization (A B : Account) :
    posteriorOdds A B = A.priorWeight / B.priorWeight * bayesFactor A B := by
  simp only [posteriorOdds, posteriorWeight, oddsOn, bayesFactor, likelihoodRatio, BayesFactor, Finset.prod_div_distrib]
  ring

/-- A schedule enumerates every registered observation exactly once. -/
structure Schedule (R : EvidenceRegister Domain Source Outcome) [DecidableEq Source] where
  items : List Source
  nodup : items.Nodup
  complete : items.toFinset = R.sources

def EvidenceRegister.schedule (R : EvidenceRegister Domain Source Outcome) : Schedule R :=
  ⟨R.sources.toList, R.sources.nodup_toList, R.sources.toList_toFinset⟩

theorem posteriorOdds_eq_kernel (A B : Account) (S : Schedule R) :
    posteriorOdds A B = PosteriorOdds (A.priorWeight / B.priorWeight)
      (S.items.map (likelihoodRatio A B)) := by
  rw [posteriorOdds_factorization]
  exact oddsOn_eq_posteriorOdds _ _ S.nodup S.complete

theorem logPosteriorOdds_decomposition (A B : Account) :
    logPosteriorOdds A B = logPriorOdds A B + ∑ e ∈ R.sources, logLR A B e := by
  rw [logPosteriorOdds, posteriorOdds_eq_kernel A B R.schedule,
    log_posteriorOdds (div_pos A.prior_pos B.prior_pos)
      (List.forall_mem_map.mpr fun e _ => likelihoodRatio_pos A B e),
    ← R.schedule.complete, List.sum_toFinset _ R.schedule.nodup, List.map_map]
  rfl

section JointModel

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Interpret the actual recorded outcome at each key as an event in one common space. -/
def EvidenceRegister.event (R : EvidenceRegister Domain Source Outcome)
    (interpret : Source → Outcome → Set Ω) (e : Source) : Set Ω := interpret e (R.observed e)

/-- Match each likelihood to the conditional probability given the hypothesis and the
preceding outcomes. This permits dependence between distinct observations. -/
def FitsSteps (μ : Measure Ω) (E : Source → Set Ω) (A : Account) :
    Set Ω → List Source → Prop
  | _, [] => True
  | H, e :: es => (A.likelihood e).val = (μ[E e | H]).toReal ∧ FitsSteps μ E A (H ∩ E e) es

/-- A joint probability model realizing one account along a complete evidence schedule. -/
structure Realizes (S : Schedule R) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (interpret : Source → Outcome → Set Ω) (H : Set Ω) (A : Account) : Prop where
  measurableH : MeasurableSet H
  measurableE : ∀ e ∈ S.items, MeasurableSet (R.event interpret e)
  joint_pos : μ (H ∩ jointEvidence (S.items.map (R.event interpret))) ≠ 0
  prior_eq : A.priorWeight = (μ H).toReal
  steps : FitsSteps μ (R.event interpret) A H S.items

omit [DecidableEq Source] in
private theorem ratios_eq_sequential (μ : Measure Ω) [IsFiniteMeasure μ]
    (E : Source → Set Ω) (A B : Account) (es : List Source) {H K : Set Ω}
    (h : SupportedHistory μ H K (es.map E)) (ha : FitsSteps μ E A H es) (hb : FitsSteps μ E B K es) :
    es.map (likelihoodRatio A B) = (sequentialBayesFactors μ (es.map E) h).map Subtype.val := by
  induction es generalizing H K with
  | nil => rfl
  | cons e es ih =>
    refine List.cons_eq_cons.mpr ⟨?_, ih h.tail ha.2 hb.2⟩
    change (A.likelihood e).val / (B.likelihood e).val = (μ[E e | H]).toReal / (μ[E e | K]).toReal
    rw [ha.1, hb.1]

private theorem supported_realizations (S : Schedule R) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (interpret : Source → Outcome → Set Ω) {H K : Set Ω} {A B : Account}
    (ha : Realizes S μ interpret H A) (hb : Realizes S μ interpret K B) :
    SupportedHistory μ H K (S.items.map (R.event interpret)) :=
  ⟨ha.measurableH, hb.measurableH, List.forall_mem_map.mpr ha.measurableE, ha.joint_pos, hb.joint_pos⟩

/-- The finite register computes actual conditional odds when both forecasts are
realized on the same measure, interpretation of outcomes and prefix order. -/
theorem posteriorOdds_eq_conditional_odds (S : Schedule R) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (interpret : Source → Outcome → Set Ω) {H K : Set Ω} {A B : Account}
    (ha : Realizes S μ interpret H A) (hb : Realizes S μ interpret K B) :
    posteriorOdds A B =
      (μ[H | jointEvidence (S.items.map (R.event interpret))]).toReal /
      (μ[K | jointEvidence (S.items.map (R.event interpret))]).toReal := by
  have h := supported_realizations S μ interpret ha hb
  rw [posteriorOdds_eq_kernel A B S, ha.prior_eq, hb.prior_eq,
    ratios_eq_sequential μ _ A B _ h ha.steps hb.steps, sequentialBayesFactors_eq_conditional_odds]

/-- Assimilating the entire observed record twice yields the same hypothesis odds. -/
theorem posteriorOdds_after_reconditioning (S : Schedule R) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (interpret : Source → Outcome → Set Ω) {H K : Set Ω} {A B : Account}
    (ha : Realizes S μ interpret H A) (hb : Realizes S μ interpret K B) :
    let J := jointEvidence (S.items.map (R.event interpret))
    (μ[|J][|J] H).toReal / (μ[|J][|J] K).toReal = posteriorOdds A B := by
  dsimp only
  have hm (es : List (Set Ω)) (meas : ∀ E ∈ es, MeasurableSet E) : MeasurableSet (jointEvidence es) := by
    induction es with
    | nil => exact MeasurableSet.univ
    | cons e es ih => exact (meas e (.head _)).inter (ih (fun E h => meas E (.tail _ h)))
  rw [cond_idempotent μ (hm _ (List.forall_mem_map.mpr ha.measurableE)),
    posteriorOdds_eq_conditional_odds S μ interpret ha hb]

/-- Reordering or repeating the same observed events preserves the odds when the new
prefix conditionals are computed from the joint model. This also covers reference aliases. -/
theorem posteriorOdds_of_recited_events (S : Schedule R) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (interpret : Source → Outcome → Set Ω) {H K : Set Ω} {A B : Account}
    (ha : Realizes S μ interpret H A) (hb : Realizes S μ interpret K B)
    (history : List (Set Ω)) (same : ∀ E, E ∈ S.items.map (R.event interpret) ↔ E ∈ history) :
    ∃ h : SupportedHistory μ H K history, posteriorOdds A B =
      PosteriorOdds (A.priorWeight / B.priorWeight) ((sequentialBayesFactors μ history h).map Subtype.val) := by
  have h := supported_realizations S μ interpret ha hb
  obtain ⟨h', eqn⟩ := posteriorOdds_of_same_events μ _ history h same
  refine ⟨h', ?_⟩
  rw [posteriorOdds_eq_kernel A B S, ha.prior_eq, hb.prior_eq,
    ratios_eq_sequential μ _ A B _ h ha.steps hb.steps, eqn]

end JointModel

/-- Changing both accounts on the same record changes log odds by at most the sum of
the bounds on the prior log ratio and the registered log likelihood ratios. -/
theorem logOdds_revision_bound (A B A' B' : Account) {priorRadius : ℝ} {radius : Source → ℝ}
    (hp : |logPriorOdds A' B' - logPriorOdds A B| ≤ priorRadius)
    (hs : ∀ e ∈ R.sources, |logLR A' B' e - logLR A B e| ≤ radius e) :
    |logPosteriorOdds A' B' - logPosteriorOdds A B| ≤ priorRadius + ∑ e ∈ R.sources, radius e := by
  let S := R.schedule
  let priorShift := logPriorOdds A' B' - logPriorOdds A B
  let shift := fun e => logLR A' B' e - logLR A B e
  have scale {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : x * Real.exp (Real.log y - Real.log x) = y := by
    rw [Real.exp_sub, Real.exp_log hx, Real.exp_log hy]
    field_simp
  have prior : A.priorWeight / B.priorWeight * Real.exp priorShift = A'.priorWeight / B'.priorWeight :=
    scale (div_pos A.prior_pos B.prior_pos) (div_pos A'.prior_pos B'.prior_pos)
  have factor (e) : likelihoodRatio A B e * Real.exp (shift e) = likelihoodRatio A' B' e :=
    scale (likelihoodRatio_pos A B e) (likelihoodRatio_pos A' B' e)
  have base := posteriorOdds_eq_kernel A B S
  have basePos : 0 < posteriorOdds A B := div_pos (posteriorWeight_pos A) (posteriorWeight_pos B)
  rw [base] at basePos
  have h := abs_log_posteriorOdds_change_le (evidence := S.items) (factor := likelihoodRatio A B)
    (priorShift := priorShift) (shift := shift) basePos hp (fun e he => hs e (S.complete ▸ List.mem_toFinset.mpr he))
  rw [perturbedPosteriorOdds, prior] at h
  simp only [factor, ← posteriorOdds_eq_kernel] at h
  simpa only [← S.complete, List.sum_toFinset _ S.nodup, logPosteriorOdds] using h

theorem logPosteriorOdds_eq_difference (A B : Account) :
    logPosteriorOdds A B = Real.log (posteriorWeight A) - Real.log (posteriorWeight B) :=
  Real.log_div (posteriorWeight_pos A).ne' (posteriorWeight_pos B).ne'

/-- Regrouping the same sources by their evidence domains preserves their total contribution. -/
theorem logPosteriorOdds_by_domain [DecidableEq Domain] (A B : Account) :
    logPosteriorOdds A B = logPriorOdds A B + ∑ d ∈ R.sources.image R.domain,
      ∑ e ∈ R.sources with R.domain e = d, logLR A B e := by
  rw [logPosteriorOdds_decomposition, Finset.sum_fiberwise_of_maps_to
    (fun e (he : e ∈ R.sources) => Finset.mem_image_of_mem R.domain he)]

theorem logPosteriorOdds_compose (A B C : Account) :
    logPosteriorOdds A B + logPosteriorOdds B C = logPosteriorOdds A C := by
  simp only [logPosteriorOdds_eq_difference]
  ring

/-- Normalization over any nonempty finite collection preserves its internal odds. -/
def posteriorShare {ι : Type*} [DecidableEq ι] (pool : Finset ι) (accounts : ι → Account) (i : ι) : ℝ :=
  if i ∈ pool then posteriorWeight (accounts i) / ∑ j ∈ pool, posteriorWeight (accounts j) else 0

theorem posteriorShare_sum {ι : Type*} [DecidableEq ι] (pool : Finset ι) (accounts : ι → Account)
    (h : pool.Nonempty) : ∑ i ∈ pool, posteriorShare pool accounts i = 1 := by
  have hp := Finset.sum_pos (fun i (_ : i ∈ pool) => posteriorWeight_pos (accounts i)) h
  calc
    _ = ∑ i ∈ pool, posteriorWeight (accounts i) / ∑ j ∈ pool, posteriorWeight (accounts j) :=
      Finset.sum_congr rfl fun i hi => ite_eq_left hi
    _ = 1 := by simp [div_eq_mul_inv, ← Finset.sum_mul, hp.ne']

theorem posteriorShare_odds {ι : Type*} [DecidableEq ι] (pool : Finset ι) (accounts : ι → Account)
    {i j : ι} (hi : i ∈ pool) (hj : j ∈ pool) :
    posteriorShare pool accounts i / posteriorShare pool accounts j =
      posteriorOdds (accounts i) (accounts j) := by
  have hp := Finset.sum_pos (fun k (_ : k ∈ pool) => posteriorWeight_pos (accounts k)) ⟨i, hi⟩
  simp [posteriorShare, hi, hj, posteriorOdds, div_div_div_cancel_right₀ hp.ne']

def Dominates (A B : Account) : Prop := 0 ≤ logPosteriorOdds A B

def Beats (A B : Account) : Prop := 0 < logPosteriorOdds A B

/-- A strict lead larger than the total uncertainty survives a simultaneous revision. -/
theorem beats_of_bounded_revision (A B A' B' : Account) {priorRadius : ℝ} {radius : Source → ℝ}
    (hp : |logPriorOdds A' B' - logPriorOdds A B| ≤ priorRadius)
    (hs : ∀ e ∈ R.sources, |logLR A' B' e - logLR A B e| ≤ radius e)
    (lead : priorRadius + ∑ e ∈ R.sources, radius e < logPosteriorOdds A B) : Beats A' B' := by
  have lower := (abs_le.mp (logOdds_revision_bound A B A' B' hp hs)).1
  unfold Beats
  linarith

theorem dominates_iff (A B : Account) : Dominates A B ↔ posteriorWeight B ≤ posteriorWeight A := by
  rw [Dominates, logPosteriorOdds_eq_difference, sub_nonneg,
    Real.log_le_log_iff (posteriorWeight_pos B) (posteriorWeight_pos A)]

theorem beats_iff (A B : Account) : Beats A B ↔ posteriorWeight B < posteriorWeight A := by
  rw [Beats, logPosteriorOdds_eq_difference, sub_pos,
    Real.log_lt_log_iff (posteriorWeight_pos B) (posteriorWeight_pos A)]

theorem dominates_trans {A B C : Account} (h : Dominates A B) (k : Dominates B C) : Dominates A C :=
  (dominates_iff ..).2 (((dominates_iff ..).1 k).trans ((dominates_iff ..).1 h))

theorem beats_trans {A B C : Account} (h : Beats A B) (k : Beats B C) : Beats A C :=
  (beats_iff ..).2 (((beats_iff ..).1 k).trans ((beats_iff ..).1 h))

theorem beats_of_chain {A B : Account} (h : Relation.TransGen Beats A B) : Beats A B := by
  induction h with
  | single h => exact h
  | tail _ h ih => exact beats_trans ih h

theorem beats_asymm {A B : Account} (h : Beats A B) : ¬ Beats B A :=
  fun k => (not_lt_of_ge ((beats_iff ..).1 h).le) ((beats_iff ..).1 k)

/-- The attained posterior masses have the inherited real linear order. Equal standings
identify precisely those accounts tied on this record. They can have different ontologies. -/
abbrev Standing (Commitment Test : Type*) {Domain Source Outcome : Type*} [DecidableEq Source]
    (R : EvidenceRegister Domain Source Outcome) := ↥(Set.range (posteriorWeight (Commitment := Commitment)
      (Test := Test) (R := R)))

def standing (A : Account) : Standing Commitment Test R := ⟨posteriorWeight A, A, rfl⟩

theorem dominates_antisymm (A B : Account) :
    Dominates A B ∧ Dominates B A ↔ standing A = standing B := by
  rw [dominates_iff, dominates_iff, Subtype.ext_iff]
  exact ⟨fun ⟨h, k⟩ => le_antisymm k h, fun h => ⟨h.ge, h.le⟩⟩

theorem posteriorOdds_self (A : Account) : posteriorOdds A A = 1 :=
  div_self (posteriorWeight_pos A).ne'

theorem beats_irrefl (A : Account) : ¬ Beats A A := by
  rw [beats_iff]
  exact lt_irrefl _

/-- A second citation of a source already in the register has a unit incremental Bayes factor. -/
theorem recitation_log_shift (A B : Account) {e : Source} (h : e ∈ R.sources) :
    (∑ i ∈ ({R with citations := e :: R.citations}).sources, logLR A B i) -
      (∑ i ∈ R.sources, logLR A B i) = Real.log 1 := by
  rw [recitation_preserves_sources R h, sub_self, Real.log_one]

/-- The indifference threshold for the log likelihood ratio of one contested source. -/
def flipBoundary (A B : Account) (e : Source) : ℝ :=
  -(logPriorOdds A B + ∑ i ∈ R.sources.erase e, logLR A B i)

theorem logPosteriorOdds_at_boundary (A B : Account) {e : Source} (he : e ∈ R.sources) :
    logPosteriorOdds A B = logLR A B e - flipBoundary A B e := by
  rw [logPosteriorOdds_decomposition, ← R.sources.sum_erase_add _ he]
  simp only [flipBoundary]
  ring

/-- The diagnostic score with one item removed exceeds the full score precisely for an adverse ratio. -/
theorem omission_inflates_iff (A B : Account) {e : Source} (he : e ∈ R.sources) :
    logPosteriorOdds A B < -flipBoundary A B e ↔ likelihoodRatio A B e < 1 := by
  rw [logPosteriorOdds_at_boundary A B he, ← Real.log_neg_iff (likelihoodRatio_pos A B e)]
  change logLR A B e - flipBoundary A B e < -flipBoundary A B e ↔ logLR A B e < 0
  constructor <;> intro h <;> linarith

/-- A proposed refinement can introduce any finite family of conditional factors.
It preserves exact log odds precisely when their product recovers the original source ratio. -/
theorem partition_conserves_iff (A B : Account) {e : Source} (he : e ∈ R.sources)
    {ι : Type*} (parts : Finset ι) (factor : ι → ℝ) (hp : ∀ i ∈ parts, 0 < factor i) :
    (∑ i ∈ parts, Real.log (factor i)) - flipBoundary A B e = logPosteriorOdds A B ↔
      (∏ i ∈ parts, factor i) = likelihoodRatio A B e := by
  rw [logPosteriorOdds_at_boundary A B he, sub_left_inj, ← Real.log_prod fun i hi => (hp i hi).ne']
  exact ⟨fun h => Real.log_injOn_pos (Finset.prod_pos hp) (likelihoodRatio_pos A B e) h,
    fun h => congrArg Real.log h⟩

/-- For nested events the residual conditional likelihood is again a probability. -/
def conditionalLikelihood (joint first : Likelihood) (nested : joint.val ≤ first.val) : Likelihood :=
  ⟨joint.val / first.val, div_pos joint.property.1 first.property.1, (div_le_one first.property.1).2 nested⟩

theorem conditional_split_conserves (A B : Account) {e : Source} (he : e ∈ R.sources)
    (firstA firstB : Likelihood) (ha : (A.likelihood e).val ≤ firstA.val)
    (hb : (B.likelihood e).val ≤ firstB.val) :
    Real.log (firstA.val / firstB.val) +
      Real.log ((conditionalLikelihood (A.likelihood e) firstA ha).val /
        (conditionalLikelihood (B.likelihood e) firstB hb).val) - flipBoundary A B e = logPosteriorOdds A B := by
  rw [logPosteriorOdds_at_boundary A B he, sub_left_inj, ← Real.log_mul
    (div_pos firstA.property.1 firstB.property.1).ne' (div_pos (conditionalLikelihood (A.likelihood e) firstA ha).property.1
      (conditionalLikelihood (B.likelihood e) firstB hb).property.1).ne']
  unfold logLR
  congr 1
  change firstA.val / firstB.val * ((A.likelihood e).val / firstA.val /
    ((B.likelihood e).val / firstB.val)) = (A.likelihood e).val / (B.likelihood e).val
  field_simp [firstA.property.1.ne', firstB.property.1.ne', (B.likelihood e).property.1.ne']

/-- The erroneous log odds obtained by treating another copy as fresh evidence. -/
def duplicatedLogOdds (A B : Account) (e : Source) (_registered : e ∈ R.sources) : ℝ :=
  Real.log (posteriorOdds A B * likelihoodRatio A B e)

theorem duplication_shift (A B : Account) {e : Source} (he : e ∈ R.sources) :
    duplicatedLogOdds A B e he - logPosteriorOdds A B = logLR A B e := by
  rw [duplicatedLogOdds, posteriorOdds, Real.log_mul (div_pos (posteriorWeight_pos A) (posteriorWeight_pos B)).ne'
    (likelihoodRatio_pos A B e).ne']
  simp [logPosteriorOdds, posteriorOdds, logLR, LLR]

theorem duplication_bias (A B : Account) {e : Source} (he : e ∈ R.sources) :
    (duplicatedLogOdds A B e he > logPosteriorOdds A B ↔ 1 < likelihoodRatio A B e) ∧
    (duplicatedLogOdds A B e he < logPosteriorOdds A B ↔ likelihoodRatio A B e < 1) ∧
    (duplicatedLogOdds A B e he = logPosteriorOdds A B ↔ likelihoodRatio A B e = 1) := by
  have h := duplication_shift A B he
  have hp := likelihoodRatio_pos A B e
  change _ = Real.log (likelihoodRatio A B e) at h
  refine ⟨?_, ?_, ?_⟩
  · rw [← Real.log_pos_iff hp.le, ← h, sub_pos]
  · rw [← Real.log_neg_iff hp, ← h, sub_neg]
  · rw [← sub_eq_zero, h]
    exact ⟨fun hz => Real.log_injOn_pos hp (show (0 : ℝ) < 1 by norm_num) (hz.trans Real.log_one.symm),
      fun hunit => by rw [hunit, Real.log_one]⟩

/-- Reporting a competitive band leaves both endpoints inclusive. Zero width gives an exact tie. -/
theorem flip_regions (A B : Account) {e : Source} (he : e ∈ R.sources) {ε : ℝ} (_hε : 0 ≤ ε) :
    (ε < logPosteriorOdds A B ↔ flipBoundary A B e + ε < logLR A B e) ∧
    (|logPosteriorOdds A B| ≤ ε ↔
      flipBoundary A B e - ε ≤ logLR A B e ∧ logLR A B e ≤ flipBoundary A B e + ε) ∧
    (logPosteriorOdds A B < -ε ↔ logLR A B e < flipBoundary A B e - ε) := by
  rw [logPosteriorOdds_at_boundary A B he, abs_le]
  constructor
  · constructor <;> intro h <;> linarith
  constructor
  · constructor <;> rintro ⟨h, k⟩ <;> constructor <;> linarith
  · constructor <;> intro h <;> linarith

theorem exact_flip (A B : Account) {e : Source} (he : e ∈ R.sources) :
    (Beats A B ↔ flipBoundary A B e < logLR A B e) ∧
    (standing A = standing B ↔ logLR A B e = flipBoundary A B e) ∧
    (Beats B A ↔ logLR A B e < flipBoundary A B e) := by
  have hab := logPosteriorOdds_at_boundary A B he
  have hba : logPosteriorOdds B A = -logPosteriorOdds A B := by
    simp only [logPosteriorOdds_eq_difference]
    ring
  rw [← dominates_antisymm, Dominates, Dominates, Beats, Beats, hba, hab]
  exact ⟨sub_pos, ⟨fun ⟨h,k⟩ => by linarith, fun h => by simp [h]⟩, by constructor <;> intro h <;> linarith⟩

abbrev ComparativeVerdict := PointFit
@[match_pattern] abbrev ComparativeVerdict.favored : ComparativeVerdict := PointFit.leftWins
@[match_pattern] abbrev ComparativeVerdict.competitive : ComparativeVerdict := PointFit.competitive
@[match_pattern] abbrev ComparativeVerdict.disfavored : ComparativeVerdict := PointFit.rightWins

/-- The reporting width is in natural log odds. Both endpoints are competitive. -/
def bandVerdict (A B : Account) (ε : Set.Ici (0 : ℝ)) : ComparativeVerdict :=
  rateGap (logPosteriorOdds A B) ε

theorem bandVerdict_at_boundary (A B : Account) {e : Source} (he : e ∈ R.sources)
    (ε : {w : ℝ // 0 ≤ w}) :
    (bandVerdict A B ε = .leftWins ↔ flipBoundary A B e + ε.val < logLR A B e) ∧
    (bandVerdict A B ε = .competitive ↔
      flipBoundary A B e - ε.val ≤ logLR A B e ∧ logLR A B e ≤ flipBoundary A B e + ε.val) ∧
    (bandVerdict A B ε = .rightWins ↔ logLR A B e < flipBoundary A B e - ε.val) := by
  obtain ⟨hw, ht, hl⟩ := flip_regions A B he ε.property
  rw [← hw, ← ht, ← hl, abs_le]
  exact rateGap_spec _ ε

/-- Revise the probability assigned to this recorded outcome at one source. -/
def WorldviewAccount.revise (A : Account) (e : Source) (p : Likelihood) : Account := by
  classical
  exact {A with forecast := Function.update A.forecast e (Function.update (A.forecast e) (R.observed e) p)}

@[simp] theorem likelihood_revise_self (A : Account) (e : Source) (p : Likelihood) :
    (A.revise e p).likelihood e = p := by
  classical
  simp [WorldviewAccount.revise, WorldviewAccount.likelihood]

theorem revision_preserves_boundary (A B : Account) (e : Source) (p q : Likelihood) :
    flipBoundary (A.revise e p) (B.revise e q) e = flipBoundary A B e := by
  unfold flipBoundary
  congr 2
  apply Finset.sum_congr rfl
  intro i hi
  simp [logLR, likelihoodRatio, WorldviewAccount.likelihood, WorldviewAccount.revise,
    Function.update_of_ne (Finset.ne_of_mem_erase hi)]

theorem revision_outside_register (A B : Account) {e : Source} (he : e ∉ R.sources)
    (p q : Likelihood) : logPosteriorOdds (A.revise e p) (B.revise e q) = logPosteriorOdds A B := by
  rw [logPosteriorOdds_decomposition, logPosteriorOdds_decomposition]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  have hne : i ≠ e := fun h => he (h ▸ hi)
  simp [logLR, likelihoodRatio, WorldviewAccount.likelihood, WorldviewAccount.revise, Function.update_of_ne hne]

/-- Every finite contested log ratio is attainable by revising the two local likelihoods
inside the open unit interval. A joint-model interpretation requires a realization. -/
theorem realizes_log_ratio (A B : Account) {e : Source} (he : e ∈ R.sources) (x : ℝ) :
    ∃ p q : Likelihood, p.val < 1 ∧ q.val < 1 ∧
      p.val + q.val = 1 ∧ logLR (A.revise e p) (B.revise e q) e = x ∧
      logPosteriorOdds (A.revise e p) (B.revise e q) = x - flipBoundary A B e := by
  obtain ⟨p, q, hp, hq, complement, ratio⟩ := positive_ratio_realizable ⟨Real.exp x, Real.exp_pos x⟩
  have hr : logLR (A.revise e p) (B.revise e q) e = x := by
    change Real.log (likelihoodRatio _ _ _) = x
    simp only [likelihoodRatio, likelihood_revise_self, ratio, Real.log_exp]
  exact ⟨p, q, hp, hq, complement, hr, by rw [logPosteriorOdds_at_boundary _ _ he, hr, revision_preserves_boundary]⟩

/-- The endpoints and every interior or exterior margin are realized by actual revisions. -/
theorem realizes_margin (A B : Account) {e : Source} (he : e ∈ R.sources) (m : ℝ) :
    ∃ p q : Likelihood, logPosteriorOdds (A.revise e p) (B.revise e q) = m := by
  obtain ⟨p, q, _, _, _, _, h⟩ := realizes_log_ratio A B he (m + flipBoundary A B e)
  exact ⟨p, q, by simpa using h⟩

/-- With the rival forecast held fixed, the upper bound on a probability gives an attained
ceiling on log odds. Every margin below the ceiling is attainable as well. -/
theorem one_sided_margin_iff (A B : Account) {e : Source} (he : e ∈ R.sources) (m : ℝ) :
    (∃ p : Likelihood, logPosteriorOdds (A.revise e p) B = m) ↔
      m ≤ -Real.log (B.likelihood e).val - flipBoundary A B e := by
  have unchanged : B.revise e (B.likelihood e) = B := by
    classical
    simp [WorldviewAccount.revise, WorldviewAccount.likelihood, Function.update_eq_self]
  have formula (p : Likelihood) : logPosteriorOdds (A.revise e p) B =
      Real.log p.val - Real.log (B.likelihood e).val - flipBoundary A B e := by
    have hb := revision_preserves_boundary A B e p (B.likelihood e)
    rw [unchanged] at hb
    rw [logPosteriorOdds_at_boundary _ _ he, hb]
    simp [logLR, LLR, likelihoodRatio, BayesFactor, Real.log_div p.property.1.ne' (B.likelihood e).property.1.ne']
  constructor
  · rintro ⟨p, hp⟩
    rw [formula] at hp
    linarith [Real.log_nonpos p.property.1.le p.property.2]
  · intro hm
    let t := m + Real.log (B.likelihood e).val + flipBoundary A B e
    have ht : t ≤ 0 := by dsimp [t]; linarith
    refine ⟨⟨Real.exp t, Real.exp_pos t, by simpa using Real.exp_le_exp.mpr ht⟩, ?_⟩
    rw [formula]
    change Real.log (Real.exp t) - _ - _ = _
    rw [Real.log_exp]
    dsimp [t]
    ring

/-- Strict preference over family indices after decisive findings. A sole survivor wins.
Two surviving indices tied at the maximum block each other, including two labels for
the same account. -/
def PreferredAmong {ι : Type*} (family : ι → Account) (observed : Finset Test) (i : ι) : Prop :=
  Survives (family i) observed ∧ ∀ j, j ≠ i → Survives (family j) observed → Beats (family i) (family j)

/-- A survivor wins exactly when every other index with at least its mass is excluded. -/
theorem preferred_iff_rivals_excluded {ι : Type*} (family : ι → Account) (observed : Finset Test)
    (i : ι) : PreferredAmong family observed i ↔ Survives (family i) observed ∧
      ∀ j, j ≠ i → posteriorWeight (family i) ≤ posteriorWeight (family j) →
        ¬ Survives (family j) observed := by
  constructor
  · exact fun ⟨hi, h⟩ => ⟨hi, fun j hj w hs => (not_lt_of_ge w) ((beats_iff ..).1 (h j hj hs))⟩
  · exact fun ⟨hi, h⟩ => ⟨hi, fun j hj hs => (beats_iff ..).2 (lt_of_not_ge fun w => h j hj w hs)⟩

theorem preferred_unique {ι : Type*} {family : ι → Account} {observed : Finset Test} {i j : ι}
    (hi : PreferredAmong family observed i) (hj : PreferredAmong family observed j) : i = j := by
  by_contra h
  exact beats_asymm (hi.2 j (Ne.symm h) hj.1) (hj.2 i h hi.1)

namespace Countermodels

/-- A cost recorded without any favorable citation. -/
def costRegister : EvidenceRegister Unit Unit Unit := ⟨id, id, [], {()}⟩

private def costAccount (commitment : Bool) (w : ℝ) (hw : 0 < w) (p : Likelihood) :
    WorldviewAccount Bool Bool costRegister where
  ontology := {commitment}
  priorWeight := w
  prior_pos := hw
  coverage := {()}
  falsifiers := {(!commitment)}
  forecast := fun _ _ => p

private def quarter : Likelihood := ⟨1 / 4, by norm_num, by norm_num⟩
private def half : Likelihood := ⟨1 / 2, by norm_num, by norm_num⟩

/-- A favorable prior loses after one uncited mandatory cost. Omitting it reverses the verdict. -/
theorem omission_reverses_preference :
    ∃ A B : WorldviewAccount Bool Bool costRegister,
      0 < logPriorOdds A B ∧ Beats B A ∧ likelihoodRatio A B () < 1 := by
  let A := costAccount true (3 / 2) (by norm_num) quarter
  let B := costAccount false 1 (by norm_num) half
  refine ⟨A, B, Real.log_pos ?_, (beats_iff ..).2 ?_, ?_⟩ <;>
    norm_num [A, B, costAccount, costRegister, posteriorWeight, likelihoodRatio,
      EvidenceRegister.sources, WorldviewAccount.likelihood, oddsOn, BayesFactor, quarter, half]

/-- Counting the same adverse item twice changes an actual winner into a loser. -/
theorem duplication_reverses_preference :
    ∃ A B : WorldviewAccount Bool Bool costRegister, Beats A B ∧ duplicatedLogOdds A B () (by decide) < 0 := by
  let A := costAccount true 3 (by norm_num) quarter
  let B := costAccount false 1 (by norm_num) half
  refine ⟨A, B, (beats_iff ..).2 ?_, Real.log_neg ?_ ?_⟩ <;>
    norm_num [A, B, costAccount, costRegister, duplicatedLogOdds, posteriorOdds, posteriorWeight,
      likelihoodRatio, EvidenceRegister.sources, WorldviewAccount.likelihood, oddsOn, BayesFactor, quarter, half]

/-- Identical predictive standings can conceal incompatible commitments and different falsifiers. -/
theorem distinct_accounts_can_tie :
    ∃ A B : WorldviewAccount Bool Bool costRegister,
      A.ontology ≠ B.ontology ∧ standing A = standing B ∧
      Survives A {true} ∧ ¬ Survives B {true} := by
  refine ⟨costAccount true 1 zero_lt_one half, costAccount false 1 zero_lt_one half, ?_, rfl, ?_, ?_⟩ <;>
    simp [costAccount, Survives]

/-- Every positive tolerance permits adjacent competitive pairs whose endpoints are separated. -/
theorem competitive_band_nontransitive (ε : ℝ) (hε : 0 < ε) :
    ∃ A B C : WorldviewAccount Bool Bool costRegister,
      |logPosteriorOdds A B| ≤ ε ∧ |logPosteriorOdds B C| ≤ ε ∧ ε < |logPosteriorOdds A C| := by
  let scaled (t : ℝ) := costAccount true (Real.exp t) (Real.exp_pos t) half
  have odds (t u : ℝ) : logPosteriorOdds (scaled t) (scaled u) = t - u := by
    rw [logPosteriorOdds_decomposition]
    simp [scaled, costAccount, logPriorOdds, logLR, LLR, likelihoodRatio, BayesFactor, WorldviewAccount.likelihood, half,
      Real.log_div (Real.exp_pos t).ne' (Real.exp_pos u).ne']
  refine ⟨scaled (2 * ε), scaled ε, scaled 0, ?_⟩
  rw [odds, odds, odds, sub_zero, sub_zero, show 2 * ε - ε = ε by ring,
    abs_of_pos hε, abs_of_pos (mul_pos (by norm_num) hε)]
  exact ⟨le_rfl, le_rfl, by linarith⟩

/-- Two readings from the same experiment, observed in the order first, then second. -/
def pairedRegister : EvidenceRegister Unit Bool Bool := ⟨fun _ => (), fun _ => true, [false, true], ∅⟩

def pairedSchedule : Schedule pairedRegister := ⟨[false, true], by decide, by decide⟩

/-- Under either hypothesis each single reading is fair. Given the first positive reading,
the second is positive in three of four trials under one hypothesis and one of four under
the other. The two marginal factors are one, while both engine and conditional odds are three. -/
theorem dependent_readings_change_odds :
    ∃ (μ : Measure (Fin 16)) (hμ : IsProbabilityMeasure μ) (H K E F : Set (Fin 16))
      (A B : WorldviewAccount Unit Unit pairedRegister),
      letI := hμ
      let interpret := fun (e yes : Bool) =>
        let reading := if e then F else E
        if yes then reading else readingᶜ
      Realizes pairedSchedule μ interpret H A ∧ Realizes pairedSchedule μ interpret K B ∧
      (μ[E | H]).toReal = 1 / 2 ∧ (μ[E | K]).toReal = 1 / 2 ∧
      (μ[F | H]).toReal = 1 / 2 ∧ (μ[F | K]).toReal = 1 / 2 ∧
      (μ[F | H ∩ E]).toReal = 3 / 4 ∧ (μ[F | K ∩ E]).toReal = 1 / 4 ∧
      posteriorOdds A B = 3 ∧ (μ[H | E ∩ F]).toReal / (μ[K | E ∩ F]).toReal = posteriorOdds A B := by
  let μ := uniformOn (Set.univ : Set (Fin 16))
  let group (b : Bool) : Finset (Fin 16) := if b then {0, 1, 2, 3, 4, 5, 6, 7}
    else {8, 9, 10, 11, 12, 13, 14, 15}
  let first : Finset (Fin 16) := {0, 1, 2, 3, 8, 9, 10, 11}
  let second : Finset (Fin 16) := {0, 1, 2, 4, 8, 12, 13, 14}
  let interpret (e yes : Bool) : Set (Fin 16) :=
    let reading : Set (Fin 16) := if e then ↑second else ↑first
    if yes then reading else readingᶜ
  let threeQuarters : Likelihood := ⟨3 / 4, by norm_num, by norm_num⟩
  let account (b : Bool) : WorldviewAccount Unit Unit pairedRegister :=
    ⟨{()}, 1 / 2, by norm_num, {()}, ∅, fun e yes => if e then (if yes = b then threeQuarters else quarter) else half⟩
  have condMass (u v : Finset (Fin 16)) :
      (μ[(v : Set _) | (u : Set _)]).toReal = ((u ∩ v).card : ℝ) / u.card := by
    have condμ : μ[|(u : Set _)] = uniformOn (u : Set _) := by
      change Measure.count[|Set.univ][|(u : Set (Fin 16))] = Measure.count[|(u : Set (Fin 16))]
      rw [cond_cond_eq_cond_inter MeasurableSet.univ u.measurableSet, Set.univ_inter]
    rw [condμ, uniformOn_apply_finset, ENNReal.toReal_div]
    simp
  have sizes (b : Bool) : (group b).card = 8 ∧ (group b ∩ first).card = 4 ∧
      (group b ∩ second).card = 4 ∧ ((group b ∩ first) ∩ second).card = (if b then 3 else 1) := by
    cases b <;> decide
  have firstProb (b : Bool) : (μ[(first : Set _) | (group b : Set _)]).toReal = 1 / 2 := by
    rw [condMass, (sizes b).1, (sizes b).2.1]
    norm_num
  have secondProb (b : Bool) : (μ[(second : Set _) | (group b : Set _)]).toReal = 1 / 2 := by
    rw [condMass, (sizes b).1, (sizes b).2.2.1]
    norm_num
  have step (b : Bool) : (μ[(second : Set _) | (group b : Set _) ∩ (first : Set _)]).toReal =
      (if b then 3 / 4 else 1 / 4) := by
    rw [← Finset.coe_inter, condMass, (sizes b).2.2.2, (sizes b).2.1]
    cases b <;> norm_num
  have history : jointEvidence (pairedSchedule.items.map (pairedRegister.event interpret)) =
      (first : Set _) ∩ (second : Set _) := by
    change _ ∩ (_ ∩ Set.univ) = _
    rw [Set.inter_univ]
    rfl
  have realized (b : Bool) : Realizes pairedSchedule μ interpret (group b : Set _) (account b) := by
    refine ⟨(group b).measurableSet, ?_, ?_, ?_, ?_⟩
    · intro e _
      cases e
      · exact first.measurableSet
      · exact second.measurableSet
    · rw [history, ← Set.inter_assoc, ← Finset.coe_inter, ← Finset.coe_inter, uniformOn_univ,
        Measure.count_apply_finset, (sizes b).2.2.2]
      cases b <;> norm_num
    · change 1 / 2 = (uniformOn Set.univ (group b : Set (Fin 16))).toReal
      rw [uniformOn_univ, Measure.count_apply_finset, (sizes b).1]
      norm_num
    · refine ⟨(firstProb b).symm, ?_, trivial⟩
      cases b
      · exact (step false).symm
      · exact (step true).symm
  have bridge := posteriorOdds_eq_conditional_odds pairedSchedule μ interpret (realized true) (realized false)
  rw [history] at bridge
  refine ⟨μ, inferInstance, group true, group false, first, second, account true, account false,
    realized true, realized false, firstProb true, firstProb false, secondProb true, secondProb false, step true, step false, ?_, bridge.symm⟩
  rw [posteriorOdds_eq_kernel _ _ pairedSchedule]
  norm_num [pairedSchedule, account, likelihoodRatio, WorldviewAccount.likelihood, pairedRegister,
    threeQuarters, quarter, half, PosteriorOdds, BayesFactor]

end Countermodels

/-! ## A common predictive experiment for rival accounts

Each domain supplies a fixed ordered panel of binary observations. The same Bernoulli
forecast prices successes and failures, including adverse observations. All five rivals
keep their forecasts and priors across every experiment. Only the observed panels vary.
-/

structure BinaryForecast where
  yes : ℝ
  yes_pos : 0 < yes
  yes_lt_one : yes < 1

structure ObservationPanel where
  successes : ℕ
  failures : ℕ
  deriving DecidableEq

/-- Probability of one specified binary sequence with the indicated counts, under iid trials. -/
def ObservationPanel.likelihood (s : ObservationPanel) (p : BinaryForecast) : Likelihood :=
  ⟨p.yes ^ s.successes * (1 - p.yes) ^ s.failures,
    mul_pos (pow_pos p.yes_pos _) (pow_pos (sub_pos.mpr p.yes_lt_one) _),
    (mul_le_of_le_one_left (pow_nonneg (sub_nonneg.mpr p.yes_lt_one.le) _)
      (pow_le_one₀ p.yes_pos.le p.yes_lt_one.le)).trans
      (pow_le_one₀ (sub_nonneg.mpr p.yes_lt_one.le) (by linarith [p.yes_pos]))⟩

/-- Count successes only among the identified trial positions. -/
def panelFromSuccesses {Trial : Type*} (trials successes : Finset Trial)
    (_valid : successes ⊆ trials) : ObservationPanel :=
  ⟨successes.card, trials.card - successes.card⟩

theorem panel_size {Trial : Type*} (trials yes : Finset Trial) (h : yes ⊆ trials) :
    (panelFromSuccesses trials yes h).successes + (panelFromSuccesses trials yes h).failures =
      trials.card := Nat.add_sub_of_le (Finset.card_le_card h)

theorem panel_probabilities_sum_one {Trial : Type*} (trials : Finset Trial) (p : BinaryForecast) :
    ∑ y ∈ trials.powerset.attach,
      ((panelFromSuccesses trials y.val (Finset.mem_powerset.mp y.property)).likelihood p).val = 1 := by
  let mass (y : Finset Trial) := p.yes ^ y.card * (1 - p.yes) ^ (trials.card - y.card)
  change ∑ y ∈ trials.powerset.attach, mass y.val = 1
  rw [Finset.sum_attach, show (∑ y ∈ trials.powerset, mass y) = (p.yes + (1 - p.yes)) ^ trials.card
    from Finset.sum_pow_mul_eq_add_pow ..]
  simp

/-- The probability of a count includes all labeled outcomes with that count. -/
def countLikelihood (n k : ℕ) (p : BinaryForecast) : ℝ :=
  n.choose k * ((ObservationPanel.mk k (n - k)).likelihood p).val

theorem countLikelihood_eq_sum {Trial : Type*} (trials : Finset Trial) (k : ℕ) (p : BinaryForecast) :
    countLikelihood trials.card k p = ∑ y ∈ (trials.powersetCard k).attach,
      ((panelFromSuccesses trials y.val (Finset.mem_powersetCard.mp y.property).1).likelihood p).val := by
  have h (y : {t // t ∈ trials.powersetCard k}) : y.val.card = k :=
    (Finset.mem_powersetCard.mp y.property).2
  simp [countLikelihood, panelFromSuccesses, h, Finset.card_powersetCard]

theorem count_probabilities_sum_one (n : ℕ) (p : BinaryForecast) :
    ∑ k ∈ Finset.range (n + 1), countLikelihood n k p = 1 := by
  simpa [countLikelihood, ObservationPanel.likelihood, mul_comm] using
    (add_pow p.yes (1 - p.yes) n).symm

theorem countLikelihood_ratio (s : ObservationPanel) (p q : BinaryForecast) :
    countLikelihood (s.successes + s.failures) s.successes p /
      countLikelihood (s.successes + s.failures) s.successes q =
      (s.likelihood p).val / (s.likelihood q).val := by
  have hc : (((s.successes + s.failures).choose s.successes : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (Nat.le_add_right _ _)).ne'
  simpa only [countLikelihood, Nat.add_sub_cancel_left] using
    mul_div_mul_left (s.likelihood p).val (s.likelihood q).val hc

/-- The independent-domain experiment gives a normalized joint law on labeled records. -/
theorem joint_panel_probabilities_sum_one {D Trial : Type*} [Fintype D] [DecidableEq D] [Fintype Trial]
    (forecast : D → BinaryForecast) :
    ∑ yes : D → Finset Trial, ∏ d : D,
      ((panelFromSuccesses Finset.univ (yes d) (Finset.subset_univ _)).likelihood (forecast d)).val = 1 := by
  classical
  rw [← Fintype.prod_sum (fun (d : D) (yes : Finset Trial) =>
    ((panelFromSuccesses Finset.univ yes (Finset.subset_univ _)).likelihood (forecast d)).val)]
  apply Finset.prod_eq_one
  intro d _
  change (∑ yes : Finset Trial,
    (forecast d).yes ^ yes.card * (1 - (forecast d).yes) ^ (Finset.univ.card - yes.card)) = 1
  rw [Finset.card_univ, Fintype.sum_pow_mul_eq_add_pow]
  simp

private def BinaryForecast.mass (p : BinaryForecast) (b : Bool) : ℝ :=
  if b then p.yes else 1 - p.yes

private theorem BinaryForecast.mass_pos (p : BinaryForecast) (b : Bool) : 0 < p.mass b := by
  cases b <;> first | exact p.yes_pos | exact sub_pos.mpr p.yes_lt_one

private theorem BinaryForecast.law (p : BinaryForecast) : IsProbabilityOn Finset.univ p.mass :=
  ⟨fun b _ => (p.mass_pos b).le, by simp [mass]⟩

/-- Distinct positive binary forecasts have strictly positive divergence in bits. -/
private theorem bernoulli_log_advantage (p q : BinaryForecast) (hne : q.yes ≠ p.yes) :
    q.yes.log * p.yes + (1 - q.yes).log * (1 - p.yes) <
      p.yes.log * p.yes + (1 - p.yes).log * (1 - p.yes) := by
  have support : SupportIncluded Finset.univ p.mass q.mass := fun b _ _ => q.mass_pos b
  have hk := klDivergence_nonneg p.law q.law support
  have strict : 0 < klDivergence Finset.univ p.mass q.mass := lt_of_le_of_ne hk fun hz =>
    hne (((klDivergence_eq_zero_iff p.law q.law support).mp hz.symm true (Finset.mem_univ _)).symm)
  have hsum := (div_pos_iff_of_pos_right (Real.log_pos (by norm_num : (1 : ℝ) < 2))).mp strict
  simp only [Fintype.sum_bool, BinaryForecast.mass, Bool.false_eq_true, ite_false, ite_true,
    Real.log_div p.yes_pos.ne' q.yes_pos.ne',
    Real.log_div (sub_pos.mpr p.yes_lt_one).ne' (sub_pos.mpr q.yes_lt_one).ne'] at hsum
  linarith

/-- Strict propriety on a finite panel whose empirical frequency is exactly p.
This separates p from every other real Bernoulli forecast in the open unit interval. -/
theorem calibrated_panel_strict (s : ObservationPanel) (p q : BinaryForecast) {n : ℝ}
    (hn : 0 < n) (hs : (s.successes : ℝ) = n * p.yes)
    (hf : (s.failures : ℝ) = n * (1 - p.yes)) (hne : q.yes ≠ p.yes) :
    (s.likelihood q).val < (s.likelihood p).val := by
  apply (Real.log_lt_log_iff (s.likelihood q).property.1 (s.likelihood p).property.1).mp
  change Real.log (_ ^ _ * _ ^ _) < Real.log (_ ^ _ * _ ^ _)
  rw [Real.log_mul (pow_pos q.yes_pos _).ne' (pow_pos (sub_pos.mpr q.yes_lt_one) _).ne',
    Real.log_mul (pow_pos p.yes_pos _).ne' (pow_pos (sub_pos.mpr p.yes_lt_one) _).ne']
  simp only [Real.log_pow, hs, hf]
  linarith only [mul_lt_mul_of_pos_left (bernoulli_log_advantage p q hne) hn]

inductive Archetype
  | ReductivePhysicalism | ValueSensitiveImpersonalism | GenericTheism
  | PersonalCreatorTheism | AgnosticSuspension
  deriving DecidableEq

instance : Fintype Archetype where
  elems := {.ReductivePhysicalism, .ValueSensitiveImpersonalism, .GenericTheism,
    .PersonalCreatorTheism, .AgnosticSuspension}
  complete a := by cases a <;> decide

inductive EvidenceDomain
  | causalClosure | irreducibleValue | historicalAgency | unrelievedHarm
  deriving DecidableEq

instance : Fintype EvidenceDomain where
  elems := {.causalClosure, .irreducibleValue, .historicalAgency, .unrelievedHarm}
  complete d := by cases d <;> decide

inductive OntologicalCommitment
  | physicalExhaustiveness | impersonalGround | objectiveValue | divineGround | personalProvidence
  deriving DecidableEq

inductive DecisiveFinding
  | irreduciblyNonphysicalCause | personalUltimateGround | noDivineGround
  | noPersonalProvidence | baselineCalibrationDefeated
  deriving DecidableEq

inductive ForecastLevel
  | low | balanced | high
  deriving DecidableEq

def ForecastLevel.forecast : ForecastLevel → BinaryForecast
  | .low => ⟨1 / 4, by norm_num, by norm_num⟩
  | .balanced => ⟨1 / 2, by norm_num, by norm_num⟩
  | .high => ⟨3 / 4, by norm_num, by norm_num⟩

def ForecastLevel.typicalPanel : ForecastLevel → ObservationPanel
  | .low => ⟨1, 3⟩
  | .balanced => ⟨2, 2⟩
  | .high => ⟨3, 1⟩

private theorem typicalPanel_strict {p q : ForecastLevel} (hne : q ≠ p) :
    (p.typicalPanel.likelihood q.forecast).val < (p.typicalPanel.likelihood p.forecast).val := by
  apply calibrated_panel_strict _ _ _ (n := 4) (by norm_num)
  · cases p <;> norm_num [ForecastLevel.typicalPanel, ForecastLevel.forecast]
  · cases p <;> norm_num [ForecastLevel.typicalPanel, ForecastLevel.forecast]
  · intro he
    cases p <;> cases q <;> simp_all [ForecastLevel.forecast]
    all_goals norm_num at *

private def domainProfile (closure value history harm : ForecastLevel) : EvidenceDomain → ForecastLevel
  | .causalClosure => closure
  | .irreducibleValue => value
  | .historicalAgency => history
  | .unrelievedHarm => harm

/-- Declared conditional expectations of the four study outcomes, fixed across experiments. -/
def forecastProfile : Archetype → EvidenceDomain → ForecastLevel
  | .ReductivePhysicalism => domainProfile .high .low .low .high
  | .ValueSensitiveImpersonalism => domainProfile .high .high .low .balanced
  | .GenericTheism => domainProfile .balanced .high .balanced .balanced
  | .PersonalCreatorTheism => domainProfile .balanced .high .high .low
  | .AgnosticSuspension => domainProfile .balanced .balanced .balanced .balanced

def archetypeOntology : Archetype → Finset OntologicalCommitment
  | .ReductivePhysicalism => {.physicalExhaustiveness}
  | .ValueSensitiveImpersonalism => {.impersonalGround, .objectiveValue}
  | .GenericTheism => {.divineGround}
  | .PersonalCreatorTheism => {.divineGround, .personalProvidence}
  | .AgnosticSuspension => ∅

def archetypeFalsifiers : Archetype → Finset DecisiveFinding
  | .ReductivePhysicalism => {.irreduciblyNonphysicalCause}
  | .ValueSensitiveImpersonalism => {.personalUltimateGround}
  | .GenericTheism => {.noDivineGround}
  | .PersonalCreatorTheism => {.noDivineGround, .noPersonalProvidence}
  | .AgnosticSuspension => {.baselineCalibrationDefeated}

/-- One panel per domain, with four labeled trials even when all four outcomes are negative. -/
abbrev BenchmarkRecord := EvidenceDomain → Finset (Fin 4)

def benchmarkPanel (yes : Finset (Fin 4)) : ObservationPanel :=
  panelFromSuccesses Finset.univ yes (Finset.subset_univ _)

/-- The harm observations enter through the mandatory register even without a citation. -/
def benchmarkRegister (observed : BenchmarkRecord) :
    EvidenceRegister EvidenceDomain EvidenceDomain (Finset (Fin 4)) :=
  ⟨id, observed, [.causalClosure, .irreducibleValue, .historicalAgency], {.unrelievedHarm}⟩

theorem benchmarkRegister_injective : Function.Injective benchmarkRegister :=
  fun _ _ h => congrArg EvidenceRegister.observed h

theorem benchmark_sources (record : BenchmarkRecord) : (benchmarkRegister record).sources = Finset.univ :=
  by
    change ({.causalClosure, .irreducibleValue, .historicalAgency} ∪
      {.unrelievedHarm} : Finset EvidenceDomain) = Finset.univ
    decide

theorem benchmark_panel_size (record : BenchmarkRecord) (d : EvidenceDomain) :
    (benchmarkPanel (record d)).successes + (benchmarkPanel (record d)).failures = 4 := by
  simpa [benchmarkPanel] using panel_size Finset.univ (record d) (Finset.subset_univ _)

abbrev BenchmarkAccount (record : BenchmarkRecord) :=
  WorldviewAccount OntologicalCommitment DecisiveFinding (benchmarkRegister record)

def benchmarkAccount (record : BenchmarkRecord) (a : Archetype) : BenchmarkAccount record where
  ontology := archetypeOntology a
  priorWeight := 1 / 5
  prior_pos := by norm_num
  coverage := Finset.univ
  falsifiers := archetypeFalsifiers a
  forecast := fun d yes => (benchmarkPanel yes).likelihood (forecastProfile a d).forecast

/-- Summing one rival's posterior weights over all labeled experiments recovers its prior. -/
theorem benchmark_weight_total (a : Archetype) :
    ∑ record : BenchmarkRecord, posteriorWeight (benchmarkAccount record a) = 1 / 5 := by
  simp only [posteriorWeight, oddsOn, benchmark_sources]
  change (∑ record : BenchmarkRecord, 1 / 5 * ∏ d : EvidenceDomain,
    ((benchmarkPanel (record d)).likelihood (forecastProfile a d).forecast).val) = 1 / 5
  rw [← Finset.mul_sum, show (∑ record : BenchmarkRecord, ∏ d : EvidenceDomain,
      ((benchmarkPanel (record d)).likelihood (forecastProfile a d).forecast).val) = 1 from
    joint_panel_probabilities_sum_one (fun d => (forecastProfile a d).forecast), mul_one]

def ForecastLevel.typicalSuccesses : ForecastLevel → Finset (Fin 4)
  | .low => {0}
  | .balanced => {0, 1}
  | .high => {0, 1, 2}

def representativeRecord (a : Archetype) (d : EvidenceDomain) : Finset (Fin 4) :=
  (forecastProfile a d).typicalSuccesses

theorem representativeRecord_realizable (a : Archetype) (d : EvidenceDomain) :
    benchmarkPanel (representativeRecord a d) = (forecastProfile a d).typicalPanel := by
  unfold representativeRecord
  cases forecastProfile a d <;> decide

theorem rival_forecasts_separate : ∀ a b : Archetype, b ≠ a →
    ∃ d : EvidenceDomain, forecastProfile b d ≠ forecastProfile a d := by decide

/-- Each fixed forecast wins strictly against all four rivals on a shared realizable record. -/
theorem benchmark_win (a b : Archetype) (hne : b ≠ a) :
    Beats (benchmarkAccount (representativeRecord a) a) (benchmarkAccount (representativeRecord a) b) := by
  apply (beats_iff ..).2
  simp only [posteriorWeight, oddsOn, benchmark_sources]
  simp only [WorldviewAccount.likelihood, benchmarkAccount,
    benchmarkRegister, representativeRecord_realizable]
  apply mul_lt_mul_of_pos_left _ (by norm_num : (0 : ℝ) < 1 / 5)
  apply Finset.prod_lt_prod₀
  · exact fun d _ => (ObservationPanel.likelihood _ _).property.1
  · intro d _
    by_cases h : forecastProfile b d = forecastProfile a d
    · simp [h]
    · exact (typicalPanel_strict h).le
  · obtain ⟨d, hd⟩ := rival_forecasts_separate a b hne
    exact ⟨d, Finset.mem_univ _, typicalPanel_strict hd⟩

private theorem discriminating_finding (a : Archetype) :
    ∃ t : DecisiveFinding, t ∉ archetypeFalsifiers a ∧
      (∃ b : Archetype, t ∈ archetypeFalsifiers b) ∧
      ∃ b : Archetype, b ≠ a ∧ t ∉ archetypeFalsifiers b := by
  cases a <;> first
    | exact ⟨.baselineCalibrationDefeated, by decide, ⟨.AgnosticSuspension, by decide⟩,
        .GenericTheism, by decide, by decide⟩
    | exact ⟨.irreduciblyNonphysicalCause, by decide, ⟨.ReductivePhysicalism, by decide⟩,
        .AgnosticSuspension, by decide, by decide⟩
    | exact ⟨.irreduciblyNonphysicalCause, by decide, ⟨.ReductivePhysicalism, by decide⟩,
        .GenericTheism, by decide, by decide⟩

/-- Each rival can win with both outcomes observed in every panel. One decisive finding
excludes a rival while leaving a distinct live competitor. All four numerical comparisons
use the same prior policy, forecast table and observed record. -/
theorem each_archetype_can_win (a : Archetype) :
    ∃ (record : BenchmarkRecord) (t : DecisiveFinding),
      (∀ d, 0 < (benchmarkPanel (record d)).successes ∧ 0 < (benchmarkPanel (record d)).failures) ∧
      (∀ b, b ≠ a → Beats (benchmarkAccount record a) (benchmarkAccount record b)) ∧
      (∃ b, ¬ Survives (benchmarkAccount record b) {t}) ∧
      (∃ b, b ≠ a ∧ Survives (benchmarkAccount record b) {t}) ∧
      PreferredAmong (benchmarkAccount record) {t} a := by
  obtain ⟨t, ha, ⟨out, hout⟩, live, hne, hlive⟩ := discriminating_finding a
  have survives (b : Archetype) : Survives (benchmarkAccount (representativeRecord a) b) {t} ↔
      t ∉ archetypeFalsifiers b := by simp [Survives, benchmarkAccount]
  refine ⟨representativeRecord a, t, ?_, benchmark_win a, ⟨out, fun h => (survives out).mp h hout⟩,
    ⟨live, hne, (survives live).mpr hlive⟩, (survives a).mpr ha, fun b h _ => benchmark_win a b h⟩
  intro d
  rw [representativeRecord_realizable]
  cases forecastProfile a d <;> decide

/-- A decisive finding excludes the unique score leader while another account remains eligible. -/
theorem falsifier_overrides_benchmark_win :
    let family := benchmarkAccount (representativeRecord .PersonalCreatorTheism)
    (∀ b, b ≠ .PersonalCreatorTheism → Beats (family .PersonalCreatorTheism) (family b)) ∧
    ¬ PreferredAmong family {.noDivineGround} .PersonalCreatorTheism ∧
    Survives (family .ValueSensitiveImpersonalism) {.noDivineGround} := by
  refine ⟨benchmark_win _, fun h => falsifier_excludes _ (t := .noDivineGround)
    (by decide) (by decide) h.1, ?_⟩
  simp [Survives, benchmarkAccount, archetypeFalsifiers]

/-- Removing one success in the value panel exchanges two global winners. -/
theorem one_observation_changes_winner :
    let g := representativeRecord .GenericTheism
    let s := representativeRecord .AgnosticSuspension
    (∀ d, d ≠ .irreducibleValue → g d = s d) ∧
    g .irreducibleValue = insert 2 (s .irreducibleValue) ∧ 2 ∉ s .irreducibleValue ∧
    posteriorOdds (benchmarkAccount g .GenericTheism) (benchmarkAccount g .AgnosticSuspension) = 27 / 16 ∧
    posteriorOdds (benchmarkAccount s .GenericTheism) (benchmarkAccount s .AgnosticSuspension) = 9 / 16 := by
  dsimp only
  refine ⟨by decide, by decide, by decide, ?_, ?_⟩ <;>
    norm_num [posteriorOdds, posteriorWeight, oddsOn, WorldviewAccount.likelihood, benchmarkAccount,
      benchmarkRegister, representativeRecord_realizable, EvidenceRegister.sources, forecastProfile,
      domainProfile, ForecastLevel.forecast, ForecastLevel.typicalPanel, ObservationPanel.likelihood,
      Finset.union_singleton, Finset.prod_insert]


end

end DDF.Reality.WorldviewComparisonEngine
