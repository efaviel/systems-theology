import DDF.Rivals.IslamicClassicalKalamAndTawhid
import DDF.Interop.AlgorithmicInformationAndMDL
import DDF.Extensions.HistoricalTestimonyAndChainOfWitness

/-!
# Hinge 3: Personal Self-Revelation (Creator) vs. Commissioned Human Agent

## What is this Hinge arguing over?
Both competing hypotheses in Hinge 3 already affirm a personal Creator and
grant that a historical vindication (miracle or sign) occurred. This Hinge is
therefore an *intra-theistic* identity dispute rather than a debate against
naturalism:
1. **`H_creator` (`.selfRevelation`):** the vindicated historical figure is
   personally identical with the Creator acting in self-revelation.
2. **`H_agent` (`.commissioned`):** the vindicated figure is a created,
   commissioned human prophet or agent acting under delegated authority, not
   identical with the Creator (`identity_commitments`).

## Why does Lean leave Hinge 3 open instead of faking a proof?
The formal model proves that shared background evidence (cosmology and a
vindicating sign that both readings predict equally) cancels out of the
likelihood ratio (`shared_likelihood_ratio`). Which reading wins depends
strictly on empirical and modeling inputs that logic alone cannot supply:
- How strongly each reading predicts historical reports of reserved divine
  prerogatives and direct identity claims (`Inquiry`, `Dossier`).
- Whether multiple affirmative reports are genuinely independent or partly
  copied from a single stream (`WitnessLaw`, `copyOrRedraw`).
- How many specification bits each hypothesis costs (`CodeLengths` for the
  conservative steelman, or `SignedCodeLengths` with no built-in direction).

Because every strictly positive posterior odds (including an exact 1:1 tie) is
realizable with strictly interior Bernoulli forecasts (`realize_target_odds`,
`critical_factor_realizable`), Lean leaves Hinge 3 open as an exact equation
rather than fabricating a victory for either side.

## Inputs and outputs
**Inputs fed into this Hinge:**
- `Inquiry ι`: binary forecasts (`yes ∈ (0, 1)`) for cosmology, vindication
  conditional on cosmology, and a family of prerogative/identity `ReportTest`s.
- `Dossier ι`: finite panel `tested` of evaluated reports and their Boolean
  outcomes `reported`.
- `SignedCodeLengths` (specifying `creatorBits` and `agentBits` symmetrically,
  so the coding-prior multiplier is `2^(agentBits - creatorBits) = 2^(-d)`
  where `d = creatorBits - agentBits`), with `CodeLengths` as the conservative
  special case conceding `d = extraBits > 0` against `H_creator`.
- `WitnessLaw` and copying rate `rate ∈ [0, 1]` for correlated two-report
  provenance tests.

**Main outputs and proved theorems:**
- **Exact odds and flip criterion (`signedOdds_eq`,
  `signed_discriminating_evidence`, `signed_tie_iff`, `signed_agent_leads_iff`):**
  Let `BF_total = BF_cosmo * BF_miracle * prerogativeBF` and let
  `d = creatorBits - agentBits`. Posterior odds equal `BF_total * 2^(-d)` (written
  as `BF_total * 2^agentBits / 2^creatorBits`). The verdict flips between
  Creator (`> 1`), tie (`= 1`), and Commissioned Agent (`< 1`) exactly where
  `BF_total * 2^agentBits` crosses `2^creatorBits`.
- **Two-part MDL equivalence (`mdl_gap`,
  `shorter_description_iff_unique_creator`):** Posterior odds winning for the
  Creator agrees bit-for-bit with having strictly shorter two-part minimum
  description length.
- **Shared-miracle neutrality (`shared_miracle_alone`,
  `signed_shared_miracle_alone`):** With equal background forecasts and no
  tested prerogative reports, the verdict reduces purely to which reading has
  the shorter description length.
- **Copying reversal (`copy_rate_threshold`, `trial_provenance_threshold`,
  `copied_report_reverses_trial`):** Allowing a second affirmative report to
  copy the first at probability `rate` preserves both single-report marginals
  yet flips the trial verdict from Creator (`9/4`) to Agent (`3/4`) as soon as
  `rate` exceeds `5/9`.

Both single-report and two-report laws concern historical reports, which can be
mistaken even when the authority at issue is genuinely non-delegable.
-/

namespace DDF.Hinges.CreatorVsCommissionedAgentHinge

open DDF.Foundations.ProbabilityAndBayesianInference
open DDF.Reality.WorldviewComparisonEngine (BinaryForecast ForecastLevel)
open DDF.Rivals.IslamicClassicalKalamAndTawhid
open DDF.Interop.AlgorithmicInformationAndMDL
open DDF.Extensions.HistoricalTestimonyAndChainOfWitness (WitnessLaw Channel)
open scoped BigOperators Classical

noncomputable section

/-- Shorthand for the personal self-revelation reading (the vindicated figure
is personally identical with the Creator). -/
abbrev H_creator : Reading := .selfRevelation

/-- Shorthand for the commissioned-agent reading (the vindicated figure is a
created human messenger acting under delegated authority). -/
abbrev H_agent : Reading := .commissioned

/-- Both readings commit to a personal Creator; only `H_creator` adds
`Commitment.incarnateIdentity`. -/
theorem identity_commitments :
    Commitment.personalCreator ∈ commitments H_agent ∧
    Commitment.personalCreator ∈ commitments H_creator ∧
    Commitment.incarnateIdentity ∉ commitments H_agent ∧
    Commitment.incarnateIdentity ∈ commitments H_creator := by decide

/-- Topic of a historical report test: either an exercise of a reserved divine
prerogative (mediating creation, forgiving by right, or indwelling as source)
or a direct claim of divine identity. -/
inductive Question where
  /-- Report concerning an exercise of a non-delegable divine prerogative. -/
  | exercise (right : Prerogative)
  /-- Report concerning a direct claim of divine identity. -/
  | divineIdentity
  deriving DecidableEq

/-- A single historical report test pairing a `Question` with the Bernoulli
forecast each reading assigns to an affirmative report. -/
structure ReportTest where
  /-- The theological or historical question investigated by this report. -/
  question : Question
  /-- Predictive probability of an affirmative report under each `Reading`. -/
  forecast : Reading → BinaryForecast

/-- Complete predictive specification for a Hinge 3 comparison over a family of
historical investigations indexed by `ι`.
Distinct keys in `ι` may test different questions or independent inquiries into
the same question. Scoring the tested panel as a product assumes conditional
independence given the reading (relaxed in the two-report copying section below). -/
structure Inquiry (ι : Type*) where
  /-- Predictive forecast for the cosmological background observation. -/
  cosmology : Reading → BinaryForecast
  /-- Predictive forecast for historical vindication, conditional on the
  cosmological Boolean outcome. -/
  vindication : Reading → Bool → BinaryForecast
  /-- Predictive forecast for each indexed historical report test `i : ι`. -/
  test : ι → ReportTest

/-- Observed historical evidence: which investigation keys were evaluated and
whether each returned an affirmative (`true`) or adverse (`false`) report. -/
structure Dossier (ι : Type*) where
  /-- Finite panel of investigation keys included in the score. -/
  tested : Finset ι
  /-- Observed Boolean result for each investigation key. -/
  reported : ι → Bool

/-- Conservative steelman specification lengths (in bits).
This structure concedes to `H_agent` that `H_creator` requires strictly more
bits (`extraBits > 0`), applying a coding-prior penalty of `2^(-extraBits)`.
`SignedCodeLengths` later drops that concession so both specification lengths
enter symmetrically. Only the bit difference affects posterior odds after
normalizing over these two readings. -/
structure CodeLengths where
  /-- Specification length (bits) of the commissioned-agent reading. -/
  agentBits : ℕ
  /-- Extra specification bits charged to the Creator self-revelation reading. -/
  extraBits : ℕ
  /-- Strict positivity of the conservative bit penalty. -/
  extra_pos : 0 < extraBits

/-- Bit length assigned to each reading under the conservative steelman. -/
def CodeLengths.bits (K : CodeLengths) : Reading → ℕ
  | .commissioned => K.agentBits
  | .selfRevelation => K.agentBits + K.extraBits

/-- By definition, `H_creator` costs `K.extraBits` more bits than `H_agent`. -/
theorem creator_length (K : CodeLengths) :
    K.bits H_creator = K.bits H_agent + K.extraBits := rfl

/-- Ratio of coding priors under `CodeLengths`: the common `agentBits` cancels,
leaving an exact penalty factor of `1 / 2^extraBits` (`= 2^(-extraBits)`). -/
theorem coding_weight_ratio (K : CodeLengths) :
    codingPrior (K.bits H_creator) / codingPrior (K.bits H_agent) =
      1 / (2 : ℝ) ^ K.extraBits := by
  have h := (codingPrior_pos K.agentBits).ne'
  change codingPrior (K.agentBits + K.extraBits) / codingPrior K.agentBits = _
  rw [show codingPrior (K.agentBits + K.extraBits) =
    codingPrior K.agentBits * codingPrior K.extraBits from pow_add ..,
    mul_div_cancel_left₀ _ h]
  simp [codingPrior]

/-- Because `extraBits > 0`, the conservative penalty threshold `2^extraBits`
is strictly greater than `1`. -/
theorem penalty_gt_one (K : CodeLengths) : 1 < (2 : ℝ) ^ K.extraBits :=
  one_lt_pow₀ (by norm_num) K.extra_pos.ne'

variable {ι : Type*} (I : Inquiry ι) (K : CodeLengths) (D : Dossier ι)

/-- The joint probability of a complete outcome on a chosen finite panel.
The two background observations may be dependent under either hypothesis. -/
def outcomeMass (h : Reading) (panel : Finset ι) (c v : Bool) (x : ↥panel → Bool) : ℝ :=
  (outcomeLikelihood (I.cosmology h) c).val *
    (outcomeLikelihood (I.vindication h c) v).val *
      ∏ i : ↥panel, (outcomeLikelihood ((I.test i).forecast h) (x i)).val

theorem outcomeMass_pos (h : Reading) (panel : Finset ι) (c v : Bool) (x : ↥panel → Bool) :
    0 < outcomeMass I h panel c v x :=
  mul_pos (mul_pos (outcomeLikelihood _ _).property.1 (outcomeLikelihood _ _).property.1)
    (Finset.prod_pos fun _ _ => (outcomeLikelihood _ _).property.1)

/-- Summing out the unobserved reports and then the conditional sign returns
unit mass under each hypothesis, for every finite choice of investigations. -/
theorem outcomeMass_normalized (h : Reading) (panel : Finset ι) :
    ∑ c : Bool, ∑ v : Bool, ∑ x : ↥panel → Bool, outcomeMass I h panel c v x = 1 := by
  have reports :
      (∑ x : ↥panel → Bool,
        ∏ i : ↥panel, (outcomeLikelihood ((I.test i).forecast h) (x i)).val) = 1 := by
    rw [← Fintype.prod_sum (fun (i : ↥panel) (b : Bool) =>
      (outcomeLikelihood ((I.test i).forecast h) b).val)]
    apply Finset.prod_eq_one
    intro i _
    simp [outcomeLikelihood]
  simp only [outcomeMass, ← Finset.mul_sum, reports, mul_one]
  simp [outcomeLikelihood]

/-- Both common observations are affirmative. Untested reports are marginalized
by evaluating the product law on the tested panel alone. -/
def likelihood (h : Reading) : ℝ :=
  outcomeMass I h D.tested true true (fun i => D.reported i)

theorem likelihood_pos (h : Reading) : 0 < likelihood I D h :=
  outcomeMass_pos I h D.tested true true _

theorem likelihood_factorization (h : Reading) :
    likelihood I D h = (I.cosmology h).yes * (I.vindication h true).yes *
      ∏ i ∈ D.tested, (outcomeLikelihood ((I.test i).forecast h) (D.reported i)).val :=
  congrArg (fun p : ℝ => (I.cosmology h).yes * (I.vindication h true).yes * p)
    (Finset.prod_coe_sort D.tested (fun i =>
      (outcomeLikelihood ((I.test i).forecast h) (D.reported i)).val))

/-- Bayes factor (`H_creator / H_agent`) from the affirmative cosmological observation. -/
def BF_cosmo : ℝ := (I.cosmology H_creator).yes / (I.cosmology H_agent).yes

/-- Bayes factor (`H_creator / H_agent`) from the affirmative vindicating sign,
conditioned on affirmative cosmology. -/
def BF_miracle : ℝ :=
  (I.vindication H_creator true).yes / (I.vindication H_agent true).yes

/-- Bayes factor (`H_creator / H_agent`) contributed by single report `i`. -/
def reportBF (i : ι) : ℝ :=
  (outcomeLikelihood ((I.test i).forecast H_creator) (D.reported i)).val /
    (outcomeLikelihood ((I.test i).forecast H_agent) (D.reported i)).val

/-- Product of all individual report Bayes factors across the tested panel. -/
def prerogativeBF : ℝ := ∏ i ∈ D.tested, reportBF I D i

/-- Neutral-background premise: both readings predict the cosmological outcome
and the conditional vindication with identical probabilities. Agreement that
those events occurred is already in the dossier; equal predictive probability
is the extra condition that makes both background Bayes factors equal `1`. -/
structure SharedEvidence (I : Inquiry ι) : Prop where
  /-- Equal probability for the cosmological observation under both readings. -/
  cosmology : (I.cosmology H_creator).yes = (I.cosmology H_agent).yes
  /-- Equal conditional probability for the vindication sign under both readings. -/
  vindication : (I.vindication H_creator true).yes = (I.vindication H_agent true).yes

/-- Cosmological Bayes factor is neutral (`= 1`) iff both readings give cosmology equal probability. -/
theorem neutral_cosmology_iff :
    BF_cosmo I = 1 ↔ (I.cosmology H_creator).yes = (I.cosmology H_agent).yes :=
  div_eq_one_iff_eq (I.cosmology H_agent).yes_pos.ne'

/-- Vindication Bayes factor is neutral (`= 1`) iff both readings give vindication equal probability. -/
theorem neutral_miracle_iff :
    BF_miracle I = 1 ↔
      (I.vindication H_creator true).yes = (I.vindication H_agent true).yes :=
  div_eq_one_iff_eq (I.vindication H_agent true).yes_pos.ne'

/-- Full likelihood ratio factorization: `likelihood(H_creator) / likelihood(H_agent)`
equals `BF_cosmo * BF_miracle * prerogativeBF`. -/
theorem likelihood_ratio :
    likelihood I D H_creator / likelihood I D H_agent =
      BF_cosmo I * BF_miracle I * prerogativeBF I D := by
  simp only [likelihood_factorization, BF_cosmo, BF_miracle, prerogativeBF,
    reportBF, Finset.prod_div_distrib, mul_div_mul_comm]

/-- Under `SharedEvidence I`, cosmology and the shared vindication cancel out
completely, leaving `prerogativeBF` as the sole discriminating likelihood factor. -/
theorem shared_likelihood_ratio (shared : SharedEvidence I) :
    likelihood I D H_creator / likelihood I D H_agent = prerogativeBF I D := by
  rw [likelihood_ratio, (neutral_cosmology_iff I).2 shared.cosmology,
    (neutral_miracle_iff I).2 shared.vindication, one_mul, one_mul]

/-! ## Normalized posteriors and description lengths

Using the coding prior `2^(-bits)` from `AlgorithmicInformationAndMDL`, we form
normalized posteriors over `{H_creator, H_agent}`, derive the exact odds ratio
and MDL bit gap, and characterize when either reading is the unique winner. -/

/-- Unnormalized posterior weight: `2^(-bits) * likelihood`. -/
def weight (h : Reading) : ℝ := codingPrior (K.bits h) * likelihood I D h

/-- Every reading keeps strictly positive posterior weight. -/
theorem weight_pos (h : Reading) : 0 < weight I K D h :=
  mul_pos (codingPrior_pos _) (likelihood_pos I D h)

/-- Normalized posterior probability over `{H_creator, H_agent}`. -/
def posterior (h : Reading) : ℝ :=
  weight I K D h / (weight I K D H_creator + weight I K D H_agent)

/-- Each normalized posterior is strictly positive. -/
theorem posterior_pos (h : Reading) : 0 < posterior I K D h :=
  div_pos (weight_pos I K D h) (add_pos (weight_pos I K D _) (weight_pos I K D _))

/-- The two normalized posteriors sum to `1`. -/
theorem posteriors_sum_one : posterior I K D H_creator + posterior I K D H_agent = 1 := by
  unfold posterior
  rw [← add_div, div_self (add_pos (weight_pos I K D _) (weight_pos I K D _)).ne']

/-- Posterior odds `P(H_creator | D) / P(H_agent | D)` under conservative lengths `K`. -/
def creatorOdds : ℝ := posterior I K D H_creator / posterior I K D H_agent

/-- Under `SharedEvidence I`, conservative posterior odds equal
`prerogativeBF / 2^extraBits`. -/
theorem odds_after_shared_evidence (shared : SharedEvidence I) :
    creatorOdds I K D = prerogativeBF I D / (2 : ℝ) ^ K.extraBits := by
  unfold creatorOdds posterior
  rw [div_div_div_cancel_right₀ (add_pos (weight_pos I K D _) (weight_pos I K D _)).ne']
  unfold weight
  rw [mul_div_mul_comm, coding_weight_ratio, shared_likelihood_ratio I D shared]
  ring

/-- Exact discriminating-evidence threshold under shared background evidence:
`H_creator` leads (`creatorOdds > 1`) iff the prerogative Bayes factor strictly
exceeds the bit penalty `2^extraBits`. -/
theorem exact_discriminating_evidence (shared : SharedEvidence I) :
    1 < creatorOdds I K D ↔ (2 : ℝ) ^ K.extraBits < prerogativeBF I D := by
  rw [odds_after_shared_evidence I K D shared, one_lt_div (by positivity)]

/-- Exact tie condition under shared background evidence: `prerogativeBF = 2^extraBits`. -/
theorem posterior_tie_iff (shared : SharedEvidence I) :
    creatorOdds I K D = 1 ↔ prerogativeBF I D = (2 : ℝ) ^ K.extraBits := by
  rw [odds_after_shared_evidence I K D shared, div_eq_one_iff_eq (by positivity)]

/-- Exact agent-lead condition under shared background evidence: `prerogativeBF < 2^extraBits`. -/
theorem agent_leads_iff (shared : SharedEvidence I) :
    creatorOdds I K D < 1 ↔ prerogativeBF I D < (2 : ℝ) ^ K.extraBits := by
  rw [odds_after_shared_evidence I K D shared, div_lt_one (by positivity)]

/-- Reading `h` is the unique winner when its posterior strictly exceeds its rival's. -/
def UniqueWinner (h : Reading) : Prop :=
  ∀ rival, rival ≠ h → posterior I K D rival < posterior I K D h

theorem unique_creator_iff : UniqueWinner I K D H_creator ↔ 1 < creatorOdds I K D := by
  rw [creatorOdds, one_lt_div (posterior_pos I K D _)]
  constructor
  · exact fun wins => wins H_agent (by decide)
  · intro lead rival distinct
    cases rival
    · exact lead
    · exact (distinct rfl).elim

theorem unique_agent_iff : UniqueWinner I K D H_agent ↔ creatorOdds I K D < 1 := by
  rw [creatorOdds, div_lt_one (posterior_pos I K D _)]
  constructor
  · exact fun wins => wins H_creator (by decide)
  · intro lead rival distinct
    cases rival
    · exact (distinct rfl).elim
    · exact lead

/-- Exact agreement between the finite posterior comparison and the difference
of two-part minimum description lengths, measured in bits. -/
theorem mdl_gap (shared : SharedEvidence I) :
    mdl (K.bits H_creator) (idealLength (likelihood I D H_creator)) -
      mdl (K.bits H_agent) (idealLength (likelihood I D H_agent)) =
        (K.extraBits : ℝ) - Real.logb 2 (prerogativeBF I D) := by
  rw [creator_length, mdl_gap_eq_bits_sub_log_ratio _ _ (likelihood_pos I D _)
    (likelihood_pos I D _), shared_likelihood_ratio I D shared]

theorem shorter_description_iff_unique_creator (shared : SharedEvidence I) :
    mdl (K.bits H_creator) (idealLength (likelihood I D H_creator)) <
      mdl (K.bits H_agent) (idealLength (likelihood I D H_agent)) ↔
        UniqueWinner I K D H_creator := by
  rw [creator_length, exact_bit_penalty_threshold _ _ (likelihood_pos I D _)
    (likelihood_pos I D _), shared_likelihood_ratio I D shared, unique_creator_iff,
    exact_discriminating_evidence I K D shared]

theorem shared_miracle_alone (shared : SharedEvidence I) (empty : D.tested = ∅) :
    creatorOdds I K D = 1 / (2 : ℝ) ^ K.extraBits ∧ UniqueWinner I K D H_agent := by
  have neutral : prerogativeBF I D = 1 := by simp [prerogativeBF, empty]
  refine ⟨by rw [odds_after_shared_evidence I K D shared, neutral], ?_⟩
  exact (unique_agent_iff I K D).2 ((agent_leads_iff I K D shared).2
    (neutral.trans_lt (penalty_gt_one K)))

/-! ## Separation with fixed forecasts -/

/-- The forecast for vindication changes with the cosmological outcome,
while remaining the same under both readings. -/
def sharedInquiry (tests : ι → ReportTest) : Inquiry ι where
  cosmology := fun _ => ForecastLevel.balanced.forecast
  vindication := fun _ c => if c then ForecastLevel.high.forecast else ForecastLevel.low.forecast
  test := tests

theorem sharedInquiry_agrees (tests : ι → ReportTest) : SharedEvidence (sharedInquiry tests) :=
  ⟨rfl, rfl⟩

def affirmative (panel : Finset ι) : Dossier ι := ⟨panel, fun _ => true⟩

/-- Two report keys, one on mediation of creation by right and one on the
bearer's claim to divine identity. The trial inquiry scores them independently. -/
inductive Trial | mediation | identity
  deriving DecidableEq

def trialTest (t : Trial) : ReportTest where
  question := match t with
    | .mediation => .exercise mediation
    | .identity => .divineIdentity
  forecast
    | .selfRevelation => ForecastLevel.high.forecast
    | .commissioned => ForecastLevel.low.forecast

def trialInquiry := sharedInquiry trialTest

def trialCode : CodeLengths := ⟨4, 2, by decide⟩

private theorem trial_agrees : SharedEvidence trialInquiry := sharedInquiry_agrees _

theorem trial_affirmative_factor (panel : Finset Trial) :
    prerogativeBF trialInquiry (affirmative panel) = (3 : ℝ) ^ panel.card := by
  norm_num [prerogativeBF, reportBF, affirmative, trialInquiry, sharedInquiry, trialTest,
    outcomeLikelihood, ForecastLevel.forecast, H_creator, H_agent]

theorem trial_odds (panel : Finset Trial) :
    creatorOdds trialInquiry trialCode (affirmative panel) = (3 : ℝ) ^ panel.card / 4 := by
  rw [odds_after_shared_evidence _ _ _ trial_agrees, trial_affirmative_factor]
  norm_num [trialCode]

/-- Same hypotheses, lengths, miracle and forecasts throughout. Either positive
report alone leaves the agent ahead. Taking both makes the Creator the unique winner. -/
theorem separation_countermodels :
    let odds := fun panel => creatorOdds trialInquiry trialCode (affirmative panel)
    let wins := fun panel => UniqueWinner trialInquiry trialCode (affirmative panel)
    odds ∅ = 1 / 4 ∧ wins ∅ H_agent ∧
      (∀ t, odds {t} = 3 / 4 ∧ wins {t} H_agent) ∧
      odds {.mediation, .identity} = 9 / 4 ∧ wins {.mediation, .identity} H_creator := by
  dsimp only
  have distinct : Trial.mediation ≠ Trial.identity := by decide
  simp only [unique_creator_iff, unique_agent_iff, trial_odds]
  norm_num [distinct]

/-- With the same two tests, one affirmative and one adverse report cancel.
The agent recovers precisely its parsimony advantage. -/
theorem opposed_reports_countermodel :
    let D : Dossier Trial := ⟨{.mediation, .identity}, fun t => decide (t = .mediation)⟩
    prerogativeBF trialInquiry D = 1 ∧
      creatorOdds trialInquiry trialCode D = 1 / 4 ∧ UniqueWinner trialInquiry trialCode D H_agent := by
  dsimp only
  have distinct : Trial.mediation ≠ Trial.identity := by decide
  rw [unique_agent_iff, odds_after_shared_evidence _ _ _ trial_agrees]
  norm_num [prerogativeBF, reportBF, trialCode, trialInquiry, sharedInquiry, trialTest,
    outcomeLikelihood, ForecastLevel.forecast, H_creator, H_agent, distinct, Ne.symm distinct]

/-! ## Two reports with shared provenance (copying vs. independent witnesses)

Independent reports multiply their Bayes factors, but historical reports can
share a common source. Here we model a two-report `WitnessLaw` where the second
report copies the first with probability `rate` and otherwise makes an
independent redraw (`copyOrRedraw`). Both single-report marginals stay identical
at every `rate`, yet increasing `rate` past an exact interior threshold
(`copy_rate_threshold`, `5/9` in the trial example) flips the verdict from
Creator (`9/4`) back to Commissioned Agent (`3/4`). -/

/-- After neutral background evidence, update the coding odds by the joint
likelihood ratio for two affirmatives. The rival must support that observation. -/
def jointReportOdds (K : CodeLengths) (creator agent : WitnessLaw)
    (support : 0 < agent.both.val) : ℝ :=
  (codingPrior (K.bits H_creator) / codingPrior (K.bits H_agent)) *
    BayesFactor creator.both.val agent.both.val creator.both.property.1 support

theorem jointReportOdds_eq (creator agent : WitnessLaw) (support : 0 < agent.both.val) :
    jointReportOdds K creator agent support =
      (creator.both.val / agent.both.val) / (2 : ℝ) ^ K.extraBits := by
  rw [jointReportOdds, coding_weight_ratio, BayesFactor]
  ring

/-- For arbitrary conditional witness laws, the bit premium sets the exact
boundary for the joint likelihood ratio, including ties and zero Creator mass. -/
theorem joint_likelihood_ratio_threshold (creator agent : WitnessLaw)
    (support : 0 < agent.both.val) :
    let odds := jointReportOdds K creator agent support
    let ratio := creator.both.val / agent.both.val
    let penalty := (2 : ℝ) ^ K.extraBits
    (1 < odds ↔ penalty < ratio) ∧ (odds = 1 ↔ ratio = penalty) ∧
      (odds < 1 ↔ ratio < penalty) := by
  dsimp only
  rw [jointReportOdds_eq]
  have hp : 0 < (2 : ℝ) ^ K.extraBits := by positivity
  exact ⟨one_lt_div hp, div_eq_one_iff_eq hp.ne', div_lt_one hp⟩

/-- With probability `rate` the second report repeats the first. Otherwise
it is a fresh draw from the same forecast. The rows condition on yes and no. -/
def copyOrRedraw (p : BinaryForecast) (rate : unitInterval) : WitnessLaw :=
  let source : unitInterval := ⟨p.yes, p.yes_pos.le, p.yes_lt_one.le⟩
  ⟨source, ⟨Set.Icc.convexComb source 1 rate, Set.Icc.convexComb source 0 rate⟩⟩

theorem copyOrRedraw_endpoints (p : BinaryForecast) :
    (copyOrRedraw p 0).Independent ∧ (copyOrRedraw p 1).next = Channel.faithful := by
  constructor
  · apply (WitnessLaw.independent_iff _).2
    exact Or.inr (Or.inr (by simp [copyOrRedraw, Channel.slope]))
  · simp [copyOrRedraw, Channel.faithful]

theorem copyOrRedraw_marginals (p : BinaryForecast) (rate : unitInterval) :
    (copyOrRedraw p rate).first.val = p.yes ∧ (copyOrRedraw p rate).second.val = p.yes := by
  refine ⟨rfl, ?_⟩
  simp [copyOrRedraw, WitnessLaw.second, Channel.transmit]
  ring

theorem copyOrRedraw_both (p : BinaryForecast) (rate : unitInterval) :
    (copyOrRedraw p rate).both.val = (1 - rate.val) * p.yes ^ 2 + rate.val * p.yes := by
  simp [copyOrRedraw, WitnessLaw.both]
  ring

theorem copyOrRedraw_both_pos (p : BinaryForecast) (rate : unitInterval) :
    0 < (copyOrRedraw p rate).both.val := by
  change 0 < p.yes * ((1 - rate.val) * p.yes + rate.val * 1)
  apply mul_pos p.yes_pos
  nlinarith [mul_nonneg rate.property.1 (sub_nonneg.mpr p.yes_lt_one.le), p.yes_pos]

def copyOrRedrawOdds (K : CodeLengths) (c a : BinaryForecast) (rate : unitInterval) : ℝ :=
  jointReportOdds K (copyOrRedraw c rate) (copyOrRedraw a rate) (copyOrRedraw_both_pos a rate)

/-- If independent reports clear the premium and a single source falls short,
the two endpoint margins determine the unique interior copying rate that ties. -/
theorem copy_rate_threshold (c a : BinaryForecast) (rate : unitInterval)
    (independentLead : (2 : ℝ) ^ K.extraBits * a.yes ^ 2 < c.yes ^ 2)
    (copiedLoss : c.yes < (2 : ℝ) ^ K.extraBits * a.yes) :
    let gain := c.yes ^ 2 - (2 : ℝ) ^ K.extraBits * a.yes ^ 2
    let loss := (2 : ℝ) ^ K.extraBits * a.yes - c.yes
    let cutoff := gain / (gain + loss)
    let odds := copyOrRedrawOdds K c a rate
    0 < cutoff ∧ cutoff < 1 ∧ (1 < odds ↔ rate.val < cutoff) ∧
      (odds = 1 ↔ rate.val = cutoff) ∧ (odds < 1 ↔ cutoff < rate.val) := by
  let penalty := (2 : ℝ) ^ K.extraBits
  let gain := c.yes ^ 2 - penalty * a.yes ^ 2
  let loss := penalty * a.yes - c.yes
  have hg : 0 < gain := sub_pos.mpr independentLead
  have hl : 0 < loss := sub_pos.mpr copiedLoss
  have hs := add_pos hg hl
  have ha := copyOrRedraw_both_pos a rate
  have margin : (copyOrRedraw c rate).both.val - penalty * (copyOrRedraw a rate).both.val =
      gain - rate.val * (gain + loss) := by
    simp only [copyOrRedraw_both, gain, loss]
    ring
  obtain ⟨win, tie, lose⟩ :=
    joint_likelihood_ratio_threshold K (copyOrRedraw c rate) (copyOrRedraw a rate) ha
  change 0 < gain / (gain + loss) ∧ gain / (gain + loss) < 1 ∧ _
  refine ⟨div_pos hg hs, (div_lt_one hs).2 (lt_add_of_pos_right _ hl), ?_⟩
  change (1 < jointReportOdds K _ _ ha ↔ rate.val < gain / (gain + loss)) ∧
    (jointReportOdds K _ _ ha = 1 ↔ rate.val = gain / (gain + loss)) ∧
    (jointReportOdds K _ _ ha < 1 ↔ gain / (gain + loss) < rate.val)
  rw [win, tie, lose, lt_div_iff₀ ha, div_eq_iff ha.ne', div_lt_iff₀ ha,
    lt_div_iff₀ hs, eq_div_iff hs.ne', div_lt_iff₀ hs]
  change (penalty * _ < _ ↔ _) ∧ (_ = penalty * _ ↔ _) ∧ (_ < penalty * _ ↔ _)
  refine ⟨?_, ?_, ?_⟩ <;> constructor <;> intro h <;> linarith only [h, margin]

/-- Both trial keys have the same marginal forecast under each reading. -/
def trialProvenanceOdds (rate : unitInterval) : ℝ :=
  copyOrRedrawOdds trialCode ((trialTest .mediation).forecast H_creator)
    ((trialTest .mediation).forecast H_agent) rate

theorem trial_provenance_odds (rate : unitInterval) :
    trialProvenanceOdds rate = (9 + 3 * rate.val) / (4 * (1 + 3 * rate.val)) := by
  rw [trialProvenanceOdds, copyOrRedrawOdds, jointReportOdds_eq, copyOrRedraw_both,
    copyOrRedraw_both]
  have ha := copyOrRedraw_both_pos ((trialTest .mediation).forecast H_agent) rate
  rw [copyOrRedraw_both] at ha
  rw [div_div, div_eq_div_iff (mul_pos ha (by positivity)).ne'
    (by linarith [rate.property.1] : 4 * (1 + 3 * rate.val) ≠ 0)]
  norm_num [trialCode, trialTest, H_creator, H_agent, ForecastLevel.forecast]
  ring

theorem trial_provenance_threshold (rate : unitInterval) :
    (1 < trialProvenanceOdds rate ↔ rate.val < 5 / 9) ∧
    (trialProvenanceOdds rate = 1 ↔ rate.val = 5 / 9) ∧
    (trialProvenanceOdds rate < 1 ↔ 5 / 9 < rate.val) := by
  have threshold := copy_rate_threshold trialCode ((trialTest .mediation).forecast H_creator)
    ((trialTest .mediation).forecast H_agent) rate
  norm_num [trialProvenanceOdds, trialCode, trialTest, H_creator, H_agent, ForecastLevel.forecast]
    at threshold ⊢
  exact threshold

/-- Holding the forecasts and coding weights fixed, independent affirmatives
give the two-key panel odds. A perfect copy gives the one-source odds. -/
theorem copied_report_reverses_trial :
    trialProvenanceOdds 0 = creatorOdds trialInquiry trialCode (affirmative {.mediation, .identity}) ∧
    trialProvenanceOdds 1 = creatorOdds trialInquiry trialCode (affirmative {.mediation}) ∧
    trialProvenanceOdds 0 = 9 / 4 ∧ trialProvenanceOdds 1 = 3 / 4 ∧
    1 < trialProvenanceOdds 0 ∧ trialProvenanceOdds 1 < 1 := by
  have distinct : Trial.mediation ≠ Trial.identity := by decide
  norm_num [trial_provenance_odds, trial_odds, distinct]

/-! ## Sharpness for every positive bit premium -/

/-- One investigation of a specified question can realize any positive posterior
odds, with strictly interior Bernoulli forecasts and the common evidence fixed. -/
theorem realize_target_odds (q : Question) (target : PositiveOdds) :
    ∃ I : Inquiry Unit, SharedEvidence I ∧ (I.test ()).question = q ∧
      creatorOdds I K (affirmative {()}) = target.val := by
  let penalty := (2 : ℝ) ^ K.extraBits
  have hp : 0 < penalty := pow_pos (by norm_num) _
  obtain ⟨c, a, hc, ha, _, ratio⟩ := positive_ratio_realizable
    (⟨target.val * penalty, mul_pos target.property hp⟩ : PositiveOdds)
  let tests : Unit → ReportTest := fun _ => ⟨q, fun
    | .selfRevelation => ⟨c.val, c.property.1, hc⟩
    | .commissioned => ⟨a.val, a.property.1, ha⟩⟩
  refine ⟨sharedInquiry tests, sharedInquiry_agrees tests, rfl, ?_⟩
  rw [odds_after_shared_evidence _ _ _ (sharedInquiry_agrees tests)]
  have factor : prerogativeBF (sharedInquiry tests) (affirmative {()}) = target.val * penalty := by
    simpa [prerogativeBF, reportBF, sharedInquiry, tests, affirmative, outcomeLikelihood,
      H_creator, H_agent, BayesFactor] using ratio
  rw [factor]
  exact mul_div_cancel_right₀ _ hp.ne'

/-- Equality at the critical Bayes factor is attainable for every bit gap. -/
theorem critical_factor_realizable (q : Question) :
    ∃ I : Inquiry Unit, SharedEvidence I ∧ (I.test ()).question = q ∧
      prerogativeBF I (affirmative {()}) = (2 : ℝ) ^ K.extraBits ∧
      posterior I K (affirmative {()}) H_creator = posterior I K (affirmative {()}) H_agent := by
  obtain ⟨I, shared, topic, tie⟩ := realize_target_odds K q ⟨1, zero_lt_one⟩
  exact ⟨I, shared, topic, (posterior_tie_iff I K _ shared).1 tie,
    (div_eq_one_iff_eq (posterior_pos I K _ H_agent).ne').1 tie⟩

/-! ## Odds when the background factors are not neutral -/

/-- Posterior odds with no assumption about cosmology or vindication. The two
background factors multiply the report factor and the bit premium divides the product. -/
theorem creatorOdds_eq :
    creatorOdds I K D =
      BF_cosmo I * BF_miracle I * prerogativeBF I D / (2 : ℝ) ^ K.extraBits := by
  unfold creatorOdds posterior
  rw [div_div_div_cancel_right₀ (add_pos (weight_pos I K D _) (weight_pos I K D _)).ne']
  unfold weight
  rw [mul_div_mul_comm, coding_weight_ratio, likelihood_ratio]
  ring

/-- The exact threshold against a rival who does not grant equal background forecasts.
All of the evidence together must clear the bit premium. -/
theorem general_discriminating_evidence :
    1 < creatorOdds I K D ↔
      (2 : ℝ) ^ K.extraBits < BF_cosmo I * BF_miracle I * prerogativeBF I D := by
  rw [creatorOdds_eq, one_lt_div (by positivity)]

theorem general_tie_iff :
    creatorOdds I K D = 1 ↔
      BF_cosmo I * BF_miracle I * prerogativeBF I D = (2 : ℝ) ^ K.extraBits := by
  rw [creatorOdds_eq, div_eq_one_iff_eq (by positivity)]

theorem general_agent_leads_iff :
    creatorOdds I K D < 1 ↔
      BF_cosmo I * BF_miracle I * prerogativeBF I D < (2 : ℝ) ^ K.extraBits := by
  rw [creatorOdds_eq, div_lt_one (by positivity)]

/-- Granting shared evidence recovers the earlier formula as a special case. -/
theorem odds_after_shared_evidence_of_general (shared : SharedEvidence I) :
    creatorOdds I K D = prerogativeBF I D / (2 : ℝ) ^ K.extraBits := by
  rw [creatorOdds_eq, (neutral_cosmology_iff I).2 shared.cosmology,
    (neutral_miracle_iff I).2 shared.vindication, one_mul, one_mul]

/-! ## Description lengths with no built-in direction (symmetric signed odds)

In the earlier conservative sections, `CodeLengths` hard-coded that `H_creator`
paid strictly more specification bits than `H_agent`. Here we drop that
one-sided concession completely: `SignedCodeLengths` takes both `creatorBits`
and `agentBits` symmetrically, so the coding-prior multiplier is
`2^agentBits / 2^creatorBits = 2^(-d)` where `d = creatorBits - agentBits` can
be positive, zero, or negative.

This section supplies the exact signed-odds theorems consumed by
`DDF.Kernel.LogicEngine.evalHinge3`:
- `signedOdds_eq`: `signedOdds = BF_cosmo * BF_miracle * prerogativeBF * 2^agentBits / 2^creatorBits`.
- `signed_discriminating_evidence`, `signed_tie_iff`, `signed_agent_leads_iff`:
  the exact threshold that flips the verdict between Creator (`> 1`), tie
  (`= 1`), and Commissioned Agent (`< 1`). -/

/-- Symmetric specification lengths (in bits) for both Hinge 3 readings. Neither
reading is assumed shorter in advance, so the sign of `d = creatorBits - agentBits`
is an explicit input. -/
structure SignedCodeLengths where
  /-- Specification length (bits) of the Creator self-revelation reading. -/
  creatorBits : ℕ
  /-- Specification length (bits) of the commissioned-agent reading. -/
  agentBits : ℕ

/-- Look up the bit length assigned to reading `h` under `SignedCodeLengths`. -/
def SignedCodeLengths.bits (L : SignedCodeLengths) : Reading → ℕ
  | .commissioned => L.agentBits
  | .selfRevelation => L.creatorBits

/-- Embed the conservative steelman `CodeLengths` into `SignedCodeLengths` by
setting `creatorBits = agentBits + extraBits`. -/
def CodeLengths.toSigned (K : CodeLengths) : SignedCodeLengths :=
  ⟨K.agentBits + K.extraBits, K.agentBits⟩

/-- Embedding `K` via `toSigned` preserves the bit length of both readings. -/
theorem CodeLengths.toSigned_bits (K : CodeLengths) (h : Reading) :
    K.toSigned.bits h = K.bits h := by
  cases h <;> rfl

/-- Symmetric coding-prior ratio:
`2^(-creatorBits) / 2^(-agentBits) = 2^agentBits / 2^creatorBits = 2^(-d)`
where `d = creatorBits - agentBits`. -/
theorem signed_coding_ratio (L : SignedCodeLengths) :
    codingPrior (L.bits H_creator) / codingPrior (L.bits H_agent) =
      (2 : ℝ) ^ L.agentBits / (2 : ℝ) ^ L.creatorBits := by
  change (1 / 2 : ℝ) ^ L.creatorBits / (1 / 2 : ℝ) ^ L.agentBits = _
  rw [one_div, inv_pow, inv_pow]
  field_simp

/-- Unnormalized signed posterior weight `2^(-L.bits h) * likelihood`. -/
def signedWeight (I : Inquiry ι) (L : SignedCodeLengths) (D : Dossier ι) (h : Reading) : ℝ :=
  codingPrior (L.bits h) * likelihood I D h

/-- Signed posterior weight is strictly positive for both readings. -/
theorem signedWeight_pos (I : Inquiry ι) (L : SignedCodeLengths) (D : Dossier ι) (h : Reading) :
    0 < signedWeight I L D h :=
  mul_pos (codingPrior_pos _) (likelihood_pos I D h)

/-- Normalized posterior probability under symmetric code lengths `L`. -/
def signedPosterior (I : Inquiry ι) (L : SignedCodeLengths) (D : Dossier ι) (h : Reading) : ℝ :=
  signedWeight I L D h / (signedWeight I L D H_creator + signedWeight I L D H_agent)

/-- The two normalized signed posteriors sum to `1`. -/
theorem signedPosteriors_sum_one (I : Inquiry ι) (L : SignedCodeLengths) (D : Dossier ι) :
    signedPosterior I L D H_creator + signedPosterior I L D H_agent = 1 := by
  unfold signedPosterior
  rw [← add_div, div_self (add_pos (signedWeight_pos I L D _) (signedWeight_pos I L D _)).ne']

/-- Symmetric posterior odds `P(H_creator | D) / P(H_agent | D)`. -/
def signedOdds (I : Inquiry ι) (L : SignedCodeLengths) (D : Dossier ι) : ℝ :=
  signedPosterior I L D H_creator / signedPosterior I L D H_agent

/-- Flagship Hinge 3 exact signed-odds equation:
`signedOdds = BF_cosmo * BF_miracle * prerogativeBF * 2^agentBits / 2^creatorBits`.
Both readings' description lengths enter symmetrically via `2^(-d)` where
`d = creatorBits - agentBits`, so simplicity can favor either side. -/
theorem signedOdds_eq (I : Inquiry ι) (L : SignedCodeLengths) (D : Dossier ι) :
    signedOdds I L D =
      BF_cosmo I * BF_miracle I * prerogativeBF I D * (2 : ℝ) ^ L.agentBits /
        (2 : ℝ) ^ L.creatorBits := by
  unfold signedOdds signedPosterior
  rw [div_div_div_cancel_right₀
    (add_pos (signedWeight_pos I L D _) (signedWeight_pos I L D _)).ne']
  unfold signedWeight
  rw [mul_div_mul_comm, signed_coding_ratio, likelihood_ratio]
  ring

/-- Verdict-flip criterion (Creator leads): `signedOdds > 1` iff total evidence
weighted by `2^agentBits` strictly exceeds `2^creatorBits`. -/
theorem signed_discriminating_evidence (I : Inquiry ι) (L : SignedCodeLengths) (D : Dossier ι) :
    1 < signedOdds I L D ↔
      (2 : ℝ) ^ L.creatorBits <
        BF_cosmo I * BF_miracle I * prerogativeBF I D * (2 : ℝ) ^ L.agentBits := by
  rw [signedOdds_eq, one_lt_div (by positivity)]

/-- Verdict-flip criterion (exact tie): `signedOdds = 1` iff total evidence
weighted by `2^agentBits` equals `2^creatorBits`. -/
theorem signed_tie_iff (I : Inquiry ι) (L : SignedCodeLengths) (D : Dossier ι) :
    signedOdds I L D = 1 ↔
      BF_cosmo I * BF_miracle I * prerogativeBF I D * (2 : ℝ) ^ L.agentBits =
        (2 : ℝ) ^ L.creatorBits := by
  rw [signedOdds_eq, div_eq_one_iff_eq (by positivity)]

/-- Verdict-flip criterion (Commissioned Agent leads): `signedOdds < 1` iff
total evidence weighted by `2^agentBits` falls short of `2^creatorBits`. -/
theorem signed_agent_leads_iff (I : Inquiry ι) (L : SignedCodeLengths) (D : Dossier ι) :
    signedOdds I L D < 1 ↔
      BF_cosmo I * BF_miracle I * prerogativeBF I D * (2 : ℝ) ^ L.agentBits <
        (2 : ℝ) ^ L.creatorBits := by
  rw [signedOdds_eq, div_lt_one (by positivity)]

/-- Signed odds under shared background evidence (`BF_cosmo = BF_miracle = 1`). -/
theorem signedOdds_shared (I : Inquiry ι) (L : SignedCodeLengths) (D : Dossier ι)
    (shared : SharedEvidence I) :
    signedOdds I L D =
      prerogativeBF I D * (2 : ℝ) ^ L.agentBits / (2 : ℝ) ^ L.creatorBits := by
  rw [signedOdds_eq, (neutral_cosmology_iff I).2 shared.cosmology,
    (neutral_miracle_iff I).2 shared.vindication, one_mul, one_mul]

/-- Under shared background evidence, Creator leads iff `prerogativeBF` clears
the signed coding threshold `2^(creatorBits - agentBits)`. -/
theorem signed_shared_discriminating_evidence (I : Inquiry ι) (L : SignedCodeLengths)
    (D : Dossier ι) (shared : SharedEvidence I) :
    1 < signedOdds I L D ↔
      (2 : ℝ) ^ L.creatorBits < prerogativeBF I D * (2 : ℝ) ^ L.agentBits := by
  rw [signedOdds_shared I L D shared, one_lt_div (by positivity)]

/-- Consistency check: evaluating `signedOdds` at `K.toSigned` recovers the
conservative `creatorOdds` identically. -/
theorem creatorOdds_eq_signedOdds : creatorOdds I K D = signedOdds I K.toSigned D := by
  rw [creatorOdds_eq, signedOdds_eq]
  change _ = _ * (2 : ℝ) ^ K.agentBits / (2 : ℝ) ^ (K.agentBits + K.extraBits)
  rw [pow_add]
  field_simp

/-- When both readings have equal description length (`creatorBits = agentBits`,
so `d = 0`), the coding ratio is `1` and the evidence product decides alone. -/
theorem equal_lengths_odds (I : Inquiry ι) (L : SignedCodeLengths) (D : Dossier ι)
    (equal : L.creatorBits = L.agentBits) :
    signedOdds I L D = BF_cosmo I * BF_miracle I * prerogativeBF I D := by
  rw [signedOdds_eq, equal, mul_div_assoc, div_self (by positivity), mul_one]

/-- With shared background evidence and an empty report dossier (`D.tested = ∅`),
the verdict is determined solely by which reading has the shorter specification
length: Creator wins iff `creatorBits < agentBits`, ties iff equal, and Agent
wins iff `agentBits < creatorBits`. -/
theorem signed_shared_miracle_alone (I : Inquiry ι) (L : SignedCodeLengths) (D : Dossier ι)
    (shared : SharedEvidence I) (empty : D.tested = ∅) :
    signedOdds I L D = (2 : ℝ) ^ L.agentBits / (2 : ℝ) ^ L.creatorBits ∧
      (1 < signedOdds I L D ↔ L.creatorBits < L.agentBits) ∧
      (signedOdds I L D = 1 ↔ L.creatorBits = L.agentBits) ∧
      (signedOdds I L D < 1 ↔ L.agentBits < L.creatorBits) := by
  have neutral : prerogativeBF I D = 1 := by simp [prerogativeBF, empty]
  have odds : signedOdds I L D = (2 : ℝ) ^ L.agentBits / (2 : ℝ) ^ L.creatorBits := by
    rw [signedOdds_shared I L D shared, neutral, one_mul]
  have two : (1 : ℝ) < 2 := by norm_num
  refine ⟨odds, ?_, ?_, ?_⟩
  · rw [odds, one_lt_div (by positivity)]
    exact pow_lt_pow_iff_right₀ two
  · rw [odds, div_eq_one_iff_eq (by positivity)]
    exact ⟨fun h => (pow_right_injective₀ (by norm_num) two.ne' h).symm,
      fun h => by rw [h]⟩
  · rw [odds, div_lt_one (by positivity)]
    exact pow_lt_pow_iff_right₀ two

end

end DDF.Hinges.CreatorVsCommissionedAgentHinge
