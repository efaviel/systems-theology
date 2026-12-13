import DDF.Epistemology
import DDF.Foundations.FrechetCouplingAndCommonShock
import DDF.Foundations.ProbabilityAndBayesianInference
import DDF.Reality.WorldviewComparisonEngine
import DDF.Reality.HumanBecomingAndDevelopment
import DDF.Meta.WorldviewParetoFrontier
import DDF.FrontierDiscovery.LatentCopyNonMonotoneUnanimityTestimony
import DDF.FrontierDiscovery.AumannWassersteinDisagreementBound
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# Whole-Account Comparison in Chapter 42

- **Purpose:** Formal comparative models for Chapter 42 (`c42-comparison`): 4-account and 6-account scoring, real-valued Bayes-factor thresholds with six residual costs, withheld-vs-inconclusive reporting, and sharp Fréchet historical dependence bounds.
- **Claims and Loci Covered:** Chapter 42 (`c42-comparison`, `c42-verdict`); Appendix B Claims `M0`, `M1`, `15A`, `36`.
- **Formal Boundaries:** Weighting policies are explicit sensitivity parameters (`ch42_authorial_vs_competitive_weighting`, `decisive_impersonal_lead`), never an unformalized "reasonable judge" filter. At reporting margin `m`, the Christian account wins exactly when `H > m * P`; for `m > 1`, `P < H <= m * P` gives a strict odds lead with a competitive rating.
- **Connected Hinges and Frontier Modules:** `DDF.Meta.WorldviewParetoFrontier`, `DDF.FrontierDiscovery.LatentCopyNonMonotoneUnanimityTestimony` (`exists_unanimity_decrease`), and `DDF.FrontierDiscovery.AumannWassersteinDisagreementBound`; bridged with `DDF.UnifiedReality.DomainSynthesisBridges.MasterGrandSynthesisBridge` (`five_remaining_philosophical_hinges`) in `DDF.Bridge.CorpusToReality`.
-/

namespace DDF.WholeAccount

open DDF.Epistemology
open DDF.Foundations DDF.Reality
open ProbabilityAndBayesianInference (PointFit PositiveOdds Likelihood Margin)
open WorldviewComparisonEngine (EvidenceRegister WorldviewAccount Schedule)

/-- Four predictive models in the Chapter 42 comparison. General theism here
predicts divine restoration without a specific identification of the creator. -/
inductive Account where
  | christianPersonalLogos | strongestImpersonalGround | generalTheism | experientialResurrectionRival
  deriving DecidableEq, Repr

instance : Fintype Account where
  elems := {.christianPersonalLogos, .strongestImpersonalGround, .generalTheism, .experientialResurrectionRival}
  complete a := by cases a <;> decide

inductive SourceHypothesis where
  | personal | impersonal | unspecified
  deriving DecidableEq, Repr

inductive EventHypothesis where
  | bodilyRestoration | experiential | unspecified
  deriving DecidableEq, Repr

def Account.source : Account → SourceHypothesis
  | .strongestImpersonalGround => .impersonal
  | .christianPersonalLogos | .generalTheism => .personal
  | .experientialResurrectionRival => .unspecified

def Account.event : Account → EventHypothesis
  | .christianPersonalLogos | .generalTheism => .bodilyRestoration
  | .experientialResurrectionRival => .experiential
  | .strongestImpersonalGround => .unspecified

/-- A withheld judgment contributes zero. A contrary finding counts in the
opposite direction to affirmation. -/
inductive Finding where
  | withheld | affirmed | contrary
  deriving DecidableEq, Repr

def Finding.credit (f : Finding) (weight : Int) : Int :=
  match f with
  | .withheld => 0
  | .affirmed => weight
  | .contrary => -weight

def Finding.ofCredit (credited : Bool) : Finding := if credited then .affirmed else .withheld

structure EvidenceProfile where
  sharedScienceExplained : Bool
  sufferingAndNonbeliefCost : Bool
  sourceReasonsCredited : Bool
  testimony : Finding
  vacancy : Finding
  identification : Finding
  deriving DecidableEq, Repr

structure WeightingPolicy where
  economyAdvantageWeight : Nat
  sufferingCostWeight : Nat
  impersonalSufferingCost : Nat := 0
  sourcePersonalFidelityWeight : Nat
  testimonyWeight : Nat
  vacancyWeight : Nat
  experientialTestimonyWeight : Nat
  experientialVacancyCost : Nat
  creatorIdentificationWeight : Nat
  generalTheismBaseline : Int := 0
  deriving DecidableEq, Repr

def WeightingPolicy.baseline (w : WeightingPolicy) (a : Account) : Int :=
  match a.source with
  | .impersonal => w.economyAdvantageWeight
  | .personal => if a = .generalTheism then w.generalTheismBaseline else 0
  | .unspecified => 0

def WeightingPolicy.suffering (w : WeightingPolicy) (s : SourceHypothesis) : Int :=
  match s with
  | .personal => w.sufferingCostWeight
  | .impersonal => w.impersonalSufferingCost
  | .unspecified => 0

inductive ScoreItem where
  | science | sourceReasons | testimony | vacancy | identification | suffering
  deriving DecidableEq, Repr

instance : Fintype ScoreItem where
  elems := {.science, .sourceReasons, .testimony, .vacancy, .identification, .suffering}
  complete i := by cases i <;> decide

def ScoreItem.weight (i : ScoreItem) (w : WeightingPolicy) (a : Account) : Int :=
  match i with
  | .science => 10
  | .sourceReasons => if a.source = .personal then w.sourcePersonalFidelityWeight else 0
  | .testimony => match a.event with
    | .bodilyRestoration => w.testimonyWeight
    | .experiential => w.experientialTestimonyWeight
    | .unspecified => 0
  | .vacancy => match a.event with
    | .bodilyRestoration => w.vacancyWeight
    | .experiential => -(w.experientialVacancyCost : Int)
    | .unspecified => 0
  | .identification => if a = .christianPersonalLogos then w.creatorIdentificationWeight else 0
  | .suffering => -w.suffering a.source

def scoreAccount (ev : EvidenceProfile) (w : WeightingPolicy) (a : Account) : Int :=
  w.baseline a + (Finding.ofCredit ev.sharedScienceExplained).credit (ScoreItem.weight .science w a) +
    (Finding.ofCredit ev.sourceReasonsCredited).credit (ScoreItem.weight .sourceReasons w a) +
    ev.testimony.credit (ScoreItem.weight .testimony w a) + ev.vacancy.credit (ScoreItem.weight .vacancy w a) +
    ev.identification.credit (ScoreItem.weight .identification w a) -
    (if ev.sufferingAndNonbeliefCost then w.suffering a.source else 0)

def reportFit (left right : Account) : PointFit → PublicExplanatoryFit × Option Account
  | .leftWins => (.superiorFit, some left)
  | .competitive => (.competitive, none)
  | .rightWins => (.superiorFit, some right)

def scoreFit (ev : EvidenceProfile) (w : WeightingPolicy) (a b : Account)
    (width : Set.Ici (0 : Int)) : PointFit :=
  ProbabilityAndBayesianInference.rateGap (scoreAccount ev w a - scoreAccount ev w b) width

def christianVsImpersonalVerdict (ev : EvidenceProfile) (w : WeightingPolicy) :
    (PublicExplanatoryFit × Option Account) × WarrantOrigin :=
  let a := Account.christianPersonalLogos
  let b := Account.strongestImpersonalGround
  (reportFit a b (scoreFit ev w a b ⟨2, by decide⟩), .authorialJudgment)

def scienceAlone : EvidenceProfile :=
  ⟨true, false, false, .withheld, .withheld, .withheld⟩

theorem impersonal_economy_advantage_on_shared_science_alone
    (w : WeightingPolicy) (hEcon : w.economyAdvantageWeight > 0) :
    scoreAccount scienceAlone w .strongestImpersonalGround >
    scoreAccount scienceAlone w .christianPersonalLogos := by
  simpa [scienceAlone, scoreAccount, Finding.ofCredit, Finding.credit, ScoreItem.weight,
    WeightingPolicy.baseline, Account.source] using hEcon

/-- With identification withheld, the two restoration models tie exactly when
their remaining baseline weights agree. -/
theorem without_creator_identification_christian_equals_general_theism
    (ev : EvidenceProfile) (w : WeightingPolicy) (h : ev.identification = .withheld) :
    scoreAccount ev w .christianPersonalLogos = scoreAccount ev w .generalTheism ↔
      w.generalTheismBaseline = 0 := by
  simp [scoreAccount, h, Finding.credit, ScoreItem.weight, WeightingPolicy.baseline,
    Account.source, Account.event]

def fullCh42Evidence : EvidenceProfile := ⟨true, true, true, .affirmed, .affirmed, .affirmed⟩

def ddfAuthorialWeights : WeightingPolicy where
  economyAdvantageWeight := 3
  sufferingCostWeight := 4
  sourcePersonalFidelityWeight := 3
  testimonyWeight := 2
  vacancyWeight := 3
  experientialTestimonyWeight := 4
  experientialVacancyCost := 1
  creatorIdentificationWeight := 2

def impersonalCompetitiveWeights : WeightingPolicy :=
  { ddfAuthorialWeights with
    economyAdvantageWeight := 5, sufferingCostWeight := 5
    sourcePersonalFidelityWeight := 2, vacancyWeight := 2 }

theorem ch42_authorial_vs_competitive_weighting :
    christianVsImpersonalVerdict fullCh42Evidence ddfAuthorialWeights =
      ((.superiorFit, some .christianPersonalLogos), .authorialJudgment) ∧
    christianVsImpersonalVerdict fullCh42Evidence impersonalCompetitiveWeights =
      ((.competitive, none), .authorialJudgment) := by decide

theorem decisive_impersonal_lead :
    let w := { ddfAuthorialWeights with economyAdvantageWeight := 100 }
    scoreAccount fullCh42Evidence w .christianPersonalLogos = 16 ∧
    scoreAccount fullCh42Evidence w .strongestImpersonalGround = 110 ∧
    christianVsImpersonalVerdict fullCh42Evidence w =
      ((.superiorFit, some .strongestImpersonalGround), .authorialJudgment) := by decide

/-- A nonempty family of admissible evidence and weight choices has a definite
public report exactly when all of its point comparisons agree. -/
def scoreFamilyVerdict (a b : Account) (width : Set.Ici (0 : Int))
    (first : EvidenceProfile × WeightingPolicy) (others : List (EvidenceProfile × WeightingPolicy)) :
    PublicExplanatoryFit × Option Account :=
  let fit (p : EvidenceProfile × WeightingPolicy) := scoreFit p.1 p.2 a b width
  if others.all (fun p => fit p == fit first) then reportFit a b (fit first)
  else (.underdetermined, none)

theorem scoreFamily_underdetermined_iff (a b : Account) (width : Set.Ici (0 : Int))
    (first : EvidenceProfile × WeightingPolicy) (others : List (EvidenceProfile × WeightingPolicy)) :
    scoreFamilyVerdict a b width first others = (.underdetermined, none) ↔
      ∃ p ∈ others, scoreFit p.1 p.2 a b width ≠ scoreFit first.1 first.2 a b width := by
  have definite (f : PointFit) : reportFit a b f ≠ (.underdetermined, none) := by
    cases f <;> simp [reportFit]
  simp [scoreFamilyVerdict, List.all_eq_true, definite]

theorem disagreement_between_weightings_is_underdetermined :
    scoreFamilyVerdict .christianPersonalLogos .strongestImpersonalGround ⟨2, by decide⟩
      (fullCh42Evidence, ddfAuthorialWeights) [(fullCh42Evidence, impersonalCompetitiveWeights)] =
      (.underdetermined, none) := by decide

/-- Under fixed forecasts each of these two accounts can beat all three rivals.
Only the creator-identification observation changes. -/
theorem identification_changes_four_way_winner :
    (∀ a : Account, a ≠ .christianPersonalLogos →
      scoreAccount fullCh42Evidence ddfAuthorialWeights a <
      scoreAccount fullCh42Evidence ddfAuthorialWeights .christianPersonalLogos) ∧
    (let ev := { fullCh42Evidence with identification := .contrary }
     ∀ a : Account, a ≠ .generalTheism →
       scoreAccount ev ddfAuthorialWeights a < scoreAccount ev ddfAuthorialWeights .generalTheism) := by
  dsimp only
  constructor <;> intro a <;> cases a <;> decide

/-- Under the same policy these opposite strict leads land exactly on the
two competitive boundaries when the reporting tolerance is two points. -/
theorem identification_at_both_score_endpoints :
    let c := Account.christianPersonalLogos
    let g := Account.generalTheism
    let yes := fullCh42Evidence
    let no := { yes with identification := .contrary }
    let w := ddfAuthorialWeights
    let width : Set.Ici (0 : Int) := ⟨2, by decide⟩
    scoreAccount yes w c - scoreAccount yes w g = 2 ∧
      scoreAccount no w c - scoreAccount no w g = -2 ∧
      scoreFit yes w c g width = .competitive ∧ scoreFit no w c g width = .competitive := by decide

theorem experiential_score_independent_of_impersonal_economy (ev : EvidenceProfile)
    (w : WeightingPolicy) (n : Nat) :
    scoreAccount ev { w with economyAdvantageWeight := n } .experientialResurrectionRival =
      scoreAccount ev w .experientialResurrectionRival := rfl

def weakenedVacancyEvidence : EvidenceProfile := { fullCh42Evidence with vacancy := .withheld }

/-- A value-sensitive impersonal rival can incur a suffering cost alongside
the personal-source accounts. Vacancy is adverse to the event-only rival. -/
theorem every_account_faces_an_adverse_observation :
    let w := { ddfAuthorialWeights with impersonalSufferingCost := 1 }
    (∀ a : Account, a.source ≠ .unspecified →
      scoreAccount fullCh42Evidence w a <
        scoreAccount { fullCh42Evidence with sufferingAndNonbeliefCost := false } w a) ∧
    scoreAccount fullCh42Evidence w .experientialResurrectionRival <
      scoreAccount weakenedVacancyEvidence w .experientialResurrectionRival := by
  dsimp only
  exact ⟨fun a => by cases a <;> decide, by decide⟩

theorem withdrawing_vacancy_weakens_christian_against_experiential_rival :
    scoreAccount fullCh42Evidence ddfAuthorialWeights .christianPersonalLogos >
      scoreAccount fullCh42Evidence ddfAuthorialWeights .experientialResurrectionRival ∧
    scoreAccount weakenedVacancyEvidence ddfAuthorialWeights .experientialResurrectionRival >
      scoreAccount weakenedVacancyEvidence ddfAuthorialWeights .christianPersonalLogos := by decide

def vacancyMargin (ev : EvidenceProfile) (w : WeightingPolicy) : Int :=
  scoreAccount ev w .christianPersonalLogos - scoreAccount ev w .experientialResurrectionRival

theorem vacancy_withdrawal_margin (w : WeightingPolicy) (ev : EvidenceProfile)
    (h : ev.vacancy = .affirmed) :
    vacancyMargin ev w - vacancyMargin { ev with vacancy := .withheld } w =
      (w.vacancyWeight : Int) + w.experientialVacancyCost := by
  simp only [vacancyMargin, scoreAccount, h, Finding.credit, ScoreItem.weight, Account.event]
  omega

theorem vacancy_withdrawal_reverses_iff (w : WeightingPolicy) (ev : EvidenceProfile)
    (h : ev.vacancy = .affirmed) (lead : 0 < vacancyMargin ev w) :
    (0 < vacancyMargin ev w ∧ vacancyMargin { ev with vacancy := .withheld } w < 0) ↔
      vacancyMargin ev w < (w.vacancyWeight : Int) + w.experientialVacancyCost := by
  have loss := vacancy_withdrawal_margin w ev h
  omega

theorem vacancy_loss_can_preserve_lead :
    let w := { ddfAuthorialWeights with creatorIdentificationWeight := 8 }
    0 < vacancyMargin weakenedVacancyEvidence w ∧
      vacancyMargin weakenedVacancyEvidence w < vacancyMargin fullCh42Evidence w := by decide

noncomputable section
/-- Pairwise comparison, conditional on the chosen source background. Later Bayes
factors condition on all earlier evidence. Neutral or withheld credit has factor 1. -/
structure OddsWeights where
  priorOdds : ℝ
  BF_sci : ℝ
  BF_suff : ℝ
  BF_res : ℝ
  BF_cid : ℝ
  prior_pos : 0 < priorOdds
  economy_penalty : priorOdds < 1
  sci_pos : 0 < BF_sci
  suff_pos : 0 < BF_suff
  res_pos : 0 < BF_res
  cid_pos : 0 < BF_cid

/-- Base odds, before any residual cost. -/
def OddsWeights.posteriorOdds (w : OddsWeights) : ℝ :=
  ProbabilityAndBayesianInference.PosteriorOdds w.priorOdds [w.BF_sci, w.BF_suff, w.BF_res, w.BF_cid]

theorem OddsWeights.posteriorOdds_eq_product (w : OddsWeights) :
    w.posteriorOdds = w.priorOdds * w.BF_sci * w.BF_suff * w.BF_res * w.BF_cid := by
  simp [OddsWeights.posteriorOdds, ProbabilityAndBayesianInference.PosteriorOdds, mul_assoc]

theorem OddsWeights.posterior_pos (w : OddsWeights) : 0 < w.posteriorOdds := by
  rw [w.posteriorOdds_eq_product]
  exact mul_pos (mul_pos (mul_pos (mul_pos w.prior_pos w.sci_pos) w.suff_pos) w.res_pos) w.cid_pos

/-- Two probabilities in (0,1], in Christian/impersonal order. For an evidence
stage these are conditional on the respective account and the preceding stages. -/
structure ProbabilityPair where
  christian : Likelihood
  impersonal : Likelihood

def ProbabilityPair.ratio (p : ProbabilityPair) : ℝ :=
  ProbabilityAndBayesianInference.BayesFactor p.christian p.impersonal p.christian.property.1.le
    p.impersonal.property.1

theorem ProbabilityPair.ratio_pos (p : ProbabilityPair) : 0 < p.ratio :=
  div_pos p.christian.property.1 p.impersonal.property.1

/-- Any positive real ratio is attainable, even by a pair that sums to one. -/
theorem positive_ratio_realizable (r : ℝ) (hr : 0 < r) :
    ∃ p : ProbabilityPair, p.ratio = r ∧ p.christian.val + p.impersonal.val = 1 := by
  obtain ⟨p, q, _, _, total, ratio⟩ := ProbabilityAndBayesianInference.positive_ratio_realizable ⟨r, hr⟩
  exact ⟨⟨p, q⟩, ratio, total⟩

/-- Choose one normalized realization of a supplied ratio for the engine adapter. -/
def pairOfRatio (r : PositiveOdds) : ProbabilityPair :=
  (positive_ratio_realizable r.val r.property).choose

theorem pairOfRatio_spec (r : PositiveOdds) :
    (pairOfRatio r).ratio = r.val ∧
    (pairOfRatio r).christian.val + (pairOfRatio r).impersonal.val = 1 :=
  (positive_ratio_realizable r.val r.property).choose_spec

def ProbabilityPair.update (p evidence : ProbabilityPair) : ProbabilityPair where
  christian := ⟨_, mul_pos p.christian.property.1 evidence.christian.property.1,
    (mul_le_of_le_one_left evidence.christian.property.1.le p.christian.property.2).trans
      evidence.christian.property.2⟩
  impersonal := ⟨_, mul_pos p.impersonal.property.1 evidence.impersonal.property.1,
    (mul_le_of_le_one_left evidence.impersonal.property.1.le p.impersonal.property.2).trans
      evidence.impersonal.property.2⟩

theorem ProbabilityPair.update_ratio (p evidence : ProbabilityPair) :
    (p.update evidence).ratio = p.ratio * evidence.ratio := by
  exact mul_div_mul_comm _ _ _ _

def OddsWeights.ofProbabilities (prior sci suff res cid : ProbabilityPair)
    (hEconomy : prior.christian.val < prior.impersonal.val) : OddsWeights where
  priorOdds := prior.ratio
  BF_sci := sci.ratio
  BF_suff := suff.ratio
  BF_res := res.ratio
  BF_cid := cid.ratio
  prior_pos := prior.ratio_pos
  economy_penalty := (div_lt_one prior.impersonal.property.1).2 hEconomy
  sci_pos := sci.ratio_pos
  suff_pos := suff.ratio_pos
  res_pos := res.ratio_pos
  cid_pos := cid.ratio_pos

/-- Algebraic cancellation of any common positive divisor. Interpreting the
quotient as conditional odds additionally requires a joint probability model. -/
theorem common_normalizer_cancellation (prior sci suff res cid : ProbabilityPair)
    (hEconomy : prior.christian.val < prior.impersonal.val) (normalizer : ℝ)
    (hMass : 0 < normalizer) :
    let joint := (((prior.update sci).update suff).update res).update cid
    (joint.christian.val / normalizer) / (joint.impersonal.val / normalizer) =
      (OddsWeights.ofProbabilities prior sci suff res cid hEconomy).posteriorOdds := by
  dsimp only
  rw [div_div_div_cancel_right₀ hMass.ne']
  change ((((prior.update sci).update suff).update res).update cid).ratio = _
  rw [OddsWeights.posteriorOdds_eq_product]
  simp only [ProbabilityPair.update_ratio, OddsWeights.ofProbabilities]

theorem impersonal_preferred_without_historical_credit (w : OddsWeights)
    (hShared : w.BF_sci = 1) (hAdverse : w.BF_suff ≤ 1)
    (hNoRes : w.BF_res = 1) (hNoCid : w.BF_cid = 1) : w.posteriorOdds < 1 := by
  simp only [OddsWeights.posteriorOdds_eq_product, hShared, hNoRes, hNoCid, mul_one]
  calc
    w.priorOdds * w.BF_suff ≤ w.priorOdds * 1 := mul_le_mul_of_nonneg_left hAdverse w.prior_pos.le
    _ < 1 := by simpa using w.economy_penalty

/-- Shared-science break-even for the base model. The final judgment has the
same break-even only when the residual product is one. -/
theorem posterior_odds_exact_threshold (w : OddsWeights) (hShared : w.BF_sci = 1) :
    (w.posteriorOdds > 1 ↔ 1 / (w.priorOdds * w.BF_suff) < w.BF_res * w.BF_cid) ∧
    (w.posteriorOdds = 1 ↔ w.BF_res * w.BF_cid = 1 / (w.priorOdds * w.BF_suff)) ∧
    (w.posteriorOdds < 1 ↔ w.BF_res * w.BF_cid < 1 / (w.priorOdds * w.BF_suff)) := by
  have hb := mul_pos w.prior_pos w.suff_pos
  simp only [OddsWeights.posteriorOdds_eq_product, hShared, mul_one, div_lt_iff₀ hb,
    eq_div_iff hb.ne', lt_div_iff₀ hb]
  constructor
  · rw [mul_comm (w.BF_res * w.BF_cid)]
    simp only [mul_assoc]
  constructor <;> simp only [mul_comm (w.BF_res * w.BF_cid) (w.priorOdds * w.BF_suff), mul_assoc]

theorem no_double_counting (bf : ℝ) (hPos : 0 < bf) (hInformative : bf ≠ 1) :
    bf ^ 2 ≠ bf := by
  simpa [ProbabilityAndBayesianInference.PosteriorOdds, sq] using
    (ProbabilityAndBayesianInference.duplicate_posteriorOdds_eq_iff zero_lt_one hPos).not.mpr hInformative

theorem double_counting_inflates_support (bf : ℝ) (hSupport : 1 < bf) : bf < bf ^ 2 := by
  simpa only [sq, mul_one] using
    (mul_lt_mul_of_pos_left hSupport (zero_lt_one.trans hSupport))

/-- For the very same observation E, its joint occurrence with itself has the
original likelihood, and the conditional factor on the second reading is 1.
The identities hold for any two likelihood assignments positive at E. -/
theorem shared_document_counts_once {Ω : Type*} (E : Set Ω) (pC pI : Set Ω → ℝ)
    (hC : 0 < pC E) (hI : 0 < pI E) (hInformative : pC E / pI E ≠ 1) :
    (pC (E ∩ E) / pC E) / (pI (E ∩ E) / pI E) = 1 ∧
    (pC E / pI E) ^ 2 ≠ pC (E ∩ E) / pI (E ∩ E) := by
  simpa only [Set.inter_self, div_self hC.ne', div_self hI.ne', div_one, true_and]
    using (no_double_counting _ (div_pos hC hI) hInformative)

/-- Residual pressures mentioned at c42-hiddenness-redress and c42-revision.
Economy is already in the prior, suffering and unequal encounter in BF_suff,
and uncertainty of the historical and identity judgments in BF_res and BF_cid. -/
inductive FurtherCost where
  | receivedCommand
  | hereditaryOwnership
  | embodiedFidelity
  | finalityWarnings
  | disputedAuthority
  | personalContinuity
  deriving DecidableEq

instance : Fintype FurtherCost where
  elems := {.receivedCommand, .hereditaryOwnership, .embodiedFidelity,
    .finalityWarnings, .disputedAuthority, .personalContinuity}
  complete i := by cases i <;> decide

/-- Each entry records the incremental weight on a fixed reading of the other
evidence. An issue already fully accounted for has residual factor 1. -/
abbrev FurtherWeights := FurtherCost → Set.Ioc (0 : ℝ) 1

def furtherFactor (costs : FurtherWeights) : ℝ := ∏ i, (costs i).val

theorem furtherFactor_pos (costs : FurtherWeights) : 0 < furtherFactor costs :=
  Finset.prod_pos fun i _ => (costs i).property.1

theorem furtherFactor_le_one (costs : FurtherWeights) : furtherFactor costs ≤ 1 := by
  simpa [furtherFactor] using Finset.prod_le_prod₀ (s := Finset.univ)
    (fun i _ => (costs i).property.1.le) (fun i _ => (costs i).property.2)

/-- A decisive finding rules out a commitment independently of soft scores. -/
inductive DecisiveFinding where
  | excludesSource (s : SourceHypothesis)
  | excludesEvent (e : EventHypothesis)
  | excludesCreatorIdentification
  deriving DecidableEq

def Account.falsifiers (a : Account) : Finset DecisiveFinding :=
  (if a.source = .unspecified then ∅ else {.excludesSource a.source}) ∪
  (if a.event = .unspecified then ∅ else {.excludesEvent a.event}) ∪
  (if a = .christianPersonalLogos then {.excludesCreatorIdentification} else ∅)

/-! ### The integer comparison as one four-account experiment -/

def ScoreItem.reading (ev : EvidenceProfile) : ScoreItem → Finding
  | .science => Finding.ofCredit ev.sharedScienceExplained
  | .sourceReasons => Finding.ofCredit ev.sourceReasonsCredited
  | .testimony => ev.testimony
  | .vacancy => ev.vacancy
  | .identification => ev.identification
  | .suffering => Finding.ofCredit ev.sufferingAndNonbeliefCost

private def scoreItems : List ScoreItem :=
  [.science, .sourceReasons, .testimony, .vacancy, .identification, .suffering]

private def recordedItems (ev : EvidenceProfile) :=
  scoreItems.filter (fun i => i.reading ev != .withheld)

/-- The third outcome completes the distribution of readings. For a withheld
judgment the register omits the observation, so its outcome field is unused. -/
inductive ScoreOutcome where
  | positive | negative | inconclusive
  deriving DecidableEq

instance : Fintype ScoreOutcome where
  elems := {.positive, .negative, .inconclusive}
  complete o := by cases o <;> decide

private def Finding.outcome : Finding → ScoreOutcome
  | .affirmed => .positive
  | .contrary => .negative
  | .withheld => .inconclusive

/-- Each scored key carries the same outcome for all four accounts. A withheld
judgment omits its key. The suffering entry is mandatory whenever it is recorded. -/
def scoreRegister (ev : EvidenceProfile) : EvidenceRegister Unit ScoreItem ScoreOutcome where
  domain := fun _ => ()
  observed i := (i.reading ev).outcome
  citations := recordedItems ev
  adverse := if ev.sufferingAndNonbeliefCost then {.suffering} else ∅

private def scoreSchedule (ev : EvidenceProfile) : Schedule (scoreRegister ev) where
  items := recordedItems ev
  nodup := (show scoreItems.Nodup by decide).filter _
  complete := by
    cases h : ev.sufferingAndNonbeliefCost <;>
      simp [EvidenceRegister.sources, scoreRegister, h, recordedItems, scoreItems,
        ScoreItem.reading, Finding.ofCredit]

theorem score_key_registered_iff (ev : EvidenceProfile) (i : ScoreItem) :
    i ∈ (scoreRegister ev).sources ↔ i.reading ev ≠ .withheld := by
  rw [← (scoreSchedule ev).complete, List.mem_toFinset]
  have member : i ∈ scoreItems := by cases i <;> decide
  simp [scoreSchedule, recordedItems, member]

private def largestWeight (f : Account → Int) : Int :=
  max (max (f .christianPersonalLogos) (f .strongestImpersonalGround))
    (max (f .generalTheism) (f .experientialResurrectionRival))

private theorem le_largestWeight (f : Account → Int) (a : Account) : f a ≤ largestWeight f := by
  cases a <;> simp [largestWeight, le_max_iff]

/-- A common divisor leaves all pairwise odds intact. Reserving at least half
the mass for an inconclusive outcome lets both signed readings have positive
probabilities for every account, even when a policy assigns large scores. -/
private def signedMass (f : Account → Int) (a : Account) : ℝ :=
  (2 : ℝ) ^ (f a - largestWeight f) / 4

private theorem signedMass_bounds (f : Account → Int) (a : Account) :
    0 < signedMass f a ∧ signedMass f a ≤ 1 / 4 :=
  ⟨by unfold signedMass; positivity, (div_le_div_iff_of_pos_right (by norm_num : (0 : ℝ) < 4)).2
    (zpow_le_one_of_nonpos₀ (by norm_num) (sub_nonpos.mpr (le_largestWeight f a)))⟩

private theorem signedMass_ratio (f : Account → Int) (a b : Account) :
    signedMass f a / signedMass f b = (2 : ℝ) ^ (f a - f b) := by
  unfold signedMass
  rw [div_div_div_cancel_right₀ (by norm_num : (4 : ℝ) ≠ 0), ← zpow_sub₀ (by norm_num)]
  congr 1
  omega

def ScoreItem.forecast (i : ScoreItem) (w : WeightingPolicy) (a : Account) : ScoreOutcome → Likelihood
  | .positive => ⟨_, (signedMass_bounds (i.weight w) a).1, (signedMass_bounds _ _).2.trans (by norm_num)⟩
  | .negative => ⟨_, (signedMass_bounds (fun b => -i.weight w b) a).1,
      (signedMass_bounds _ _).2.trans (by norm_num)⟩
  | .inconclusive =>
    let yes := signedMass_bounds (i.weight w) a
    let no := signedMass_bounds (fun b => -i.weight w b) a
    ⟨1 - signedMass (i.weight w) a - signedMass (fun b => -i.weight w b) a, by linarith [yes.2, no.2],
      by linarith [yes.1, no.1]⟩

theorem ScoreItem.forecast_total (i : ScoreItem) (w : WeightingPolicy) (a : Account) :
    (i.forecast w a .positive).val + (i.forecast w a .negative).val +
      (i.forecast w a .inconclusive).val = 1 := by
  unfold ScoreItem.forecast
  ring

/-- The four prior masses share one normalizing constant for the entire policy. -/
def scorePrior (w : WeightingPolicy) (a : Account) : ℝ :=
  (2 : ℝ) ^ w.baseline a / ∑ b : Account, (2 : ℝ) ^ w.baseline b

private theorem baseline_sum_pos (w : WeightingPolicy) :
    0 < ∑ b : Account, (2 : ℝ) ^ w.baseline b :=
  Finset.sum_pos (fun _ _ => by positivity) ⟨.christianPersonalLogos, Finset.mem_univ _⟩

theorem scorePrior_pos (w : WeightingPolicy) (a : Account) : 0 < scorePrior w a :=
  div_pos (by positivity) (baseline_sum_pos w)

theorem scorePrior_total (w : WeightingPolicy) : ∑ a, scorePrior w a = 1 := by
  simp only [scorePrior, ← Finset.sum_div, div_self (baseline_sum_pos w).ne']

theorem authorial_impersonal_prior : scorePrior ddfAuthorialWeights .strongestImpersonalGround = 8 / 11 := by
  have allAccounts : (Finset.univ : Finset Account) =
      {.christianPersonalLogos, .strongestImpersonalGround, .generalTheism, .experientialResurrectionRival} := by decide
  norm_num [scorePrior, allAccounts, Finset.sum_insert, WeightingPolicy.baseline, Account.source,
    ddfAuthorialWeights]

def scoreEngineAccount (ev : EvidenceProfile) (w : WeightingPolicy) (a : Account) :
    WorldviewAccount Account DecisiveFinding (scoreRegister ev) where
  ontology := {a}
  priorWeight := scorePrior w a
  prior_pos := scorePrior_pos w a
  coverage := {()}
  falsifiers := a.falsifiers
  forecast i := i.forecast w a

/-- A point is one bit of illustrative log odds. A fixed policy gives every
account one prior and one forecast per key, shared across all comparisons. -/
theorem score_gap_eq_engine_odds (ev : EvidenceProfile) (w : WeightingPolicy) (a b : Account) :
    WorldviewComparisonEngine.posteriorOdds (scoreEngineAccount ev w a) (scoreEngineAccount ev w b) =
      (2 : ℝ) ^ (scoreAccount ev w a - scoreAccount ev w b) := by
  let gap (i : ScoreItem) :=
    (i.reading ev).credit (i.weight w a) - (i.reading ev).credit (i.weight w b)
  let lr := WorldviewComparisonEngine.likelihoodRatio (scoreEngineAccount ev w a) (scoreEngineAccount ev w b)
  have step (i : ScoreItem) : (if i.reading ev != .withheld then lr i else 1) = (2 : ℝ) ^ gap i := by
    cases h : i.reading ev <;>
      simp [lr, WorldviewComparisonEngine.likelihoodRatio, ProbabilityAndBayesianInference.BayesFactor,
        WorldviewComparisonEngine.WorldviewAccount.likelihood, scoreEngineAccount, scoreRegister,
        h, Finding.outcome, ScoreItem.forecast, signedMass_ratio, gap, Finding.credit]
  have factors (xs : List ScoreItem) :
      ((xs.filter (fun i => i.reading ev != .withheld)).map lr).prod = (2 : ℝ) ^ (xs.map gap).sum := by
    induction xs with
    | nil => simp
    | cons i xs ih =>
      rw [List.map_cons, List.sum_cons, zpow_add₀ (by norm_num), ← step]
      by_cases h : (i.reading ev != .withheld) = true <;> simp [h, ih]
  rw [WorldviewComparisonEngine.posteriorOdds_eq_kernel _ _ (scoreSchedule ev)]
  change scorePrior w a / scorePrior w b * ((recordedItems ev).map lr).prod = _
  unfold scorePrior
  rw [div_div_div_cancel_right₀ (baseline_sum_pos w).ne', ← zpow_sub₀ (by norm_num), recordedItems,
    factors, ← zpow_add₀ (by norm_num)]
  congr 1
  cases h : ev.sufferingAndNonbeliefCost <;>
    simp [gap, scoreItems, ScoreItem.reading, scoreAccount, h, Finding.ofCredit, Finding.credit,
      ScoreItem.weight] <;> omega

/-- The score tolerance and its base-two odds margin agree for every pair,
including ties and both endpoints. -/
theorem score_fit_eq_engine_fit (ev : EvidenceProfile) (w : WeightingPolicy) (a b : Account)
    (width : Set.Ici (0 : Int)) :
    let left := scoreEngineAccount ev w a
    let right := scoreEngineAccount ev w b
    let margin : Margin := ⟨(2 : ℝ) ^ width.val, one_le_zpow₀ (by norm_num : (1 : ℝ) ≤ 2) width.property⟩
    scoreFit ev w a b width = ProbabilityAndBayesianInference.rateOdds
      ⟨WorldviewComparisonEngine.posteriorOdds left right, div_pos
        (WorldviewComparisonEngine.posteriorWeight_pos left) (WorldviewComparisonEngine.posteriorWeight_pos right)⟩
      margin := by
  dsimp only
  unfold scoreFit ProbabilityAndBayesianInference.rateOdds ProbabilityAndBayesianInference.rateGap
    ProbabilityAndBayesianInference.LLR
  simp only [score_gap_eq_engine_odds, Real.log_zpow, ← neg_mul,
    mul_lt_mul_iff_left₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))]
  norm_cast

/-- Among surviving accounts, engine preference is exactly a strict integer lead
over every surviving rival. Each decisive test applies to the account it excludes. -/
theorem score_preferred_iff (ev : EvidenceProfile) (w : WeightingPolicy)
    (observed : Finset DecisiveFinding) (a : Account) :
    WorldviewComparisonEngine.PreferredAmong (scoreEngineAccount ev w) observed a ↔
      Disjoint observed a.falsifiers ∧ ∀ b, b ≠ a → Disjoint observed b.falsifiers →
        scoreAccount ev w b < scoreAccount ev w a := by
  have beats (b : Account) : WorldviewComparisonEngine.Beats (scoreEngineAccount ev w a)
      (scoreEngineAccount ev w b) ↔ scoreAccount ev w b < scoreAccount ev w a := by
    rw [WorldviewComparisonEngine.Beats, WorldviewComparisonEngine.logPosteriorOdds,
      score_gap_eq_engine_odds, Real.log_pos_iff (by positivity),
      one_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2), sub_pos]
  unfold WorldviewComparisonEngine.PreferredAmong
  simp only [beats]
  rfl

theorem identification_falsifier_overrides_score_lead :
    let family := scoreEngineAccount fullCh42Evidence ddfAuthorialWeights
    WorldviewComparisonEngine.PreferredAmong family ∅ .christianPersonalLogos ∧
      ¬ WorldviewComparisonEngine.PreferredAmong family {.excludesCreatorIdentification} .christianPersonalLogos ∧
      WorldviewComparisonEngine.PreferredAmong family {.excludesCreatorIdentification} .generalTheism := by
  dsimp only
  simp only [score_preferred_iff]
  refine ⟨⟨Finset.disjoint_empty_left _, fun b hb _ => identification_changes_four_way_winner.1 b hb⟩,
    fun h => (by decide : ¬ Disjoint {DecisiveFinding.excludesCreatorIdentification}
      Account.christianPersonalLogos.falsifiers) h.1, by decide, ?_⟩
  intro b
  cases b <;> decide

/-- A binary identification forecast on equal background odds. Withholding
the identification has zero trials. The forecasts stay fixed in all cases. -/
theorem identification_odds_on_equal_background :
    let christian : WorldviewComparisonEngine.BinaryForecast := ⟨3 / 4, by norm_num, by norm_num⟩
    let general : WorldviewComparisonEngine.BinaryForecast := ⟨1 / 4, by norm_num, by norm_num⟩
    let odds (observation : WorldviewComparisonEngine.ObservationPanel) :=
      ProbabilityAndBayesianInference.PosteriorOdds 1
        [(observation.likelihood christian).val / (observation.likelihood general).val]
    odds ⟨1, 0⟩ = 3 ∧ odds ⟨0, 1⟩ = 1 / 3 ∧ odds ⟨0, 0⟩ = 1 := by
  norm_num [ProbabilityAndBayesianInference.PosteriorOdds, WorldviewComparisonEngine.ObservationPanel.likelihood]

/-! ### Two additional rivals on the Chapter 42 record -/

/-- The original four rows embed in a larger comparison. The covenantal row affirms a
personal creator and permits restoration by a commissioned agent. Its identification
weight is an independent input to the comparison. -/
inductive ExtendedAccount where
  | original (a : Account)
  | personalSourceExperiential
  | covenantalNonIncarnational
  deriving DecidableEq

/-- The covenantal rival attributes the restoration to an agent distinct from the creator. -/
inductive IdentificationHypothesis where
  | incarnateCreator | distinctCovenantalAgent | unspecified
  deriving DecidableEq

def ExtendedAccount.identification : ExtendedAccount → IdentificationHypothesis
  | .original .christianPersonalLogos => .incarnateCreator
  | .covenantalNonIncarnational => .distinctCovenantalAgent
  | _ => .unspecified

def ExtendedAccount.weight (a : ExtendedAccount) (w : WeightingPolicy)
    (covenantalIdentification : Int) (i : ScoreItem) : Int :=
  match i with
  | .identification => match a.identification with
    | .incarnateCreator => w.creatorIdentificationWeight
    | .distinctCovenantalAgent => covenantalIdentification
    | .unspecified => 0
  | _ => match a with
    | .original b => i.weight w b
    | .personalSourceExperiential => match i with
      | .sourceReasons | .suffering => i.weight w .christianPersonalLogos
      | _ => i.weight w .experientialResurrectionRival
    | .covenantalNonIncarnational => i.weight w .christianPersonalLogos

/-- Both added personal-source rivals use the Christian baseline. All six accounts
answer the same signed observations under the same policy. -/
def ExtendedAccount.score (a : ExtendedAccount) (ev : EvidenceProfile) (w : WeightingPolicy)
    (covenantalIdentification : Int) : Int :=
  let prior := match a with
    | .original b => w.baseline b
    | _ => w.baseline .christianPersonalLogos
  prior + (scoreItems.map fun i => (i.reading ev).credit (a.weight w covenantalIdentification i)).sum

theorem extended_score_original (a : Account) (ev : EvidenceProfile) (w : WeightingPolicy) (k : Int) :
    (ExtendedAccount.original a).score ev w k = scoreAccount ev w a := by
  cases a <;> cases h : ev.sufferingAndNonbeliefCost <;>
    simp [ExtendedAccount.score, ExtendedAccount.weight, scoreItems, ScoreItem.reading, scoreAccount,
      ExtendedAccount.identification, ScoreItem.weight, Finding.ofCredit, Finding.credit, h] <;> omega

/-- The personal-source experiential rival inherits the event-only rival's event forecasts
and takes both the personal-source credit and its suffering cost. -/
theorem personal_experiential_score (ev : EvidenceProfile) (w : WeightingPolicy) (k : Int) :
    ExtendedAccount.personalSourceExperiential.score ev w k =
      scoreAccount ev w .experientialResurrectionRival +
        (if ev.sourceReasonsCredited then (w.sourcePersonalFidelityWeight : Int) else 0) -
        (if ev.sufferingAndNonbeliefCost then (w.sufferingCostWeight : Int) else 0) := by
  cases hs : ev.sourceReasonsCredited <;> cases hc : ev.sufferingAndNonbeliefCost <;>
    simp [ExtendedAccount.score, ExtendedAccount.weight, ExtendedAccount.identification,
      scoreItems, ScoreItem.reading, scoreAccount,
      ScoreItem.weight, WeightingPolicy.suffering, WeightingPolicy.baseline, Account.source,
      Finding.ofCredit, Finding.credit, hs, hc] <;> omega

/-- With shared source, event forecasts and prior, the only surviving log odds are
the two credits for the observed identification. This also covers contrary evidence. -/
theorem covenantal_identification_gap (ev : EvidenceProfile) (w : WeightingPolicy) (k : Int) :
    scoreAccount ev w .christianPersonalLogos - ExtendedAccount.covenantalNonIncarnational.score ev w k =
      ev.identification.credit w.creatorIdentificationWeight - ev.identification.credit k := by
  rw [← extended_score_original .christianPersonalLogos ev w k]
  simp [ExtendedAccount.score, ExtendedAccount.weight, ExtendedAccount.identification, scoreItems,
    ScoreItem.reading, ScoreItem.weight]

/-- At any multiplicative margin the ratio due to identification alone decides the
comparison. Matching identification weights give odds one for any strength of shared evidence. -/
theorem covenantal_identification_threshold (ev : EvidenceProfile) (w : WeightingPolicy)
    (k : Int) (m : Margin) :
    let gap := scoreAccount ev w .christianPersonalLogos - ExtendedAccount.covenantalNonIncarnational.score ev w k
    (ProbabilityAndBayesianInference.rateOdds ⟨(2 : ℝ) ^ gap, by positivity⟩ m = .leftWins ↔
      m.val < (2 : ℝ) ^ (ev.identification.credit w.creatorIdentificationWeight - ev.identification.credit k)) ∧
    (k = w.creatorIdentificationWeight ∨ ev.identification = .withheld → (2 : ℝ) ^ gap = 1) := by
  dsimp only
  rw [covenantal_identification_gap]
  refine ⟨(ProbabilityAndBayesianInference.rateOdds_spec _ m).1, ?_⟩
  rintro (rfl | h)
  · simp
  · simp [h, Finding.credit]

/-- Each added row can strictly lead the entire six-account pool. The first policy reduces
the suffering cost and withholds vacancy. The second keeps the default policy and gives
the covenantal row an opposing identification forecast. -/
theorem extended_rivals_can_win :
    let ev := { weakenedVacancyEvidence with identification := .contrary }
    let w := { ddfAuthorialWeights with sufferingCostWeight := 1 }
    (∀ a : ExtendedAccount, a ≠ .personalSourceExperiential →
      a.score ev w 0 < ExtendedAccount.personalSourceExperiential.score ev w 0) ∧
    (let no := { fullCh42Evidence with identification := .contrary }
     ∀ a : ExtendedAccount, a ≠ .covenantalNonIncarnational →
       a.score no ddfAuthorialWeights (-2) < ExtendedAccount.covenantalNonIncarnational.score no ddfAuthorialWeights (-2)) := by
  dsimp only
  constructor <;> intro a <;> cases a with
    | original b => cases b <;> decide
    | personalSourceExperiential => decide
    | covenantalNonIncarnational => decide

/-- For the Christian and covenantal pair, the prior mass and joint likelihood of all
shared evidence can be arbitrary. The two identification probabilities are conditional
on that evidence. Even arbitrarily strong shared history cancels from the reporting test. -/
theorem covenantal_identification_likelihood_threshold (prior shared christian covenantal : Likelihood)
    (m : Margin) :
    let mass (p : Likelihood) := prior.val * shared.val * p.val
    let odds := mass christian / mass covenantal
    odds = christian.val / covenantal.val ∧
      (ProbabilityAndBayesianInference.rateOdds ⟨odds, div_pos
        (mul_pos (mul_pos prior.property.1 shared.property.1) christian.property.1)
        (mul_pos (mul_pos prior.property.1 shared.property.1) covenantal.property.1)⟩ m = .leftWins ↔
        m.val * covenantal.val < christian.val) ∧
      (christian = covenantal → odds = 1) := by
  dsimp only
  have h := mul_div_mul_left christian.val covenantal.val (mul_pos prior.property.1 shared.property.1).ne'
  refine ⟨h, (ProbabilityAndBayesianInference.rateOdds_spec _ m).1.trans ?_, ?_⟩
  · dsimp only
    rw [h, lt_div_iff₀ covenantal.property.1]
  · rintro rfl
    rw [h, div_self christian.property.1.ne']

/-! ### Withholding, recording and inconclusive readings -/

/-- Omission marginalizes over whether the source reported. A checked but missing
report observes non-recording. A returned report includes its actual reading. -/
inductive ReportObservation where
  | omitted | missing | recorded (o : ScoreOutcome)

def ReportObservation.ofFinding : Finding → ReportObservation
  | .withheld => .omitted
  | .affirmed => .recorded .positive
  | .contrary => .recorded .negative

theorem score_register_omits_iff (ev : EvidenceProfile) (i : ScoreItem) :
    i ∉ (scoreRegister ev).sources ↔ ReportObservation.ofFinding (i.reading ev) = .omitted := by
  rw [score_key_registered_iff]
  cases i.reading ev <;> simp [ReportObservation.ofFinding]

/-- At the current evidence prefix, each account supplies a reporting probability.
Within an account the reporting indicator is independent of the reading in this model. -/
def ReportObservation.mass (obs : ReportObservation) (report : Set.Ioo (0 : ℝ) 1)
    (i : ScoreItem) (w : WeightingPolicy) (a : Account) : ℝ :=
  match obs with
  | .omitted => 1
  | .missing => 1 - report.val
  | .recorded o => report.val * (i.forecast w a o).val

theorem report_outcomes_total (p : Set.Ioo (0 : ℝ) 1) (i : ScoreItem) (w : WeightingPolicy)
    (a : Account) :
    ReportObservation.missing.mass p i w a + (ReportObservation.recorded .positive).mass p i w a +
      (ReportObservation.recorded .negative).mass p i w a +
      (ReportObservation.recorded .inconclusive).mass p i w a = ReportObservation.omitted.mass p i w a := by
  simp only [ReportObservation.mass]
  nlinarith [congrArg (p.val * ·) (i.forecast_total w a)]

def ReportObservation.factor (obs : ReportObservation) (p q : Set.Ioo (0 : ℝ) 1)
    (i : ScoreItem) (w : WeightingPolicy) (a b : Account) : ℝ :=
  obs.mass p i w a / obs.mass q i w b

theorem ReportObservation.mass_pos (obs : ReportObservation) (p : Set.Ioo (0 : ℝ) 1)
    (i : ScoreItem) (w : WeightingPolicy) (a : Account) : 0 < obs.mass p i w a := by
  cases obs with
  | omitted => exact zero_lt_one
  | missing => exact sub_pos.mpr p.property.2
  | recorded o => exact mul_pos p.property.1 (i.forecast w a o).property.1

def ReportObservation.rating (obs : ReportObservation) (prior : PositiveOdds) (m : Margin)
    (p q : Set.Ioo (0 : ℝ) 1) (i : ScoreItem) (w : WeightingPolicy) (a b : Account) :
    PublicExplanatoryFit × Option Account :=
  reportFit a b (ProbabilityAndBayesianInference.rateOdds ⟨prior.val * obs.factor p q i w a b,
    mul_pos prior.property (div_pos (obs.mass_pos p i w a) (obs.mass_pos q i w b))⟩ m)

theorem missing_report_neutral_iff (prior : PositiveOdds) (p q : Set.Ioo (0 : ℝ) 1)
    (i : ScoreItem) (w : WeightingPolicy) (a b : Account) :
    prior.val * ReportObservation.missing.factor p q i w a b = prior.val ↔ p.val = q.val := by
  simp only [ReportObservation.factor, ReportObservation.mass, mul_eq_left₀ prior.property.ne',
    div_eq_one_iff_eq (sub_pos.mpr q.property.2).ne', sub_right_inj]

theorem authorial_inconclusive_testimony_masses :
    (ScoreItem.testimony.forecast ddfAuthorialWeights .christianPersonalLogos .inconclusive).val = 7 / 8 ∧
    (ScoreItem.testimony.forecast ddfAuthorialWeights .strongestImpersonalGround .inconclusive).val = 47 / 64 := by
  constructor <;> norm_num [ScoreItem.forecast, signedMass, largestWeight, ScoreItem.weight,
    Account.event, ddfAuthorialWeights]

/-- At equal reporting probabilities the observed default inconclusive testimony has
factor 56/47. At equal incoming odds and unit margin, this changes the public report. -/
theorem withheld_vs_inconclusive_testimony (p : Set.Ioo (0 : ℝ) 1) :
    let factor (obs : ReportObservation) := obs.factor p p .testimony ddfAuthorialWeights
      .christianPersonalLogos .strongestImpersonalGround
    let rating (obs : ReportObservation) := obs.rating ⟨1, by norm_num⟩ ⟨1, by norm_num⟩
      p p .testimony ddfAuthorialWeights .christianPersonalLogos .strongestImpersonalGround
    factor .omitted = 1 ∧ factor (.recorded .inconclusive) = 56 / 47 ∧
      rating .omitted = (.competitive, none) ∧
      rating (.recorded .inconclusive) = (.superiorFit, some .christianPersonalLogos) := by
  dsimp only
  have omittedFactor : ReportObservation.omitted.factor p p .testimony ddfAuthorialWeights
      .christianPersonalLogos .strongestImpersonalGround = 1 := by
    norm_num [ReportObservation.factor, ReportObservation.mass]
  have inc : (ReportObservation.recorded .inconclusive).factor p p .testimony ddfAuthorialWeights
      .christianPersonalLogos .strongestImpersonalGround = 56 / 47 := by
    rw [ReportObservation.factor, ReportObservation.mass, ReportObservation.mass,
      mul_div_mul_left _ _ p.property.1.ne', authorial_inconclusive_testimony_masses.1,
      authorial_inconclusive_testimony_masses.2]
    norm_num
  refine ⟨omittedFactor, inc, ?_, ?_⟩
  · apply congrArg (reportFit .christianPersonalLogos .strongestImpersonalGround)
      (a₂ := .competitive)
    apply (ProbabilityAndBayesianInference.rateOdds_spec _ _).2.1.mpr
    norm_num [omittedFactor]
  · apply congrArg (reportFit .christianPersonalLogos .strongestImpersonalGround) (a₂ := .leftWins)
    apply (ProbabilityAndBayesianInference.rateOdds_spec _ _).1.mpr
    norm_num [inc]

/-- The historical factor is the joint testimony and vacancy increment.
Its inputs must already account for dependence. It occurs only once. -/
inductive ComparisonObservation where
  | science | suffering | history | identification | residual (issue : FurtherCost)
  deriving DecidableEq

def residualOrder : List FurtherCost :=
  [.receivedCommand, .hereditaryOwnership, .embodiedFidelity, .finalityWarnings,
    .disputedAuthority, .personalContinuity]

def ch42Register : EvidenceRegister Unit ComparisonObservation Bool where
  domain := fun _ => ()
  observed := fun _ => true
  citations := [.science, .history, .identification]
  adverse := insert .suffering (residualOrder.map ComparisonObservation.residual).toFinset

def ch42Schedule : Schedule ch42Register where
  items := [.science, .suffering, .history, .identification] ++ residualOrder.map .residual
  nodup := by decide
  complete := by decide

def observationFactor (w : OddsWeights) (costs : FurtherWeights) : ComparisonObservation → PositiveOdds
  | .science => ⟨w.BF_sci, w.sci_pos⟩
  | .suffering => ⟨w.BF_suff, w.suff_pos⟩
  | .history => ⟨w.BF_res, w.res_pos⟩
  | .identification => ⟨w.BF_cid, w.cid_pos⟩
  | .residual issue => ⟨costs issue, (costs issue).property.1⟩

inductive ComparisonSide where
  | christian | impersonal
  deriving DecidableEq

def ComparisonSide.account : ComparisonSide → Account
  | .christian => .christianPersonalLogos
  | .impersonal => .strongestImpersonalGround

def ComparisonSide.probability : ComparisonSide → ProbabilityPair → Likelihood
  | .christian, p => p.christian
  | .impersonal, p => p.impersonal

def ch42Account (w : OddsWeights) (costs : FurtherWeights) (side : ComparisonSide) :
    WorldviewAccount Account DecisiveFinding ch42Register where
  ontology := {side.account}
  priorWeight := (side.probability (pairOfRatio ⟨w.priorOdds, w.prior_pos⟩)).val
  prior_pos := (side.probability _).property.1
  coverage := {()}
  falsifiers := side.account.falsifiers
  forecast item yes :=
    let p := pairOfRatio (observationFactor w costs item)
    if yes then side.probability p else
      match side with
      | .christian => p.impersonal
      | .impersonal => p.christian

private theorem residual_product (costs : FurtherWeights) :
    (residualOrder.map (fun i => (costs i).val)).prod = furtherFactor costs := by
  have hs : residualOrder.toFinset = Finset.univ := by decide
  rw [furtherFactor, ← hs, List.prod_toFinset _ (show residualOrder.Nodup by decide)]

/-- The engine uses every base observation and every residual exactly once.
Repeated citations cannot introduce a second increment for a registered key. -/
theorem ch42_odds_eq_engine (w : OddsWeights) (costs : FurtherWeights) :
    WorldviewComparisonEngine.posteriorOdds (ch42Account w costs .christian)
      (ch42Account w costs .impersonal) = w.posteriorOdds * furtherFactor costs := by
  have step (i : ComparisonObservation) :
      WorldviewComparisonEngine.likelihoodRatio (ch42Account w costs .christian)
        (ch42Account w costs .impersonal) i = (observationFactor w costs i).val :=
    (pairOfRatio_spec _).1
  rw [WorldviewComparisonEngine.posteriorOdds_eq_kernel _ _ ch42Schedule]
  change ProbabilityAndBayesianInference.PosteriorOdds (pairOfRatio ⟨w.priorOdds, w.prior_pos⟩).ratio _ = _
  simp only [ProbabilityAndBayesianInference.PosteriorOdds, (pairOfRatio_spec _).1,
    ch42Schedule, step, List.map_append, List.prod_append, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil, List.map_map, Function.comp_def, observationFactor,
    residual_product, OddsWeights.posteriorOdds_eq_product, mul_one]
  ring

/-- Supplied weights, residuals and the reporting convention uniquely determine
the returned odds, winner and provenance. -/
structure ComparativeJudgment where
  weights : OddsWeights
  furtherCosts : FurtherWeights
  margin : Margin

def ch42Judgment (w : OddsWeights) (costs : FurtherWeights) (margin : Margin) : ComparativeJudgment :=
  ⟨w, costs, margin⟩

def ComparativeJudgment.origin (_ : ComparativeJudgment) : WarrantOrigin := .authorialJudgment

def ComparativeJudgment.odds (j : ComparativeJudgment) : ℝ :=
  WorldviewComparisonEngine.posteriorOdds (ch42Account j.weights j.furtherCosts .christian)
    (ch42Account j.weights j.furtherCosts .impersonal)

theorem ComparativeJudgment.odds_eq_product (j : ComparativeJudgment) :
    j.odds = j.weights.posteriorOdds * furtherFactor j.furtherCosts :=
  ch42_odds_eq_engine _ _

theorem ComparativeJudgment.odds_pos (j : ComparativeJudgment) : 0 < j.odds := by
  rw [j.odds_eq_product]
  exact mul_pos j.weights.posterior_pos (furtherFactor_pos _)

def ComparativeJudgment.fit (j : ComparativeJudgment) : PointFit :=
  ProbabilityAndBayesianInference.rateOdds ⟨j.odds, j.odds_pos⟩ j.margin

def ComparativeJudgment.rating (j : ComparativeJudgment) : PublicExplanatoryFit × Option Account :=
  reportFit .christianPersonalLogos .strongestImpersonalGround j.fit

private theorem report_spec (f : PointFit) :
    let r := reportFit .christianPersonalLogos .strongestImpersonalGround f
    (r = (.superiorFit, some .christianPersonalLogos) ↔ f = .leftWins) ∧
    (r = (.competitive, none) ↔ f = .competitive) ∧
    (r = (.superiorFit, some .strongestImpersonalGround) ↔ f = .rightWins) := by
  cases f <;> decide

/-- Solve the final judgment for the historical evidence at any reporting
margin. Science parity is optional. Equality at either endpoint is competitive. -/
theorem ch42_historical_thresholds (w : OddsWeights) (costs : FurtherWeights) (m : Margin) :
    let j := ch42Judgment w costs m
    let B := w.priorOdds * w.BF_sci * w.BF_suff * furtherFactor costs
    let H := w.BF_res * w.BF_cid
    0 < B ∧ j.odds = B * H ∧
    (j.rating = (.superiorFit, some .christianPersonalLogos) ↔ m.val / B < H) ∧
    (j.rating = (.competitive, none) ↔ 1 / (m.val * B) ≤ H ∧ H ≤ m.val / B) ∧
    (j.rating = (.superiorFit, some .strongestImpersonalGround) ↔ H < 1 / (m.val * B)) ∧
    (j.odds = 1 ↔ H = 1 / B) := by
  intro j B H
  have hb : 0 < B := mul_pos (mul_pos (mul_pos w.prior_pos w.sci_pos) w.suff_pos) (furtherFactor_pos costs)
  have hh : 0 < H := mul_pos w.res_pos w.cid_pos
  have eq : j.odds = B * H := by
    rw [j.odds_eq_product]
    change w.posteriorOdds * furtherFactor costs = _
    rw [w.posteriorOdds_eq_product]
    dsimp [B, H]
    ring
  have fit : j.fit = ProbabilityAndBayesianInference.rateOdds ⟨B * H, mul_pos hb hh⟩ m := by
    unfold ComparativeJudgment.fit
    congr 1
    exact Subtype.ext eq
  have bands := ProbabilityAndBayesianInference.rateOdds_mul_thresholds ⟨B, hb⟩ ⟨H, hh⟩ m
  have report := report_spec j.fit
  rw [← fit] at bands
  refine ⟨hb, eq, report.1.trans bands.1, report.2.1.trans bands.2.1,
    report.2.2.trans bands.2.2, ?_⟩
  rw [eq, eq_div_iff hb.ne', mul_comm H B]

/-- Under shared science and a unit margin, the residual product remains
in the historical break-even denominator. -/
theorem ch42_shared_science_break_even (w : OddsWeights) (costs : FurtherWeights)
    (shared : w.BF_sci = 1) :
    let j := ch42Judgment w costs ⟨1, by norm_num⟩
    (j.rating = (.superiorFit, some .christianPersonalLogos) ↔
      1 / (w.priorOdds * w.BF_suff * furtherFactor costs) < w.BF_res * w.BF_cid) ∧
    (j.odds = 1 ↔ w.BF_res * w.BF_cid = 1 / (w.priorOdds * w.BF_suff * furtherFactor costs)) := by
  have t := ch42_historical_thresholds w costs ⟨1, by norm_num⟩
  simpa only [shared, mul_one] using And.intro t.2.2.1 t.2.2.2.2.2

/-- At either endpoint the actual judgment reports a competition with no winner. -/
theorem ch42_band_endpoints (j : ComparativeJudgment)
    (endpoint : j.odds = j.margin.val⁻¹ ∨ j.odds = j.margin.val) :
    j.rating = (.competitive, none) := by
  have hm : 1 ≤ j.margin.val := j.margin.property
  have ordered : j.margin.val⁻¹ ≤ j.margin.val := (inv_le_one_of_one_le₀ hm).trans hm
  apply (report_spec j.fit).2.1.mpr
  apply (ProbabilityAndBayesianInference.rateOdds_spec ⟨j.odds, j.odds_pos⟩ j.margin).2.1.mpr
  rcases endpoint with h | h <;> simp [h, ordered]

/-- Only the command cost varies. At unit reporting margin it changes the winner. -/
theorem residual_cost_reverses_ch42_judgment :
    let w : OddsWeights := ⟨1 / 2, 1, 1, 3, 1, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num⟩
    let neutral : FurtherWeights := fun _ => ⟨1, by norm_num⟩
    let costs : FurtherWeights := Function.update neutral .receivedCommand ⟨1 / 2, by norm_num⟩
    let m : Margin := ⟨1, by norm_num⟩
    w.posteriorOdds = 3 / 2 ∧
      (ch42Judgment w neutral m).rating = (.superiorFit, some .christianPersonalLogos) ∧
      (ch42Judgment w costs m).odds = 3 / 4 ∧
      (ch42Judgment w costs m).rating = (.superiorFit, some .strongestImpersonalGround) := by
  intro w neutral costs m
  have base : w.posteriorOdds = 3 / 2 := by norm_num [OddsWeights.posteriorOdds_eq_product, w]
  have f₀ : furtherFactor neutral = 1 := by simp [furtherFactor, neutral]
  have f₁ : furtherFactor costs = 1 / 2 := by
    rw [← residual_product]
    norm_num [residualOrder, costs, Function.update, neutral]
  have bands₀ := ch42_historical_thresholds w neutral m
  have bands₁ := ch42_historical_thresholds w costs m
  refine ⟨base, bands₀.2.2.1.mpr ?_, ?_, bands₁.2.2.2.2.1.mpr ?_⟩
  · norm_num [f₀, w, m]
  · rw [ComparativeJudgment.odds_eq_product]
    change w.posteriorOdds * furtherFactor costs = _
    rw [base, f₁]
    norm_num
  · norm_num [f₁, w, m]

/-- These are bookkeeping projections, independent of the odds inequalities below. -/
theorem ch42_judgment_inputs (w : OddsWeights) (costs : FurtherWeights) (m : Margin) :
    let j := ch42Judgment w costs m
    j.origin = .authorialJudgment ∧ j.weights = w ∧ j.furtherCosts = costs := ⟨rfl, rfl, rfl⟩

theorem ch42_authorial_judgment_preserves_adverse_weights (w : OddsWeights)
    (hAdverse : w.BF_suff ≤ 1) (costs : FurtherWeights) (margin : Margin) :
    (ch42Judgment w costs margin).odds ≤ w.posteriorOdds ∧
    w.posteriorOdds ≤ w.priorOdds * w.BF_sci * w.BF_res * w.BF_cid := by
  rw [ComparativeJudgment.odds_eq_product]
  refine ⟨mul_le_of_le_one_right w.posterior_pos.le (furtherFactor_le_one costs), ?_⟩
  rw [w.posteriorOdds_eq_product]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right (mul_pos w.prior_pos w.sci_pos).le hAdverse)
    w.res_pos.le) w.cid_pos.le

/-- Only a direction supplied by the Chapter 42 comparison can license
abductive preference for the Christian account through an adequate bridge. -/
def ComparativeJudgment.direction (j : ComparativeJudgment) : ComparativeDirection :=
  match j.fit with
  | .leftWins => .favorsProposed
  | .competitive => .neutral
  | .rightWins => .favorsRival

theorem ch42_abductively_preferred_iff (b : CrossFieldBridge) (j : ComparativeJudgment) :
    b.statusUnder j.direction = .abductivelyPreferred ↔
      b.earnsWarrant ∧ j.rating = (.superiorFit, some .christianPersonalLogos) := by
  rw [bridge_directional_preference_iff]
  unfold ComparativeJudgment.direction ComparativeJudgment.rating
  cases j.fit <;> simp [reportFit]

open MeasureTheory ProbabilityTheory

/-- In any probability model, take the two hypothesis events to include the prior
record. Learning that a report is missing leaves their odds unchanged exactly when
the two conditional probabilities of non-recording agree. -/
theorem observed_nonreport_neutral_iff {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {H K missing : Set Ω}
    (hH : MeasurableSet H) (hK : MeasurableSet K) (hm : MeasurableSet missing)
    (hpos : μ H ≠ 0) (kpos : μ (K ∩ missing) ≠ 0) :
    (μ[H | missing]).toReal / (μ[K | missing]).toReal = (μ H).toReal / (μ K).toReal ↔
      (μ[missing | H]).toReal = (μ[missing | K]).toReal := by
  rw [ProbabilityAndBayesianInference.conditional_odds_eq_posteriorOdds μ hH hK hm hpos kpos]
  have hp := ENNReal.toReal_pos hpos (measure_ne_top μ H)
  have hq := ENNReal.toReal_pos (measure_pos_of_superset Set.inter_subset_left kpos).ne' (measure_ne_top μ K)
  have hmpos := ENNReal.toReal_pos (cond_pos_of_inter_ne_zero hK kpos).ne' (measure_ne_top _ _)
  simp only [ProbabilityAndBayesianInference.PosteriorOdds, List.prod_cons, List.prod_nil, mul_one,
    ProbabilityAndBayesianInference.finiteEventBayesFactor, ProbabilityAndBayesianInference.BayesFactor,
    mul_eq_left₀ (div_pos hp hq).ne', div_eq_one_iff_eq hmpos.ne']

/-! ### Probability model for the four score accounts -/

instance : MeasurableSpace Account := ⊤
instance : MeasurableSpace ScoreOutcome := ⊤
instance : MeasurableSingletonClass Account := ⟨fun _ => trivial⟩
instance : MeasurableSingletonClass ScoreOutcome := ⟨fun _ => trivial⟩

/-- A world names one account and records a potential outcome at each of the six keys. -/
abbrev ScoreWorld := Account × (ScoreItem → ScoreOutcome)

def scoreHypothesis (a : Account) : Set ScoreWorld := {x | x.1 = a}

def scoreObservation (i : ScoreItem) (o : ScoreOutcome) : Set ScoreWorld := {x | x.2 i = o}

/-- Every one of the 4 * 3^6 elementary worlds belongs to exactly one hypothesis. -/
theorem scoreWorld_partition :
    Fintype.card ScoreWorld = 2916 ∧ ∀ x : ScoreWorld, ∃! a, x ∈ scoreHypothesis a := by
  constructor
  · rw [Fintype.card_prod, Fintype.card_fun, show Fintype.card Account = 4 by decide,
      show Fintype.card ScoreOutcome = 3 by decide, show Fintype.card ScoreItem = 6 by decide]
    decide
  · intro x
    exact ⟨x.1, rfl, fun _ h => Eq.symm h⟩

private def outcomeLaw (w : WeightingPolicy) (a : Account) (i : ScoreItem) : PMF ScoreOutcome :=
  PMF.ofFintype (fun o => ENNReal.ofReal (i.forecast w a o).val) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun o _ => (i.forecast w a o).property.1.le)]
    have outcomes : (Finset.univ : Finset ScoreOutcome) = {.positive, .negative, .inconclusive} := by decide
    simp [outcomes, Finset.sum_insert, ← add_assoc, i.forecast_total w a])

/-- The prior selects an account. Conditional on that label, the illustrative forecasts
generate independent readings. The law is fixed before any evidence profile is chosen. -/
def scoreJointLaw (w : WeightingPolicy) : Measure ScoreWorld :=
  Measure.sum fun a => ENNReal.ofReal (scorePrior w a) •
    (Measure.dirac a).prod (Measure.pi fun i => (outcomeLaw w a i).toMeasure)

instance (w : WeightingPolicy) : IsProbabilityMeasure (scoreJointLaw w) := by
  constructor
  simp only [scoreJointLaw, Measure.sum_apply _ MeasurableSet.univ, smul_apply,
    measure_univ, smul_eq_mul, mul_one, tsum_fintype]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ => (scorePrior_pos w a).le), scorePrior_total,
    ENNReal.ofReal_one]

/-- The named account together with the readings at precisely the specified keys. -/
def scoreCylinder (a : Account) (r : ScoreItem → ScoreOutcome) (s : Finset ScoreItem) :
    Set ScoreWorld := {a} ×ˢ (s : Set ScoreItem).pi (fun i => {r i})

private theorem scoreCylinder_empty (a : Account) (r : ScoreItem → ScoreOutcome) :
    scoreCylinder a r ∅ = scoreHypothesis a := by
  ext x
  simp [scoreCylinder, scoreHypothesis]

private theorem scoreCylinder_insert (a : Account) (r : ScoreItem → ScoreOutcome)
    (s : Finset ScoreItem) (i : ScoreItem) :
    scoreCylinder a r (insert i s) = scoreCylinder a r s ∩ scoreObservation i (r i) := by
  ext x
  simp [scoreCylinder, scoreObservation, Set.mem_pi, and_left_comm, and_comm]

/-- Summing out every unobserved coordinate leaves exactly the product on the specified keys. -/
theorem scoreCylinder_mass (w : WeightingPolicy) (a : Account)
    (r : ScoreItem → ScoreOutcome) (s : Finset ScoreItem) :
    ((scoreJointLaw w) (scoreCylinder a r s)).toReal =
      scorePrior w a * ∏ i ∈ s, (i.forecast w a (r i)).val := by
  classical
  rw [scoreJointLaw, Measure.sum_apply _ .of_discrete, tsum_fintype, Finset.sum_eq_single a]
  · simp only [scoreCylinder, smul_apply, smul_eq_mul, Measure.prod_prod,
      Measure.dirac_apply_of_mem (Set.mem_singleton a), one_mul, Measure.pi_pi_finset,
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), outcomeLaw, PMF.ofFintype_apply,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (scorePrior_pos w a).le, ENNReal.toReal_prod]
    exact congrArg (scorePrior w a * ·) (Finset.prod_congr rfl fun i _ =>
      ENNReal.toReal_ofReal (i.forecast w a (r i)).property.1.le)
  · intro b _ h
    simp [scoreCylinder, Measure.prod_prod, Set.indicator, h]
  · simp

private theorem scoreCylinder_pos (w : WeightingPolicy) (a : Account)
    (r : ScoreItem → ScoreOutcome) (s : Finset ScoreItem) :
    0 < ((scoreJointLaw w) (scoreCylinder a r s)).toReal := by
  rw [scoreCylinder_mass]
  exact mul_pos (scorePrior_pos w a) (Finset.prod_pos fun i _ => (i.forecast w a (r i)).property.1)

/-- After any supported partial record, a fresh coordinate has the stated forecast,
including its inconclusive outcome. -/
theorem scoreCylinder_conditional (w : WeightingPolicy) (a : Account) (r : ScoreItem → ScoreOutcome)
    (s : Finset ScoreItem) (i : ScoreItem) (fresh : i ∉ s) :
    (ProbabilityTheory.cond (scoreJointLaw w) (scoreCylinder a r s) (scoreObservation i (r i))).toReal =
      (i.forecast w a (r i)).val := by
  rw [cond_apply .of_discrete, ← scoreCylinder_insert, ENNReal.toReal_mul, ENNReal.toReal_inv,
    scoreCylinder_mass, scoreCylinder_mass, Finset.prod_insert fresh]
  have hp := scoreCylinder_pos w a r s
  rw [scoreCylinder_mass] at hp
  rw [mul_left_comm (scorePrior w a), mul_comm (i.forecast w a (r i)).val, inv_mul_cancel_left₀ hp.ne']

theorem inconclusive_testimony_conditional_factor (r : ScoreItem → ScoreOutcome) (s : Finset ScoreItem)
    (fresh : .testimony ∉ s) (reading : r .testimony = .inconclusive) :
    let chance (a : Account) :=
      (ProbabilityTheory.cond (scoreJointLaw ddfAuthorialWeights) (scoreCylinder a r s)
        (scoreObservation .testimony .inconclusive)).toReal
    chance .christianPersonalLogos / chance .strongestImpersonalGround = 56 / 47 := by
  dsimp only
  rw [← reading, scoreCylinder_conditional _ _ _ _ _ fresh, scoreCylinder_conditional _ _ _ _ _ fresh,
    reading, authorial_inconclusive_testimony_masses.1, authorial_inconclusive_testimony_masses.2]
  norm_num

private theorem scoreCylinder_history (a : Account) (r : ScoreItem → ScoreOutcome)
    (es : List ScoreItem) (s : Finset ScoreItem) :
    scoreCylinder a r s ∩ ProbabilityAndBayesianInference.jointEvidence
      (es.map fun i => scoreObservation i (r i)) = scoreCylinder a r (s ∪ es.toFinset) := by
  induction es generalizing s with
  | nil => simp [ProbabilityAndBayesianInference.jointEvidence]
  | cons i es ih =>
    simp only [List.map_cons, ProbabilityAndBayesianInference.jointEvidence, List.foldr_cons,
      ← Set.inter_assoc, ← scoreCylinder_insert, List.toFinset_cons]
    rw [ih, Finset.insert_union, Finset.union_insert]

/-- All four hypotheses use the same finite measure and observation events. Every complete
schedule works, since each new coordinate conditions on distinct earlier coordinates. -/
theorem scoreJointLaw_realizes (w : WeightingPolicy) (ev : EvidenceProfile)
    (S : Schedule (scoreRegister ev)) (a : Account) :
    WorldviewComparisonEngine.Realizes S (scoreJointLaw w) scoreObservation
      (scoreHypothesis a) (scoreEngineAccount ev w a) := by
  let r := (scoreRegister ev).observed
  have steps (es : List ScoreItem) (s : Finset ScoreItem) (hn : es.Nodup)
      (fresh : ∀ i ∈ es, i ∉ s) :
      WorldviewComparisonEngine.FitsSteps (scoreJointLaw w) ((scoreRegister ev).event scoreObservation)
        (scoreEngineAccount ev w a) (scoreCylinder a r s) es := by
    induction es generalizing s with
    | nil => trivial
    | cons i es ih =>
      obtain ⟨hi, ht⟩ := List.nodup_cons.mp hn
      change _ = (ProbabilityTheory.cond (scoreJointLaw w) (scoreCylinder a r s)
        (scoreObservation i (r i))).toReal ∧ _
      constructor
      · exact (scoreCylinder_conditional w a r s i (fresh i (.head _))).symm
      · change WorldviewComparisonEngine.FitsSteps _ _ _ (scoreCylinder a r s ∩ scoreObservation i (r i)) es
        rw [← scoreCylinder_insert]
        apply ih _ ht
        intro j hj
        simp only [Finset.mem_insert, not_or]
        exact ⟨fun e => hi (e ▸ hj), fresh j (.tail _ hj)⟩
  refine ⟨.of_discrete, fun _ _ => .of_discrete, ?_, ?_, ?_⟩
  · change (scoreJointLaw w) (scoreHypothesis a ∩ ProbabilityAndBayesianInference.jointEvidence
        (S.items.map fun i => scoreObservation i (r i))) ≠ 0
    rw [← scoreCylinder_empty a r, scoreCylinder_history]
    exact fun h => (scoreCylinder_pos w a r _).ne' (by rw [h, ENNReal.toReal_zero])
  · rw [← scoreCylinder_empty a r, scoreCylinder_mass]
    simp [scoreEngineAccount]
  · simpa only [scoreCylinder_empty] using steps S.items ∅ S.nodup (by simp)

/-- The actual conditional odds on this law reproduce every signed score gap,
including partial and empty records. -/
theorem simultaneous_normalized_score_realization (w : WeightingPolicy) :
    (∑ a, scorePrior w a) = 1 ∧ ∀ (ev : EvidenceProfile) (S : Schedule (scoreRegister ev)),
      (∀ a, WorldviewComparisonEngine.Realizes S (scoreJointLaw w) scoreObservation
        (scoreHypothesis a) (scoreEngineAccount ev w a)) ∧
      ∀ a b, let E := ProbabilityAndBayesianInference.jointEvidence
                         (S.items.map ((scoreRegister ev).event scoreObservation))
             (ProbabilityTheory.cond (scoreJointLaw w) E (scoreHypothesis a)).toReal /
               (ProbabilityTheory.cond (scoreJointLaw w) E (scoreHypothesis b)).toReal =
                 (2 : ℝ) ^ (scoreAccount ev w a - scoreAccount ev w b) := by
  refine ⟨scorePrior_total w, fun ev S => ⟨scoreJointLaw_realizes w ev S, fun a b => ?_⟩⟩
  exact (WorldviewComparisonEngine.posteriorOdds_eq_conditional_odds S _ _
    (scoreJointLaw_realizes w ev S a) (scoreJointLaw_realizes w ev S b)).symm.trans
      (score_gap_eq_engine_odds ev w a b)

/-- Actual posterior odds require both sides to realize their forecasts on the
same probability space and in the specified order. -/
theorem ch42_conditional_odds {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (event : ComparisonObservation → Bool → Set Ω) {H K : Set Ω}
    (j : ComparativeJudgment)
    (hc : WorldviewComparisonEngine.Realizes ch42Schedule μ event H
      (ch42Account j.weights j.furtherCosts .christian))
    (hi : WorldviewComparisonEngine.Realizes ch42Schedule μ event K
      (ch42Account j.weights j.furtherCosts .impersonal)) :
    let E := ProbabilityAndBayesianInference.jointEvidence (ch42Schedule.items.map (ch42Register.event event))
    j.odds = (μ[H | E]).toReal / (μ[K | E]).toReal :=
  WorldviewComparisonEngine.posteriorOdds_eq_conditional_odds ch42Schedule μ event hc hi

/-- Repeated citations can repeat events in the history. Recomputing each
increment on its actual prefix leaves the judgment's odds unchanged. -/
theorem ch42_recited_history {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (event : ComparisonObservation → Bool → Set Ω) {H K : Set Ω} (j : ComparativeJudgment)
    (hc : WorldviewComparisonEngine.Realizes ch42Schedule μ event H
      (ch42Account j.weights j.furtherCosts .christian))
    (hi : WorldviewComparisonEngine.Realizes ch42Schedule μ event K
      (ch42Account j.weights j.furtherCosts .impersonal))
    (history : List (Set Ω))
    (same : ∀ E, E ∈ ch42Schedule.items.map (ch42Register.event event) ↔ E ∈ history) :
    ∃ h : ProbabilityAndBayesianInference.SupportedHistory μ H K history,
      j.odds = ProbabilityAndBayesianInference.PosteriorOdds j.weights.priorOdds
        ((ProbabilityAndBayesianInference.sequentialBayesFactors μ history h).map Subtype.val) := by
  obtain ⟨h, eqn⟩ := WorldviewComparisonEngine.posteriorOdds_of_recited_events ch42Schedule μ event hc hi history same
  refine ⟨h, ?_⟩
  change j.odds = ProbabilityAndBayesianInference.PosteriorOdds
    (pairOfRatio ⟨j.weights.priorOdds, j.weights.prior_pos⟩).ratio _ at eqn
  rwa [(pairOfRatio_spec _).1] at eqn

/-- Distinct testimony and vacancy readings can each have marginal factor one
while their joint historical factor is three on the same probability space. -/
theorem neutral_marginals_can_hide_historical_support :
    ∃ (μ : Measure (Fin 16)) (_ : IsProbabilityMeasure μ) (H K testimony vacancy : Set (Fin 16)),
      (μ[testimony | H]).toReal / (μ[testimony | K]).toReal = 1 ∧
      (μ[vacancy | H]).toReal / (μ[vacancy | K]).toReal = 1 ∧
      (μ[vacancy | H ∩ testimony]).toReal / (μ[vacancy | K ∩ testimony]).toReal = 3 ∧
      (μ[H | testimony ∩ vacancy]).toReal / (μ[K | testimony ∩ vacancy]).toReal = 3 := by
  obtain ⟨μ, prob, H, K, T, V, A, B, _, _, tH, tK, vH, vK, vHT, vKT, odds, joint⟩ :=
    WorldviewComparisonEngine.Countermodels.dependent_readings_change_odds
  exact ⟨μ, prob, H, K, T, V, by rw [tH, tK]; norm_num, by rw [vH, vK]; norm_num,
    by rw [vHT, vKT]; norm_num, joint.trans odds⟩

/-! ### Historical dependence with fixed testimony and vacancy marginals -/

section HistoricalFrechet
open DDF.Foundations.FrechetCouplingAndCommonShock

structure HistoricalMarginals where
  testimony : Set.Icc (0 : ℝ) 1
  vacancy : Set.Icc (0 : ℝ) 1

def HistoricalMarginals.lower (m : HistoricalMarginals) : ℝ := frechetLower m.testimony.1 m.vacancy.1
def HistoricalMarginals.upper (m : HistoricalMarginals) : ℝ := frechetUpper m.testimony.1 m.vacancy.1

theorem HistoricalMarginals.feasible (m : HistoricalMarginals) : m.lower ≤ m.upper :=
  frechetLower_le_frechetUpper m.testimony.2.1 m.testimony.2.2 m.vacancy.2.1 m.vacancy.2.2

/-- The four disjoint cells of a probability law on two binary historical observations. -/
structure HistoricalTable (m : HistoricalMarginals) where
  both : ℝ
  testimonyOnly : ℝ
  vacancyOnly : ℝ
  neither : ℝ
  nonneg : 0 ≤ both ∧ 0 ≤ testimonyOnly ∧ 0 ≤ vacancyOnly ∧ 0 ≤ neither
  total : both + testimonyOnly + vacancyOnly + neither = 1
  testimony_eq : both + testimonyOnly = m.testimony.val
  vacancy_eq : both + vacancyOnly = m.vacancy.val

private def HistoricalTable.toJoint {m : HistoricalMarginals} (t : HistoricalTable m) : JointTable2x2 ℝ :=
  ⟨t.both, t.testimonyOnly, t.vacancyOnly, t.neither,
    t.nonneg.1, t.nonneg.2.1, t.nonneg.2.2.1, t.nonneg.2.2.2, t.total⟩

private def HistoricalTable.ofJoint {m : HistoricalMarginals} (T : JointTable2x2 ℝ)
    (h1 : T.marg1 = m.testimony.1) (h2 : T.marg2 = m.vacancy.1) : HistoricalTable m :=
  ⟨T.p11, T.p10, T.p01, T.p00, ⟨T.p11_nonneg, T.p10_nonneg, T.p01_nonneg, T.p00_nonneg⟩, T.sum_one, h1, h2⟩

theorem HistoricalTable.bounds {m : HistoricalMarginals} (t : HistoricalTable m) :
    t.both ∈ Set.Icc m.lower m.upper := by
  simpa [HistoricalMarginals.lower, HistoricalMarginals.upper, HistoricalTable.toJoint,
    JointTable2x2.marg1, JointTable2x2.marg2, t.testimony_eq, t.vacancy_eq] using t.toJoint.bounds

/-- Every point of the marginal interval is attained by this explicit table. -/
def HistoricalMarginals.tableAt (m : HistoricalMarginals) (x : ℝ)
    (hx : x ∈ Set.Icc m.lower m.upper) : HistoricalTable m :=
  HistoricalTable.ofJoint (JointTable2x2.ofJoint m.testimony.1 m.vacancy.1 x hx.1 hx.2)
    (JointTable2x2.ofJoint_marg1 ..) (JointTable2x2.ofJoint_marg2 ..)

/-- Measured marginals from any probability law induce a compatible table whose
first cell is the actual joint probability. The law can itself be conditional on an account. -/
def HistoricalMarginals.tableOfEvents {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (T V : Set Ω) (hv : MeasurableSet V) :
    HistoricalTable ⟨⟨μ.real T, measureReal_nonneg, measureReal_le_one⟩,
      ⟨μ.real V, measureReal_nonneg, measureReal_le_one⟩⟩ :=
  HistoricalMarginals.tableAt _ (μ.real (T ∩ V)) ⟨max_le measureReal_nonneg (by
      have := measureReal_le_one (μ := μ) (s := T ∪ V)
      have := measureReal_union_add_inter (μ := μ) (s := T) hv
      dsimp; linarith),
    le_min (measureReal_mono Set.inter_subset_left) (measureReal_mono Set.inter_subset_right)⟩

/-- An odds factor requires positive support for the joint observation under the denominator. -/
def AttainableHistoricalFactor (c i : HistoricalMarginals) (r : ℝ) : Prop :=
  ∃ (tc : HistoricalTable c) (ti : HistoricalTable i), 0 < ti.both ∧ tc.both / ti.both = r

private theorem attainableHistoricalFactor_iff_coupling (c i : HistoricalMarginals) (r : ℝ) :
    AttainableHistoricalFactor c i r ↔
      AttainableCouplingRatio c.testimony.1 c.vacancy.1 i.testimony.1 i.vacancy.1 r :=
  ⟨fun ⟨tc, ti, ht, hr⟩ => ⟨tc.toJoint, ti.toJoint, tc.testimony_eq, tc.vacancy_eq,
      ti.testimony_eq, ti.vacancy_eq, ht, hr⟩,
   fun ⟨TC, TI, h1, h2, h3, h4, ht, hr⟩ => ⟨.ofJoint TC h1 h2, .ofJoint TI h3 h4, ht, hr⟩⟩

/-- With a positive impersonal lower bound, the attainable Bayes factors are exactly
the closed Fréchet interval. Testimony and vacancy may be dependent within either account. -/
theorem sharp_frechet_historical_bounds (c i : HistoricalMarginals) (hi : 0 < i.lower) (r : ℝ) :
    AttainableHistoricalFactor c i r ↔ r ∈ Set.Icc (c.lower / i.upper) (c.upper / i.lower) :=
  (attainableHistoricalFactor_iff_coupling c i r).trans
    (sharp_frechet_ratio_interval c.testimony.2.1 c.testimony.2.2 c.vacancy.2.1 c.vacancy.2.2
      i.testimony.2.1 i.testimony.2.2 i.vacancy.2.1 i.vacancy.2.2 hi r)

/-- Opposite endpoint choices for the two four-cell tables attain both bounds. -/
theorem frechet_endpoint_tables (c i : HistoricalMarginals) (hi : 0 < i.lower) :
    AttainableHistoricalFactor c i (c.lower / i.upper) ∧
    AttainableHistoricalFactor c i (c.upper / i.lower) :=
  let h := frechet_ratio_endpoint_tables c.testimony.2.1 c.testimony.2.2 c.vacancy.2.1 c.vacancy.2.2
    i.testimony.2.1 i.testimony.2.2 i.vacancy.2.1 i.vacancy.2.2 hi
  ⟨(attainableHistoricalFactor_iff_coupling c i _).2 h.1,
   (attainableHistoricalFactor_iff_coupling c i _).2 h.2⟩

/-- A strict reporting margin survives every compatible historical coupling exactly
when it survives the least favorable endpoint. The base includes all other odds factors. -/
theorem frechet_robust_christian_lead (c i : HistoricalMarginals) (hi : 0 < i.lower)
    (base : PositiveOdds) (m : Margin) :
    (∀ r, AttainableHistoricalFactor c i r → m.val < base.val * r) ↔
      m.val < base.val * (c.lower / i.upper) :=
  ⟨fun h => h _ (frechet_endpoint_tables c i hi).1, fun h r hr =>
    h.trans_le (mul_le_mul_of_nonneg_left ((sharp_frechet_historical_bounds c i hi r).mp hr).1
      base.property.le)⟩

/-- At a zero lower denominator the zero-support table exists. If no positive
denominator is possible there is no factor. Otherwise positive numerator capacity
gives arbitrarily large finite factors, and zero numerator capacity forces factor zero. -/
theorem frechet_zero_lower_denominator (c i : HistoricalMarginals) (hz : i.lower = 0) :
    (∃ ti : HistoricalTable i, ti.both = 0) ∧
    (i.upper = 0 → ∀ r, ¬ AttainableHistoricalFactor c i r) ∧
    (0 < i.upper → 0 < c.upper → ∀ M : ℝ, ∃ r, AttainableHistoricalFactor c i r ∧ M < r) ∧
    (c.upper = 0 → ∀ r, AttainableHistoricalFactor c i r → r = 0) :=
  ⟨⟨i.tableAt i.lower ⟨le_rfl, i.feasible⟩, hz⟩,
   fun hu r hr => frechet_ratio_empty_of_zero_upper_denom hu r
     ((attainableHistoricalFactor_iff_coupling c i r).1 hr),
   fun hu hc M => ⟨max M (c.lower / i.upper) + 1,
     (attainableHistoricalFactor_iff_coupling c i _).2
       ((sharp_frechet_ratio_ray c.testimony.2.1 c.testimony.2.2 c.vacancy.2.1 c.vacancy.2.2
         i.testimony.2.1 i.testimony.2.2 i.vacancy.2.1 i.vacancy.2.2 hz hu hc _).2
         (show c.lower / i.upper ≤ max M (c.lower / i.upper) + 1 by
           linarith [le_max_right M (c.lower / i.upper)])),
     by linarith [le_max_left M (c.lower / i.upper)]⟩,
   fun hc r ⟨tc, _, _, hr⟩ => by rw [← hr, le_antisymm (hc ▸ tc.bounds.2) tc.nonneg.1, zero_div]⟩

end HistoricalFrechet

/-- Strengthening any one adverse entry strictly lowers the final odds, even
if a large historical factor leaves the same account preferred. -/
theorem stronger_adverse_weight_lowers_odds (w : OddsWeights) (a b : FurtherWeights)
    (margin : Set.Ici (1 : ℝ)) (hAll : ∀ i, (a i).val ≤ (b i).val)
    (hOne : ∃ i, (a i).val < (b i).val) :
    (ch42Judgment w a margin).odds < (ch42Judgment w b margin).odds := by
  rw [ComparativeJudgment.odds_eq_product, ComparativeJudgment.odds_eq_product]
  obtain ⟨i, hi⟩ := hOne
  exact mul_lt_mul_of_pos_left
    (Finset.prod_lt_prod₀ (fun k _ => (a k).property.1) (fun k _ => hAll k)
      ⟨i, Finset.mem_univ i, hi⟩) w.posterior_pos

/-- For fixed costs and all other factors, solve for the positive resurrection
factor giving any requested positive final odds. This witnesses both sides
and the equality case without stipulating any historical probability. -/
theorem historical_reweighting_realizes_target (w : OddsWeights) (costs : FurtherWeights)
    (margin : Set.Ici (1 : ℝ)) (target : ℝ) (hTarget : 0 < target) :
    ∃ (r : ℝ) (hr : 0 < r),
      (ch42Judgment { w with BF_res := r, res_pos := hr } costs margin).odds = target := by
  let base := w.priorOdds * w.BF_sci * w.BF_suff * w.BF_cid * furtherFactor costs
  have hBase : 0 < base := mul_pos
    (mul_pos (mul_pos (mul_pos w.prior_pos w.sci_pos) w.suff_pos) w.cid_pos)
    (furtherFactor_pos costs)
  refine ⟨target / base, div_pos hTarget hBase, ?_⟩
  rw [ComparativeJudgment.odds_eq_product, OddsWeights.posteriorOdds_eq_product]
  change w.priorOdds * w.BF_sci * w.BF_suff * (target / base) * w.BF_cid * furtherFactor costs = target
  calc
    _ = target / base * base := by dsimp [base]; ring
    _ = target := div_mul_cancel₀ target hBase.ne'

open HumanBecomingAndDevelopment HumanBecomingAndDevelopment.Witnesses in
/-- Chapter 42's machine comparison uses the Preface's standing premise.
Agreement on full standing at the capacity extremes suffices under monotonicity.
On the same measurements a monotone cutoff rule awards full standing at the
top and withholds it from this human. -/
theorem machine_performance_and_human_standing (human machine : PerformanceProfile)
    (task : PerformanceDimension) (lead : human task < machine task) :
    (∀ rule : PerformanceProfile → PersonalStanding Unit, Monotone rule →
      rule ⊥ = rule ⊤ → rule ⊤ = fullStanding → rule human = fullStanding) ∧
    ∃ rule : PerformanceProfile → PersonalStanding Unit, Monotone rule ∧
      rule ⊤ = fullStanding ∧ rule human = withheldStanding ∧ rule human ≠ fullStanding := by
  constructor
  · intro rule ordered endpoints anchor
    exact ((endpoint_agreement_iff_constant ordered).mp endpoints human ⊤).trans anchor
  · let gate := thresholdAssessment task (machine task) withheldStanding fullStanding
    have loss : gate human = withheldStanding := by simp [gate, thresholdAssessment, lead.not_ge]
    exact ⟨gate, thresholdAssessment_monotone _ _ standing_verdicts_separated.1,
      by simp [gate, thresholdAssessment], loss, loss ▸ standing_verdicts_separated.2⟩

end

end DDF.WholeAccount
