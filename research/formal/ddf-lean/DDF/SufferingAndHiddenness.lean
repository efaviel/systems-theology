import DDF.Meta.KernelHygieneAndVacuityAudit
import DDF.Reality.GoodPrivationAndSuffering
import DDF.Reality.TruthEncounterAndEpistemicLight
import DDF.Reality.JusticeRedressAndFinality
import DDF.Reality.WorldviewComparisonEngine
import DDF.Hinges.EvidentialHorrorAndHiddennessHinge
import DDF.FrontierDiscovery.FifthHingePreHumanAnimalPainAndFullHiddenness

/-!
# Suffering and Unequal Encounter

- **Purpose:** Formal models of horror permission, bearer-indexed defeat vs. endorsement, animal consummation, clinical/pastoral care boundaries, and nonresistant hiddenness.
- **Claims and Loci Covered:** Chapters 26, 27, and 35 (`c26-suffering`, `c27-hiddenness`, `c35-animals`); Appendix A premises 5 and 6; Appendix B Claims `9C`, `28`, `29`, `30`, `31`, `37`, and `38`.
- **Formal Boundaries:** Witnesses exhibit consistency and non-entailment under stated premises without attributing reasons to particular historical lives; eschatological restoration answers fairness without altering mortal empirical likelihood ratios.
- **Connected Hinges and Frontier Modules:** `DDF.Hinges.EvidentialHorrorAndHiddennessHinge` (`sighting_and_miss_balance`, `free_miss_iff_worthless_sighting`, `resolved_history_evidential_penalty`, `observed_resolution_factor`) and `DDF.FrontierDiscovery.FifthHingePreHumanAnimalPainAndFullHiddenness` (`PainPanel.selective_prevention_tends_to_zero`, `reserved_weight_floor`, `PainPanel.reserve_blocks_collapse`, `MortalStudy.postmortem_preserves_likelihood_ratio`, `no_episode_classifier_general`).
-/

namespace DDF.SufferingAndHiddenness

open scoped NNReal
open DDF.Reality
open GoodPrivationAndSuffering
open DDF.Foundations.AgencyChoiceAndIncentives (Agreement)

noncomputable section

/-! ## Claim 9C. The bearer of a loss and the route by which it arose -/

inductive Person where
  | neighbor | aggressor | child
  deriving DecidableEq

inductive HumanGood where
  | bodilyIntegrity | consciousReciprocity
  deriving DecidableEq

abbrev EpisodeKey (P : Type) := LossKey Nat P HumanGood

/-- At each incident, bearer and good, compare the available courses on the
same scale. The attribution fields refer to the act in this episode. -/
structure Harm (P : Type) (Route : Type) where
  key : EpisodeKey P
  atKey : EpisodeKey P → CausalMechanism Route Unit Unit
  actual : Route
  dependent : Bool
  naturalInjury : Bool
  actor : Option P
  powerMisused : Bool
  understood : Bool
  hadControl : Bool
  assented : Bool
  testingRevealed : Bool
  judgmentRevealed : Bool

def Harm.bearer {P R} (h : Harm P R) := h.key.bearer
def Harm.course {P R} (h : Harm P R) := (h.atKey h.key).course h.actual
def Harm.impaired {P R} (h : Harm P R) : Prop := 0 < h.course.loss ()

def MoralEvil {P R} (h : Harm P R) (p : P) : Prop :=
  h.actor = some p ∧ h.powerMisused = true ∧ h.understood = true ∧
    h.hadControl = true ∧ h.assented = true

/-- Project each possible future back to the incident, person and good it
continues. All coordinates start at their own injury and pass through their own review. -/
def Harm.keyedCourse {P R} (h : Harm P R) : WelfareHistory (EpisodeKey P) :=
  ⟨fun k => ((h.atKey k).course h.actual).baseline (),
   fun k => ((h.atKey k).course h.actual).acute (),
   fun k => ((h.atKey k).course h.actual).review ()⟩

def Harm.continueAtKey {P R B} (h : Harm P R) [DecidableEq P] (c : Continuation h.course B) :
    Continuation h.keyedCourse B where
  level b n k := if k = h.key then c.level b n ()
    else if n = 0 then h.keyedCourse.acute k else h.keyedCourse.review k
  atInjury b k := by
    split
    · subst k
      exact c.atInjury b ()
    · rfl
  atReview b k := by
    split
    · subst k
      exact c.atReview b ()
    · rfl

theorem Harm.continueAtKey_level {P R B} (h : Harm P R) [DecidableEq P]
    (c : Continuation h.course B) (b : B) (n : Nat) :
    (h.continueAtKey c).level b n h.key = c.level b n () := by
  simp [Harm.continueAtKey]

private def coursesAt (injured : EpisodeKey Person) (saferDelivers : Bool) (k : EpisodeKey Person) :
    CausalMechanism Bool Unit Unit :=
  if k = injured then exposureMechanism 1 saferDelivers
  else {exposureMechanism 1 false with acute := fun _ _ => 1}

private def neighborInjury : EpisodeKey Person := ⟨0, .neighbor, .bodilyIntegrity⟩

def developing : Harm Person Bool where
  key := neighborInjury
  atKey := coursesAt neighborInjury false
  actual := false
  dependent := true
  naturalInjury := false
  actor := none
  powerMisused := false
  understood := false
  hadControl := false
  assented := false
  testingRevealed := false
  judgmentRevealed := false

private def assault : Harm Person Bool := { developing with
  actual := true, actor := some .aggressor, powerMisused := true
  understood := true, hadControl := true, assented := true }

private theorem developing_healthy : ¬ developing.impaired := by
  norm_num [Harm.impaired, Harm.course, developing, coursesAt, exposureMechanism, CausalMechanism.course,
    WelfareHistory.loss]

private theorem assault_injures : assault.impaired := by
  change 0 < ((exposureMechanism 1 false).course true).loss ()
  rw [(exposure_has_causalExplanation 1 false).1]
  norm_num

/-- Developmental dependence, natural injury and guilt have distinct witnesses. -/
theorem finitude_disorder_and_guilt_are_separable :
    ∃ healthy injured mixed : Harm Person Bool,
      healthy.dependent = true ∧ ¬ healthy.impaired ∧
      injured.dependent = true ∧ injured.naturalInjury = true ∧ injured.impaired ∧
      (∀ p, ¬ MoralEvil injured p) ∧ injured.testingRevealed = false ∧
      injured.judgmentRevealed = false ∧ mixed.naturalInjury = true ∧
      mixed.impaired ∧ MoralEvil mixed .aggressor ∧ ¬ MoralEvil mixed mixed.bearer := by
  let injured := { developing with actual := true, naturalInjury := true }
  let mixed := { assault with naturalInjury := true }
  exact ⟨developing, injured, mixed, rfl, developing_healthy, rfl, rfl, assault_injures,
    (fun _ h => by cases h.1), rfl, rfl, rfl, assault_injures, ⟨rfl, rfl, rfl, rfl, rfl⟩,
    fun h => by cases h.1⟩

structure PermissionCase (P Route Reason : Type) where
  injury : Harm P Route
  standard : Reason → PermissionStandard Unit
  disclosed : Reason → Prop
  /-- Remedy actually received, credited in units of the good at the specified incident. -/
  deliveredRemedy : EpisodeKey P → ℝ≥0 := fun _ => 0

namespace PermissionCase

variable {P R G : Type} (c : PermissionCase P R G)

/-- Check recovery of the power and receipt of the remedy separately at the injured key. -/
def PersonallyRestored : Prop := SubsequentRestoration c.injury.course () ∧
  c.injury.course.loss () ≤ (c.deliveredRemedy c.injury.key : ℝ)

def Justifies (g : G) : Prop :=
  MoralPermissionJustification (c.standard g) (c.injury.atKey c.injury.key) c.injury.actual ()

def PermissionExplained : Prop := ∃ g, c.disclosed g ∧ c.Justifies g

theorem unaddressed_protection_defeats_explanation (r : R)
    (available : r ∈ (c.injury.atKey c.injury.key).feasible)
    (safer : ((c.injury.atKey c.injury.key).course r).loss () < c.injury.course.loss ())
    (protects : ∀ g, c.disclosed g →
      (c.standard g).required () ≤ (c.injury.atKey c.injury.key).benefits.secured r ()) :
    ¬ c.PermissionExplained := by
  rintro ⟨g, disclosed, justified⟩
  exact safer.not_ge (justified.leastHarm r available (protects g disclosed))

end PermissionCase

inductive Intervention where
  | replaceSharedHistory | interruptAssault
  deriving DecidableEq

/-- Losing a particular friendship under one alternative cannot establish
that every available protection would lose it (26.109 to 26.111). -/
theorem replacement_comparison_does_not_settle_local_protection :
    ∃ available preservesFriendship : Intervention → Prop,
      available .replaceSharedHistory ∧ ¬ preservesFriendship .replaceSharedHistory ∧
      available .interruptAssault ∧ preservesFriendship .interruptAssault ∧
      ¬ (∀ r, available r → ¬ preservesFriendship r) := by
  refine ⟨fun _ => True, fun r => r = .interruptAssault, trivial, ?_, trivial, rfl, ?_⟩
  · decide
  · intro all
    exact all .interruptAssault trivial rfl

private def childInjury : EpisodeKey Person := ⟨0, .child, .bodilyIntegrity⟩

/-- Only the alternative delivery for the injured child changes. -/
private def protectionCase (saferDelivers : Bool) : PermissionCase Person Bool Unit where
  injury := { assault with key := childInjury, atKey := coursesAt childInjury saferDelivers }
  standard := fun _ => protectionStandard
  disclosed := fun _ => False
  deliveredRemedy := fun key => if key = childInjury then 1 else 0

private theorem protection_at_injury (d : Bool) :
    (protectionCase d).injury.atKey (protectionCase d).injury.key = exposureMechanism 1 d :=
  by simp [protectionCase, coursesAt]

/-- The same actual injury, actual receipts and recovering futures obtain in both
cases. The route that avoids injury supplies the required good in just one. -/
theorem restoration_leaves_permission_open :
    ∃ a b : PermissionCase Person Bool Unit,
      a.injury.key = ⟨0, .child, .bodilyIntegrity⟩ ∧ a.injury.key = b.injury.key ∧
      a.injury.course = b.injury.course ∧ a.deliveredRemedy = b.deliveredRemedy ∧
      (a.injury.atKey a.injury.key).benefits.delivered a.injury.actual () =
        (b.injury.atKey b.injury.key).benefits.delivered b.injury.actual () ∧
      a.injury.impaired ∧ a.PersonallyRestored ∧ b.PersonallyRestored ∧
      (∃ continuation : Continuation a.injury.keyedCourse Bool,
        continuation.level true 2 a.injury.key ≠ continuation.level false 2 a.injury.key ∧
        ∀ branch n, a.injury.keyedCourse.baseline a.injury.key ≤ continuation.level branch (1 + n) a.injury.key) ∧
      ¬ a.PermissionExplained ∧ ¬ b.PermissionExplained ∧
      a.Justifies () ∧ ¬ b.Justifies () ∧
      ({a with disclosed := fun _ => True}).PermissionExplained := by
  obtain ⟨same, loss, futures, _, _⟩ := restoration_on_every_branch_leaves_permission_open
  have course (d : Bool) : (protectionCase d).injury.course = (exposureMechanism 1 d).course true := by
    unfold Harm.course
    rw [protection_at_injury]
    rfl
  have restored : SubsequentRestoration ((exposureMechanism 1 false).course true) () :=
    ⟨loss, le_rfl⟩
  have verdict (d : Bool) : (protectionCase d).Justifies () ↔ d = false := by
    unfold PermissionCase.Justifies
    rw [protection_at_injury]
    exact exposure_justified_iff 1 d
  refine ⟨protectionCase false, protectionCase true, rfl, rfl, (course false).trans (same.trans (course true).symm), rfl, rfl,
    ?_, ?_, ?_, ?_, fun ⟨_, h, _⟩ => h, fun ⟨_, h, _⟩ => h,
    (verdict false).2 rfl, fun h => Bool.noConfusion ((verdict true).1 h),
    ⟨(), trivial, (verdict false).2 rfl⟩⟩
  · simpa only [Harm.impaired, course] using loss
  · refine ⟨?_, ?_⟩
    · simpa only [course] using restored
    · rw [course, (exposure_has_causalExplanation 1 false).1]
      norm_num [protectionCase]
  · refine ⟨?_, ?_⟩
    · simpa only [course, ← same] using restored
    · rw [course, (exposure_has_causalExplanation 1 true).1]
      norm_num [protectionCase]
  · let h := (protectionCase false).injury
    rw [← course false] at futures
    obtain ⟨future, differ, restored⟩ := futures
    let lifted := h.continueAtKey future
    refine ⟨lifted, ?_, ?_⟩
    · change (h.continueAtKey future).level true 2 h.key ≠ (h.continueAtKey future).level false 2 h.key
      rw [h.continueAtKey_level, h.continueAtKey_level]
      exact differ
    · intro branch n
      change h.course.baseline () ≤ (h.continueAtKey future).level branch (1 + n) h.key
      rw [h.continueAtKey_level]
      exact restored branch n

/-- Split any full evidence profile into its other evidence and its combined
suffering and nonbelief flag. The equivalence preserves all fields on reassembly. -/
def recordPermission {P R G Profile Background : Type} (c : PermissionCase P R G)
    (fields : Profile ≃ Background × Bool) (ev : Profile) : Profile := by
  classical
  exact fields.symm ((fields ev).1, (fields ev).2 || decide (c.injury.impaired ∧ ¬ c.PermissionExplained))

def comparisonScore {Profile Background : Type} (fields : Profile ≃ Background × Bool)
    (backgroundScore : Background → Int) (weight : Nat) (ev : Profile) : Int :=
  backgroundScore (fields ev).1 - (if (fields ev).2 then (weight : Int) else 0)

theorem no_loss_preserves_profile {P R G E B} (c : PermissionCase P R G)
    (fields : E ≃ B × Bool) (ev : E) (healthy : ¬ c.injury.impaired) :
    recordPermission c fields ev = ev := by simp [recordPermission, healthy]

theorem healthy_development_adds_no_cost {E B} (fields : E ≃ B × Bool) (ev : E)
    (disclosed : Unit → Prop) :
    recordPermission ⟨developing, fun _ => protectionStandard, disclosed, fun _ => 0⟩ fields ev = ev :=
  no_loss_preserves_profile _ fields ev developing_healthy

theorem existing_nonbelief_cost_is_preserved {P R G E B} (c : PermissionCase P R G)
    (fields : E ≃ B × Bool) (ev : E) (already : (fields ev).2 = true) :
    recordPermission c fields ev = ev := by
  apply fields.injective
  apply Prod.ext <;> simp [recordPermission, already]

/-- The comparator is the original record, with the identical background score.
A prior entry makes the marginal charge zero, for every weighting. -/
theorem unresolved_permission_enters_comparison {P R G E B} (c : PermissionCase P R G)
    (loss : c.injury.impaired) (unresolved : ¬ c.PermissionExplained)
    (fields : E ≃ B × Bool) (ev : E) (backgroundScore : B → Int) (weight : Nat) :
    (fields (recordPermission c fields ev)).2 = true ∧
    comparisonScore fields backgroundScore weight (recordPermission c fields ev) +
      (if (fields ev).2 then 0 else (weight : Int)) =
      comparisonScore fields backgroundScore weight ev := by
  cases prior : (fields ev).2 <;>
    simp [recordPermission, comparisonScore, loss, unresolved, prior]

theorem new_unresolved_loss_subtracts_weight {P R G E B} (c : PermissionCase P R G)
    (fields : E ≃ B × Bool) (ev : E) (backgroundScore : B → Int) (weight : Nat)
    (clear : (fields ev).2 = false) (loss : c.injury.impaired) (unresolved : ¬ c.PermissionExplained) :
    comparisonScore fields backgroundScore weight (recordPermission c fields ev) =
      comparisonScore fields backgroundScore weight ev - (weight : Int) := by
  have marginal := (unresolved_permission_enters_comparison c loss unresolved fields ev backgroundScore weight).2
  simp only [clear, Bool.false_eq_true, ite_false] at marginal
  omega

theorem prior_cost_has_zero_marginal_score {P R G E B} (c : PermissionCase P R G)
    (fields : E ≃ B × Bool) (ev : E) (prior : (fields ev).2 = true) (score : E → Int) :
    score (recordPermission c fields ev) = score ev :=
  congrArg score (existing_nonbelief_cost_is_preserved c fields ev prior)

/-- Each incident has one prespecified protocol. Both accounts forecast its
outcome on the same trace. An incident key can include the event, animal and good. -/
structure HorrorSurvey (Key : Type) where
  trace : DistressTrace Key
  protocol : Key → ObservationProtocol Key
  atIncident : ∀ k, (protocol k).key = k
  design : (k : Key) → SufferingForecast (protocol k)
  rival : (k : Key) → SufferingForecast (protocol k)

namespace HorrorSurvey

open DDF.Foundations.ProbabilityAndBayesianInference (PositiveOdds oddsOn)

variable {Key : Type} (s : HorrorSurvey Key)

/-- Acute excess burden over baseline, in the survey's common units. A
missing review or another outcome contributes nothing to this particular sum. -/
def burden (seen : Finset Key) : ℝ :=
  ∑ k ∈ seen, if classifyAtReview (s.protocol k) s.trace = some .uncompensatedHorror then
    (s.trace.burden (s.protocol k).acute k : ℝ) - s.trace.burden (s.protocol k).baseline k else 0

theorem fresh_horror_adds_burden [DecidableEq Key] (seen : Finset Key) (k : Key) (fresh : k ∉ seen)
    (measured : classifyAtReview (s.protocol k) s.trace = some .uncompensatedHorror) :
    let excess := (s.trace.burden (s.protocol k).acute k : ℝ) - s.trace.burden (s.protocol k).baseline k
    s.burden (insert k seen) = s.burden seen + excess ∧ s.burden seen < s.burden (insert k seen) := by
  have severe := ((classified_uncompensated_iff _ _).1 measured).2.1
  rw [s.atIncident k] at severe
  have positive := (s.protocol k).threshold_pos.trans_le severe
  simp only [burden, Finset.sum_insert fresh, measured, ite_true]
  exact ⟨add_comm _ _, lt_add_of_pos_left _ positive⟩

/-- Membership requires a measured uncompensated horror and positive support
from both forecasts. Distinct keys alone do not establish independence. -/
abbrev Observed := {k : Key // classifyAtReview (s.protocol k) s.trace = some .uncompensatedHorror ∧
  0 < (s.design k).mass .uncompensatedHorror ∧ 0 < (s.rival k).mass .uncompensatedHorror}

def factor (e : s.Observed) : PositiveOdds :=
  ⟨finiteBayesFactor (s.design e.val) (s.rival e.val) _ e.property.2.2,
    div_pos e.property.2.1 e.property.2.2⟩

/-- Start from odds that already include the background evidence. Marginal
forecasts multiply when the incidents are independent under each account. -/
def odds (background : PositiveOdds) (seen : Finset s.Observed) : ℝ :=
  oddsOn background.val seen fun e => (s.factor e).val

def logScore (background : PositiveOdds) (seen : Finset s.Observed) : ℝ :=
  Real.log background.val + ∑ e ∈ seen, Real.log (s.factor e).val

theorem log_odds_eq_score (background : PositiveOdds) (seen : Finset s.Observed) :
    Real.log (s.odds background seen) = s.logScore background seen := by
  unfold odds oddsOn logScore
  rw [Real.log_mul background.property.ne' (Finset.prod_pos fun e _ => (s.factor e).property).ne',
    Real.log_prod fun e _ => (s.factor e).property.ne']

variable [DecidableEq Key]

theorem fresh_horror_marginal (background : PositiveOdds) (seen : Finset s.Observed)
    (e : s.Observed) (fresh : e ∉ seen) :
    s.odds background (insert e seen) = s.odds background seen * (s.factor e).val ∧
    s.logScore background (insert e seen) = s.logScore background seen + Real.log (s.factor e).val := by
  simp only [odds, oddsOn, logScore, Finset.prod_insert fresh, Finset.sum_insert fresh]
  constructor <;> ac_rfl

/-- Every fresh adverse observation lowers both scores, whatever horrors or
nonbelief have already been priced into the comparison. -/
theorem fresh_adverse_horror_lowers_scores (background : PositiveOdds) (seen : Finset s.Observed)
    (e : s.Observed) (fresh : e ∉ seen)
    (adverse : (s.design e.val).mass .uncompensatedHorror < (s.rival e.val).mass .uncompensatedHorror) :
    s.odds background (insert e seen) < s.odds background seen ∧
    s.logScore background (insert e seen) < s.logScore background seen := by
  have discount : (s.factor e).val < 1 := (bayesFactor_lt_one_iff e.property.2.2).2 adverse
  have positive : 0 < s.odds background seen :=
    mul_pos background.property (Finset.prod_pos fun i _ => (s.factor i).property)
  obtain ⟨product, sum⟩ := s.fresh_horror_marginal background seen e fresh
  rw [product, sum]
  exact ⟨mul_lt_of_lt_one_right positive discount,
    by linarith [Real.log_neg (s.factor e).property discount]⟩

theorem repeated_horror_preserves_scores (background : PositiveOdds) (seen : Finset s.Observed)
    (e : s.Observed) (recorded : e ∈ seen) :
    s.odds background (insert e seen) = s.odds background seen ∧
    s.logScore background (insert e seen) = s.logScore background seen := by
  simp [Finset.insert_eq_of_mem recorded]

open MeasureTheory ProbabilityTheory in
/-- Independence under both accounts justifies using the two marginal forecasts
to price their joint occurrence. The measured events must realize those forecasts. -/
theorem independent_pair_odds {Ω : Type*} [MeasurableSpace Ω]
    (design rival : Measure Ω) [IsProbabilityMeasure design] [IsProbabilityMeasure rival]
    (event : s.Observed → Set Ω) (background : PositiveOdds) (first second : s.Observed)
    (distinct : second ≠ first)
    (designFits : ∀ e ∈ ({second, first} : Finset s.Observed),
      (design (event e)).toReal = (s.design e.val).mass .uncompensatedHorror)
    (rivalFits : ∀ e ∈ ({second, first} : Finset s.Observed),
      (rival (event e)).toReal = (s.rival e.val).mass .uncompensatedHorror)
    (designIndep : IndepSet (event second) (event first) design)
    (rivalIndep : IndepSet (event second) (event first) rival) :
    s.odds background {second, first} = background.val *
      ((design (event second ∩ event first)).toReal / (rival (event second ∩ event first)).toReal) := by
  rw [designIndep.measure_inter_eq_mul, rivalIndep.measure_inter_eq_mul]
  simp only [ENNReal.toReal_mul]
  rw [designFits second (by simp), designFits first (by simp),
    rivalFits second (by simp), rivalFits first (by simp)]
  simp [odds, oddsOn, distinct, factor, finiteBayesFactor,
    DDF.Foundations.ProbabilityAndBayesianInference.BayesFactor]

end HorrorSurvey

section RegisteredForecast

open WorldviewComparisonEngine (EvidenceRegister WorldviewAccount)
open DDF.Foundations.ProbabilityAndBayesianInference (Likelihood)

variable {Key Domain Commitment Test : Type} {p : ObservationProtocol Key}

/-- The positive-support comparison reads the mass assigned to the very
outcome measured under this protocol. Other support cases stay in the shared forecast API. -/
def unansweredLikelihood (forecast : SufferingForecast p)
    (positive : 0 < forecast.mass .uncompensatedHorror) : Likelihood :=
  ⟨_, positive, by linarith [forecast.mass_total, forecast.mass_nonneg .belowThreshold,
    forecast.mass_nonneg .redressedHorror]⟩

variable [DecidableEq (ObservationProtocol Key)]
  {register : EvidenceRegister Domain (ObservationProtocol Key) (Option SufferingOutcome)}

def oddsWithoutObservation (a b : WorldviewAccount Commitment Test register)
    (protocol : ObservationProtocol Key) : ℝ :=
  a.priorWeight / b.priorWeight *
    ∏ i ∈ register.sources.erase protocol, WorldviewComparisonEngine.likelihoodRatio a b i

/-- Register the protocol itself, including its bearer, windows and horizon.
Both forecasts revise the same observed outcome. All remaining likelihoods and
the prior stay fixed, so the measured factor enters the product exactly once. -/
theorem registered_suffering_cost (a b : WorldviewAccount Commitment Test register)
    (mandatory : p ∈ register.adverse) (trace : DistressTrace Key)
    (recorded : register.observed p = classifyAtReview p trace)
    (covered : trace.Covered p)
    (severe : p.threshold ≤ (trace.burden p.acute p.key : ℝ) - trace.burden p.baseline p.key)
    (unpaid : trace.burden p.baseline p.key < trace.burden p.review p.key)
    (design rival : SufferingForecast p) (positive : 0 < design.mass .uncompensatedHorror)
    (occurs : 0 < (design.incidence : ℝ)) (incidence : design.incidence ≤ rival.incidence)
    (redress : rival.redressGivenHorror < design.redressGivenHorror) :
    let rivalPos := positive.trans (uncompensated_mass_lt_of_better_redress occurs incidence redress)
    let factor := finiteBayesFactor design rival .uncompensatedHorror rivalPos
    let a' := a.revise p (unansweredLikelihood design positive)
    let b' := b.revise p (unansweredLikelihood rival rivalPos)
    register.observed p = some .uncompensatedHorror ∧
      WorldviewComparisonEngine.likelihoodRatio a' b' p = factor ∧
      WorldviewComparisonEngine.posteriorOdds a' b' = oddsWithoutObservation a b p * factor ∧
      WorldviewComparisonEngine.logPosteriorOdds a' b' = Real.log factor -
        WorldviewComparisonEngine.flipBoundary a b p ∧
      0 < WorldviewComparisonEngine.posteriorOdds a' b' ∧
      WorldviewComparisonEngine.posteriorOdds a' b' < oddsWithoutObservation a b p := by
  let less := uncompensated_mass_lt_of_better_redress occurs incidence redress
  let rivalPos := positive.trans less
  let factor := finiteBayesFactor design rival .uncompensatedHorror rivalPos
  let a' := a.revise p (unansweredLikelihood design positive)
  let b' := b.revise p (unansweredLikelihood rival rivalPos)
  have included := WorldviewComparisonEngine.adverse_included register mandatory
  have ratio : WorldviewComparisonEngine.likelihoodRatio a' b' p = factor := by
    simp [a', b', WorldviewComparisonEngine.likelihoodRatio, factor, finiteBayesFactor, unansweredLikelihood]
  have others (i) (hi : i ∈ register.sources.erase p) :
      WorldviewComparisonEngine.likelihoodRatio a' b' i = WorldviewComparisonEngine.likelihoodRatio a b i := by
    simp [a', b', WorldviewComparisonEngine.likelihoodRatio, WorldviewAccount.likelihood,
      WorldviewAccount.revise, Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  have update : WorldviewComparisonEngine.posteriorOdds a' b' = oddsWithoutObservation a b p * factor := by
    rw [WorldviewComparisonEngine.posteriorOdds_factorization, WorldviewComparisonEngine.bayesFactor,
      ← register.sources.prod_erase_mul _ included, ratio, Finset.prod_congr rfl others]
    exact (mul_assoc _ _ _).symm
  have priorPos : 0 < oddsWithoutObservation a b p := mul_pos (div_pos a.prior_pos b.prior_pos)
    (Finset.prod_pos fun i _ => WorldviewComparisonEngine.likelihoodRatio_pos a b i)
  have discount : factor < 1 := (bayesFactor_lt_one_iff rivalPos).2 less
  refine ⟨recorded.trans ((classified_uncompensated_iff ..).2 ⟨covered, severe, unpaid⟩), ratio,
    update, ?_, div_pos (WorldviewComparisonEngine.posteriorWeight_pos a')
      (WorldviewComparisonEngine.posteriorWeight_pos b'), ?_⟩
  · rw [WorldviewComparisonEngine.logPosteriorOdds_at_boundary a' b' included,
      WorldviewComparisonEngine.revision_preserves_boundary]
    change Real.log (WorldviewComparisonEngine.likelihoodRatio a' b' p) - _ = _
    rw [ratio]
  · rw [update]
    simpa only [mul_one] using mul_lt_mul_of_pos_left discount priorPos

end RegisteredForecast

/-! ## Claim 37. Access is relative to a person, an address and a time -/

inductive Witness where
  | absent | distorted | abusive | trustworthy
  deriving DecidableEq

inductive World where
  | noGiver | giverSilent | addressed
  deriving DecidableEq

inductive Channel where
  | testimony | independent
  deriving DecidableEq

inductive Phase where
  | mortal | beyondDeath
  deriving DecidableEq

open TruthEncounterAndEpistemicLight (EncounterContext PersonalResponse WitnessEnvironment
  WitnessCondition PracticalAnswer)

/-- Belief in existence and attribution of this address have different contents.
A hearer can reject one presentation while responding separately to the giver. -/
structure Encounter where
  context : EncounterContext World Channel
  addressContent : context.claim = {World.addressed}
  reply : PersonalResponse World
  rejectedReports : Set Channel
  assentsToExistence : Prop
  openToGiver : Prop
  seeksReciprocity : Prop

abbrev EncounterHistory (P G : Type) := P → G → Phase → Nat → Encounter

def existenceClaim : Set World := {w | w ≠ .noGiver}

def SustainingDependence (e : Encounter) := TruthEncounterAndEpistemicLight.ExistentialDependence e.context
def AvailableEvidence (e : Encounter) :=
  TruthEncounterAndEpistemicLight.AvailableLight {e.context with claim := existenceClaim}
def HearsCredibleExistenceTestimony (e : Encounter) : Prop :=
  Channel.testimony ∈ e.context.heard ∧ e.context.env.condition .testimony = .intact ∧
    e.context.env.report .testimony = existenceClaim

def Recognizable (e : Encounter) := TruthEncounterAndEpistemicLight.Recognizable e.context
def ExplicitRecognition (e : Encounter) := TruthEncounterAndEpistemicLight.ExplicitRecognition e.context e.reply
def SavingParticipation (e : Encounter) := TruthEncounterAndEpistemicLight.PracticalFidelity e.context e.reply
def AdequateEncounter (e : Encounter) := TruthEncounterAndEpistemicLight.AdequateEncounter e.context
def CulpableKnowingRefusal (e : Encounter) :=
  TruthEncounterAndEpistemicLight.CulpableKnowingRefusal e.context e.reply

def Encounter.believesExists (e : Encounter) : Prop :=
  e.assentsToExistence ∨ e.reply.attribution = some e.context.claim

def Encounter.nonresistant (e : Encounter) : Prop :=
  e.openToGiver ∧ ¬ CulpableKnowingRefusal e

theorem reception_is_of_an_actual_address {e : Encounter} (received : SavingParticipation e) :
    e.context.env.actual = .addressed := by
  have actual : e.context.env.actual ∈ e.context.claim := received.1
  rwa [e.addressContent] at actual

theorem reception_requires_capacity_and_opportunity {e : Encounter} (received : SavingParticipation e) :
    e.context.capable ∧ e.context.opportunity := ⟨received.2.1, received.2.2.1⟩

theorem nonresistant_nonbelief_challenges_perfect_love {P : Type}
    (perfectLove : Prop) (capable nonresistant believesExists : P → Prop)
    (universalAvailability : perfectLove →
      ∀ p, capable p → nonresistant p → believesExists p)
    (counterexample : ∃ p, capable p ∧ nonresistant p ∧ ¬ believesExists p) :
    ¬ perfectLove := by
  obtain ⟨p, canRespond, willing, lacksBelief⟩ := counterexample
  exact fun love => lacksBelief (universalAvailability love p canRespond willing)

private def condition : Witness → WitnessCondition
  | .abusive => .abusive
  | .absent | .distorted => .distorted
  | .trustworthy => .intact

private def environment (w : Witness) (addressed : Bool) : WitnessEnvironment World Channel where
  actual := if addressed then .addressed else .giverSilent
  condition
    | .testimony => condition w
    | .independent => .intact
  report
    | .testimony => if w = .trustworthy then existenceClaim else {World.noGiver}
    | .independent => {if addressed then World.addressed else World.giverSilent}
  accurate := by
    intro i hi
    cases i with
    | independent => rfl
    | testimony =>
      cases w <;> cases addressed <;> simp_all [condition, existenceClaim]

def occasion (w : Witness) (addressed independent : Bool) : EncounterContext World Channel where
  env := environment w addressed
  claim := {World.addressed}
  dependenceWorlds := existenceClaim
  heard := {i | match i with
    | .testimony => w ≠ .absent
    | .independent => independent = true}
  capable := True
  opportunity := True

private theorem hearsOnlyImpaired (w : Witness) (bad : w ≠ .trustworthy) (addressed : Bool) :
    ∀ i ∈ (occasion w addressed false).heard,
      (occasion w addressed false).env.condition i ≠ .intact := by
  intro i heard
  cases i with
  | independent => cases heard
  | testimony => cases w <;> simp_all [occasion, environment, condition]

private theorem disclosed_address_is_adequate (w : Witness) :
    TruthEncounterAndEpistemicLight.AdequateEncounter (occasion w true true) :=
  ⟨⟨.giverSilent, fun h => World.noConfusion h⟩, fun _ live => live .independent rfl rfl, trivial, trivial⟩

theorem deficient_witness_without_other_access (e : Encounter)
    (impaired : ∀ i ∈ e.context.heard, e.context.env.condition i ≠ .intact) :
    ¬ CulpableKnowingRefusal e :=
  TruthEncounterAndEpistemicLight.absent_or_impaired_witness_precludes_knowing_refusal
    (Or.inr impaired) e.reply

def RejectsCounterfeit (e : Encounter) : Prop :=
  ∃ i ∈ e.context.heard, i ∈ e.rejectedReports ∧
    e.context.env.actual ∉ e.context.env.report i

private def seeker : Encounter :=
  ⟨occasion .trustworthy false false, rfl, ⟨none, .defer⟩, ∅, False, True, True⟩

private theorem seeker_testimony : HearsCredibleExistenceTestimony seeker :=
  ⟨fun h => Witness.noConfusion h, rfl, rfl⟩

private theorem seeker_evidence : AvailableEvidence seeker := by
  refine ⟨⟨.noGiver, fun h => h rfl, fun live => ?_⟩,
    .giverSilent, TruthEncounterAndEpistemicLight.actual_remains_live _ _, fun h => World.noConfusion h⟩
  exact (live .testimony (fun h => Witness.noConfusion h) rfl) rfl

private theorem seeker_not_adequate : ¬ AdequateEncounter seeker := by
  intro adequate
  have truth := (TruthEncounterAndEpistemicLight.adequate_encounter_supplies_truth_and_light adequate).1
  cases truth

/-- If the rejected counterfeit was the only presentation heard, the actual
world falsifies its report. Accuracy therefore excludes an intact channel. -/
theorem rejecting_counterfeit_is_no_knowing_refusal (e : Encounter) (rejected : RejectsCounterfeit e)
    (onlyChannel : ∀ i ∈ e.context.heard, ∀ j ∈ e.context.heard, i = j) :
    ¬ CulpableKnowingRefusal e := by
  obtain ⟨i, heard, _, falseReport⟩ := rejected
  apply deficient_witness_without_other_access
  intro j accessible intact
  obtain rfl := onlyChannel j accessible i heard
  exact falseReport (e.context.env.accurate _ intact)

/-- The speaker and hearer are fixed across the two accounts. Both reject the
same abusive report and record the same answer to the giver. Only one hears
the independent, intact address that warrants imputing a knowing refusal. -/
theorem same_counterfeit_rejection_allows_opposite_verdicts (date : Nat) :
    ∃ life : Bool → EncounterHistory Person Unit,
      let dark := life false .neighbor () .mortal date
      let clear := life true .neighbor () .mortal date
      dark.context.env = clear.context.env ∧ dark.reply = clear.reply ∧
      dark.rejectedReports = clear.rejectedReports ∧ RejectsCounterfeit dark ∧ RejectsCounterfeit clear ∧
      (∀ i ∈ dark.context.heard, dark.context.env.condition i ≠ .intact) ∧
      ¬ CulpableKnowingRefusal dark ∧ Channel.independent ∈ clear.context.heard ∧
      clear.context.env.condition .independent = .intact ∧ AdequateEncounter clear ∧
      ExplicitRecognition clear ∧ CulpableKnowingRefusal clear := by
  let visit (independent : Bool) : Encounter :=
    { seeker with
      context := occasion .abusive true independent
      reply := ⟨some {World.addressed}, .refuse⟩, rejectedReports := {.testimony} }
  have rejected (i) : RejectsCounterfeit (visit i) := ⟨.testimony, fun h => Witness.noConfusion h, rfl, fun h => World.noConfusion h⟩
  have impaired := hearsOnlyImpaired .abusive (by decide) true
  have adequate := disclosed_address_is_adequate .abusive
  exact ⟨fun independent _ _ _ _ => visit independent, rfl, rfl, rfl, rejected false, rejected true, impaired,
    deficient_witness_without_other_access _ impaired, rfl, rfl, adequate,
    ⟨rfl, rfl⟩, adequate, ⟨rfl, rfl⟩, rfl⟩

/-- Credible testimony of existence reaches the seeker before any identifiable
address. The same hearer at the same date supplies the objection's missing belief. -/
theorem trustworthy_testimony_can_leave_seeker_waiting :
    ∃ e : Encounter, SustainingDependence e ∧ HearsCredibleExistenceTestimony e ∧
      AvailableEvidence e ∧ e.context.capable ∧
      e.nonresistant ∧ e.seeksReciprocity ∧ ¬ e.believesExists ∧ e.reply.answer = .defer ∧
      ¬ ExplicitRecognition e ∧ ¬ SavingParticipation e ∧ ¬ CulpableKnowingRefusal e := by
  exact ⟨seeker, fun h => World.noConfusion h, seeker_testimony, seeker_evidence, trivial,
    ⟨trivial, fun h => seeker_not_adequate h.1⟩, trivial, (by rintro (h | h) <;> cases h), rfl,
    (fun h => by cases h.1), (fun h => by cases h.2.2.2), fun h => seeker_not_adequate h.1⟩

theorem waiting_seeker_supplies_objection_witness (date : Nat) :
    ∃ life : EncounterHistory Person Unit,
      let visit := fun p => life p () .mortal date
      HearsCredibleExistenceTestimony (visit .neighbor) ∧ AvailableEvidence (visit .neighbor) ∧
      (visit .neighbor).seeksReciprocity ∧
      (visit .neighbor).context.capable ∧ (visit .neighbor).nonresistant ∧
      ¬ (visit .neighbor).believesExists ∧ ¬ ExplicitRecognition (visit .neighbor) ∧
      ExplicitRecognition (life .neighbor () .mortal (date + 1)) ∧
      (life .neighbor () .mortal (date + 1)).believesExists ∧
      ∀ love : Prop, (love → ∀ p, (visit p).context.capable → (visit p).nonresistant →
        (visit p).believesExists) → ¬ love := by
  let arrival : Encounter := {seeker with
    context := occasion .trustworthy true true
    reply := ⟨some {World.addressed}, .receive⟩}
  let life : EncounterHistory Person Unit := fun _ _ _ t => if t ≤ date then seeker else arrival
  have willing : seeker.nonresistant := ⟨trivial, fun h => seeker_not_adequate h.1⟩
  have lacks : ¬ seeker.believesExists := by rintro (h | h) <;> cases h
  refine ⟨life, ?_⟩
  simp only [life, le_refl, ite_true, Nat.not_succ_le_self, ite_false]
  refine ⟨seeker_testimony, seeker_evidence, trivial, trivial, willing, lacks, (fun h => by cases h.1),
    ⟨rfl, rfl⟩, Or.inr rfl, ?_⟩
  intro love availability
  exact nonresistant_nonbelief_challenges_perfect_love (P := Person) love _ _ _
    availability ⟨.neighbor, trivial, willing, lacks⟩

/-- A person can affirm God's existence on the same testimony without
recognizing any particular address. -/
theorem existence_belief_without_recognition :
    ∃ e : Encounter, AvailableEvidence e ∧ e.believesExists ∧ ¬ ExplicitRecognition e :=
  ⟨{seeker with assentsToExistence := True}, seeker_evidence, Or.inl trivial, fun h => by cases h.1⟩

theorem nonreceipt_under_each_deficient_witness (w : Witness) (bad : w ≠ .trustworthy) :
    ∃ e : Encounter, e.context = occasion w false false ∧ SustainingDependence e ∧
      ¬ AvailableEvidence e ∧ ¬ ExplicitRecognition e ∧ ¬ CulpableKnowingRefusal e := by
  let e := {seeker with context := occasion w false false}
  have impaired := hearsOnlyImpaired w bad false
  exact ⟨e, rfl, fun h => World.noConfusion h, TruthEncounterAndEpistemicLight.impaired_only_precludes_light
    (c := {e.context with claim := existenceClaim}) impaired, (fun h => by cases h.1),
    deficient_witness_without_other_access e impaired⟩

/-- Both occasions concern the same giver and recipient. The early reply to a
true address precedes the intact channel that makes identification practicable. -/
theorem participation_can_precede_recognition :
    ∃ history : Nat → Encounter,
      (history 0).context.env = (history 1).context.env ∧
      (history 0).context.heard ⊂ (history 1).context.heard ∧
      SavingParticipation (history 0) ∧ ¬ ExplicitRecognition (history 0) ∧
      SavingParticipation (history 1) ∧ ExplicitRecognition (history 1) ∧ AdequateEncounter (history 1) := by
  let visit (later : Bool) : Encounter := {seeker with
    context := occasion .abusive true later
    reply := ⟨if later then some {World.addressed} else none, .receive⟩}
  refine ⟨fun n => visit (decide (0 < n)), rfl, ?_, ⟨rfl, trivial, trivial, rfl⟩,
    (fun h => by cases h.1), ⟨rfl, trivial, trivial, rfl⟩, ⟨rfl, rfl⟩, disclosed_address_is_adequate _⟩
  constructor
  · intro i hi
    cases i with
    | testimony => exact hi
    | independent => cases hi
  · exact fun reverse => Bool.noConfusion (reverse (show Channel.independent ∈ (visit true).context.heard from rfl))

/-- Under a stated norm for conscious reciprocity, the due good at the earlier
date can be lost even when participation occurred and recognition follows. -/
def reciprocityProfile (history : Nat → Encounter) (due : Nat → Prop) : GoodProfile Nat Unit := by
  classical
  exact ⟨fun _ _ => 1, fun t _ => if due t then 1 else 0,
    fun t _ => if ExplicitRecognition (history t) ∧ SavingParticipation (history t) then 1 else 0,
    fun _ _ => by split <;> simp⟩

theorem later_recognition_preserves_history (due : Nat → Prop) (owed : due 0) :
    ∃ history : Nat → Encounter, SavingParticipation (history 0) ∧
      Privation (reciprocityProfile history due) 0 () ∧ ExplicitRecognition (history 1) ∧
      ¬ Privation (reciprocityProfile history due) 1 () := by
  obtain ⟨h, _, _, received, missed, later, identifies, _⟩ := participation_can_precede_recognition
  refine ⟨h, received, ?_, identifies, ?_⟩
  · simp [Privation, reciprocityProfile, missed, owed]
  · by_cases duty : due 1 <;> simp [Privation, reciprocityProfile, duty, identifies, later]

theorem adequate_recognized_encounter_leaves_response_open :
    ∃ vary : PracticalAnswer → Encounter,
      (∀ r, (vary r).context = (vary .receive).context ∧ AdequateEncounter (vary r) ∧
        ExplicitRecognition (vary r)) ∧ SavingParticipation (vary .receive) ∧
      (¬ SavingParticipation (vary .defer) ∧ ¬ CulpableKnowingRefusal (vary .defer)) ∧
      (CulpableKnowingRefusal (vary .refuse) ∧ ¬ SavingParticipation (vary .refuse)) := by
  let vary (r : PracticalAnswer) : Encounter := { seeker with
    context := occasion .abusive true true
    assentsToExistence := True, reply := ⟨some {World.addressed}, r⟩ }
  have adequate := disclosed_address_is_adequate .abusive
  exact ⟨vary, fun _ => ⟨rfl, adequate, rfl, rfl⟩, ⟨rfl, trivial, trivial, rfl⟩,
    ⟨(fun h => by cases h.2.2.2), fun h => by cases h.2.2⟩,
    ⟨adequate, ⟨rfl, rfl⟩, rfl⟩, fun h => by cases h.2.2.2⟩

theorem beyond_death_encounter_of_provision {P G} (life : EncounterHistory P G) (p : P) (g : G)
    (provision : ∃ phase t, AdequateEncounter (life p g phase t))
    (deprived : ∀ t, ¬ AdequateEncounter (life p g .mortal t)) :
    ∃ t, Recognizable (life p g .beyondDeath t) ∧ (life p g .beyondDeath t).context.capable ∧
      (life p g .beyondDeath t).context.opportunity := by
  obtain ⟨phase, t, adequate⟩ := provision
  cases phase with
  | mortal => exact (deprived t adequate).elim
  | beyondDeath => exact ⟨t, (TruthEncounterAndEpistemicLight.adequate_encounter_iff _).1 adequate⟩

theorem beyond_death_recognition_of_uptake {P G} (life : EncounterHistory P G) (p : P) (g : G)
    (provision : ∃ phase t, AdequateEncounter (life p g phase t))
    (deprived : ∀ t, ¬ AdequateEncounter (life p g .mortal t))
    (uptake : ∀ t, AdequateEncounter (life p g .beyondDeath t) →
      (life p g .beyondDeath t).reply.attribution = some (life p g .beyondDeath t).context.claim) :
    ∃ t, ExplicitRecognition (life p g .beyondDeath t) ∧ AdequateEncounter (life p g .beyondDeath t) := by
  obtain ⟨t, access⟩ := beyond_death_encounter_of_provision life p g provision deprived
  have adequate := (TruthEncounterAndEpistemicLight.adequate_encounter_iff _).2 access
  exact ⟨t, ⟨uptake t adequate,
    (TruthEncounterAndEpistemicLight.adequate_encounter_supplies_truth_and_light adequate).1⟩, adequate⟩

/-- The same final disclosure reaches the same deprived person under either
reply. Its grounds distinguish the giver even when the hearer defers identification. -/
theorem final_disclosure_leaves_identification_open :
    ∃ life : Bool → EncounterHistory Person Unit,
      (∀ phase t, (life true .neighbor () phase t).context = (life false .neighbor () phase t).context) ∧
      (∀ uptake t, ¬ AdequateEncounter (life uptake .neighbor () .mortal t)) ∧
      (∀ uptake t, AdequateEncounter (life uptake .neighbor () .beyondDeath t)) ∧
      (∀ t, ExplicitRecognition (life true .neighbor () .beyondDeath t)) ∧
      ∀ phase t, ¬ ExplicitRecognition (life false .neighbor () phase t) := by
  let finalVisit (uptake : Bool) : Encounter := {seeker with
    context := occasion .trustworthy true true
    reply := ⟨if uptake then some {World.addressed} else none, .defer⟩}
  let life (uptake : Bool) : EncounterHistory Person Unit := fun _ _ phase _ =>
    match phase with
    | .mortal => seeker
    | .beyondDeath => finalVisit uptake
  refine ⟨life, ?_, fun _ _ => seeker_not_adequate, fun _ _ => disclosed_address_is_adequate _,
    fun _ => ⟨rfl, rfl⟩, ?_⟩
  · intro phase t
    cases phase <;> rfl
  · intro phase t recognized
    cases phase <;> cases recognized.1

theorem fair_attribution_alone_does_not_provide_encounter :
    ∃ life : EncounterHistory Person Unit,
      (∀ phase t, SustainingDependence (life .neighbor () phase t) ∧
        AvailableEvidence (life .neighbor () phase t)) ∧
      (∀ phase t, ¬ CulpableKnowingRefusal (life .neighbor () phase t)) ∧
      ¬ (∃ phase t, AdequateEncounter (life .neighbor () phase t)) := by
  exact ⟨fun _ _ _ _ => seeker, fun _ _ => ⟨fun h => World.noConfusion h, seeker_evidence⟩,
    fun _ _ h => seeker_not_adequate h.1, fun ⟨_, _, h⟩ => seeker_not_adequate h⟩

theorem disclosure_without_opportunity :
    ∃ e : Encounter, ExplicitRecognition e ∧ Recognizable e ∧ e.context.capable ∧
      ¬ e.context.opportunity ∧ e.reply.answer = .receive ∧ ¬ SavingParticipation e ∧
      ¬ AdequateEncounter e ∧ ¬ CulpableKnowingRefusal e := by
  let e := {seeker with
    context := {occasion .abusive true true with opportunity := False}
    reply := ⟨some {World.addressed}, .receive⟩}
  have access := (TruthEncounterAndEpistemicLight.adequate_encounter_iff _).1
    (disclosed_address_is_adequate .abusive)
  exact ⟨e, ⟨rfl, rfl⟩, access.1, trivial, id, rfl, fun h => h.2.2.1,
    fun h => h.2.2.2, fun h => h.1.2.2.2⟩

/-- An incomplete record and a complete record can both be silent about the
same person and date. The negative inference needs coverage of this encounter. -/
theorem silence_without_reporting_coverage {P : Type} (p : P) (date : Nat) :
    (∃ appeared missed reported : P → Nat → Prop,
      appeared p date ∧ ¬ missed p date ∧ ¬ reported p date ∧
      (∀ q t, reported q t → appeared q t) ∧ (∀ q t, reported q t → missed q t)) ∧
    ∀ (appeared reported : P → Nat → Prop),
      (appeared p date → reported p date) → ¬ reported p date → ¬ appeared p date := by
  refine ⟨⟨fun q t => q = p ∧ t = date, fun _ _ => False, fun _ _ => False,
    ⟨rfl, rfl⟩, id, id, fun _ _ h => h.elim, fun _ _ h => h⟩, ?_⟩
  exact fun _ _ coverage silent appearance => silent (coverage appearance)

/-! ## Claims 28 to 31. Care, discernment and communion -/

inductive CareTask where
  | accompany | clinicalDiagnosis | individualTreatmentPlan
  deriving DecidableEq

/-- Pastoral and clinical qualifications may belong to the same person. -/
structure Caregiver where
  offersTruthfulCare : Bool
  clinicallyQualified : Bool

def WithinCareRole (c : Caregiver) (t : CareTask) : Prop :=
  c.offersTruthfulCare = true ∧ (t ≠ .accompany → c.clinicallyQualified = true)

theorem truthful_care_and_clinical_competence :
    ∃ companion clinician : Caregiver, WithinCareRole companion .accompany ∧
      ¬ WithinCareRole companion .clinicalDiagnosis ∧
      ¬ WithinCareRole companion .individualTreatmentPlan ∧
      (∀ t, WithinCareRole clinician t) := by
  refine ⟨⟨true, false⟩, ⟨true, true⟩, ⟨rfl, fun h => (h rfl).elim⟩,
    ?_, ?_, fun _ => ⟨rfl, fun _ => rfl⟩⟩
  · intro h; cases h.2 (by decide)
  · intro h; cases h.2 (by decide)

structure TraumaHistory where
  injury : Harm Person Bool
  trustImpaired : Bool
  reportsGrowth : Bool
  spiritualFunctionBefore : Nat
  spiritualFunctionAfter : Nat

/-- A report and a measured trajectory can diverge. The scale is an ordinal
witness for change in one capacity, with no clinical or theological cutoff. -/
theorem trauma_effects_do_not_entail_sin_or_growth :
    ∃ h : TraumaHistory, h.injury.impaired ∧ h.trustImpaired = true ∧
      h.reportsGrowth = true ∧ MoralEvil h.injury .aggressor ∧ ¬ MoralEvil h.injury h.injury.bearer ∧
      ¬ (h.spiritualFunctionBefore < h.spiritualFunctionAfter) := by
  exact ⟨⟨assault, true, true, 1, 0⟩, assault_injures, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl⟩,
    (fun h => by cases h.1), by decide⟩

/-- Attribution follows the act and its author across two distinct incidents. -/
theorem an_injured_person_can_be_responsible_for_a_later_act :
    ∃ earlier later : Harm Person Bool, earlier.impaired ∧ later.impaired ∧
      earlier.key.event < later.key.event ∧ earlier.bearer ≠ later.bearer ∧
      ¬ MoralEvil earlier earlier.bearer ∧ MoralEvil later earlier.bearer ∧
      ¬ MoralEvil later later.bearer := by
  let laterKey : EpisodeKey Person := ⟨1, .aggressor, .bodilyIntegrity⟩
  let later := { assault with key := laterKey, atKey := coursesAt laterKey false, actor := some Person.neighbor }
  exact ⟨assault, later, assault_injures, assault_injures, by decide, by decide,
    (fun h => by cases h.1), ⟨rfl, rfl, rfl, rfl, rfl⟩, fun h => by cases h.1⟩

/-- The observed follow-up can show real change. Its value without exposure
at that same follow-up is a separate counterfactual (26.186). -/
theorem measured_gain_leaves_traumas_contribution_open :
    ∃ (baseline : Nat) (outcomeA outcomeB : Bool → Nat),
      baseline < outcomeA true ∧ outcomeA true = outcomeB true ∧
      outcomeA false < outcomeA true ∧ outcomeB false = outcomeB true := by
  exact ⟨0, (fun exposed => if exposed then 1 else 0), (fun _ => 1),
    by decide, rfl, by decide, rfl⟩

structure ReligiousPresentation where
  intensity : Nat
  religiousContent : Bool
  reliefAfterPrayer : Bool

structure ReligiousEpisode (Agent : Type) where
  observed : ReligiousPresentation
  invisibleContributor : Option Agent

/-- Any fixed presentation, including religious content and relief after
prayer at any intensity, fits two histories. Ordinary processes can operate
in both. Agent identification requires evidence that separates the histories. -/
theorem presentation_cannot_identify_invisible_agency {Agent : Type}
    (candidate : Agent) (observed : ReligiousPresentation) :
    ¬ ∃ classify : ReligiousPresentation → Option Agent,
      ∀ e : ReligiousEpisode Agent, e.observed = observed →
        classify e.observed = e.invisibleContributor := by
  rintro ⟨classify, correct⟩
  have ordinary := correct ⟨observed, none⟩ rfl
  have agent := correct ⟨observed, some candidate⟩ rfl
  have impossible : (none : Option Agent) = some candidate := ordinary.symm.trans agent
  cases impossible

/-- Visible contact and an expression of assent can occur under pressure.
The terms describe the options and consequences facing this recipient. -/
structure ExerciseOfPower where
  contactObserved : Bool
  terms : Agreement Unit Unit
  usesPowerAgainstNeighbor : Bool
  concealsAbuse : Bool

def SafeWaysToDecline (a : ExerciseOfPower) : Set Unit :=
  (a.terms.exits ∩ a.terms.usable) \ a.terms.reprisals

def CoercedContact (a : ExerciseOfPower) : Prop :=
  a.contactObserved = true ∧
    ((a.terms.exits ∩ a.terms.usable) = ∅ ∨ (a.terms.exits ∩ a.terms.reprisals).Nonempty)

def Abusive (a : ExerciseOfPower) : Prop :=
  CoercedContact a ∨ a.usesPowerAgainstNeighbor = true ∨ a.concealsAbuse = true

def ServesCommunion (a : ExerciseOfPower) : Prop :=
  a.contactObserved = true ∧ a.terms.Free ∧
    a.usesPowerAgainstNeighbor = false ∧ a.concealsAbuse = false

theorem coercion_precludes_free_reception (a : ExerciseOfPower) (forced : CoercedContact a) :
    ¬ a.terms.Free := by
  rcases forced.2 with blocked | ⟨exit, offered, threatened⟩
  · exact fun free => free.exit.ne_empty blocked
  · exact Agreement.not_free_of_reprisal offered threatened

theorem abuse_violates_communion (a : ExerciseOfPower) (abuse : Abusive a) :
    ¬ ServesCommunion a := by
  rintro ⟨_, agreed, safe, truthful⟩
  rcases abuse with forced | exploit | conceal
  · exact coercion_precludes_free_reception a forced agreed
  · simp_all
  · simp_all

private def offeredContact : ExerciseOfPower where
  contactObserved := true
  terms := ⟨Set.univ, Set.univ, Set.univ, True, True, Set.univ, Set.univ, ∅⟩
  usesPowerAgainstNeighbor := false
  concealsAbuse := false

private theorem contact_is_free : offeredContact.terms.Free :=
  ⟨trivial, trivial, Set.Subset.rfl, Set.subset_univ _, ⟨(), trivial, trivial⟩, Set.disjoint_empty _⟩

theorem same_contact_with_different_options :
    ∃ free forced : ExerciseOfPower, free.contactObserved = true ∧
      forced.contactObserved = free.contactObserved ∧ free.terms.assented ∧ forced.terms.assented ∧
      free.terms.exits = forced.terms.exits ∧ free.terms.usable = forced.terms.usable ∧
      (SafeWaysToDecline free).Nonempty ∧ SafeWaysToDecline forced = ∅ ∧
      ServesCommunion free ∧ CoercedContact forced ∧ ¬ forced.terms.Free ∧ ¬ ServesCommunion forced := by
  let forced := {offeredContact with terms := {offeredContact.terms with reprisals := Set.univ}}
  have coercion : CoercedContact forced := ⟨rfl, Or.inr ⟨(), trivial, trivial⟩⟩
  exact ⟨offeredContact, forced, rfl, rfl, trivial, trivial, rfl, rfl,
    ⟨(), ⟨trivial, trivial⟩, id⟩, (by simp [forced, offeredContact, SafeWaysToDecline]), ⟨rfl, contact_is_free, rfl, rfl⟩, coercion, coercion_precludes_free_reception _ coercion,
    abuse_violates_communion _ (Or.inl coercion)⟩

/-- What the person is told about the proposed exposure, in the same units
as the loss and the secured benefit used to test proportionality. -/
structure ExposureDisclosure where
  episode : EpisodeKey Person
  loss : ℝ
  benefit : ℝ

def exposureTerms (key : EpisodeKey Person) (m : CausalMechanism Bool Unit Unit) :
    Agreement ExposureDisclosure Bool :=
  let terms : Set ExposureDisclosure := {⟨key, (m.course true).loss (), m.benefits.secured true ()⟩}
  ⟨terms, terms, terms, True, True, {false},
    {route | route ∈ m.feasible ∧ (m.course route).loss () < (m.course true).loss ()}, ∅⟩

private theorem free_exposure {key} {m : CausalMechanism Bool Unit Unit}
    (available : false ∈ m.feasible) (safer : (m.course false).loss () < (m.course true).loss ()) :
    (exposureTerms key m).Free :=
  ⟨trivial, trivial, Set.Subset.rfl, Set.inter_subset_left, ⟨false, rfl, available, safer⟩,
    Set.disjoint_empty _⟩

/-- The same recipient assents under full disclosure and has a safer exit in
both cases. One unit of loss is proportionate to two units of benefit. Three
units of loss for that same benefit fail the very same standard. -/
theorem voluntary_pain_has_a_proportional_limit (key : EpisodeKey Person) :
    let mild := exposureMechanism 1 false
    let severe := {mild with acute := fun exposed s => if exposed then -2 else mild.acute exposed s}
    (exposureTerms key mild).Free ∧ (exposureTerms key severe).Free ∧
      (mild.course true).loss () = 1 ∧ (severe.course true).loss () = 3 ∧
      ¬ HorrificInjury (mild.course true) () 3 ∧ HorrificInjury (severe.course true) () 3 ∧
      mild.benefits.secured true () = 2 ∧ severe.benefits = mild.benefits ∧
      MoralPermissionJustification protectionStandard mild true () ∧
      ¬ MoralPermissionJustification protectionStandard severe true () := by
  refine ⟨free_exposure (Set.mem_univ _) ?_, free_exposure (Set.mem_univ _) ?_, ?_, ?_, ?_, ?_, ?_, rfl,
    (exposure_justified_iff 1 false).2 rfl, ?_⟩
  · norm_num [exposureMechanism, CausalMechanism.course, WelfareHistory.loss]
  · norm_num [exposureMechanism, CausalMechanism.course, WelfareHistory.loss]
  · exact (exposure_has_causalExplanation 1 false).1
  · norm_num [exposureMechanism, CausalMechanism.course, WelfareHistory.loss]
  · norm_num [HorrificInjury, exposureMechanism, CausalMechanism.course, WelfareHistory.loss]
  · norm_num [HorrificInjury, exposureMechanism, CausalMechanism.course, WelfareHistory.loss]
  · norm_num [exposureMechanism, protectionDeliveries, BenefitRecord.secured]
  · intro permission
    have bound := permission.proportionate
    norm_num [exposureMechanism, CausalMechanism.course, WelfareHistory.loss,
      protectionDeliveries, BenefitRecord.secured] at bound

open JusticeRedressAndFinality (AccountabilityLedger WaiverRequest ScopedVoluntaryWaiver)

/-- Safety and the survivor's decision govern contact even after forgiveness. -/
structure AfterAbuse (P : Type) where
  survivor : P
  forgiven : Bool
  safe : Bool
  survivorConsents : Bool

def ContactAdmissible {P} (a : AfterAbuse P) : Prop := a.safe = true ∧ a.survivorConsents = true

/-- Releasing one remedy leaves a distinct remedy for this same victim and
incident outstanding. The recorded shipment failed to repair the loss by the decision date. -/
theorem forgiveness_leaves_contact_and_accountability_distinct :
    ∃ (a : AfterAbuse Bool) (ledger : AccountabilityLedger Bool Bool Bool Bool Bool)
      (w : WaiverRequest Bool Bool Bool Bool Bool) (lives : Bool → JusticeRedressAndFinality.MoralHistory),
      a.survivor = w.signer ∧ a.forgiven = true ∧ a.safe = true ∧ ¬ ContactAdmissible a ∧ ScopedVoluntaryWaiver ledger w ∧
      w.claim.bearer = w.signer ∧ w.alternative.bearer = w.signer ∧
      w.alternative.wrong = w.claim.wrong ∧ w.alternative.remedy ≠ w.claim.remedy ∧
      w.claim ∉ (ledger.release w).accounts.owed ∧ w.alternative ∈ (ledger.release w).accounts.owed ∧
      ∀ t ≤ w.date, ¬ JusticeRedressAndFinality.ReceivesRedressAt lives w.claim.wrong
        (ledger.release w).schedule t := by
  obtain ⟨ledger, w, _, lives, _, _, _, _, valid, _, gone, remains, _, _, _, _, _, _, _, _, _, unpaid⟩ :=
    JusticeRedressAndFinality.waiver_without_repair_possible
  exact ⟨⟨w.signer, true, true, false⟩, ledger, w, lives, rfl, rfl, rfl, (fun h => by cases h.2), valid,
    valid.certified.holder w.claim rfl, valid.sameBearer, valid.sameLoss, valid.distinctRemedy,
    gone, remains, fun t bound => (unpaid t bound).2⟩

/-! ## Claim 38. Relief must reach the animal whose good was injured -/

structure AnimalHistory (Animal Good : Type) where
  injured : Animal → Good → Prop
  flourishing : Animal → Prop
  restoredInLife : Animal → Good → Prop
  restoredInRenewal : Animal → Good → Prop
  communityGain : ℝ
  ecosystemRecovered : Prop
  creationRenewed : Prop

namespace AnimalHistory

variable {A G : Type} (h : AnimalHistory A G)

def Answered (a : A) (g : G) : Prop := h.restoredInLife a g ∨ h.restoredInRenewal a g

/-- The contested distributive premise in Appendix A. Creation's renewal
answers each injured bearer in respect of the particular good lost. -/
def IndividualConsummation : Prop :=
  h.creationRenewed → ∀ a g, h.injured a g → h.Answered a g

theorem renewal_reaches_unhealed_loss (eachCreature : h.IndividualConsummation)
    (renewal : h.creationRenewed) {a : A} {g : G} (loss : h.injured a g)
    (unhealed : ¬ h.restoredInLife a g) : h.restoredInRenewal a g := by
  rcases eachCreature renewal a g loss with mortal | final
  · exact (unhealed mortal).elim
  · exact final

end AnimalHistory

inductive Animal where
  | fawn | herdMate
  deriving DecidableEq

inductive AnimalGood where
  | mobility | nourishment
  deriving DecidableEq

/-- The community history measures the fawn's mobility. A separate history,
when supplied, measures its nourishment before injury, at injury and in life after care. -/
def animalRenewalWithNourishment (h : WelfareHistory CommunityMember)
    (food : Option (WelfareHistory Unit)) : AnimalHistory Animal AnimalGood where
  injured := fun a g => a = .fawn ∧ match g with
    | .mobility => 0 < h.loss .injuredAnimal
    | .nourishment => ∃ n, food = some n ∧ 0 < n.loss ()
  flourishing := fun a => a = .herdMate ∧ h.baseline .conspecific < h.review .conspecific
  restoredInLife := fun a g => a = .fawn ∧ g = .nourishment ∧
    ∃ n, food = some n ∧ SubsequentRestoration n ()
  restoredInRenewal := fun a g => a = .fawn ∧ g = .mobility ∧ SubsequentRestoration h .injuredAnimal
  communityGain := populationBalance h CommunityMember.community
  ecosystemRecovered := EcosystemRecovery h CommunityMember.animalGuild
  creationRenewed := True

/-- The community history alone supplies no nourishment readings. -/
def animalRenewal (h : WelfareHistory CommunityMember) : AnimalHistory Animal AnimalGood :=
  animalRenewalWithNourishment h none

theorem animalRenewal_records_only_measured_loss (h : WelfareHistory CommunityMember) :
    ((animalRenewal h).injured .fawn .mobility ↔ 0 < h.loss .injuredAnimal) ∧
    ¬ (animalRenewal h).injured .fawn .nourishment ∧
    ¬ (animalRenewal h).restoredInLife .fawn .nourishment := by
  simp [animalRenewal, animalRenewalWithNourishment]

/-- For the community readings alone, the distributive premise has exactly
one obligation whenever the fawn's measured mobility declines. -/
theorem animalRenewal_individualConsummation_iff (h : WelfareHistory CommunityMember) :
    (animalRenewal h).IndividualConsummation ↔
      (0 < h.loss .injuredAnimal → IndividualRedress h .injuredAnimal) := by
  constructor
  · intro each hurt
    rcases each trivial .fawn .mobility ⟨rfl, hurt⟩ with inLife | renewal
    · cases inLife.2.1
    · exact renewal.2.2.2
  · rintro restores _ a g ⟨rfl, hurt⟩
    cases g with
    | mobility => exact Or.inr ⟨rfl, rfl, hurt, restores hurt⟩
    | nourishment =>
      obtain ⟨_, absent, _⟩ := hurt
      cases absent

theorem fawn_nourishment_tracks_own_readings (h : WelfareHistory CommunityMember)
    (n : WelfareHistory Unit) :
    let a := animalRenewalWithNourishment h (some n)
    (a.injured .fawn .nourishment ↔ 0 < n.loss ()) ∧
    (a.restoredInLife .fawn .nourishment ↔ SubsequentRestoration n ()) := by
  simp [animalRenewalWithNourishment]

/-- Equal aggregate gains, ecosystem recovery and nourishment of the very
same injured fawn leave the outcome for its mobility open. -/
theorem common_renewal_leaves_individual_repair_open :
    ∃ without withRepair : AnimalHistory Animal AnimalGood,
      without.injured = withRepair.injured ∧ without.restoredInLife = withRepair.restoredInLife ∧
      without.communityGain = withRepair.communityGain ∧ 0 < without.communityGain ∧
      without.injured .fawn .mobility ∧ without.ecosystemRecovered ∧ withRepair.ecosystemRecovered ∧
      without.creationRenewed ∧ withRepair.creationRenewed ∧
      without.flourishing .herdMate ∧ withRepair.flourishing .herdMate ∧
      without.restoredInLife .fawn .nourishment ∧
      ¬ without.Answered .fawn .mobility ∧ ¬ without.IndividualConsummation ∧
      withRepair.IndividualConsummation ∧ withRepair.restoredInRenewal .fawn .mobility := by
  obtain ⟨unpaid, repaired, statsU, statsR, lossU, lossR, outstanding, restored⟩ :=
    CommunityMember.sentient_loss_is_nonfungible 1 zero_lt_one
  obtain ⟨_, _, _, gainU, _, ecosystemU, mateU⟩ := statsU
  obtain ⟨_, _, _, gainR, _, ecosystemR, mateR⟩ := statsR
  let food : WelfareHistory Unit := ⟨fun _ => 1, fun _ => 0, fun _ => 1⟩
  let model := fun h => animalRenewalWithNourishment h (some food)
  have fed : SubsequentRestoration food () := by
    norm_num [SubsequentRestoration, IndividualRedress, WelfareHistory.loss, food]
  have injury : (model unpaid).injured .fawn .mobility := ⟨rfl, lossU.symm ▸ zero_lt_one⟩
  have missing : ¬ (model unpaid).Answered .fawn .mobility := by
    rintro (inLife | renewal)
    · cases inLife.2.1
    · exact outstanding renewal.2.2.2
  refine ⟨model unpaid, model repaired, ?_, rfl, gainU.trans gainR.symm,
    ?_, injury, ecosystemU, ecosystemR, trivial, trivial, ⟨rfl, mateU⟩, ⟨rfl, mateR⟩,
    ⟨rfl, rfl, food, rfl, fed⟩,
    missing, fun each => missing (each trivial _ _ injury), ?_, ⟨rfl, rfl, restored⟩⟩
  · funext a g
    cases g <;> simp only [model, animalRenewalWithNourishment, lossU, lossR]
  · change 0 < populationBalance unpaid CommunityMember.community
    rw [gainU]
    norm_num
  · intro _ a g hurt
    cases g with
    | mobility => exact Or.inr ⟨hurt.1, rfl, restored⟩
    | nourishment => exact Or.inl ⟨hurt.1, rfl, food, rfl, fed⟩

/-- Even full payment to the herd mate for mobility, or to the fawn for
nourishment, leaves the fawn's own mobility shortfall at this incident. -/
theorem other_relief_leaves_fawn_mobility_open (event : Nat)
    (h : WelfareHistory (LossKey Nat Animal AnimalGood))
    (short : h.review ⟨event, .fawn, .mobility⟩ < h.baseline ⟨event, .fawn, .mobility⟩) :
    ∀ k ∈ ([⟨event, .herdMate, .mobility⟩, ⟨event, .fawn, .nourishment⟩] :
        List (LossKey Nat Animal AnimalGood)), 0 < h.loss k →
      let paid := {h with review := Function.update h.review k (h.baseline k)}
      SubsequentRestoration paid k ∧ ¬ IndividualRedress paid ⟨event, .fawn, .mobility⟩ := by
  intro k member injured
  have different : (⟨event, .fawn, .mobility⟩ : LossKey Nat Animal AnimalGood) ≠ k := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl <;> simp
  obtain ⟨stillShort, restored, _⟩ := other_key_repair_preserves_unanswered_loss h different short injured
  exact ⟨restored, stillShort⟩

end

end DDF.SufferingAndHiddenness

#ddf_audit_axioms
