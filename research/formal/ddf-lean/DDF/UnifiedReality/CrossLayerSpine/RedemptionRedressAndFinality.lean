/- Discipline: Systems Theology | Elijah Faviel -/
import DDF.CorruptionAndFormation.SufferingWoundAndNonFungibleRedress
import DDF.CorruptionAndFormation.RedemptionHealingAndConsummation
import DDF.Reality.JusticeRedressAndFinality
import DDF.Meta.CompleteDisputeDecisionCatalog
import DDF.Extensions.EschatologicalConvergenceModels

/-!
# Redress and Finality

The case ledger and the distress observation follow the same injured person.
The population contains the participants in that case and the inhabitants of
any world satisfying the shared laws of invitation, justice, and settlement.
The finite decision procedure takes a report about a population. Its coverage
proof accounts for arbitrary populations, including infinite ones.

## For Mathematical & Formal-Methods Researchers
This module couples non-fungible incident accounting (`CareTrace`, `Life`,
`ReceiptSettlement`, `receipt_settlement`), Bayesian diagnostic inference on
early silence (`followup_silence_likelihood`, `posterior_from_case_search`),
asymptotic formation-burden convergence (`Tendsto ... (𝓝 0)`), finite roster
scanning (`scanSeals`, `finite_branches_attained`), and complete dispute-catalog
classification (`CompleteRedemptiveArchitectureTheorem`). Every claim is tied
strictly to its named bearer and receipt key so replaying a visit is idempotent
and cross-crediting another occasion is forbidden (`other : k ≠ injury → caseReceipts care k = 0`).
On the finality layer, `CompleteRedemptiveArchitectureTheorem` proves exact
hinge equivalences (`ExactHinge`) separating `Finality.ConditionalTermination`
(equivalent to `IrrevocableSelfSealedRefusalPossible`) and
`Finality.UniversalRestoration` (equivalent to `AllEventuallyAssent`) as
genuinely open under `Finality.Shared`, while proving that proportional punitive
justice with bounded liability (and, independently, shared settlement with
release) strictly refutes `PunitiveJustice.ECT`. A compile-time `run_cmd`
audits all declarations in the namespace against `{propext, Classical.choice, Quot.sound}`.

## For Systems Theologians & Biblical Scholars
Within **systems theology**, this module
separates what redemptive justice structurally requires from what remains an
honestly open eschatological hinge. On the settled side, genuine healing tracks
concrete injured persons rather than fungible aggregates, burdens decay along
a coherent five-work redemptive trajectory, and proportional bounded justice
together with released settlement excludes unending retributive torment. On
the open side, whether any free creature ultimately seals an irrevocable refusal
(conditional termination) or every creature eventually assents (universal
restoration) is proved to be an exact structural hinge rather than a forced
deduction from shared axioms alone.

### Scriptural Resonances
> Note: Scriptural references below identify structural and theological resonances
> with the formal invariants proved in this module; Lean verifies mathematical
> consequences of explicit axioms and does not derive biblical exegesis from ZFC.

- **Colossians 1:15-20** (*"to reconcile to himself all things, whether on earth
  or in heaven, making peace"*): Resonates with the fivefold redemptive trajectory
  and shared laws of invitation, settlement, and reconciliation verified in
  `CompleteRedemptiveArchitectureTheorem`.
- **Romans 8:18-23** (*"the sufferings of this present time are not worth comparing
  with the glory that is to be revealed"*): Resonates with `receipt_settlement`,
  `PersonalRepair`, and the convergence of formation burden to zero while retaining
  exact remembrance of each concrete injury.
- **Revelation 21:4-5** (*"He will wipe away every tear from their eyes, and death
  shall be no more"*): Resonates with the exact non-fungible settlement of every
  named victim's wound (`owed ... injury = 0`) paired with the asymptotic vanishing
  of distress along the redemptive path.
-/

namespace DDF.UnifiedReality.CrossLayerSpine.RedemptionRedressAndFinality

open DDF.CorruptionAndFormation.SufferingWoundAndNonFungibleRedress
open DDF.CorruptionAndFormation.RedemptionHealingAndConsummation
open DDF.Reality.GoodPrivationAndSuffering
open DDF.Reality.JusticeRedressAndFinality
open DDF.Reality.DisputeResolutionEngine
open DDF.Extensions.EschatologicalConvergenceModels
open DDF.Meta.CompleteDisputeDecisionCatalog
open DDF.Foundations.ProbabilityAndBayesianInference (PosteriorOdds)
open Filter
open scoped NNReal Topology

section Injury

abbrev CareTrace := ℕ → Care Participant Unit Unit Unit

noncomputable def caseTrace : CareTrace := fun t => (Example.trajectory t).care

/-- The original baseline remains the due level at every review. -/
noncomputable def lifeFromCare (trace : CareTrace) : Life Participant Unit := fun t =>
  let due := fun p => (Example.incident.baseline p).toNNReal
  let level := fun p => ((trace t).reading p).toNNReal
  { due := fun p _ => due p
    realized := fun p _ => level p
    capacity := fun p _ => max (due p) (level p)
    realized_le_capacity := fun _ _ => le_max_right _ _ }

noncomputable def caseLife : Life Participant Unit := lifeFromCare caseTrace

def injury : Occasion Participant Unit := ⟨0, .victim, ()⟩

private theorem readings_before_delivery :
    wound caseLife injury = 3 ∧ wound caseLife ⟨1, .victim, ()⟩ = 3 := by
  change max 0 (((5 : ℝ).toNNReal : ℝ) - ((2 : ℝ).toNNReal : ℝ)) = 3 ∧
    max 0 (((5 : ℝ).toNNReal : ℝ) - ((2 : ℝ).toNNReal : ℝ)) = 3
  norm_num

/-- The grant measures a single shipment's allocation. The care ledger retains
its receipt key. Epoch zero dates the incident in the case ledger. -/
def posting (r : Redress Participant Unit Unit Unit Unit) : Grant Participant Unit :=
  ⟨⟨0, r.deliveredTo, r.good⟩, r.credit Example.claim⟩

/-- Read this parcel's contribution once, by claim, visit date and parcel identifier. -/
noncomputable def caseReceipts (care : Care Participant Unit Unit Unit) : Occasion Participant Unit → ℝ≥0 :=
  fun k => if Example.visit.receiptKey Example.incident ∈ care.posted ∧ k = (posting Example.shipment).purpose
    then (posting Example.shipment).amount else 0

structure ReceiptSettlement : Prop where
  replay : Example.visit.apply Example.incident (Example.trajectory 3).care 0 = (Example.trajectory 3).care
  credited : caseReceipts (Example.trajectory 3).care injury = 3
  stock : ∀ care k, caseReceipts care k ≤ (Example.shipment.quantity : ℝ≥0)
  settled : owed caseLife (caseReceipts (Example.trajectory 3).care) injury = 0
  other : ∀ care k, k ≠ injury → caseReceipts care k = 0

theorem receipt_settlement : ReceiptSettlement := by
  have applied : (Example.trajectory 3).care =
      Example.visit.apply Example.incident Example.initial.care 0 := rfl
  have sent : Example.visit.Dispatches 0 := ⟨trivial, by decide⟩
  have key : Example.visit.receiptKey Example.incident ∈ (Example.trajectory 3).care.posted := by
    rw [applied]
    simp [CareVisit.apply, sent, Example.initial]
  have purpose : (posting Example.shipment).purpose = injury := rfl
  have amount : (posting Example.shipment).amount = 3 := by
    simp [posting, Example.shipment]
  have credited : caseReceipts (Example.trajectory 3).care injury = 3 := by
    simp [caseReceipts, key, purpose, amount]
  refine ⟨applied ▸ processing_same_visit_twice _ _ _, credited, ?_, ?_, ?_⟩
  · intro care k
    change caseReceipts care k ≤ 3
    unfold caseReceipts
    split <;> simp [amount]
  · rw [owed_eq_shortfall, readings_before_delivery.1, credited]
    norm_num
  · intro care k distinct
    simp [caseReceipts, purpose, distinct]

structure PersonalRepair (lives : Participant → MoralHistory) : Prop where
  received : ReceivesClaimAt lives Example.claim Example.schedule 3
  wound_size : wound caseLife injury = 3
  settlement : ∃ r ∈ Example.schedule.delivered 3,
    EffectiveRedress Example.schedule.verdict Example.incident.loss r ∧
    (posting r).purpose = injury ∧ ∀ receipts : Occasion Participant Unit → ℝ≥0,
      owed caseLife ((posting r).credit receipts) injury = 0 ∧
      ∀ k ≠ injury, owed caseLife ((posting r).credit receipts) k = owed caseLife receipts k
  misdirected : ∀ g : Grant Participant Unit, g.purpose ≠ injury →
    owed caseLife (g.credit (fun _ => 0)) injury = 3
  receipt : ReceiptSettlement

/-- Presence at receipt suffices. The conclusion also specifies the balance
at every other occasion before and after the very same posting. -/
theorem repair_at_delivery (lives : Participant → MoralHistory)
    (alive : (lives .victim).state 3 ≠ .ceased) : PersonalRepair lives := by
  have historical := readings_before_delivery.1
  have receipt := (healing_under_every_offender_history lives alive (lives .offender)).2
  have received : ReceivesClaimAt lives Example.claim Example.schedule 3 := by
    simpa only [Function.update_eq_self] using receipt
  obtain ⟨r, sent, effective, covered⟩ := received.2.2
  have directed : (posting r).purpose = injury := by
    have recipient : r.deliveredTo = .victim := effective .reachesVictim
    simp [posting, injury, recipient]
  have funds : (3 : ℝ) ≤ (r.credit Example.claim : ℝ) := by
    exact_mod_cast (show 3 ≤ r.credit Example.claim from covered)
  refine ⟨received, historical, ⟨r, sent, effective, directed, ?_⟩, ?_, receipt_settlement⟩
  · intro receipts
    constructor
    · rw [← directed, (personal_payment caseLife receipts (posting r)).2, directed,
        owed_eq_shortfall, historical]
      change max 0 (3 - (receipts injury : ℝ)) ≤ (r.credit Example.claim : ℝ)
      exact max_le (by positivity) ((sub_le_self _ (receipts injury).coe_nonneg).trans funds)
    · intro k other
      exact (credit_at_another_occasion caseLife receipts (posting r)
        (fun eq => other (eq.trans directed))).1
  · intro g other
    rw [(credit_at_another_occasion caseLife _ g other.symm).1, owed_eq_shortfall, historical]
    norm_num

/-- A unit-exposure instrument calibrated to the deficit in this case.
Its first slot is baseline and the next two sample the pre-delivery readings. -/
noncomputable def distressFrom (life : Life Participant Unit) : DistressTrace Participant where
  duration _ _ := 1
  intensity p
    | 0 => 0
    | n + 1 => (wound life ⟨n, p, ()⟩).toNNReal

noncomputable def distress : DistressTrace Participant := distressFrom caseLife

def protocol : ObservationProtocol Participant :=
  .threeReadings .victim 3 (by norm_num)

/-- Review slot two reads care epoch one. The next search checks the victim's
parcel in the same trace at care epoch two. -/
noncomputable def receiptDetected (trace : CareTrace) : Bool :=
  decide (0 < caseReceipts (trace protocol.horizon) injury)

noncomputable def horrorCohort {ι : Type*} (sample : Finset ι) (trace : ι → CareTrace) : Finset ι :=
  sample.filter fun i => classifyAtReview protocol (distressFrom (lifeFromCare (trace i))) =
    some .uncompensatedHorror

/-- For equally weighted traces, the same receipt search determines both the conditional
miss rate among observed horrors and the joint frequency in the whole sample. -/
theorem followup_silence_likelihood {ι : Type*} (sample : Finset ι) (trace : ι → CareTrace)
    (support : (horrorCohort sample trace).Nonempty) :
    let cohort := horrorCohort sample trace
    let hit := fun i => receiptDetected (trace i) = true
    let detected : ℝ := (cohort.filter hit).card
    let silent : ℝ := (cohort.filter fun i => ¬ hit i).card
    let rate := detected / cohort.card
    silent / cohort.card = 1 - rate ∧
      silent / sample.card = (cohort.card / (sample.card : ℝ)) * (1 - rate) := by
  let cohort := horrorCohort sample trace
  let hit := fun i => receiptDetected (trace i) = true
  have partition : ((cohort.filter hit).card : ℝ) + (cohort.filter fun i => ¬ hit i).card = cohort.card := by
    exact_mod_cast Finset.card_filter_add_card_filter_not (s := cohort) hit
  have pos : (0 : ℝ) < cohort.card := by exact_mod_cast Finset.card_pos.mpr support
  have ratio : ((cohort.filter fun i => ¬ hit i).card : ℝ) / cohort.card =
      1 - (cohort.filter hit).card / (cohort.card : ℝ) := by
    rw [← div_self pos.ne', ← sub_div]
    congr 1
    linarith
  refine ⟨ratio, ?_⟩
  dsimp only
  rw [← ratio, div_mul_eq_mul_div₀, mul_div_cancel₀ _ pos.ne']

/-- Use the observed detection fraction as the design's conditional sensitivity.
With certain rival silence the posterior uses the observed fraction of misses. -/
theorem posterior_from_case_search {ι : Type*} (sample : Finset ι) (trace : ι → CareTrace)
    (support : (horrorCohort sample trace).Nonempty) (design rival : SufferingForecast protocol)
    {prior : ℝ} (live : 0 < prior) (possible : 0 < design.mass .uncompensatedHorror)
    (supported : 0 < rival.mass .uncompensatedHorror) :
    let cohort := horrorCohort sample trace
    let hit := fun i => receiptDetected (trace i) = true
    ∃ detect : unitInterval, (detect : ℝ) = (cohort.filter hit).card / (cohort.card : ℝ) ∧
      PosteriorOdds prior [finiteBayesFactor design rival _ supported, silenceFactor detect 0 (by norm_num)] =
        prior * (design.mass .uncompensatedHorror *
          ((cohort.filter fun i => ¬ hit i).card / (cohort.card : ℝ)) / rival.mass .uncompensatedHorror) := by
  let cohort := horrorCohort sample trace
  let hit := fun i => receiptDetected (trace i) = true
  have pos : (0 : ℝ) < cohort.card := by exact_mod_cast Finset.card_pos.mpr support
  let detect : unitInterval := ⟨(cohort.filter hit).card / (cohort.card : ℝ), by positivity,
    (div_le_one pos).2 (by exact_mod_cast Finset.card_filter_le cohort hit)⟩
  refine ⟨detect, rfl, ?_⟩
  rw [← (horror_then_silence design rival detect live possible supported).1,
    (followup_silence_likelihood sample trace support).1]

/-- The trace supplies both observations. The threshold takes a conditional sensitivity
for the search and assumes certain silence under the rival. -/
structure EarlyEvidence : Prop where
  observed : classifyAtReview protocol distress = some .uncompensatedHorror
  search : receiptDetected caseTrace = false
  threshold : ∀ (design rival : SufferingForecast protocol) (detect : unitInterval)
    (prior : ℝ) (_ : 0 < prior) (_ : 0 < design.mass .uncompensatedHorror)
    (supported : 0 < rival.mass .uncompensatedHorror),
    PosteriorOdds prior [finiteBayesFactor design rival _ supported,
      silenceFactor detect 0 (by norm_num)] < 1 ↔
      1 - rival.mass .uncompensatedHorror / (prior * design.mass .uncompensatedHorror) <
        (detect : ℝ)

theorem early_evidence : EarlyEvidence := by
  constructor
  · apply (classified_uncompensated_iff ..).2
    have covered : distress.Covered protocol := by
      constructor <;> simp [DistressTrace.Covers, protocol, ObservationProtocol.threeReadings,
        distress, distressFrom]
    have atZero : wound caseLife ⟨0, .victim, ()⟩ = 3 := readings_before_delivery.1
    refine ⟨covered, ?_, ?_⟩ <;>
      norm_num [DistressTrace.burden, protocol, ObservationProtocol.threeReadings, distress, distressFrom,
        atZero, readings_before_delivery.2]
  · have empty : (caseTrace protocol.horizon).posted = ∅ := rfl
    simp [receiptDetected, caseReceipts, empty]
  · intro design rival detect prior live possible supported
    let d := design.mass .uncompensatedHorror
    let r := rival.mass .uncompensatedHorror
    have update := (horror_then_silence design rival detect live possible supported).1
    rw [← update]
    change prior * (d * (1 - detect) / r) < 1 ↔ 1 - r / (prior * d) < (detect : ℝ)
    rw [show prior * (d * (1 - detect) / r) = (1 - detect) * (prior * d) / r by ring,
      div_lt_one supported, ← lt_div_iff₀ (mul_pos live possible)]
    constructor <;> intro h <;> linarith

end Injury

section Orbits

/-- The endpoint determines the destination of a countdown. Its epoch is
the final waiting tick, so the destination is observable one tick later. -/
def destination (l : Finality.Life) : PersonalState :=
  match l.endpoint with
  | .communion _ => .communion
  | .cessation _ => .ceased
  | .unsettled => .excluded

def lastWait (l : Finality.Life) : ℕ :=
  match l.endpoint with
  | .communion t | .cessation t => t
  | .unsettled => 0

private theorem destination_spec (l : Finality.Life) :
    (destination l = .communion ↔ Finality.Restored l) ∧
    (destination l = .ceased ↔ Finality.Terminated l) := by
  cases h : l.endpoint <;> simp [destination, Finality.Restored, Finality.Terminated, h]

/-- The endpoint-only countdown projects the state at each tick. -/
def endpointProjection (l : Finality.Life) : ℕ → PersonalState :=
  (decisionRecord (destination l) (lastWait l)).state

/-- Last dated entry through the final waiting tick, with zero for an empty log. -/
def lastReply (l : Finality.Life) : ℕ :=
  Nat.findGreatest (fun t => l.response t ≠ none) (lastWait l)

def personalResponse : Option Finality.Response → PersonalResponse
  | some .assent => .freelyAcceptsInvitation
  | some .decline | some .seal => .freelyDeclines
  | none => .unrecorded

private def replyOutcome : Option Finality.Response → PersonalState
  | some .assent => .communion
  | some .seal => .ceased
  | some .decline | none => .excluded

/-- Responses retain their source dates. A final seal closes the decision window
at its own tick. The state transition takes place after the final waiting tick. -/
def responseHistory (l : Finality.Life) : MoralHistory where
  state := (decisionRecord (replyOutcome (l.response (lastReply l))) (lastWait l)).state
  initiallyExcluded := (decisionRecord ..).initiallyExcluded
  settled := (decisionRecord ..).settled
  response t := if t ≤ lastReply l then personalResponse (l.response t) else .unrecorded
  deadline := if l.response (lastReply l) = some .seal then some (lastReply l) else none
  silentAfterCessation t ceased := by
    have bound : lastReply l ≤ lastWait l := Nat.findGreatest_le _
    change (if t ≤ lastWait l then PersonalState.excluded else _) = .ceased at ceased
    split at ceased
    · contradiction
    · simp [show ¬ t ≤ lastReply l by omega]
  windowClosed d window t later := by
    split at window
    · cases window
      simp [Nat.not_le_of_gt later]
    · contradiction
  respectsRefusal d u declined _ joined := by
    change (if u ≤ lastWait l then PersonalState.excluded else _) = .communion at joined
    split at joined
    · contradiction
    rename_i late
    have assent : l.response (lastReply l) = some .assent := by
      cases h : l.response (lastReply l) with
      | none => simp [h, replyOutcome] at joined
      | some r => cases r <;> simp_all [replyOutcome]
    split at declined
    · rename_i before
      have earlier : d < lastReply l := lt_of_le_of_ne before fun eq => by
        simp [eq, assent, personalResponse] at declined
      have bound : lastReply l ≤ lastWait l := Nat.findGreatest_le _
      exact ⟨lastReply l, earlier, by omega, by simp [assent, personalResponse]⟩
    · contradiction
  initialDebt := l.ledger.initialCeiling.getD 0
  infiniteGravity := PunitiveJustice.InfiniteGuiltWeight l.ledger
  acts _ := none

private theorem entry_le_wait {l : Finality.Life} (law : Finality.MoralLaws l)
    {t r} (entry : l.response t = some r) : t ≤ lastWait l := by
  have window := (law.voluntary t r entry).1.1
  obtain ⟨_, e, _, h | h⟩ := law.goodEnd
  · simpa [Finality.OpenAt, lastWait, h] using window
  · have before : t < e := by simpa [Finality.OpenAt, h] using window
    simpa [lastWait, h] using before.le

private theorem binding_last {l : Finality.Life} (law : Finality.MoralLaws l)
    {t r} (entry : l.response t = some r) (binding : r ≠ .decline) : lastReply l = t := by
  apply Nat.findGreatest_eq_iff.2
  exact ⟨entry_le_wait law entry, fun _ => by simp [entry],
    fun _ later _ => not_not_intro (law.binding t r entry binding _ later)⟩

theorem response_preserved {l : Finality.Life} (law : Finality.MoralLaws l) (t : ℕ) :
    (responseHistory l).response t = personalResponse (l.response t) := by
  change (if t ≤ lastReply l then _ else _) = _
  split
  · rfl
  · cases entry : l.response t with
    | none => rfl
    | some r => exact False.elim (by
        have : t ≤ lastReply l := Nat.le_findGreatest (entry_le_wait law entry) (by simp [entry])
        contradiction)

theorem seal_deadline_iff {l : Finality.Life} (law : Finality.MoralLaws l) (t : ℕ) :
    (responseHistory l).deadline = some t ↔ l.response t = some .seal := by
  change (if _ then some (lastReply l) else none) = some t ↔ _
  constructor
  · intro h
    split at h
    · cases h
      assumption
    · contradiction
  · intro entry
    simp [binding_last law entry (by decide), entry]

/-- The personal response and its decision window jointly encode all three choices. -/
def RecordedChoiceAt (h : MoralHistory) (t : ℕ) : Finality.Response → Prop
  | .assent => h.response t = .freelyAcceptsInvitation
  | .decline => h.response t = .freelyDeclines ∧ h.deadline ≠ some t
  | .seal => h.response t = .freelyDeclines ∧ h.deadline = some t

theorem recorded_choice_iff {l : Finality.Life} (law : Finality.MoralLaws l) (t : ℕ)
    (r : Finality.Response) : RecordedChoiceAt (responseHistory l) t r ↔ Finality.FreeChoiceAt l t r := by
  have free : Finality.FreeChoiceAt l t r ↔ l.response t = some r :=
    ⟨fun h => h.2.1, law.voluntary t r⟩
  rw [free]
  cases r <;> simp only [RecordedChoiceAt, ne_eq, response_preserved law, seal_deadline_iff law]
  all_goals cases entry : l.response t with
    | none => decide
    | some r => cases r <;> decide

private theorem outcome_agrees {l : Finality.Life} (law : Finality.MoralLaws l) :
    replyOutcome (l.response (lastReply l)) = destination l := by
  obtain ⟨_, e, _, ended | ended⟩ := law.goodEnd
  · obtain ⟨s, _, entry⟩ := law.freedom e ended
    simp [binding_last law entry (by decide), entry, replyOutcome, destination, ended]
  · obtain ⟨s, _, entry⟩ := law.selfClosure e ended
    simp [binding_last law entry (by decide), entry, replyOutcome, destination, ended]

theorem state_projection {l : Finality.Life} (law : Finality.MoralLaws l) :
    (responseHistory l).state = endpointProjection l := by
  simp only [responseHistory, endpointProjection, outcome_agrees law]

private theorem history_lasts {l : Finality.Life} (s : PersonalState) :
    LastingState (responseHistory l) s ↔ replyOutcome (l.response (lastReply l)) = s :=
  record_lasts_iff ..

theorem persuasion_iff_assent {l : Finality.Life} (law : Finality.MoralLaws l) :
    EffectivePersuasion (responseHistory l) ↔ ∃ t, Finality.FreeChoiceAt l t .assent := by
  constructor
  · rintro ⟨t, _, accepted, _⟩
    exact ⟨t, (recorded_choice_iff law t .assent).1 accepted⟩
  · rintro ⟨t, choice⟩
    obtain ⟨e, before, endpoint⟩ := law.restoration t choice
    have states := congrFun (state_projection law)
    exact ⟨t, by simp [states, endpointProjection, decisionRecord, lastWait, endpoint, before],
      (recorded_choice_iff law t .assent).2 choice, e + 1, by omega,
      by simp [states, endpointProjection, decisionRecord, lastWait, destination, endpoint]⟩

theorem cessation_iff_recorded_seal (l : Finality.Life) :
    TerminalCessation (responseHistory l) ↔ ∃ t, RecordedChoiceAt (responseHistory l) t .seal := by
  rw [TerminalCessation, history_lasts]
  cases entry : l.response (lastReply l) with
  | none => simp [RecordedChoiceAt, responseHistory, entry, replyOutcome]
  | some r =>
    cases r <;> simp [RecordedChoiceAt, responseHistory, entry, replyOutcome, personalResponse]

theorem recorded_seal_irreversible {l : Finality.Life} {t : ℕ}
    (closed : RecordedChoiceAt (responseHistory l) t .seal) : IrreversibleRefusalAt (responseHistory l) t := by
  apply final_window_refusal_irreversible closed.2 _ closed.1
  have early : t ≤ lastReply l := by
    by_contra late
    have refused := closed.1
    simp [responseHistory, late] at refused
  have bound : lastReply l ≤ lastWait l := Nat.findGreatest_le _
  simp [responseHistory, decisionRecord, early.trans bound]

/-- The refusal witness declines at zero and exercises a binding seal at one.
Its cessation becomes visible at three. -/
theorem refusal_timeline :
    RecordedChoiceAt (responseHistory Finality.declines) 0 .decline ∧
    IrreversibleRefusalAt (responseHistory Finality.declines) 1 ∧
    (responseHistory Finality.declines).state 2 = .excluded ∧
    (responseHistory Finality.declines).state 3 = .ceased :=
  ⟨⟨rfl, by decide⟩, recorded_seal_irreversible ⟨rfl, rfl⟩, rfl, rfl⟩

/-- Local participants follow the case history. External participants retain their
dated choices and the original settlement clock. -/
def population (world : Set Finality.Life) : Participant ⊕ world → MoralHistory
  | .inl _ => decisionRecord .communion 3
  | .inr p => responseHistory p.val

theorem population_repair (w : Set Finality.Life) :
    PersonalRepair (fun p => population w (.inl p)) := by
  apply repair_at_delivery
  simp [population, decisionRecord]

/-- For participants drawn from the external world, repair is possible exactly
when the mapped victim is present at delivery. The credited shipment reaches that person. -/
theorem mapped_population_repair_iff {w : Set Finality.Life} (person : Participant → w) :
    (PersonalRepair (fun p => population w (.inr (person p))) ∧
      ∃ r ∈ Example.schedule.delivered 3, person r.deliveredTo = person .victim ∧
        EffectiveRedress Example.schedule.verdict Example.incident.loss r ∧
        Example.incident.loss.required ≤ r.credit Example.claim) ↔
      (population w (.inr (person .victim))).state 3 ≠ .ceased := by
  refine ⟨fun h => h.1.received.2.1, fun present => ?_⟩
  have repair := repair_at_delivery (fun p => population w (.inr (person p))) present
  obtain ⟨r, sent, effective, funded⟩ := repair.received.2.2
  exact ⟨repair, r, sent, congrArg person (effective .reachesVictim), effective, funded⟩

private theorem population_good_end {w : Set Finality.Life} (hw : Finality.Shared w)
    (p : Participant ⊕ w) : SustenanceRequiresGoodEnd (population w p) := by
  apply (good_end_iff_no_perpetual_exclusion _).2
  cases p with
  | inl p => exact fun h => PersonalState.noConfusion ((record_lasts_iff ..).1 h)
  | inr p =>
    have law := hw.laws p.val p.property
    obtain ⟨_, t, _, hc | ht⟩ := law.goodEnd <;>
      simp [population, PerpetualConsciousExclusion, history_lasts, outcome_agrees law, destination, *]

theorem cessation_iff_seal {w : Set Finality.Life} (hw : Finality.Shared w) :
    CI (toHistory (population w)) ↔ Finality.IrrevocableSelfSealedRefusalPossible w := by
  rw [(population_finality_of_personal_histories _).2.1]
  constructor
  · rintro ⟨_, p, lost⟩
    have ceased : TerminalCessation (population w p) := by
      by_contra no
      exact lost ((unending_sustenance_iff_no_cessation _).2 no)
    cases p with
    | inl p => exact False.elim (PersonalState.noConfusion ((record_lasts_iff ..).1 ceased))
    | inr p =>
      have law := hw.laws p.val p.property
      obtain ⟨t, closed⟩ := (cessation_iff_recorded_seal p.val).1 ceased
      have free := (recorded_choice_iff law t .seal).1 closed
      exact ⟨p.val, p.property, t, free, law.binding t .seal free.2.1 (by decide)⟩
  · rintro ⟨l, member, t, free, _⟩
    refine ⟨population_good_end hw, .inr ⟨l, member⟩, fun live => ?_⟩
    exact (unending_sustenance_iff_no_cessation _).1 live
      ((cessation_iff_recorded_seal l).2 ⟨t, (recorded_choice_iff (hw.laws l member) t .seal).2 free⟩)

/-- Assent is evidenced in both descriptions. The shared freedom and
restoration laws connect the recorded invitation to the accepted orbit. -/
theorem population_assent {w : Set Finality.Life} (hw : Finality.Shared w) :
    (UR (toHistory (population w)) ↔ Finality.AllEventuallyAssent w) ∧
    (UniversalEffectivePersuasion (population w) ↔ Finality.AllEventuallyAssent w) := by
  have persuaded : UniversalEffectivePersuasion (population w) ↔ Finality.AllEventuallyAssent w := by
    constructor
    · exact fun h l hl => (persuasion_iff_assent (hw.laws l hl)).1 (h (.inr ⟨l, hl⟩))
    · intro all p
      cases p with
      | inl p => exact (record_persuasion_iff ..).2 rfl
      | inr p => exact (persuasion_iff_assent (hw.laws _ p.property)).2 (all _ p.property)
  refine ⟨⟨?_, fun all p => (settles_toHistory_iff ..).2
    (effective_persuasion_reconciles (persuaded.2 all p))⟩, persuaded⟩
  intro restored l hl
  have joined := (settles_toHistory_iff (population w) (.inr ⟨l, hl⟩) .communion).1
    (restored (.inr ⟨l, hl⟩))
  have outcome := (history_lasts _).1 joined
  rw [outcome_agrees (hw.laws l hl)] at outcome
  exact (Finality.yield_iff_restored (hw.laws l hl)).2 ((destination_spec l).1.1 outcome)

/-- A bound on the actual endpoint epochs is precisely what upgrades
individual assent to arrival of the whole external population by tick N. -/
theorem deadline_iff_bounded_restoration (w : Set Finality.Life) (N : ℕ) :
    Deadline (routeStep (fun p : w => destination p.val)) (joinedSet w)
      (starts fun p : w => lastWait p.val) N ↔
      ∀ l ∈ w, ∃ t < N, l.endpoint = .communion t := by
  rw [route_deadline_iff]
  constructor
  · intro all l hl
    obtain ⟨arrives, early⟩ := all ⟨l, hl⟩
    obtain ⟨t, ht⟩ := (destination_spec l).1.1 arrives
    exact ⟨t, by simpa [lastWait, ht] using early, ht⟩
  · intro bound p
    obtain ⟨t, early, ht⟩ := bound p.val p.property
    exact ⟨(destination_spec _).1.2 ⟨t, ht⟩, by simpa [lastWait, ht] using early⟩

end Orbits

section Classification

/-- Three distinct observations: an exercised permanent seal, an actual
cessation, and a ledger with perpetual punitive exposure. -/
structure Report where
  sealed : Bool
  cessation : Bool
  torment : Bool
  deriving DecidableEq, Repr

def Report.Describes (s : Report) (w : Set Finality.Life) : Prop :=
  (s.sealed = true ↔ Finality.IrrevocableSelfSealedRefusalPossible w) ∧
  (s.cessation = true ↔ Finality.ConditionalTermination w) ∧
  (s.torment = true ↔ ∃ l ∈ w, PunitiveJustice.ECT l.ledger)

def Realizable (s : Report) : Prop := ∃ w, Finality.Shared w ∧ s.Describes w

def branchReport (b : Bool) : Report := ⟨b, b, false⟩

/-- At the settlement tick, release supplies a counterexample to perpetual punishment. -/
theorem settlement_and_release_refute_ect {l : Finality.Life}
    (settles : ∃ t, Finality.SettledBy l t)
    (release : ∀ t, Finality.SettledBy l t → ¬ PunitiveJustice.PunishedAt l.ledger t) :
    ¬ PunitiveJustice.ECT l.ledger := by
  obtain ⟨t, settled⟩ := settles
  exact fun endless => release t settled (endless t)

private theorem shared_release_refutes_ect :
    RefutedBy Finality.Shared (fun w => ∃ l ∈ w, PunitiveJustice.ECT l.ledger) := by
  rintro w hw ⟨l, member, endless⟩
  have law := hw.laws l member
  exact settlement_and_release_refute_ect law.goodEnd law.release endless

private theorem describes_branch {w : Set Finality.Life} (hw : Finality.Shared w) {b : Bool}
    (branch : b = true ↔ Finality.ConditionalTermination w) : (branchReport b).Describes w :=
  ⟨branch.trans (Finality.ci_iff hw).symm, branch,
    iff_of_false Bool.noConfusion (shared_release_refutes_ect w hw)⟩

/-- Completeness of the report space is proved from laws on lives. Each
surviving report has an explicit population, with a genuine option to decline. -/
theorem realizable_iff (s : Report) :
    Realizable s ↔ s = branchReport false ∨ s = branchReport true := by
  constructor
  · rintro ⟨w, hw, closure, ends, punishment⟩
    have agree := closure.trans ((Finality.ci_iff hw).trans ends.symm)
    have excluded := fun h => shared_release_refutes_ect w hw (punishment.1 h)
    obtain ⟨a, b, c⟩ := s
    cases a <;> cases b <;> cases c <;> simp_all [branchReport]
  · rintro (rfl | rfl)
    · refine ⟨_, Finality.yielding_shared, describes_branch Finality.yielding_shared ?_⟩
      apply iff_of_false Bool.noConfusion
      intro ends
      exact (Finality.remaining_finalities_partition
        (fun l hl => (Finality.yielding_shared.laws l hl).goodEnd)).2
        ⟨ends, Finality.yielding_restores⟩
    · exact ⟨_, Finality.refusal_shared, describes_branch Finality.refusal_shared
        (iff_of_true rfl Finality.refusal_terminates)⟩

instance : DecidablePred Realizable :=
  fun s => decidable_of_iff _ (realizable_iff s).symm

def catalogue : Catalogue Realizable where
  models := [branchReport false, branchReport true]
  covers s hs := by simpa using (realizable_iff s).1 hs

def cessationDecision : Decision :=
  classifyFinite catalogue (fun s => s.cessation = true) (fun s => s.sealed = true)

def reunionDecision : Decision :=
  classifyFinite catalogue (fun s => s.cessation = false) (fun s => s.sealed = false)

def tormentDecision : Decision :=
  classifyFinite catalogue (fun s => s.torment = true) (fun s => s.sealed = true)

/-- Kernel reduction and classifier reflection certify both sides of the
dispute and the absence of any admissible perpetual-punishment report. -/
theorem classified_finalities :
    cessationDecision = ⟨.underdetermined, true⟩ ∧
    reunionDecision = ⟨.underdetermined, true⟩ ∧
    tormentDecision = ⟨.refuted, false⟩ ∧
    ExactHinge Realizable (fun s => s.cessation = true) (fun s => s.sealed = true) ∧
    ExactHinge Realizable (fun s => s.cessation = false) (fun s => s.sealed = false) := by
  refine ⟨by decide, by decide, by decide, ?_, ?_⟩ <;>
    exact (classifyFinite_hingeExact_iff catalogue _ _).1 (by decide)

end Classification

structure PopulationReport (w : Set Finality.Life) (s : Report) : Prop where
  describes : s.Describes w
  cessation : s.sealed = true ↔ CI (toHistory (population w))
  reunion : s.sealed = false ↔ UR (toHistory (population w))
  persuaded : s.sealed = false ↔ UniversalEffectivePersuasion (population w)
  repair : PersonalRepair (fun p => population w (.inl p))
  choices : ∀ (p : w) t r, RecordedChoiceAt (population w (.inr p)) t r ↔ Finality.FreeChoiceAt p.val t r

private theorem report_of_seal_test {w : Set Finality.Life} (hw : Finality.Shared w) {b : Bool}
    (yes : b = true ↔ Finality.IrrevocableSelfSealedRefusalPossible w) :
    PopulationReport w (branchReport b) := by
  have no : b = false ↔ Finality.AllEventuallyAssent w := by
    rw [← Finality.one_hinge hw, ← yes]
    exact Bool.eq_false_iff
  exact ⟨describes_branch hw (yes.trans (Finality.ci_iff hw)),
    yes.trans (cessation_iff_seal hw).symm, no.trans (population_assent hw).1.symm,
    no.trans (population_assent hw).2.symm, population_repair w,
    fun p => recorded_choice_iff (hw.laws _ p.property)⟩

/-- Every shared world has a report, including worlds with infinitely many
inhabitants. The two branches use the same victim and the same receipt. -/
theorem population_report {w : Set Finality.Life} (hw : Finality.Shared w) :
    ∃ s, PopulationReport w s := by
  classical
  exact ⟨_, report_of_seal_test hw (b := decide (Finality.IrrevocableSelfSealedRefusalPossible w))
    (by simp)⟩

section FiniteRosters

def rosterWorld (roster : List Finality.Life) : Set Finality.Life := {l | l ∈ roster}

/-- Search the response log strictly before settlement. The endpoint supplies
the search bound. The test reads only the dated response at each inspected tick. -/
def hasRecordedSeal (l : Finality.Life) : Bool :=
  (List.range (lastWait l)).any fun t => decide (l.response t = some .seal)

def scanSeals (roster : List Finality.Life) : Bool := roster.any hasRecordedSeal

theorem recorded_seal_iff {l : Finality.Life} (law : Finality.MoralLaws l) :
    hasRecordedSeal l = true ↔ Finality.Sealed l := by
  simp only [hasRecordedSeal, List.any_eq_true, List.mem_range, decide_eq_true_eq]
  constructor
  · rintro ⟨t, _, entry⟩
    exact ⟨t, law.voluntary t .seal entry, law.binding t .seal entry (by decide)⟩
  · intro closed
    obtain ⟨epoch, he⟩ := (Finality.sealed_iff_terminated law).1 closed
    obtain ⟨t, choice, _⟩ := closed
    have earlier : t < epoch := by simpa [Finality.OpenAt, he] using choice.1.1
    exact ⟨t, by simpa [lastWait, he] using earlier, choice.2.1⟩

theorem finite_roster_report (roster : List Finality.Life) (hw : Finality.Shared (rosterWorld roster)) :
    PopulationReport (rosterWorld roster) (branchReport (scanSeals roster)) := by
  apply report_of_seal_test hw
  simp only [scanSeals, List.any_eq_true, Finality.IrrevocableSelfSealedRefusalPossible]
  exact ⟨fun ⟨l, member, hit⟩ => ⟨l, member, (recorded_seal_iff (hw.laws l member)).1 hit⟩,
    fun ⟨l, member, closed⟩ => ⟨l, member, (recorded_seal_iff (hw.laws l member)).2 closed⟩⟩

/-- The supplied audit tick is inclusive. Extract only the dated response prefix. -/
def responseLog (through : ℕ) (l : Finality.Life) : List (Option Finality.Response) :=
  (List.range (through + 1)).map l.response

/-- One observed seal decides cessation. Reunion requires an assent in every log.
An inconclusive collection of prefixes returns no verdict. -/
def scanResponseLogs (logs : List (List (Option Finality.Response))) : Option Bool :=
  if logs.any (·.contains (some .seal)) then some true
  else if logs.all (·.contains (some .assent)) then some false
  else none

private theorem seal_in_logs (roster : List Finality.Life) (n : ℕ) :
    (roster.map (responseLog n)).any (·.contains (some .seal)) = true ↔
      ∃ l ∈ roster, ∃ t ≤ n, l.response t = some .seal := by
  simp [responseLog]

private theorem assents_in_logs (roster : List Finality.Life) (n : ℕ) :
    (roster.map (responseLog n)).all (·.contains (some .assent)) = true ↔
      ∀ l ∈ roster, ∃ t ≤ n, l.response t = some .assent := by
  simp [responseLog]

theorem observed_roster_report {roster : List Finality.Life} (hw : Finality.Shared (rosterWorld roster))
    {n : ℕ} {b : Bool} (seen : scanResponseLogs (roster.map (responseLog n)) = some b) :
    PopulationReport (rosterWorld roster) (branchReport b) := by
  apply report_of_seal_test hw
  unfold scanResponseLogs at seen
  split at seen
  · cases seen
    obtain ⟨l, member, t, _, entry⟩ := (seal_in_logs roster n).1 (by assumption)
    have law := hw.laws l member
    exact iff_of_true rfl ⟨l, member, t, law.voluntary t .seal entry, law.binding t .seal entry (by decide)⟩
  · split at seen
    · cases seen
      apply iff_of_false Bool.noConfusion
      rintro ⟨l, member, closed⟩
      obtain ⟨t, _, entry⟩ := (assents_in_logs roster n).1 (by assumption) l member
      have law := hw.laws l member
      exact Finality.sealed_excludes_assent law closed ⟨t, law.voluntary t .assent entry⟩
    · contradiction

theorem settled_roster_logs_complete {roster : List Finality.Life} (hw : Finality.Shared (rosterWorld roster))
    (n : ℕ) (bound : ∀ l ∈ roster, Finality.SettledBy l n) :
    ∃ b, scanResponseLogs (roster.map (responseLog n)) = some b ∧
      PopulationReport (rosterWorld roster) (branchReport b) := by
  suffices result : ∃ b, scanResponseLogs (roster.map (responseLog n)) = some b by
    obtain ⟨b, seen⟩ := result
    exact ⟨b, seen, observed_roster_report hw seen⟩
  unfold scanResponseLogs
  split
  · exact ⟨true, rfl⟩
  · rename_i noSeal
    have all := (assents_in_logs roster n).2 (by
      intro l member
      have law := hw.laws l member
      obtain ⟨e, early, joined | ended⟩ := bound l member
      · obtain ⟨t, before, entry⟩ := law.freedom e joined
        exact ⟨t, before.trans early, entry⟩
      · obtain ⟨t, before, entry⟩ := law.selfClosure e ended
        exact False.elim (noSeal ((seal_in_logs roster n).2 ⟨l, member, t, before.le.trans early, entry⟩)))
    exact ⟨false, ite_eq_left all⟩

/-- These lawful rosters have identical open prefixes. Their later answers separate them. -/
theorem partial_log_branches :
    let yielding := [Finality.accepts 0, Finality.accepts 2]
    let refusing := [Finality.accepts 0, Finality.declines]
    yielding.map (responseLog 0) = refusing.map (responseLog 0) ∧
    scanResponseLogs (yielding.map (responseLog 0)) = none ∧
    scanResponseLogs (yielding.map (responseLog 2)) = some false ∧
    scanResponseLogs (refusing.map (responseLog 1)) = some true :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Both scan results occur on finite rosters with an early assent and a
revisable decline. Adding one binding refusal changes the computed branch. -/
theorem finite_branches_attained (b : Bool) :
    ∃ roster, Finality.Shared (rosterWorld roster) ∧ scanSeals roster = b := by
  let roster := [Finality.accepts 0, Finality.accepts 2] ++ (if b then [Finality.declines] else [])
  have members (l) : l ∈ rosterWorld roster ↔
      l = Finality.accepts 0 ∨ l = Finality.accepts 2 ∨ (b = true ∧ l = Finality.declines) := by
    cases b <;> simp [rosterWorld, roster]
  refine ⟨roster, ⟨?_, ⟨_, (members _).2 (Or.inl rfl), (Finality.accepts_laws 0).voluntary 0 _ rfl⟩,
    ⟨_, (members _).2 (Or.inr (Or.inl rfl)), (Finality.accepts_laws 2).voluntary 0 _ rfl⟩⟩, ?_⟩
  · intro l member
    rcases (members l).1 member with rfl | rfl | ⟨_, rfl⟩
    · exact Finality.accepts_laws 0
    · exact Finality.accepts_laws 2
    · exact Finality.declines_laws
  · cases b <;> rfl

end FiniteRosters

/-- The causal trajectory, the measured injury, and the report classifier
have simultaneous witnesses. Proportionality with bounded liability excludes
perpetual punishment. Settlement together with release excludes it independently. -/
theorem CompleteRedemptiveArchitectureTheorem :
    (∀ n (work : Work), work.Holds Example.initial (Example.trajectory (n + 5))) ∧
    Tendsto (fun n => ((Example.trajectory (n + 5)).formation.burden : ℝ)) atTop (𝓝 0) ∧
    EarlyEvidence ∧
    (∀ w, Finality.Shared w → ∃ s, PopulationReport w s) ∧
    (∀ roster, Finality.Shared (rosterWorld roster) →
      PopulationReport (rosterWorld roster) (branchReport (scanSeals roster))) ∧
    (∀ b : Bool, ∃ roster, Finality.Shared (rosterWorld roster) ∧ scanSeals roster = b) ∧
    (cessationDecision = ⟨.underdetermined, true⟩ ∧ reunionDecision = ⟨.underdetermined, true⟩ ∧
      tormentDecision = ⟨.refuted, false⟩) ∧
    ExactHinge Finality.Shared Finality.ConditionalTermination
      Finality.IrrevocableSelfSealedRefusalPossible ∧
    ExactHinge Finality.Shared Finality.UniversalRestoration Finality.AllEventuallyAssent ∧
    (∀ l : PunitiveJustice.Ledger,
      PunitiveJustice.Proportional l ∧ ¬ PunitiveJustice.UnboundedBasis l → ¬ PunitiveJustice.ECT l) ∧
    RefutedBy Finality.Shared (fun w => ∃ l ∈ w, PunitiveJustice.ECT l.ledger) := by
  obtain ⟨path, start, step, _, _, works, _, limit⟩ := fivefold_redemption_jointly_consistent
  have same (t : ℕ) : path t = Example.trajectory t := by
    induction t with
    | zero => exact start
    | succ t ih => rw [step, ih, Example.trajectory]
  simp only [same] at works limit
  obtain ⟨ceases, reunites, torment, _, _⟩ := classified_finalities
  exact ⟨works, limit, early_evidence, fun _ => population_report,
    finite_roster_report, finite_branches_attained,
    ⟨ceases, reunites, torment⟩, Finality.conditional_termination_exact,
    Finality.universal_restoration_exact,
    fun _ h endless => h.2 (PunitiveJustice.ect_requires_basis h.1 endless),
    shared_release_refutes_ect⟩

#print axioms CompleteRedemptiveArchitectureTheorem

open Lean in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let scope := `DDF.UnifiedReality.CrossLayerSpine.RedemptionRedressAndFinality
  let owned := (← getEnv).constants.map₂.toList.filter fun (name, _) =>
    scope.isPrefixOf (privateToUserName name)
  unless owned.any (fun (name, _) => name == ``CompleteRedemptiveArchitectureTheorem) do
    throwError "Missing architecture theorem in dependency check"
  for (name, _) in owned do
    for dep in ← collectAxioms name do
      unless allowed.contains dep do
        throwError "Unexpected logical dependency {dep} in {name}"
  logInfo m!"Checked logical dependencies of {owned.length} declarations."

end DDF.UnifiedReality.CrossLayerSpine.RedemptionRedressAndFinality
