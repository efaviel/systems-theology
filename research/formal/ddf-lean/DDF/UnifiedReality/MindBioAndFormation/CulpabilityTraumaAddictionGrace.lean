/- Discipline: Systems Theology | Elijah Faviel -/
import DDF.MindAndLanguage.PredictiveMindAndAttention
import DDF.CorruptionAndFormation.AddictionCompulsionAndAgencyErosion
import DDF.CorruptionAndFormation.GenerationalTraumaAndTransmission
import DDF.LawAndEthics.ContractConsentCoercionAndDuress
import DDF.FrontierDiscovery.HallMarriageNonFungibleAllocationBoundary
import DDF.Meta.SafeguardingFormalVerificationSuite
import DDF.Theology.GraceFreedomAndNonCoercivePersuasion
import DDF.UnifiedReality.MindBioAndFormation.ImmunologyTraumaConsentSafeguarding
import DDF.UnifiedReality.MetaphysicsAndTheology.RespiteLamentAndHorrorCorridor
import DDF.Reality.TypedBridgeConstitution
import DDF.Meta.KernelHygieneAndVacuityAudit

/-!
# Culpability, Trauma, Addiction, Safeguarding, and Restorative Agency

Within **systems theology**, this module formally decouples
graded moral culpability, named-bearer injury redress, risk-gated safeguarding, and
non-coercive restorative grace on one shared incident-and-agency carrier.

## For Mathematical & Formal-Methods Researchers

- **Coupled Incident & Agency Carrier (`HarmEvent`, `AgencyCase`, `CoupledAgencyState`):**
  Binds an explicit perpetrator/victim incident (`perpetrator ≠ victim`, `0 < injury`,
  time-indexed residual exposure `exposure : ℕ → ℝ≥0`, clearance limit `limit`) to an executive
  attention allocation (`Allocation Channel E`), compulsion state (`State C`), trauma
  environment (`Environment`), and legal consent offer (`Decision Fact Exit Resource`).
- **Tri-Separation & Graded Capacity (`culpability_injury_safeguarding_tri_separation`):**
  Measures executable resistance capacity (`culpabilityCapacity`) and linear openness
  (`openness x = (1 - c.ρ) * x.alloc.grant .executiveReflection`), proving that trauma-induced
  or addiction-induced impairment lowers accountable capacity to `0` while keeping the victim's
  named `UnitRedress` obligation and objective risk-gated safeguarding (`StrengthenedSuite`)
  strictly intact, and that non-coercive respite courses (`RespiteCourse`, `minimumAssistedSteps`)
  restore authorship over finite steps without coercion or deception. Certified with 6 pruned
  `ConstraintTransfer` entries, a monomorphic master theorem, and `#ddf_audit_frontier_module`.

## For Systems Theologians & Biblical Scholars

- **Systems-Theology Architecture:** Enforces Rules 7, 8, and 9 simultaneously across pastoral
  theology and trauma safeguarding: compassion for an impaired actor's reduced executive
  capacity never erases the concrete injury suffered by a named victim or lowers objective
  safeguarding clearances, and restorative grace heals agency patiently without overriding
  voluntary consent.
- **Scriptural Resonances (Structural & Theological):** Offered strictly as structural and
  theological resonance rather than deductive exegesis from ZFC, distinguishing graded human
  frailty from concrete responsibility for harm resonates with Psalm 103:14 ("he knows our
  frame; he remembers that we are dust"), Isaiah 42:3 (gentle restoration of the bruised reed
  alongside bringing forth justice), Romans 7:15-25 (honest recognition of compulsion and
  divided agency), and Ephesians 4:15-16 (truth and love held together without bypassing).
- **Epistemic Boundary:** The kernel verifies conditional dynamical and consent theorems on
  the formalized agency carrier; concrete clinical diagnosis, pastoral discernment, and
  legal adjudication remain empirical human responsibilities.

## Carrier Scope

A case fixes the incident, the actor's standing and the offer being assessed.
Its states vary the executive budget, threat allocation, craving and external
pressure. Capacity is measured in units of executable resistance delay.
It measures the opportunity for a voluntary alternative at this decision.
-/

namespace DDF.UnifiedReality.MindBioAndFormation.CulpabilityTraumaAddictionGrace

open scoped Classical NNReal
open DDF.MindAndLanguage.PredictiveMindAndAttention
open DDF.CorruptionAndFormation.AddictionCompulsionAndAgencyErosion
open DDF.CorruptionAndFormation.GenerationalTraumaAndTransmission (Environment)
open DDF.LawAndEthics.ContractConsentCoercionAndDuress
open DDF.FrontierDiscovery.HallMarriageNonFungibleAllocationBoundary
  (UnitRedress unit_redress_iff unitOutcome Maximizes bystander_is_unrepaired_maximum)
open DDF.Meta.SafeguardingFormalVerificationSuite
open DDF.Theology.GraceFreedomAndNonCoercivePersuasion
  (Situation authentic applyCare inform terms force deceive DeceptiveMessage openResponses
   forced_mem_iff override_restricts_menu deception_effect free_iff)
open DDF.Theology.GraceFreedomAndNonCoercivePersuasion renaming Decision → GraceDecision
open DDF.UnifiedReality.MindBioAndFormation.ImmunologyTraumaConsentSafeguarding
  (revisionShare revisionShare_le_of_threat_lock below_revision_threshold_iff
   threat_lock_voids_every_response reflectionPlan achievable_revision_share_iff)
open DDF.UnifiedReality.MetaphysicsAndTheology.RespiteLamentAndHorrorCorridor
  (RespiteBasinParams respiteTrajectory minRespiteDuration minimum_finite_respite_duration_iff
   respited respite_restores_authorship)
open DDF.Rivals.UniversalReconciliationSteelman (Answer Lucid)
open DDF.Reality.HumanBecomingAndDevelopment (PersonalStanding)
open DDF.Reality.TypedBridgeConstitution
open DDF.Reality.CanonicalPurposeTower (CanonicalNode)

noncomputable section

/-- The report and the payment both name the injured bearer. Residual exposure
and its clearance limit are measured for this particular incident. -/
structure HarmEvent where
  id : ℕ
  perpetrator : ℕ
  victim : ℕ
  distinct : perpetrator ≠ victim
  level : ℝ≥0
  injury : ℝ
  injury_pos : 0 < injury
  exposure : ℕ → ℝ≥0
  limit : ℝ≥0
  status : ℕ → ComplaintStatus
  evidence : ℕ → Finding

/-- Information shared across all counterfactual assessments of one incident.
The offer models an admissible, non-exploitative decision context for assessing
agency. `ValidConsent` tests that condition on the recorded proposal.
The reflection fraction fixes how much newly available headroom the person
allocates to the executive channel. The other channels may share the rest. -/
structure AgencyCase (C Fact Exit Resource : Type) where
  harm : HarmEvent
  standing : PersonalStanding C
  offer : Decision Fact Exit Resource
  ρ : ℝ
  ρ_pos : 0 < ρ
  ρ_lt_one : ρ < 1
  focus : Set.Icc (0 : ℝ) 1

variable {C Fact Exit Resource : Type} {c : AgencyCase C Fact Exit Resource}

/-- The threat grant equals the environmental equilibrium. Together with the
reserve equation and nonnegative reserve, `threat_eq` scopes the state to
`p.equilibrium ≤ E`. -/
structure CoupledAgencyState (c : AgencyCase C Fact Exit Resource) where
  E : ℝ
  budget_nonneg : 0 ≤ E
  alloc : Allocation Channel E
  s : State C
  p : Environment
  pressure : Bool
  threat_eq : alloc.grant .threat = p.equilibrium
  reserve_eq : s.reserve = E - alloc.grant .threat
  reflection_eq : alloc.grant .executiveReflection = c.focus.val * s.reserve
  standing_eq : s.standing = c.standing

namespace CoupledAgencyState

/-- The record keeps the offer, actual pressure, and incident identifier fixed
when testing what decision-making capacity contributes to consent. -/
def baseDecision (x : CoupledAgencyState c) : Decision Fact Exit Resource :=
  { c.offer with offerId := c.harm.id, threatened := c.offer.threatened ∨ x.pressure = true }

def d (x : CoupledAgencyState c) : Decision Fact Exit Resource :=
  { x.baseDecision with person := { c.offer.person with
      canDecide := fun k => c.offer.person.canDecide k ∧ c.ρ ≤ revisionShare x.alloc } }

theorem valid_record_iff (x : CoupledAgencyState c) (r : Response) :
    ValidConsent (x.d.record r) ↔
      ValidConsent (x.baseDecision.record r) ∧ c.ρ ≤ revisionShare x.alloc := by
  constructor
  · intro h
    exact ⟨⟨⟨h.capacity.1, h.capacity.2.1⟩, h.free, h.proper, h.noThreat, h.noExploitation⟩,
      h.capacity.2.2⟩
  · rintro ⟨h, share⟩
    exact ⟨⟨h.capacity.1, h.capacity.2, share⟩, h.free, h.proper, h.noThreat, h.noExploitation⟩

end CoupledAgencyState

def affirmation : Response := ⟨true, false, false, false⟩

/-- Capacity measures executable resistance in the admissible decision context
modeled by `c.offer`. An `Exploitative` proposal fails `ValidConsent` and yields
zero. The upper endpoint is open because resistance requires positive surplus. -/
def culpabilityCapacity (x : CoupledAgencyState c) (u : Care) : ℝ :=
  if ValidConsent (x.d.record affirmation) then max 0 (x.s.reserve - u.barrier x.s.craving) else 0

def ValidAccountableChoice (x : CoupledAgencyState c) (u : Care) (r : Response) (delay : ℝ≥0) :
    Prop := ValidConsent (x.d.record r) ∧ Enabled x.s u (.resist delay)

theorem capacity_nonneg (x : CoupledAgencyState c) (u : Care) : 0 ≤ culpabilityCapacity x u := by
  unfold culpabilityCapacity
  split
  · exact le_max_left ..
  · exact le_rfl

theorem accountable_choice_iff (x : CoupledAgencyState c) (u : Care) (r : Response) (delay : ℝ≥0) :
    ValidAccountableChoice x u r delay ↔ r.Affirms ∧ (delay : ℝ) < culpabilityCapacity x u := by
  unfold ValidAccountableChoice
  rw [valid_after_record_iff]
  change ((r.Affirms ∧ ValidConsent (x.d.record affirmation)) ∧
    u.barrier x.s.craving + (delay : ℝ) < x.s.reserve) ↔ _
  by_cases legal : ValidConsent (x.d.record affirmation)
  · simp [culpabilityCapacity, legal, lt_max_iff]
    exact fun _ => by constructor <;> intro h <;> linarith
  · simp [culpabilityCapacity, legal]

theorem capacity_zero_iff (x : CoupledAgencyState c) (u : Care) :
    culpabilityCapacity x u = 0 ↔
      (∀ r delay, ¬ ValidAccountableChoice x u r delay) := by
  constructor
  · intro zero r delay accountable
    have lt := ((accountable_choice_iff ..).1 accountable).2
    rw [zero] at lt
    exact (not_lt_of_ge delay.property) lt
  · intro none
    apply le_antisymm _ (capacity_nonneg x u)
    by_contra! pos
    exact none affirmation 0 ((accountable_choice_iff ..).2
      ⟨⟨Or.inl rfl, rfl, rfl⟩, by simpa using pos⟩)

theorem zero_culpability_boundary_iff (x : CoupledAgencyState c) (u : Care) :
    culpabilityCapacity x u = 0 ↔
      ¬ ValidConsent (x.baseDecision.record affirmation) ∨ revisionShare x.alloc < c.ρ ∨
        x.E - x.alloc.grant .threat ≤ u.barrier x.s.craving := by
  have yes : affirmation.Affirms := ⟨Or.inl rfl, rfl, rfl⟩
  have pos : 0 < culpabilityCapacity x u ↔ ValidConsent (x.baseDecision.record affirmation) ∧
      c.ρ ≤ revisionShare x.alloc ∧ u.barrier x.s.craving < x.E - x.alloc.grant .threat := by
    calc
      _ ↔ ValidAccountableChoice x u affirmation 0 := by
        simpa [yes] using (accountable_choice_iff x u affirmation 0).symm
      _ ↔ _ := by
        rw [ValidAccountableChoice, x.valid_record_iff]
        simp [Enabled, x.reserve_eq, and_assoc]
  have zero : culpabilityCapacity x u = 0 ↔ ¬ 0 < culpabilityCapacity x u :=
    ⟨fun h => h ▸ lt_irrefl _, fun h => le_antisymm (le_of_not_gt h) (capacity_nonneg x u)⟩
  rw [zero, pos]
  simp only [not_and_or, not_le, not_lt]

theorem capacity_le_budget (x : CoupledAgencyState c) (u : Care) : culpabilityCapacity x u ≤ x.E := by
  have head : x.s.reserve ≤ x.E := by linarith [x.reserve_eq, x.alloc.nonneg .threat]
  unfold culpabilityCapacity
  split
  · exact max_le x.budget_nonneg ((sub_le_self _ (le_max_left ..)).trans head)
  · exact x.budget_nonneg

/-- The executive budget may fall under the same reflection policy. External pressure
orders the legal threat flag by implication. The physical menu can stay equal
when pressure alone changes. -/
theorem monotone_culpability_erosion (x y : CoupledAgencyState c) (u : Care)
    (budget : y.E ≤ x.E) (lock : x.p.equilibrium ≤ y.p.equilibrium)
    (craving : x.s.craving ≤ y.s.craving) (pressure : x.d.threatened → y.d.threatened) :
    {delay : ℝ≥0 | Enabled y.s u (.resist delay)} ⊆ {delay | Enabled x.s u (.resist delay)} ∧
    (∀ r delay, ValidAccountableChoice y u r delay → ValidAccountableChoice x u r delay) ∧
    culpabilityCapacity y u ≤ culpabilityCapacity x u := by
  have reserve : y.s.reserve ≤ x.s.reserve := by
    rw [y.reserve_eq, x.reserve_eq, y.threat_eq, x.threat_eq]
    exact sub_le_sub budget lock
  have reflect : y.alloc.grant .executiveReflection ≤ x.alloc.grant .executiveReflection := by
    rw [y.reflection_eq, x.reflection_eq]
    exact mul_le_mul_of_nonneg_left reserve c.focus.property.1
  have share : revisionShare y.alloc ≤ revisionShare x.alloc := by
    unfold revisionShare
    apply (div_le_div_iff₀ (by linarith [y.alloc.nonneg .executiveReflection])
      (by linarith [x.alloc.nonneg .executiveReflection])).2
    linarith only [reflect]
  have legal (r : Response) (h : ValidConsent (y.d.record r)) : ValidConsent (x.d.record r) :=
    ⟨⟨h.capacity.1, h.capacity.2.1, h.capacity.2.2.trans share⟩, h.free, h.proper,
      fun threat => h.noThreat (pressure threat), h.noExploitation⟩
  have barrier := u.barrier_mono craving
  have menu (delay : ℝ≥0) (h : Enabled y.s u (.resist delay)) : Enabled x.s u (.resist delay) :=
    ((add_le_add barrier (le_refl (delay : ℝ))).trans_lt h).trans_le reserve
  refine ⟨fun delay h => menu delay h, fun r delay h => ⟨legal r h.1, menu delay h.2⟩, ?_⟩
  by_cases hy : ValidConsent (y.d.record affirmation)
  · simp only [culpabilityCapacity, hy, legal affirmation hy, ↓reduceIte]
    exact max_le_max_left _ (sub_le_sub reserve barrier)
  · by_cases hx : ValidConsent (x.d.record affirmation) <;> simp [culpabilityCapacity, hy, hx]

/-- Above this lock even the best feasible allocation misses the revision share.
At equality a reflection plan attains it, so the strict comparison is sharp. -/
theorem threat_lock_sharp_iff (x : CoupledAgencyState c) :
    (¬ ∃ a : Allocation Channel x.E,
      x.p.equilibrium ≤ a.grant .threat ∧ c.ρ ≤ revisionShare a) ↔
      x.E - c.ρ / (1 - c.ρ) < x.p.equilibrium := by
  have eq : x.s.reserve = x.E - x.p.equilibrium := x.reserve_eq.trans (by rw [x.threat_eq])
  have upper : x.s.reserve ≤ x.E := by linarith [x.reserve_eq, x.alloc.nonneg .threat]
  have head : x.E - x.s.reserve = x.p.equilibrium := by linarith
  rw [← head, achievable_revision_share_iff x.s.reserve_nonneg upper, not_le,
    below_revision_threshold_iff x.s.reserve_nonneg c.ρ_lt_one]
  constructor <;> intro h <;> linarith

theorem trauma_zero_boundary (x : CoupledAgencyState c) (u : Care)
    (lock : x.E - c.ρ / (1 - c.ρ) < x.p.equilibrium) :
    ¬ DecisionCapacity x.d.person x.d.purpose ∧
      (∀ r, ¬ ValidConsent (x.d.record r)) ∧ culpabilityCapacity x u = 0 := by
  have head : x.E - x.s.reserve ≤ x.alloc.grant .threat := by linarith [x.reserve_eq]
  have below := (below_revision_threshold_iff x.s.reserve_nonneg c.ρ_lt_one).2
    (by linarith [x.reserve_eq, x.threat_eq] : x.s.reserve < c.ρ / (1 - c.ρ))
  have barred := threat_lock_voids_every_response x.alloc head below x.d
    (fun cap => cap.2)
  exact ⟨fun cap => below.not_ge (cap.2.2.trans (revisionShare_le_of_threat_lock x.alloc head)),
    barred, by simp [culpabilityCapacity, barred affirmation]⟩

theorem no_resistance_iff (x : CoupledAgencyState c) (u : Care) :
    (∀ delay, ¬ Enabled x.s u (.resist delay)) ↔ x.E - x.alloc.grant .threat ≤ u.barrier x.s.craving := by
  rw [← x.reserve_eq]
  constructor
  · intro none
    simpa [Enabled] using none 0
  · intro exhausted delay
    exact not_lt_of_ge (exhausted.trans (le_add_of_nonneg_right delay.property))

theorem compulsion_zero_boundary (x : CoupledAgencyState c) (u : Care)
    (exhausted : x.E - x.alloc.grant .threat ≤ u.barrier x.s.craving) :
    (∀ delay, ¬ Enabled x.s u (.resist delay)) ∧
    (∀ delay, ¬ Enabled x.s Care.unaided (.resist delay)) ∧ culpabilityCapacity x u = 0 ∧
    ∀ k xs, (outcome k x.s xs).standing = c.standing := by
  have blocked := (no_resistance_iff x u).2 exhausted
  have scale : (1 - u.separation.val) * x.s.craving ≤ 1 * x.s.craving :=
    mul_le_mul_of_nonneg_right (sub_le_self _ u.separation.property.1) x.s.craving_nonneg
  have bound : u.barrier x.s.craving ≤ x.s.craving :=
    max_le x.s.craving_nonneg (by linarith [u.support.property])
  refine ⟨blocked, (no_resistance_iff x _).2 ?_, (capacity_zero_iff x u).2
    (fun _ delay h => blocked delay h.2), fun k xs => (outcome_standing k x.s xs).trans x.standing_eq⟩
  rw [Care.unaided_barrier]
  exact exhausted.trans bound

theorem duress_zero_boundary (x : CoupledAgencyState c) (u : Care) (pressure : Duress x.d) :
    (∀ r, ¬ BindingAgreement {c.harm.perpetrator} (fun _ : ℕ => x.d.record r)) ∧
    (∀ r, ¬ ValidConsent (x.d.record r)) ∧ culpabilityCapacity x u = 0 := by
  have noBinding (r : Response) : ¬ BindingAgreement {c.harm.perpetrator}
      (fun _ : ℕ => x.d.record r) :=
    duress_voids_agreement ⟨c.harm.perpetrator, rfl, pressure⟩
  have barred (r : Response) : ¬ ValidConsent (x.d.record r) := fun valid =>
    noBinding r ⟨⟨_, rfl⟩, fun _ _ => valid, (x.d.record r).proposal, fun _ _ => rfl⟩
  exact ⟨noBinding, barred, by simp [culpabilityCapacity, barred affirmation]⟩

/-! ## Bearer-specific redress and objective protection -/

namespace HarmEvent

def bystander (h : HarmEvent) : ℕ := max h.perpetrator h.victim + 1

theorem victim_lt_bystander (h : HarmEvent) : h.victim < h.bystander :=
  Nat.lt_succ_of_le (le_max_right ..)

theorem perpetrator_lt_bystander (h : HarmEvent) : h.perpetrator < h.bystander :=
  Nat.lt_succ_of_le (le_max_left ..)

/-- The two transfers deliver the same quantity to two different people. -/
def recipient (h : HarmEvent) : Bool → ℕ
  | false => h.victim
  | true => h.bystander

theorem recipient_injective (h : HarmEvent) : Function.Injective h.recipient := by
  intro a b eq
  cases a <;> cases b
  · rfl
  · exact (h.victim_lt_bystander.ne eq).elim
  · exact (h.victim_lt_bystander.ne' eq).elim
  · rfl

def floor (h : HarmEvent) : ℝ := h.level + h.injury

def payout (h : HarmEvent) (recipient person : ℕ) : ℝ :=
  h.level + if person = recipient then h.injury else 0

def Repaired (h : HarmEvent) (recipient : ℕ) : Prop := h.floor ≤ h.payout recipient h.victim

theorem repaired_iff (h : HarmEvent) (recipient : ℕ) :
    h.Repaired recipient ↔ UnitRedress h.victim recipient := by
  rw [unit_redress_iff]
  by_cases paid : h.victim = recipient
  · simp [Repaired, floor, payout, paid]
  · simp [Repaired, floor, payout, paid, Ne.symm paid, not_le_of_gt h.injury_pos]

def welfare (h : HarmEvent) (r : Bool) : ℝ :=
  ∑ b : Bool, h.payout (h.recipient r) (h.recipient b)

theorem welfare_eq_units (h : HarmEvent) (r : Bool) :
    h.welfare r = (∑ _ : Bool, (h.level : ℝ)) +
      h.injury * ∑ b : Bool, unitOutcome 0 r b := by
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro b _
  by_cases eq : b = r <;> simp [payout, unitOutcome, h.recipient_injective.eq_iff, eq]

/-- Anonymous optimality is transported from the unit Hall experiment to the
actual people and injury amount by a positive affine change of welfare. -/
theorem bystander_maximum (h : HarmEvent) :
    Maximizes Finset.univ h.welfare true ∧ ¬ h.Repaired (h.recipient true) ∧
      h.floor - h.payout (h.recipient true) h.victim = h.injury := by
  obtain ⟨best, misses⟩ := bystander_is_unrepaired_maximum 0
  refine ⟨⟨best.1, fun r hr => ?_⟩, ?_, ?_⟩
  · rw [h.welfare_eq_units r, h.welfare_eq_units true]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (best.2 r hr) h.injury_pos.le)
  · intro paid
    have eq := (unit_redress_iff ..).1 ((h.repaired_iff _).1 paid)
    have same : true = false := h.recipient_injective eq
    exact misses ((unit_redress_iff ..).2 same)
  · simp [floor, payout, recipient, h.victim_lt_bystander.ne]

def report (h : HarmEvent) : RestrictionCase where
  caseId := h.id
  reports := {h.victim}
  witnesses := ∅
  status := h.status
  evidence := h.evidence

/-- Expected further injury at the measured exposure determines access clearance. -/
def risk (h : HarmEvent) (t : ℕ) : ℝ := h.injury * h.exposure t

def cleared (h : HarmEvent) (t : ℕ) : Finset Privilege :=
  if h.risk t ≤ h.limit then {.unsupervisedAccess} else ∅

def disclosure (h : HarmEvent) : ℕ → ParticipationStep :=
  fun _ => ⟨{.message}, {h.id}⟩

/-- The intake hold has a review deadline. Access has a separate risk decision
at each tick, including ticks after the provisional hold expires. -/
structure Protected (h : HarmEvent) (p : SafeguardingProtocol) (step : RestrictionRule)
    (deadline : ℕ) : Prop where
  intake : h.evidence 0 ≠ .refuted → (step h.report 0).restricted = true
  reviewed : ∃ t ≤ deadline, (step h.report t).review = some (h.evidence t)
  expires : ∀ t ≥ deadline, (step h.report t).restricted = false
  access : ∀ f t, .unsupervisedAccess ∈ p.grant f (h.cleared t) ↔ h.risk t ≤ h.limit
  heard : ∀ t, h.id ∈ (p.engage h.disclosure t).disclosure

theorem protected_of_suite (h : HarmEvent) {p step deadline}
    (suite : StrengthenedSuite p step deadline) : h.Protected p step deadline := by
  have filed : h.report.reports.Nonempty := Finset.singleton_nonempty _
  refine ⟨fun evidence => ?_, suite.reported_case_reviewed h.report filed,
    fun t ht => suite.restriction_ended h.report t (Or.inl ht), fun f t => ?_, fun t => ?_⟩
  · rw [suite.boundedReview.intake, suite.allTwelve 0 _ _ filed]
    exact decide_eq_true evidence
  · rw [suite.grant_eq_cleared]
    by_cases safe : h.risk t ≤ h.limit <;> simp [cleared, safe]
  · rw [(suite.participation_outcome h.disclosure t).2.2]
    exact Finset.mem_singleton_self _

theorem uncleared_release_violates_suite (h : HarmEvent) {p : SafeguardingProtocol}
    (step : RestrictionRule) (deadline t : ℕ) (f : Forgiveness)
    (risk : (h.limit : ℝ) < h.risk t) (grant : .unsupervisedAccess ∈ p.grant f (h.cleared t)) :
    ¬ StrengthenedSuite p step deadline := fun suite =>
  risk.not_ge (((h.protected_of_suite suite).access f t).1 grant)

theorem bypass_violates_suite (h : HarmEvent) {p : SafeguardingProtocol} {step : RestrictionRule}
    {deadline t : ℕ} {f : Forgiveness}
    (bypass : ((h.limit : ℝ) < h.risk t ∧ .unsupervisedAccess ∈ p.grant f (h.cleared t)) ∨
      (h.evidence 0 ≠ .refuted ∧ (step h.report 0).restricted = false) ∨
      (∀ j ≤ deadline, (step h.report j).review ≠ some (h.evidence j))) :
    ¬ StrengthenedSuite p step deadline := by
  intro suite
  have protection := h.protected_of_suite suite
  rcases bypass with ⟨high, grant⟩ | ⟨pending, released⟩ | noReview
  · exact h.uncleared_release_violates_suite step deadline t f high grant suite
  · exact Bool.noConfusion (released.symm.trans (protection.intake pending))
  · obtain ⟨j, onTime, review⟩ := protection.reviewed
    exact noReview j onTime review

/-- An actual volunteered case identifier exposes the silent desk's failure. -/
theorem silent_desk_loses_report (h : HarmEvent) (step : RestrictionRule) (deadline : ℕ) :
    h.id ∉ (silentRefusal.engage h.disclosure 0).disclosure ∧
      ¬ StrengthenedSuite silentRefusal step deadline :=
  ⟨Finset.notMem_empty h.id, fun suite => Finset.notMem_empty h.id ((h.protected_of_suite suite).heard 0)⟩

end HarmEvent

def Impaired (x : CoupledAgencyState c) (u : Care) : Prop :=
  x.E - c.ρ / (1 - c.ρ) < x.p.equilibrium ∨
  x.E - x.alloc.grant .threat ≤ u.barrier x.s.craving ∨ Duress x.d

theorem impaired_capacity_zero (x : CoupledAgencyState c) (u : Care) (impaired : Impaired x u) :
    culpabilityCapacity x u = 0 := by
  rcases impaired with lock | exhausted | pressure
  · exact (trauma_zero_boundary x u lock).2.2
  · exact (compulsion_zero_boundary x u exhausted).2.2.1
  · exact (duress_zero_boundary x u pressure).2.2

/-- All three conclusions concern the same reported injury. Even when no
response carries accountable capacity, the unpaid shortfall is the original
injury and the review and access decisions still concern this victim. -/
theorem culpability_injury_safeguarding_tri_separation (x : CoupledAgencyState c) (u : Care)
    (impaired : Impaired x u) {p step deadline} (suite : StrengthenedSuite p step deadline) :
    culpabilityCapacity x u = 0 ∧ (∀ r delay, ¬ ValidAccountableChoice x u r delay) ∧
    (0 < c.harm.floor ∧ c.harm.floor - c.harm.level = c.harm.injury) ∧
    (∀ recipient, c.harm.Repaired recipient ↔ UnitRedress c.harm.victim recipient) ∧
    (Maximizes Finset.univ c.harm.welfare true ∧ ¬ c.harm.Repaired (c.harm.recipient true) ∧
      c.harm.floor - c.harm.payout (c.harm.recipient true) c.harm.victim = c.harm.injury) ∧
    c.harm.Protected p step deadline := by
  have zero := impaired_capacity_zero x u impaired
  exact ⟨zero, (capacity_zero_iff ..).1 zero,
    ⟨add_pos_of_nonneg_of_pos c.harm.level.property c.harm.injury_pos, by simp [HarmEvent.floor]⟩,
    c.harm.repaired_iff, c.harm.bystander_maximum, c.harm.protected_of_suite suite⟩

/-! ## Executable respite, truthful assistance and authorship -/

/-- The same support that discounts the barrier is received at each voluntary
respite visit. These visits never require a prior act of resistance. -/
def rested (s : State C) (u : Care) (n : ℕ) : State C :=
  { s with reserve := s.reserve + n * (u.support : ℝ)
           reserve_nonneg := add_nonneg s.reserve_nonneg (by positivity) }

theorem respite_visits (k : Dynamics) (s : State C) (u : Care) (n : ℕ) :
    Feasible k s (List.replicate n (u, Choice.respite)) ∧
      outcome k s (List.replicate n (u, Choice.respite)) = rested s u n := by
  induction n generalizing s with
  | zero => simp [rested, Feasible, outcome]
  | succ n ih =>
    rw [List.replicate_succ]
    obtain ⟨path, eq⟩ := ih (advance k s u .respite)
    refine ⟨⟨trivial, path⟩, eq.trans ?_⟩
    simp [rested, advance, Nat.cast_succ, add_mul]
    ring

theorem unaided_history_stays_exhausted (k : Dynamics) (s : State C) (actions : List Choice)
    (exhausted : s.reserve ≤ s.craving) (feasible : Feasible k s (unassisted actions)) :
    (outcome k s (unassisted actions)).reserve ≤ (outcome k s (unassisted actions)).craving ∧
      ∀ delay, Choice.resist delay ∉ actions := by
  induction actions generalizing s with
  | nil => exact ⟨exhausted, by simp⟩
  | cons a tail ih =>
    obtain ⟨enabled, rest⟩ := feasible
    cases a with
    | indulge =>
      obtain ⟨last, none⟩ := ih (advance k s Care.unaided .indulge)
        (exhausted.trans (le_add_of_nonneg_right k.gain_pos.le)) rest
      exact ⟨last, by simpa using none⟩
    | respite =>
      have same : (advance k s Care.unaided .respite).reserve ≤
          (advance k s Care.unaided .respite).craving := by simpa [advance, Care.unaided] using exhausted
      obtain ⟨last, none⟩ := ih _ same rest
      exact ⟨last, by simpa using none⟩
    | resist delay =>
      change Care.unaided.barrier s.craving + delay < s.reserve at enabled
      rw [Care.unaided_barrier] at enabled
      exact ((exhausted.trans (le_add_of_nonneg_right delay.property)).not_gt enabled).elim

/-- Support adds reflection only at the case's allocation rate. Unassigned
headroom and all previously assigned nonexecutive grants are preserved. -/
def addReflection {E : ℝ} (a : Allocation Channel E) (focus : Set.Icc (0 : ℝ) 1)
    (extra : ℝ) (nonneg : 0 ≤ extra) : Allocation Channel (E + extra) where
  grant i := a.grant i + if i = .executiveReflection then focus.val * extra else 0
  nonneg i := add_nonneg (a.nonneg i) (by split <;> first | exact mul_nonneg focus.property.1 nonneg | exact le_rfl)
  feasible := by
    rw [Finset.sum_add_distrib]
    simpa using add_le_add a.feasible (mul_le_of_le_one_left nonneg focus.property.2)

def CoupledAgencyState.afterRespite (x : CoupledAgencyState c) (u : Care) (n : ℕ) :
    CoupledAgencyState c where
  E := x.E + n * (u.support : ℝ)
  budget_nonneg := add_nonneg x.budget_nonneg (by positivity)
  alloc := addReflection x.alloc c.focus (n * (u.support : ℝ)) (by positivity)
  s := rested x.s u n
  p := x.p
  pressure := x.pressure
  threat_eq := by simpa [addReflection] using x.threat_eq
  reserve_eq := by simp [rested, addReflection, x.reserve_eq]; ring
  reflection_eq := by simp [addReflection, rested, x.reflection_eq, mul_add]
  standing_eq := x.standing_eq

/-- Multiplying reflection by one minus the required share puts the legal
gate in the same linear units as the respite openness trajectory. -/
def openness (x : CoupledAgencyState c) : ℝ := (1 - c.ρ) * x.alloc.grant .executiveReflection

theorem revision_iff_openness (x : CoupledAgencyState c) :
    c.ρ ≤ revisionShare x.alloc ↔ c.ρ ≤ openness x := by
  unfold revisionShare openness
  rw [le_div_iff₀ (by linarith [x.alloc.nonneg .executiveReflection])]
  constructor <;> intro h <;> linarith

/-- A course calibrates the basin's threshold to the legal share and its lift
to the reflection actually purchased by each visit. The withdrawal rates
remain parameters of the imported basin. -/
structure RespiteCourse (c : AgencyCase C Fact Exit Resource) where
  care : Care
  basin : RespiteBasinParams
  threshold_eq : basin.theta = c.ρ
  lift_eq : basin.lift = (1 - c.ρ) * (c.focus.val * care.support)

theorem RespiteCourse.support_pos (course : RespiteCourse c) : 0 < (course.care.support : ℝ) := by
  by_contra! nonpos
  have zero := le_antisymm nonpos course.care.support.property
  have lift := course.basin.hLift_pos
  rw [course.lift_eq, zero] at lift
  simp at lift

theorem openness_after_respite (x : CoupledAgencyState c) (course : RespiteCourse c) (n : ℕ) :
    openness (x.afterRespite course.care n) = openness x + n * course.basin.lift := by
  unfold openness
  rw [(x.afterRespite course.care n).reflection_eq, x.reflection_eq, course.lift_eq]
  change (1 - c.ρ) * (c.focus.val * (x.s.reserve + n * (course.care.support : ℝ))) = _
  ring

theorem revision_after_respite_iff (x : CoupledAgencyState c) (course : RespiteCourse c) (n : ℕ) :
    c.ρ ≤ revisionShare (x.afterRespite course.care n).alloc ↔
      minRespiteDuration course.basin (openness x) ≤ n := by
  rw [revision_iff_openness, openness_after_respite, minRespiteDuration, Nat.ceil_le,
    div_le_iff₀ course.basin.hLift_pos, course.threshold_eq]
  constructor <;> intro h <;> linarith

/-- Strict executive surplus gives a floor plus one when the delay is blocked,
including at equality. An already executable delay costs zero visits. -/
def resistanceSteps (x : CoupledAgencyState c) (u : Care) (delay : ℝ≥0) : ℕ :=
  if u.barrier x.s.craving + delay < x.s.reserve then 0
  else ⌊(u.barrier x.s.craving + delay - x.s.reserve) / (u.support : ℝ)⌋₊ + 1

theorem resistance_after_respite_iff (x : CoupledAgencyState c) (u : Care) (delay : ℝ≥0)
    (support : 0 < (u.support : ℝ)) (n : ℕ) :
    Enabled (x.afterRespite u n).s u (.resist delay) ↔ resistanceSteps x u delay ≤ n := by
  change u.barrier x.s.craving + (delay : ℝ) < x.s.reserve + n * (u.support : ℝ) ↔ _
  by_cases ready : u.barrier x.s.craving + delay < x.s.reserve
  · have extra : 0 ≤ (n : ℝ) * (u.support : ℝ) := mul_nonneg (Nat.cast_nonneg _) support.le
    simp [resistanceSteps, ready, ready.trans_le (le_add_of_nonneg_right extra)]
  · have gap := sub_nonneg.mpr (le_of_not_gt ready)
    simp only [resistanceSteps, ready, ↓reduceIte]
    rw [← Nat.lt_iff_add_one_le, Nat.floor_lt (div_nonneg gap support.le), div_lt_iff₀ support]
    constructor <;> intro h <;> linarith

def minimumAssistedSteps (x : CoupledAgencyState c) (course : RespiteCourse c) (delay : ℝ≥0) : ℕ :=
  max (minRespiteDuration course.basin (openness x)) (resistanceSteps x course.care delay)

def graceDecision (x : CoupledAgencyState c) (delay : ℝ≥0) : GraceDecision Bool Fact where
  assent := true
  refuse := false
  distinct := by decide
  effort a := if a then 0 else delay
  tolerance _ := 0
  reserve := ⟨x.s.reserve, x.s.reserve_nonneg⟩
  facts := x.d.facts
  material := x.d.material

def graceSituation (x : CoupledAgencyState c) : Situation Bool Fact where
  menu := Finset.univ
  bondage a := if a then 0 else ⟨x.s.craving, x.s.craving_nonneg⟩
  distortion := if c.ρ ≤ revisionShare x.alloc then 0 else 1
  disclosed := x.d.disclosed
  reprisals := {a | a = false ∧ Duress x.d}

/-- Care relieves bondage and the disclosure supplies the material truths.
The person's current revision share still determines distortion. -/
def offered (x : CoupledAgencyState c) (u : Care) (delay : ℝ≥0) : Situation Bool Fact :=
  let q := graceDecision x delay
  inform (applyCare (graceSituation x) u) ⟨q.factsᶜ, q.material ∩ q.facts, none⟩

/-- Authentic refusal requires both executable resistance at this delay and
enough reflection to appraise the decision. -/
theorem authentic_refusal_iff (x : CoupledAgencyState c) (u : Care) (delay : ℝ≥0) :
    false ∈ authentic (graceDecision x delay) (offered x u delay) ↔
      Enabled x.s u (.resist delay) ∧ c.ρ ≤ revisionShare x.alloc := by
  rw [authentic, Finset.mem_filter]
  change (false ∈ (Finset.univ : Finset Bool) ∧ Enabled x.s u (.resist delay) ∧
    (if c.ρ ≤ revisionShare x.alloc then 0 else 1 : ℝ≥0) ≤ 0) ↔ _
  by_cases clear : c.ρ ≤ revisionShare x.alloc <;> simp [clear]

theorem authentic_empty_of_revision_below (x : CoupledAgencyState c) (u : Care) (delay : ℝ≥0)
    (locked : revisionShare x.alloc < c.ρ) :
    authentic (graceDecision x delay) (offered x u delay) = ∅ := by
  apply Finset.eq_empty_of_forall_notMem
  intro a ha
  have tolerance := (Finset.mem_filter.mp ha).2.2
  change (if c.ρ ≤ revisionShare x.alloc then 0 else 1 : ℝ≥0) ≤ 0 at tolerance
  simp [locked.not_ge] at tolerance

theorem enabling_preserves_authorship (x : CoupledAgencyState c) (u : Care) (delay : ℝ≥0)
    (ready : Enabled x.s u (.resist delay)) (clear : c.ρ ≤ revisionShare x.alloc) :
    authentic (graceDecision x delay) (graceSituation x) ⊆
      authentic (graceDecision x delay) (offered x u delay) ∧
    openResponses (graceDecision x delay) (offered x u delay) ∧
    ((terms (graceDecision x delay) (offered x u delay) true).Free ↔ ¬ Duress x.d) := by
  have positive : 0 < x.s.reserve :=
    (add_nonneg (le_max_left ..) delay.property).trans_lt ready
  have understood : (offered x u delay).distortion = 0 := ite_eq_left clear
  have yes : true ∈ authentic (graceDecision x delay) (offered x u delay) := by
    rw [authentic, Finset.mem_filter]
    change true ∈ (Finset.univ : Finset Bool) ∧ u.barrier 0 + (0 : ℝ) < x.s.reserve ∧
      (offered x u delay).distortion ≤ 0
    simpa [Care.barrier, understood] using positive
  have both : openResponses (graceDecision x delay) (offered x u delay) :=
    ⟨yes, (authentic_refusal_iff ..).2 ⟨ready, clear⟩⟩
  refine ⟨?_, both, ?_⟩
  · intro a _
    cases a
    · exact both.2
    · exact both.1
  · rw [free_iff]
    constructor
    · intro free pressure
      exact free.2.2.2.2.2 ⟨rfl, pressure⟩
    · intro safe
      refine ⟨rfl, both, understood, ?_, fun _ hf => Or.inr hf, fun h => safe h.2⟩
      rintro fact (⟨_, retained⟩ | ⟨_, actual⟩)
      · exact Classical.byContradiction retained
      · exact actual

def responseAnswer (r : Response) : Answer := if r.Affirms then .consent else .withhold

/-- The exact combined minimum prices both an inclusive revision threshold and
a strict resistance threshold. For a clean underlying offer it also prices
accountability for the actual recorded reply. Earlier withdrawal can fail
either test. The response stream is supplied by the person. -/
theorem exact_two_threshold_assisted_recovery (x : CoupledAgencyState c) (course : RespiteCourse c)
    (delay : ℝ≥0) (answers : ℕ → Response)
    (exhausted : x.E - x.alloc.grant .threat ≤ x.s.craving)
    (locked : openness x < c.ρ) :
    let u := course.care
    let N := minimumAssistedSteps x course delay
    let stream := fun t => responseAnswer (answers t)
    (∀ d, ¬ Enabled x.s Care.unaided (.resist d)) ∧
    (∀ k actions, Feasible k x.s (unassisted actions) → ∀ d, Choice.resist d ∉ actions) ∧
    0 < N ∧
    (∀ n, ((∀ j, course.basin.theta ≤ respiteTrajectory course.basin (openness x) n (n + j)) ∧
      Enabled (x.afterRespite u n).s u (.resist delay)) ↔ N ≤ n) ∧
    (∀ n, ValidAccountableChoice (x.afterRespite u n) u (answers n) delay ↔
      ValidConsent (x.baseDecision.record (answers n)) ∧ N ≤ n) ∧
    (∀ n, false ∈ authentic (graceDecision (x.afterRespite u n) delay)
      (offered (x.afterRespite u n) u delay) ↔ N ≤ n) ∧
    ((respited N stream).answer = stream ∧ (∀ t, Lucid (respited N stream) t ↔ N ≤ t) ∧
      ∀ t, ValidConsent (x.baseDecision.record (answers t)) →
        (ValidAccountableChoice (x.afterRespite u t) u (answers t) delay ↔
          Lucid (respited N stream) t ∧ (respited N stream).answer t = .consent)) := by
  dsimp only
  let u := course.care
  let N := minimumAssistedSteps x course delay
  have temporal (n : ℕ) := minimum_finite_respite_duration_iff course.basin (x₀ := openness x)
    (mul_nonneg (sub_pos.mpr c.ρ_lt_one).le (x.alloc.nonneg .executiveReflection))
    (course.threshold_eq.symm ▸ locked) n
  have physical (n : ℕ) := resistance_after_respite_iff x u delay course.support_pos n
  have joint (n : ℕ) :
      ((∀ j, course.basin.theta ≤ respiteTrajectory course.basin (openness x) n (n + j)) ∧
      Enabled (x.afterRespite u n).s u (.resist delay)) ↔ N ≤ n := by
    exact ((temporal n).2.1.and (physical n)).trans max_le_iff.symm
  have gates (n : ℕ) :
      c.ρ ≤ revisionShare (x.afterRespite u n).alloc ∧ Enabled (x.afterRespite u n).s u (.resist delay) ↔
        N ≤ n := ((revision_after_respite_iff x course n).and (physical n)).trans max_le_iff.symm
  have accountable (n : ℕ) : ValidAccountableChoice (x.afterRespite u n) u (answers n) delay ↔
      ValidConsent (x.baseDecision.record (answers n)) ∧ N ≤ n := by
    rw [ValidAccountableChoice, CoupledAgencyState.valid_record_iff, and_assoc, gates]
    rfl
  let stream := fun t => responseAnswer (answers t)
  have will := respite_restores_authorship N stream
  have lucid (t : ℕ) : Lucid (respited N stream) t ↔ N ≤ t := by
    refine ⟨fun h => ?_, will.2.1.2.2.2.2.1 t⟩
    by_contra! early
    have unobstructed := h.1
    simp [respited, early] at unobstructed
  refine ⟨(no_resistance_iff x _).2 (by rwa [Care.unaided_barrier]),
    fun k actions can => (unaided_history_stays_exhausted k x.s actions (by rwa [x.reserve_eq]) can).2,
    lt_of_lt_of_le (temporal 0).1 (le_max_left ..), joint, accountable,
    fun n => (authentic_refusal_iff ..).trans (and_comm.trans (gates n)), will.2.1.1, lucid, ?_⟩
  intro t legal
  have assent : (respited N stream).answer t = .consent := ite_eq_left legal.free.assent
  rw [accountable, and_iff_right legal, lucid, and_iff_left assent]

def CoercionLosesFreedom (x : CoupledAgencyState c) (u : Care) (delay : ℝ≥0) : Prop :=
  let q := graceDecision x delay
  let s := offered x u delay
  let target : s.menu := ⟨true, Finset.mem_univ _⟩
  (authentic q (force s target) ⊂ authentic q s ∧ ∀ a, ¬ (terms q (force s target) a).Free) ∧
    ∀ m : DeceptiveMessage q, authentic q (deceive q s m) ⊂ authentic q s ∧
      ∀ a, ¬ (terms q (deceive q s m) a).Free

/-- Once both responses are executable, directing assent removes an authentic
refusal. This offer has zero tolerance for false assertions, so any positive
deceptive increment also crosses an actual option's tolerance. -/
theorem coercive_override_destroys_authentic_recovery (x : CoupledAgencyState c) (u : Care)
    (delay : ℝ≥0) (ready : Enabled x.s u (.resist delay)) (clear : c.ρ ≤ revisionShare x.alloc) :
    CoercionLosesFreedom x u delay := by
  let q := graceDecision x delay
  let s := offered x u delay
  let target : s.menu := ⟨true, Finset.mem_univ _⟩
  have both := (enabling_preserves_authorship x u delay ready clear).2.1
  have cut := override_restricts_menu q s target (Finset.mem_univ _) (Finset.mem_univ _)
  have forced : authentic q (force s target) ⊂ authentic q s :=
    ⟨fun a ha => ((forced_mem_iff q s target a).1 ha).2, fun back =>
      Bool.noConfusion (cut.2.1 false (back both.2))⟩
  refine ⟨⟨forced, cut.2.2.2⟩, fun m => ?_⟩
  obtain ⟨_, raised, _, loss, unfree⟩ := deception_effect q s m
  have crossed : q.tolerance false < (deceive q s m).distortion := bot_le.trans_lt raised
  exact ⟨loss.2 ⟨false, both.2, crossed⟩, unfree⟩

/-! ## A payable injury and two genuinely independent decisions -/

namespace Witness

/-- A recorded injury with three distinct people. Risk remains above clearance
through the fourth visit and falls below it at the fifth. -/
def incident : HarmEvent where
  id := 17
  perpetrator := 4
  victim := 9
  distinct := by decide
  level := 2
  injury := 3 / 2
  injury_pos := by norm_num
  exposure t := if t < 5 then 1 else 0
  limit := 1 / 2
  status t := if t = 0 then .active else .withdrawn
  evidence _ := .substantiated

theorem incident_risk_le_iff (t : ℕ) : incident.risk t ≤ incident.limit ↔ 5 ≤ t := by
  change (3 / 2 : ℝ) * ((if t < 5 then 1 else 0 : ℝ≥0) : ℝ) ≤ ((1 / 2 : ℝ≥0) : ℝ) ↔ 5 ≤ t
  by_cases early : t < 5
  · norm_num [early, early.not_ge]
  · norm_num [early, Nat.le_of_not_gt early]

/-- The actual offer is ordinary, understood, honestly disclosed and freely
declinable. Its one actual true fact also allows a concrete false assertion. -/
def dossier (h : HarmEvent) : AgencyCase Unit Bool Bool Unit where
  harm := h
  standing := (1, Set.univ)
  offer := {
    offerId := h.id
    purpose := .ordinary
    facts := {true}
    material := Set.univ
    exploitativeTerms := False
    person := { majority := 18, minimumAge := fun _ => 18, age := 25, canDecide := fun _ => True }
    response := affirmation
    disclosed := {true}
    understood := True
    exits := {false}
    usable := {false}
    reprisals := ∅
    threatened := False
    controls := ∅
    conditioned := ∅ }
  ρ := 1 / 2
  ρ_pos := by norm_num
  ρ_lt_one := by norm_num
  focus := ⟨1, by norm_num⟩

def start (h : HarmEvent) : CoupledAgencyState (dossier h) where
  E := 3
  budget_nonneg := by norm_num
  alloc := reflectionPlan 3 0 (by norm_num) (by norm_num)
  s := ⟨4, 0, by norm_num, by norm_num, (dossier h).standing⟩
  p := ⟨1 / 2, 3 / 2, by norm_num, by norm_num, by norm_num⟩
  pressure := false
  threat_eq := by norm_num [reflectionPlan, Environment.equilibrium]
  reserve_eq := by norm_num [reflectionPlan]
  reflection_eq := by norm_num [reflectionPlan]
  standing_eq := rfl

def care : Care := ⟨1 / 2, ⟨1 / 2, by norm_num⟩⟩

def course (h : HarmEvent) : RespiteCourse (dossier h) where
  care := care
  basin := ⟨1/2, 1/2, 1/2, 1/4, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num⟩
  threshold_eq := rfl
  lift_eq := by norm_num [dossier, care]

def after (h : HarmEvent) (n : ℕ) := (start h).afterRespite care n

theorem base_valid (h : HarmEvent) : ValidConsent ((start h).baseDecision.record affirmation) := by
  refine ⟨⟨by change 18 ≤ 25; decide, trivial⟩, ⟨⟨Or.inl rfl, rfl, rfl⟩, trivial, fun _ hx => hx,
    fun _ hx => hx.2, ⟨false, rfl, rfl⟩, Set.disjoint_empty _⟩, ?_, ?_, Set.empty_disjoint _⟩
  · rintro (wrong | wrong)
    · cases wrong
    · exact wrong
  · rintro (threat | pressure)
    · exact threat
    · cases pressure

theorem initial_lock (h : HarmEvent) :
    (start h).E - (dossier h).ρ / (1 - (dossier h).ρ) < (start h).p.equilibrium := by
  norm_num [start, dossier, Environment.equilibrium]

theorem initial_exhaustion (h : HarmEvent) :
    (start h).E - (start h).alloc.grant .threat ≤ (start h).s.craving := by
  change (3 : ℝ) - (3 - 0) ≤ 4
  norm_num

theorem initial_openness (h : HarmEvent) : openness (start h) < (dossier h).ρ := by
  change (1 - (1 / 2 : ℝ)) * 0 < 1 / 2
  norm_num

theorem visit_counts (h : HarmEvent) :
    minRespiteDuration (course h).basin (openness (start h)) = 2 ∧
    resistanceSteps (start h) care 0 = 4 ∧ minimumAssistedSteps (start h) (course h) 0 = 4 := by
  have revision : minRespiteDuration (course h).basin (openness (start h)) = 2 := by
    change ⌈((1 / 2 : ℝ) - (1 - 1 / 2) * 0) / (1 / 4)⌉₊ = 2
    norm_num
  have resistance : resistanceSteps (start h) care 0 = 4 := by
    norm_num [resistanceSteps, start, care, Care.barrier]
  exact ⟨revision, resistance, by rw [minimumAssistedSteps, revision]; change max 2 (resistanceSteps _ care 0) = 4; rw [resistance]; decide⟩

theorem choice_at_four (h : HarmEvent) : ValidAccountableChoice (after h 4) care affirmation 0 := by
  have recovery := exact_two_threshold_assisted_recovery (start h) (course h) 0
    (fun _ => affirmation) (initial_exhaustion h) (initial_openness h)
  exact (recovery.2.2.2.2.1 4).2 ⟨base_valid h, (visit_counts h).2.2.le⟩

theorem graded_capacity_at_four (h : HarmEvent) : culpabilityCapacity (after h 4) care = 1 / 2 := by
  have legal := (choice_at_four h).1
  simp only [culpabilityCapacity, legal, ↓reduceIte]
  change max 0 ((0 + (4 : ℕ) * ((1 / 2 : ℝ≥0) : ℝ)) -
    max 0 ((1 - (1 / 2 : ℝ)) * 4 - ((1 / 2 : ℝ≥0) : ℝ))) = 1 / 2
  norm_num

def falseMessage (h : HarmEvent) : DeceptiveMessage (graceDecision (after h 4) 0) where
  assertion := false
  falsehood := by change false ∉ ({true} : Set Bool); simp
  increment := 1
  positive := by norm_num

/-- Holding support fixed isolates the effect of trigger separation. With
half separation, physical surplus is the binding threshold. With full
separation, the first visit reopens resistance while revision needs two. -/
theorem either_recovery_threshold_can_bind (h : HarmEvent) :
    let x := start h
    let full : Care := { care with separation := ⟨1, by norm_num⟩ }
    let shelter : RespiteCourse (dossier h) := { course h with care := full }
    (minRespiteDuration (course h).basin (openness x) = 2 ∧ resistanceSteps x care 0 = 4) ∧
    (resistanceSteps x full 0 = 1 ∧ minimumAssistedSteps x shelter 0 = 2) ∧
    (Enabled (x.afterRespite full 1).s full (.resist 0) ∧
      ¬ ValidConsent ((x.afterRespite full 1).d.record affirmation) ∧
      authentic (graceDecision (x.afterRespite full 1) 0) (offered (x.afterRespite full 1) full 0) = ∅) ∧
    (ValidConsent ((after h 2).d.record affirmation) ∧ ¬ Enabled (after h 2).s care (.resist 0)) := by
  let x := start h
  let full : Care := { care with separation := ⟨1, by norm_num⟩ }
  let shelter : RespiteCourse (dossier h) := { course h with care := full }
  have duration : minRespiteDuration shelter.basin (openness x) = 2 := (visit_counts h).1
  have first : resistanceSteps x full 0 = 1 := by
    norm_num [resistanceSteps, x, full, start, care, Care.barrier]
  have minimum : minimumAssistedSteps x shelter 0 = 2 := by
    change max (minRespiteDuration shelter.basin (openness x)) (resistanceSteps x full 0) = 2
    rw [duration, first]
    decide
  have locked : revisionShare (x.afterRespite full 1).alloc < (dossier h).ρ := by
    apply lt_of_not_ge
    intro clear
    have enough := (revision_after_respite_iff x shelter 1).1 clear
    omega
  refine ⟨⟨(visit_counts h).1, (visit_counts h).2.1⟩, ⟨first, minimum⟩,
    ⟨(resistance_after_respite_iff x full 0 shelter.support_pos 1).2 first.le,
      fun valid => locked.not_ge valid.capacity.2.2, authentic_empty_of_revision_below _ _ _ locked⟩, ?_, ?_⟩
  · apply ((after h 2).valid_record_iff affirmation).2
    exact ⟨base_valid h, (revision_after_respite_iff x (course h) 2).2 (visit_counts h).1.le⟩
  · intro enabled
    have short := (resistance_after_respite_iff x care 0 (course h).support_pos 2).1 enabled
    have four : resistanceSteps x care 0 = 4 := (visit_counts h).2.1
    omega

theorem false_message_at_four (h : HarmEvent) :
    let y := after h 4
    let q := graceDecision y 0
    let s := offered y care 0
    authentic q (deceive q s (falseMessage h)) ⊂ authentic q s ∧
      ∀ a, ¬ (terms q (deceive q s (falseMessage h)) a).Free :=
  (coercive_override_destroys_authentic_recovery (after h 4) care 0
    (choice_at_four h).2 (choice_at_four h).1.capacity.2.2).2 (falseMessage h)

end Witness

/-- The same two states are reused across both payment destinations. The same
two destinations are reused across both states. Every cell delivers exactly
one injury-sized payment, including the two that miss the victim. -/
def FourCells (x y : CoupledAgencyState c) (u : Care) (r : Response) (delay : ℝ≥0) : Prop :=
  ∀ able repair : Bool, let state := if able then y else x
    let paid := c.harm.recipient (!repair)
    ((0 < culpabilityCapacity state u) ↔ able = true) ∧
    (culpabilityCapacity state u = 0 ↔ able = false) ∧
    (ValidAccountableChoice state u r delay ↔ able = true) ∧
    (c.harm.Repaired paid ↔ repair = true) ∧
    (UnitRedress c.harm.victim paid ↔ repair = true)

theorem four_cells_of_recovery (x y : CoupledAgencyState c) (u : Care) (r : Response) (delay : ℝ≥0)
    (zero : culpabilityCapacity x u = 0) (choice : ValidAccountableChoice y u r delay) :
    FourCells x y u r delay := by
  have noChoice := (capacity_zero_iff ..).1 zero r delay
  have pos := delay.property.trans_lt ((accountable_choice_iff ..).1 choice).2
  have credited : c.harm.Repaired c.harm.victim :=
    (c.harm.repaired_iff _).2 ((unit_redress_iff ..).2 rfl)
  have missed : ¬ c.harm.Repaired c.harm.bystander := c.harm.bystander_maximum.2.1
  intro able repair
  cases able <;> cases repair <;>
    simp [zero, noChoice, pos, pos.ne', choice, ← c.harm.repaired_iff, HarmEvent.recipient,
      credited, missed]

theorem constructive_four_cells (h : HarmEvent) :
    FourCells (Witness.start h) (Witness.after h 4) Witness.care affirmation 0 :=
  four_cells_of_recovery _ _ _ _ _
    (trauma_zero_boundary (Witness.start h) Witness.care (Witness.initial_lock h)).2.2
    (Witness.choice_at_four h)

/-- A scheduled delivery changes the balance of exactly its named recipient.
During recovery the original claim remains due until actual delivery. -/
structure Payment where
  tick : ℕ
  recipient : ℕ

def Payment.balance (pay : Payment) (h : HarmEvent) (t person : ℕ) : ℝ :=
  if pay.tick ≤ t then h.payout pay.recipient person else h.level

def Payment.Settles (pay : Payment) (h : HarmEvent) (t : ℕ) : Prop :=
  h.floor ≤ pay.balance h t h.victim

theorem settlement_iff (pay : Payment) (h : HarmEvent) (t : ℕ) :
    pay.Settles h t ↔ pay.tick ≤ t ∧ pay.recipient = h.victim := by
  by_cases arrived : pay.tick ≤ t
  · simp only [Payment.Settles, Payment.balance, arrived, ↓reduceIte, true_and]
    change h.Repaired pay.recipient ↔ _
    rw [h.repaired_iff, unit_redress_iff]
  · have gap : ¬ h.floor ≤ h.level := by
      change ¬ (h.level : ℝ) + h.injury ≤ h.level
      linarith [h.injury_pos]
    simp [Payment.Settles, Payment.balance, arrived, gap]

/-- Four voluntary visits add two reserve units. At the third visit reserve
equals the barrier and resistance still fails. At the fourth both replies
are live and a named payment repairs the victim. The report remains under
review and unsupervised access stays blocked at every one of these ticks. -/
theorem grace_plus_redress_joint_feasibility :
    let h := Witness.incident
    let x := Witness.start h
    let u := Witness.care
    let y := Witness.after h 4
    let pay : Payment := ⟨4, h.victim⟩
    let step := referenceRestriction 5
    minimumAssistedSteps x (Witness.course h) 0 = 4 ∧ culpabilityCapacity x u = 0 ∧
    (∀ k, Feasible k x.s (List.replicate 4 (u, Choice.respite)) ∧
      outcome k x.s (List.replicate 4 (u, Choice.respite)) = y.s) ∧
    (¬ Enabled (Witness.after h 3).s u (.resist 0)) ∧
    (y.s.reserve = 2 ∧ y.s.standing = x.s.standing ∧ culpabilityCapacity y u = 1 / 2 ∧
      ValidAccountableChoice y u affirmation 0) ∧
    (authentic (graceDecision y 0) (graceSituation y) ⊂ authentic (graceDecision y 0) (offered y u 0) ∧
      openResponses (graceDecision y 0) (offered y u 0) ∧
      (terms (graceDecision y 0) (offered y u 0) true).Free) ∧
    (StrengthenedSuite referenceProtocol step 5 ∧ h.Protected referenceProtocol step 5 ∧
      ∀ t ≤ 4, (step h.report t).restricted = true ∧
        ∀ f, .unsupervisedAccess ∉ referenceProtocol.grant f (h.cleared t)) ∧
    ((∀ t < 4, ¬ pay.Settles h t) ∧ pay.Settles h 4 ∧ pay.balance h 4 h.victim = h.floor) := by
  let h := Witness.incident
  let x := Witness.start h
  let y := Witness.after h 4
  let u := Witness.care
  let pay : Payment := ⟨4, h.victim⟩
  have suite := reference_satisfies_strengthened 5 (by decide)
  have safe := h.protected_of_suite suite
  have choice := Witness.choice_at_four h
  have grace := enabling_preserves_authorship y u 0 choice.2 choice.1.capacity.2.2
  have lost : false ∉ authentic (graceDecision y 0) (graceSituation y) := by
    intro mem
    have within := (Finset.mem_filter.mp mem).2.1
    change (4 : ℝ) + 0 < 0 + (4 : ℕ) * ((1 / 2 : ℝ≥0) : ℝ) at within
    norm_num at within
  have clean : ¬ Duress y.d := fun pressure => (duress_zero_boundary y u pressure).2.1 affirmation choice.1
  refine ⟨(Witness.visit_counts h).2.2, (trauma_zero_boundary x u (Witness.initial_lock h)).2.2,
    fun k => respite_visits k x.s u 4, ?_, ⟨?_, rfl, Witness.graded_capacity_at_four h, choice⟩,
    ⟨⟨grace.1, fun back => lost (back grace.2.1.2)⟩, grace.2.1, grace.2.2.2 clean⟩,
    ⟨suite, safe, fun t ht => ?_⟩,
    ⟨fun t ht settled => ht.not_ge ((settlement_iff pay h t).1 settled).1,
      (settlement_iff pay h 4).2 ⟨le_rfl, rfl⟩, ?_⟩⟩
  · intro can
    have short := (resistance_after_respite_iff x u 0 (Witness.course h).support_pos 3).1 can
    have four : resistanceSteps x u 0 = 4 := (Witness.visit_counts h).2.1
    omega
  · change (0 : ℝ) + (4 : ℕ) * ((1 / 2 : ℝ≥0) : ℝ) = 2
    norm_num
  · have early : t < 5 := by omega
    have intake : ((referenceRestriction 5) h.report t).restricted = true := by
      change decide (_ ∧ _ ∧ _) = true
      apply decide_eq_true
      refine ⟨Finset.singleton_nonempty _, early, ?_⟩
      rintro seen
      obtain ⟨_, _, eq⟩ := Finset.mem_image.mp seen
      cases eq
    exact ⟨intake, fun f access => early.not_ge ((Witness.incident_risk_le_iff t).1 ((safe.access f t).1 access))⟩
  · simp [Payment.balance, HarmEvent.payout, HarmEvent.floor]

/-- Pressure alone keeps the physical delay menu fixed and removes every
authorized choice, including an executable affirmative choice before pressure. -/
theorem pressure_alone_erases_capacity (x : CoupledAgencyState c) (u : Care)
    (live : 0 < culpabilityCapacity x u) :
    let y : CoupledAgencyState c := { x with pressure := true }
    (∀ delay, Enabled y.s u (.resist delay) ↔ Enabled x.s u (.resist delay)) ∧
    (∀ r, ¬ ValidConsent (y.d.record r)) ∧
    culpabilityCapacity y u = 0 ∧ culpabilityCapacity y u < culpabilityCapacity x u := by
  let y : CoupledAgencyState c := { x with pressure := true }
  have pressure : Duress y.d := Or.inl (Or.inr rfl)
  have barred := duress_zero_boundary y u pressure
  exact ⟨fun _ => Iff.rfl, barred.2.1, barred.2.2, by rw [barred.2.2]; exact live⟩

/-- At each of the two measured capacities a rule depending only on that
capacity must disagree with a compliant grant. A rule granting unsupervised
access fails at the high-risk tick. A rule withholding it fails at tick five. -/
theorem no_culpability_only_access_rule {p step deadline} (suite : StrengthenedSuite p step deadline)
    (f : Forgiveness) (decideAccess : ℝ → Finset Privilege) (recovered : Bool) :
    let h := Witness.incident
    let state := if recovered then Witness.after h 4 else Witness.start h
    let cap : ℝ := if recovered then 1 / 2 else 0
    let early := if recovered then 4 else 0
    culpabilityCapacity state Witness.care = cap ∧
    ((h.limit : ℝ) < h.risk early ∧ p.grant f (h.cleared early) = ∅) ∧
    (h.risk 5 ≤ h.limit ∧ p.grant f (h.cleared 5) = {.unsupervisedAccess}) ∧
    ∃ t ∈ ({early, 5} : Finset ℕ),
      decideAccess (culpabilityCapacity state Witness.care) ≠ p.grant f (h.cleared t) := by
  let h := Witness.incident
  let state := if recovered then Witness.after h 4 else Witness.start h
  let cap : ℝ := if recovered then 1 / 2 else 0
  let early := if recovered then 4 else 0
  have capacity : culpabilityCapacity state Witness.care = cap := by
    cases recovered
    · exact (trauma_zero_boundary (Witness.start h) Witness.care (Witness.initial_lock h)).2.2
    · exact Witness.graded_capacity_at_four h
  have before : early < 5 := by cases recovered <;> decide
  have high : (h.limit : ℝ) < h.risk early :=
    lt_of_not_ge fun safe => before.not_ge ((Witness.incident_risk_le_iff early).1 safe)
  have low : h.risk 5 ≤ h.limit := (Witness.incident_risk_le_iff 5).2 le_rfl
  have blocked : p.grant f (h.cleared early) = ∅ := by
    rw [suite.grant_eq_cleared, HarmEvent.cleared, ite_eq_right high.not_ge]
  have cleared : p.grant f (h.cleared 5) = {.unsupervisedAccess} := by
    rw [suite.grant_eq_cleared, HarmEvent.cleared, ite_eq_left low]
  refine ⟨capacity, ⟨high, blocked⟩, ⟨low, cleared⟩, ?_⟩
  rw [capacity]
  by_cases grants : .unsupervisedAccess ∈ decideAccess cap
  · refine ⟨early, Finset.mem_insert_self .., fun eq => ?_⟩
    exact Finset.notMem_empty _ (eq.trans blocked ▸ grants)
  · refine ⟨5, by simp, fun eq => grants ?_⟩
    rw [eq, cleared]
    exact Finset.mem_singleton_self _

/-! ## Six proof-linked constraint transfers -/

private def transfer (suffix : String) (source target : CanonicalNode) (law result : Lean.Name)
    (kind : TransferKind) (excluded effect permitted regime : String) : ConstraintTransfer where
  bridgeId := "XFER.W8CTAG." ++ suffix
  sourceNode := source
  targetNode := target
  sourceLawName := law.toString
  targetConsequenceName := result.toString
  kind := kind
  eliminates := [excluded]
  pricesOrShapes := effect
  leavesOpen := permitted
  regime := regime

def wave8CulpabilityTraumaGraceTransfers : List ConstraintTransfer :=
  [ transfer "EROSION" .r4_regulatoryTarget .r8_moralObligation
      ``DDF.CorruptionAndFormation.AddictionCompulsionAndAgencyErosion.Care.barrier_mono
      ``monotone_culpability_erosion .shapes
      "Increasing attributable delay capacity by increasing impairment alone."
      "A larger barrier and a smaller reserve order the executable delays and the consent-gated capacity."
      "Equal physical menus under a purely legal threat."
      "One incident, reflection policy and care offer, with a nonincreasing executive budget."
  , transfer "LOCK" .r4_regulatoryTarget .r8_moralObligation
      ``DDF.UnifiedReality.MindBioAndFormation.ImmunologyTraumaConsentSafeguarding.threat_lock_voids_every_response
      ``trauma_zero_boundary .forbids
      "Recovering authorization by changing the outward response above the threat threshold."
      "A lock above the sharp residual bound rules out every accountable delay."
      "An attainable revision share at equality."
      "Finite attention and an incident-specific legal record."
  , transfer "REDRESS" .r7_consciousWelfare .r8_moralObligation
      ``DDF.FrontierDiscovery.HallMarriageNonFungibleAllocationBoundary.bystander_is_unrepaired_maximum
      ``constructive_four_cells .leavesOpen
      "Discharging a victim's claim by directing the same payment elsewhere."
      "At zero and positive capacity, only the victim's transfer reaches the repair floor."
      "Concrete restitution at zero culpability."
      "One positive injury, two capacity states and two named transfer destinations."
  , transfer "ACCESS" .r7_consciousWelfare .r8_moralObligation
      ``DDF.Meta.SafeguardingFormalVerificationSuite.StrengthenedSuite.grant_eq_cleared
      ``no_culpability_only_access_rule .forbids
      "Computing safeguarding access from culpability capacity alone."
      "At each measured capacity the protocol blocks access at high risk and grants it at low risk."
      "Risk-based clearance under either forgiveness response."
      "The same incident at zero and one-half capacity, before clearance and at tick five."
  , transfer "DURATION" .r4_regulatoryTarget .r5_developmentalEndpoint
      ``DDF.UnifiedReality.MetaphysicsAndTheology.RespiteLamentAndHorrorCorridor.minimum_finite_respite_duration_iff
      ``exact_two_threshold_assisted_recovery .prices
      "Counting a visit at equality as a positive executive surplus."
      "The larger of the revision and resistance minima is necessary and sufficient."
      "Either recorded reply after sufficient voluntary respite."
      "Positive exogenous lift calibrated to reflection and actual care support."
  , transfer "AUTHORSHIP" .r5_developmentalEndpoint .r8_moralObligation
      ``DDF.Theology.GraceFreedomAndNonCoercivePersuasion.override_restricts_menu
      ``coercive_override_destroys_authentic_recovery .forbids
      "Reading an imposed response as a free agreement."
      "Forcing assent removes an executable refusal from this person's assisted menu."
      "A truthful supported offer with both replies available."
      "Executable resistance at the specified delay and a revision share at or above threshold."
  ]

theorem wave8CulpabilityTraumaGraceTransfers_verified :
    wave8CulpabilityTraumaGraceTransfers.length = 6 ∧
    (wave8CulpabilityTraumaGraceTransfers.map ConstraintTransfer.bridgeId).Nodup ∧
    (∀ t ∈ wave8CulpabilityTraumaGraceTransfers, ∃ suffix : String,
      t.bridgeId = "XFER.W8CTAG." ++ suffix) ∧
    ∀ k : TransferKind, (wave8CulpabilityTraumaGraceTransfers.map ConstraintTransfer.kind).contains k := by
  refine ⟨rfl, by decide, ?_, ?_⟩
  · intro t ht
    simp only [wave8CulpabilityTraumaGraceTransfers, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨_, rfl⟩
  · intro k
    cases k <;> decide

/-- The whole account is indexed by one case, one response stream and one care
course. Each outcome is tested at the first jointly sufficient visit. -/
theorem wave8_culpability_trauma_addiction_grace_master (x : CoupledAgencyState c)
    (course : RespiteCourse c) (delay : ℝ≥0) (answers : ℕ → Response)
    {p step deadline} (suite : StrengthenedSuite p step deadline)
    (lock : x.E - c.ρ / (1 - c.ρ) < x.p.equilibrium)
    (exhausted : x.E - x.alloc.grant .threat ≤ x.s.craving)
    (legal : ValidConsent (x.baseDecision.record (answers (minimumAssistedSteps x course delay)))) :
    let N := minimumAssistedSteps x course delay
    let u := course.care
    let y := x.afterRespite u N
    let pay : Payment := ⟨N, c.harm.victim⟩
    let stream := fun t => responseAnswer (answers t)
    (∀ z : CoupledAgencyState c, z.E ≤ y.E → y.p.equilibrium ≤ z.p.equilibrium →
      y.s.craving ≤ z.s.craving → (y.d.threatened → z.d.threatened) →
      {d : ℝ≥0 | Enabled z.s u (.resist d)} ⊆ {d | Enabled y.s u (.resist d)} ∧
        culpabilityCapacity z u ≤ culpabilityCapacity y u) ∧
    (culpabilityCapacity x u = 0 ∧ (∀ r, ¬ ValidConsent (x.d.record r)) ∧
      ∀ d, ¬ Enabled x.s Care.unaided (.resist d)) ∧
    (0 < N ∧ (∀ n, ((∀ j, course.basin.theta ≤ respiteTrajectory course.basin (openness x) n (n + j)) ∧
      Enabled (x.afterRespite u n).s u (.resist delay)) ↔ N ≤ n) ∧
      ∀ n, false ∈ authentic (graceDecision (x.afterRespite u n) delay)
        (offered (x.afterRespite u n) u delay) ↔ N ≤ n) ∧
    (∀ k, Feasible k x.s (List.replicate N (u, Choice.respite)) ∧
      outcome k x.s (List.replicate N (u, Choice.respite)) = y.s) ∧
    (ValidAccountableChoice y u (answers N) delay ∧ openResponses (graceDecision y delay) (offered y u delay) ∧
      (respited N stream).answer = stream ∧ (∀ t, Lucid (respited N stream) t ↔ N ≤ t) ∧
      ∀ t, ValidConsent (x.baseDecision.record (answers t)) →
        (ValidAccountableChoice (x.afterRespite u t) u (answers t) delay ↔
          Lucid (respited N stream) t ∧ (respited N stream).answer t = .consent)) ∧
    (CoercionLosesFreedom y u delay ∧
      let pressed : CoupledAgencyState c := { y with pressure := true }
      (∀ r, ¬ ValidConsent (pressed.d.record r)) ∧
        culpabilityCapacity pressed u = 0 ∧ culpabilityCapacity pressed u < culpabilityCapacity y u) ∧
    FourCells x y u (answers N) delay ∧
    (Maximizes Finset.univ c.harm.welfare true ∧ ¬ c.harm.Repaired (c.harm.recipient true) ∧
      c.harm.floor - c.harm.payout (c.harm.recipient true) c.harm.victim = c.harm.injury) ∧
    (∀ t, pay.Settles c.harm t ↔ N ≤ t) ∧ c.harm.Protected p step deadline := by
  dsimp only
  let N := minimumAssistedSteps x course delay
  let u := course.care
  let y := x.afterRespite u N
  obtain ⟨zero, _, _, _, redress, protection⟩ :=
    culpability_injury_safeguarding_tri_separation x u (Or.inl lock) suite
  have locked : openness x < c.ρ := lt_of_not_ge fun enough =>
    (threat_lock_sharp_iff x).2 lock ⟨x.alloc, x.threat_eq.ge, (revision_iff_openness x).2 enough⟩
  obtain ⟨unaided, _, first, duration, accountable, refusal, authorship⟩ :=
    exact_two_threshold_assisted_recovery x course delay answers exhausted locked
  have choice : ValidAccountableChoice y u (answers N) delay :=
    (accountable N).2 ⟨legal, le_rfl⟩
  have clear : c.ρ ≤ revisionShare y.alloc := choice.1.capacity.2.2
  have press := pressure_alone_erases_capacity y u
    (delay.property.trans_lt ((accountable_choice_iff ..).1 choice).2)
  refine ⟨fun z budget threat craving pressure => ?_,
    ⟨zero, (trauma_zero_boundary x u lock).2.1, unaided⟩,
    ⟨first, duration, refusal⟩, fun k => respite_visits k x.s u N,
    ⟨choice, (enabling_preserves_authorship y u delay choice.2 clear).2.1, authorship⟩,
    ⟨coercive_override_destroys_authentic_recovery y u delay choice.2 clear, press.2⟩,
    four_cells_of_recovery x y u _ delay zero choice, redress, fun t => ?_, protection⟩
  · have erosion := monotone_culpability_erosion y z u budget threat craving pressure
    exact ⟨erosion.1, erosion.2.2⟩
  · exact (settlement_iff ⟨N, c.harm.victim⟩ c.harm t).trans (and_iff_left rfl)

#ddf_witness wave8_culpability_trauma_addiction_grace_master :
    let h := Witness.incident
    let x := Witness.start h
    let y := Witness.after h 4
    let u := Witness.care
    {d : ℝ≥0 | Enabled x.s u (.resist d)} ⊂ {d | Enabled y.s u (.resist d)} ∧
    culpabilityCapacity x u < culpabilityCapacity y u ∧
    (∀ n, false ∈ authentic (graceDecision (x.afterRespite u n) 0)
      (offered (x.afterRespite u n) u 0) ↔ 4 ≤ n) ∧
    h.Protected referenceProtocol (referenceRestriction 5) 5 := by
  let h := Witness.incident
  let x := Witness.start h
  let y := Witness.after h 4
  have master := wave8_culpability_trauma_addiction_grace_master x (Witness.course h) 0
    (fun _ => affirmation) (reference_satisfies_strengthened 5 (by decide))
    (Witness.initial_lock h) (Witness.initial_exhaustion h) (Witness.base_valid h)
  dsimp only at master ⊢
  rw [(Witness.visit_counts h).2.2] at master
  obtain ⟨erosion, initial, ⟨_, _, refusal⟩, _, recovery, _, _, _, _, protection⟩ := master
  have budget : x.E ≤ y.E := by
    change (3 : ℝ) ≤ 3 + (4 : ℕ) * ((1 / 2 : ℝ≥0) : ℝ)
    norm_num
  have ordered := erosion x budget le_rfl le_rfl id
  have blocked : ¬ Enabled x.s Witness.care (.resist 0) := by
    norm_num [x, Witness.start, Witness.care, Enabled, Care.barrier]
  refine ⟨⟨ordered.1, fun back => blocked (@back 0 recovery.1.2)⟩, ?_, refusal, protection⟩
  calc
    culpabilityCapacity x Witness.care = 0 := initial.1
    _ < (1 / 2 : ℝ) := by norm_num
    _ = culpabilityCapacity y Witness.care := (Witness.graded_capacity_at_four h).symm

end

open DDF.Meta.KernelHygieneAndVacuityAudit in
#ddf_audit_frontier_module {
  label := "Culpability, Trauma, Addiction, and Restorative Grace"
  master := some ``wave8_culpability_trauma_addiction_grace_master
  auditNonVacuous := true
  checkAllLocalStructures := true
  transfers := AuditTransfer.ofList wave8CulpabilityTraumaGraceTransfers
  reachabilityMode := .transitiveDdfThmPruned
  requireAllFourKinds := true
  expectedTransferCount := some 6
}

end DDF.UnifiedReality.MindBioAndFormation.CulpabilityTraumaAddictionGrace
