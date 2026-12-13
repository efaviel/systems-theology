import DDF.Reality.JusticeRedressAndFinality
import DDF.Reality.GoodPrivationAndSuffering
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Redemption, healing and consummation

A single incident fixes the parties, the injury and the public verdict. A dated
care visit draws on independent stock and any units supplied by the offender.
A signed decision counts once at its own epoch. Comparing witnessed behavior
before and after that decision supplies separate evidence for reconciliation.
Community oversight has its own witnesses, appeal procedure and office decision.
-/

namespace DDF.CorruptionAndFormation.RedemptionHealingAndConsummation

open DDF.Foundations.AgencyChoiceAndIncentives (Agreement)
open DDF.Reality.JusticeRedressAndFinality
open DDF.Reality.GoodPrivationAndSuffering (WelfareHistory SubsequentRestoration IndividualRedress)
open Filter
open scoped Classical Topology NNReal

noncomputable section

variable {P E G A : Type*}

/-- The baseline and acute readings use the same units as the recorded deprivation. -/
structure Crisis (P E G A : Type*) where
  loss : VictimLoss P E G A
  distinct : loss.wrong.victim ≠ loss.wrong.offender
  community : Finset P
  hazardous : Finset ℕ
  verdict : Verdict P E
  baseline : P → ℝ
  acute : P → ℝ
  measured : baseline loss.wrong.victim - acute loss.wrong.victim = loss.required

structure Contact where
  routes : Finset ℕ
  access : Bool
  meeting : Bool
  consent : Bool
  affection : Bool
  safeMeeting : Bool

/-- Cut the dangerous channels and suspend direct access and meetings. -/
def Contact.protect (b : Contact) (hazards : Finset ℕ) : Contact :=
  { b with routes := b.routes \ hazards, access := false, meeting := false }

def Contact.Protected (b : Contact) (hazards : Finset ℕ) : Prop :=
  Disjoint b.routes hazards ∧ b.access = false ∧ b.meeting = false

theorem protection_cuts_exactly_hazardous_routes (b : Contact) (hazards : Finset ℕ) :
    (b.protect hazards).Protected hazards ∧
    (∀ k ∈ b.routes, k ∈ (b.protect hazards).routes ↔ k ∉ hazards) ∧
    (b.protect hazards).consent = b.consent := by
  refine ⟨⟨Finset.disjoint_left.mpr (fun _ hm => (Finset.mem_sdiff.mp hm).2), rfl, rfl⟩,
    fun k hk => ?_, rfl⟩
  simp [Contact.protect, hk]

structure Care (P E G A : Type*) where
  deliveries : List (Redress P E G A Unit)
  reading : P → ℝ
  posted : Finset (RemedyClaim P E G A Unit × ℕ × ℕ) := ∅

/-- Record a shipment and a contemporaneous reading from its actual recipient. -/
def Care.receive (k : Care P E G A) (r : Redress P E G A Unit) (reading : ℝ) : Care P E G A :=
  { k with deliveries := r :: k.deliveries, reading := Function.update k.reading r.deliveredTo reading }

structure Answer (P E : Type*) where
  signer : P
  date : ℕ
  terms : Agreement (Wrongdoing P E) Unit

variable (c : Crisis P E G A)

def Answer.Valid (a : Answer P E) : Prop :=
  a.signer = c.loss.wrong.offender ∧ TruthfulCondemnation c.verdict c.loss.wrong ∧
  c.loss.wrong ∈ a.terms.material ∧ c.loss.wrong ∈ a.terms.disclosed ∧ a.terms.Free

/-- A witness counts breaches of the same boundary over a fixed exposure window. -/
structure ConductReading (P E : Type*) where
  incident : Wrongdoing P E
  witness : P
  opportunities : ℕ
  breaches : Fin (opportunities + 1)

structure ResponseEpoch (P E : Type*) where
  submission : Option (Answer P E)
  readings : List (ConductReading P E)

/-- The position in the ledger supplies the receipt date independently of the signature. -/
def ResponseEpoch.Accepted (e : ResponseEpoch P E) (t : ℕ) : Prop :=
  ∃ a, e.submission = some a ∧ a.date = t ∧ a.Valid c

structure Formation (P E : Type*) where
  history : List (ResponseEpoch P E)
  burden : ℝ≥0

def Formation.lastAnswer (f : Formation P E) : Option (Answer P E) :=
  f.history.head?.bind ResponseEpoch.submission

/-- Each opportunity consumes one slot, including silence, refusal and replay.
A signature receives credit only in its own slot. History is stored newest first. -/
def Formation.record (f : Formation P E) (e : ResponseEpoch P E) : Formation P E :=
  ⟨e :: f.history, if e.Accepted c f.history.length then f.burden / 2 else f.burden⟩

def Formation.respond (f : Formation P E) (a : Answer P E) : Formation P E :=
  f.record c ⟨some a, []⟩

@[simp] theorem recorded_burden (f : Formation P E) (a : Answer P E) (obs : List (ConductReading P E)) :
    (f.record c ⟨some a, obs⟩).burden =
      if a.date = f.history.length ∧ a.Valid c then f.burden / 2 else f.burden := by
  simp [Formation.record, ResponseEpoch.Accepted]

theorem threat_blocks_transformation (f : Formation P E) (a : Answer P E)
    (offered : () ∈ a.terms.exits) (threatened : () ∈ a.terms.reprisals) :
    (f.respond c a).burden = f.burden ∧ ¬ a.Valid c := by
  have invalid : ¬ a.Valid c := fun h =>
    Agreement.not_free_of_reprisal offered threatened h.2.2.2.2
  exact ⟨by simp [Formation.respond, invalid], invalid⟩

theorem consumed_signature_cannot_reduce_burden_again (f : Formation P E) (a : Answer P E)
    (used : a.date < f.history.length) :
    (f.respond c a).burden = f.burden := by
  simp [Formation.respond, Nat.ne_of_lt used]

/-- The two counts concern the same incident, independent witness and exposure.
The follow-up must occupy a later ledger slot than the accepted commitment. -/
def Formation.WitnessedChange (f : Formation P E) : Prop :=
  ∃ before signed later : ℕ, before ≤ signed ∧ signed < later ∧
    ∃ b s l : ResponseEpoch P E,
      f.history.reverse[before]? = some b ∧ f.history.reverse[signed]? = some s ∧
      f.history.reverse[later]? = some l ∧ s.Accepted c signed ∧
      ∃ x ∈ b.readings, ∃ y ∈ l.readings,
        x.incident = c.loss.wrong ∧ y.incident = x.incident ∧
        x.witness ≠ c.loss.wrong.offender ∧ y.witness = x.witness ∧
        y.opportunities = x.opportunities ∧ y.breaches.val < x.breaches.val

theorem no_change_without_observations (f : Formation P E)
    (unobserved : ∀ e ∈ f.history, e.readings = []) : ¬ f.WitnessedChange c := by
  rintro ⟨_, _, later, _, _, _, _, l, _, _, hl, _, _, _, y, hy, _⟩
  have member : l ∈ f.history.reverse := List.mem_of_getElem? hl
  rw [unobserved l (List.mem_reverse.mp member)] at hy
  exact List.not_mem_nil hy

structure Review (P : Type*) where
  signers : Finset P
  appellants : Finset P
  qualified : Finset P

/-- Count community signers after excluding both parties to the incident. -/
def Review.panel (r : Review P) : Finset P :=
  ((r.signers ∩ c.community).erase c.loss.wrong.victim).erase c.loss.wrong.offender

def Review.Accountable (r : Review P) : Prop :=
  1 < (r.panel c).card ∧ c.loss.wrong.victim ∈ r.appellants

def Review.Eligible (r : Review P) : Prop :=
  r.Accountable c ∧ c.loss.wrong.offender ∈ r.qualified

theorem accountable_review_has_independent_witnesses (r : Review P) (h : r.Accountable c) :
    ∃ i j : P, i ≠ j ∧ ∀ p ∈ ({i, j} : Finset P),
      p ∈ c.community ∧ p ∈ r.signers ∧ p ≠ c.loss.wrong.victim ∧ p ≠ c.loss.wrong.offender := by
  obtain ⟨i, hi, j, hj, distinct⟩ := Finset.one_lt_card.mp h.1
  refine ⟨i, j, distinct, fun p hp => ?_⟩
  have member : p ∈ r.panel c := by
    rcases Finset.mem_insert.mp hp with rfl | h
    · exact hi
    · exact Finset.mem_singleton.mp h ▸ hj
  simp only [Review.panel, Finset.mem_erase, Finset.mem_inter] at member
  exact ⟨member.2.2.2, member.2.2.1, member.2.1, member.1⟩

structure Institution (P : Type*) where
  report : Review P
  entrusted : Bool

/-- Publish a ruling after testing the evidence and the appeal procedure. -/
def Institution.renew (r : Review P) : Institution P :=
  ⟨r, decide (r.Eligible c)⟩

def Institution.Renewed (i : Institution P) : Prop :=
  i.report.Accountable c ∧ (i.entrusted = true ↔ i.report.Eligible c)

theorem review_can_withdraw_office (r : Review P) (h : r.Accountable c)
    (unfit : c.loss.wrong.offender ∉ r.qualified) :
    (Institution.renew c r).Renewed c ∧ (Institution.renew c r).entrusted = false := by
  have denied : ¬ r.Eligible c := fun e => unfit e.2
  exact ⟨⟨h, by simp [Institution.renew]⟩, by simp [Institution.renew, denied]⟩

structure State (c : Crisis P E G A) where
  contact : Contact
  seeksVengeance : Bool
  care : Care P E G A
  formation : Formation P E
  institution : Institution P

variable {c}

def State.welfare (s : State c) : WelfareHistory P := ⟨c.baseline, c.acute, s.care.reading⟩

def State.Healed (s : State c) : Prop :=
  (∃ r ∈ s.care.deliveries, EffectiveRedress c.verdict c.loss r) ∧
    SubsequentRestoration s.welfare c.loss.wrong.victim

/-- On the fixed injury, actual recovery at review has a sharp threshold. -/
theorem healed_iff_delivery_and_baseline (s : State c) :
    s.Healed ↔ (∃ r ∈ s.care.deliveries, EffectiveRedress c.verdict c.loss r) ∧
      c.baseline c.loss.wrong.victim ≤ s.care.reading c.loss.wrong.victim := by
  have positive : (0 : ℝ) < c.loss.required := by exact_mod_cast c.loss.nonzero
  have loss : 0 < s.welfare.loss c.loss.wrong.victim := by
    simpa [WelfareHistory.loss, State.welfare, c.measured, max_eq_right positive.le] using positive
  exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, loss, h.2⟩⟩

def State.Transformed (start s : State c) : Prop :=
  (∃ e rest, s.formation.history = e :: rest ∧ e.Accepted c rest.length) ∧
    s.formation.burden < start.formation.burden

/-- Project the incident onto the case-indexed relational evidence. Trust here
concerns the review of this case. Actual access and meeting have separate entries. -/
def State.response (s : State c) : RelationalResponse c.loss.wrong where
  seeksVengeance := s.seeksVengeance
  evidence :=
    { verdict := c.verdict
      consent := {w | w = c.loss.wrong ∧ s.contact.consent = true}
      changedConduct := {w | w = c.loss.wrong ∧ s.formation.WitnessedChange c}
      freeAffection := {w | w = c.loss.wrong ∧ s.contact.affection = true}
      safeContact := {w | w = c.loss.wrong ∧ s.contact.safeMeeting = true}
      actualContact := {w | w = c.loss.wrong ∧ s.contact.meeting = true}
      access := {w | w = c.loss.wrong ∧ s.contact.access = true}
      trust := {w | w = c.loss.wrong ∧ s.institution.report.Accountable c}
      office := {w | w = c.loss.wrong ∧ s.institution.entrusted = true} }

def State.Pardoned (s : State c) : Prop :=
  Forgiveness s.response ∧ TruthfulCondemnation s.response.evidence.verdict c.loss.wrong

theorem protected_distance_excludes_reconciliation (s : State c)
    (safe : s.contact.Protected c.hazardous) : ¬ SafeReconciliation s.response := by
  intro together
  have actual := together.2.2.2.2.2.2
  have meeting : s.contact.meeting = true := actual.2
  simp [safe.2.2] at meeting

theorem reconciliation_requires_witnessed_change (s : State c)
    (reconciled : SafeReconciliation s.response) : s.formation.WitnessedChange c :=
  reconciled.2.2.2.1.2

inductive Work
  | safety | pardon | healing | repentance | renewal
  deriving DecidableEq, Repr

def Work.Holds (start s : State c) : Work → Prop
  | .safety => s.contact.Protected c.hazardous
  | .pardon => s.Pardoned
  | .healing => s.Healed
  | .repentance => start.Transformed s
  | .renewal => s.institution.Renewed c

/-- A care team can use its own stock and any contribution actually made at the visit. -/
structure CareVisit (P E G A : Type*) where
  date : ℕ
  shipment : Redress P E G A Unit
  serial : ℕ
  parcelId : ℕ
  reserve : ℕ
  uptake : ℕ
  present : P → ℕ → Prop

def CareVisit.claim (v : CareVisit P E G A) (c : Crisis P E G A) : RemedyClaim P E G A Unit :=
  ⟨c.loss.wrong.victim, c.loss, (), v.serial⟩

/-- The date and parcel identifier distinguish instalments for the same claim. -/
def CareVisit.receiptKey (v : CareVisit P E G A) (c : Crisis P E G A) :=
  (v.claim c, v.date, v.parcelId)

def CareVisit.Dispatches (v : CareVisit P E G A) (contribution : ℕ) : Prop :=
  v.present v.shipment.deliveredTo v.date ∧ v.shipment.quantity ≤ v.reserve + contribution

/-- Only usable units credited to this issuance enter the gain in functioning. -/
def CareVisit.gain (v : CareVisit P E G A) (c : Crisis P E G A) : ℕ :=
  if v.shipment.deliveredTo = c.loss.wrong.victim ∧ v.shipment.good = c.loss.deprivedGood ∧
      v.shipment.canUse c.loss.wrong.victim c.loss.deprivedGood then
    min v.uptake (v.shipment.credit (v.claim c))
  else 0

def CareVisit.apply (v : CareVisit P E G A) (c : Crisis P E G A) (k : Care P E G A)
    (contribution : ℕ) : Care P E G A :=
  if v.Dispatches contribution ∧ v.receiptKey c ∉ k.posted then
    { k.receive v.shipment (k.reading v.shipment.deliveredTo + v.gain c) with
      posted := insert (v.receiptKey c) k.posted }
  else k

theorem processing_same_visit_twice (v : CareVisit P E G A) (k : Care P E G A) (units : ℕ) :
    v.apply c (v.apply c k units) units = v.apply c k units := by
  by_cases h : v.Dispatches units ∧ v.receiptKey c ∉ k.posted <;> simp [CareVisit.apply, h]

structure OffenderAction (P E : Type*) where
  submission : Option (Answer P E)
  contribution : ℕ

/-- The same dated offender history supplies decisions and any stock the offender contributes. -/
structure Intervention (c : Crisis P E G A) where
  visit : CareVisit P E G A
  actions : ℕ → OffenderAction P E
  observations : ℕ → List (ConductReading P E)
  review : Review P

def Intervention.epoch (i : Intervention c) (t : ℕ) : ResponseEpoch P E :=
  ⟨(i.actions t).submission, i.observations t⟩

def Intervention.schedule (i : Intervention c) : DeliverySchedule P E G A Unit :=
  ⟨c.verdict, fun t => if t = i.visit.date ∧ i.visit.Dispatches (i.actions t).contribution
    then [i.visit.shipment] else []⟩

def Intervention.step (i : Intervention c) (s : State c) : Work → State c
  | .safety => { s with contact := s.contact.protect c.hazardous }
  | .pardon => { s with seeksVengeance := s.response.forgive.seeksVengeance }
  | .healing => { s with care := i.visit.apply c s.care (i.actions i.visit.date).contribution }
  | .repentance => { s with formation := s.formation.record c (i.epoch s.formation.history.length) }
  | .renewal => { s with institution := Institution.renew c i.review }

/-- Distinct operations commute, even for interventions with different evidence.
The latest reading or latest answer can matter when the same operation is repeated. -/
theorem distinct_steps_commute (i j : Intervention c) (s : State c) {u v : Work} (h : u ≠ v) :
    j.step (i.step s u) v = i.step (j.step s v) u := by
  cases u <;> cases v <;> first | rfl | exact (h rfl).elim

def course (i : Intervention c) (s : State c) (actions : List Work) : State c :=
  actions.foldl i.step s

theorem CareVisit.gain_of_effective (v : CareVisit P E G A)
    (effective : EffectiveRedress c.verdict c.loss v.shipment) :
    v.gain c = min v.uptake (v.shipment.credit (v.claim c)) := by
  exact ite_eq_left ⟨effective .reachesVictim, (effective .addressesDeprivation).1, effective .receivable⟩

/-- For a first visit, the dispatch gate and the usable credit exactly characterize healing. -/
theorem healing_at_visit_iff (i : Intervention c) (s : State c)
    (firstVisit : s.care.deliveries = []) (fresh : i.visit.receiptKey c ∉ s.care.posted)
    (effective : EffectiveRedress c.verdict c.loss i.visit.shipment) :
    (i.step s .healing).Healed ↔ i.visit.Dispatches (i.actions i.visit.date).contribution ∧
      c.baseline c.loss.wrong.victim ≤ s.care.reading c.loss.wrong.victim +
        (min i.visit.uptake (i.visit.shipment.credit (i.visit.claim c)) : ℕ) := by
  rw [healed_iff_delivery_and_baseline]
  have recipient : i.visit.shipment.deliveredTo = c.loss.wrong.victim := effective .reachesVictim
  by_cases sent : i.visit.Dispatches (i.actions i.visit.date).contribution
  · simp [Intervention.step, CareVisit.apply, sent, fresh, Care.receive, firstVisit, effective,
      recipient, i.visit.gain_of_effective effective]
  · simp [Intervention.step, CareVisit.apply, sent, firstVisit]

/-- Independent stock can cover the entire parcel. Varying both the offender's
decision and contribution then preserves dispatch and recovery on this visit. -/
theorem healing_independent_of_answer (i : Intervention c) (s : State c)
    (fresh : i.visit.receiptKey c ∉ s.care.posted)
    (present : i.visit.present i.visit.shipment.deliveredTo i.visit.date)
    (stock : i.visit.shipment.quantity ≤ i.visit.reserve)
    (effective : EffectiveRedress c.verdict c.loss i.visit.shipment)
    (recovery : c.baseline c.loss.wrong.victim ≤ s.care.reading c.loss.wrong.victim +
      (min i.visit.uptake (i.visit.shipment.credit (i.visit.claim c)) : ℕ))
    (actions : ℕ → OffenderAction P E) :
    let j := {i with actions}
    (j.step s .healing).Healed ∧ i.visit.shipment ∈ j.schedule.delivered i.visit.date := by
  have sent : i.visit.Dispatches (actions i.visit.date).contribution :=
    ⟨present, stock.trans (Nat.le_add_right ..)⟩
  have recipient : i.visit.shipment.deliveredTo = c.loss.wrong.victim := effective .reachesVictim
  constructor
  · apply (healed_iff_delivery_and_baseline _).2
    simp only [Intervention.step, CareVisit.apply, ite_eq_left (And.intro sent fresh), Care.receive]
    exact ⟨⟨_, List.mem_cons_self .., effective⟩, by
      simpa [recipient, i.visit.gain_of_effective effective] using recovery⟩
  · simp [Intervention.schedule, sent]

/-- Formation continues on the same dated ledger after institutional review. -/
def afterResponses (i : Intervention c) (s : State c) : ℕ → State c
  | 0 => s
  | n + 1 => i.step (afterResponses i s n) .repentance

theorem response_epochs_elapsed (i : Intervention c) (s : State c) (n : ℕ) :
    (afterResponses i s n).formation.history.length = s.formation.history.length + n := by
  induction n with
  | zero => rfl
  | succ n ih => simpa only [afterResponses, Intervention.step, Formation.record,
      List.length_cons, Nat.add_succ] using congrArg Nat.succ ih

theorem response_history_by_date (i : Intervention c) (s : State c) (n : ℕ) :
    (afterResponses i s n).formation.history.reverse = s.formation.history.reverse ++
      (List.range n).map (fun k => i.epoch (s.formation.history.length + k)) := by
  induction n with
  | zero => simp [afterResponses]
  | succ n ih =>
    simp [afterResponses, Intervention.step, Formation.record, response_epochs_elapsed, ih,
      List.range_succ, List.append_assoc]

/-- Offsets from the opening ledger index distinct signing opportunities. -/
def acceptedDates (i : Intervention c) (s : State c) (n : ℕ) : Finset ℕ :=
  (Finset.range n).filter fun k =>
    let t := s.formation.history.length + k
    (i.epoch t).Accepted c t

theorem fixed_signature_counts_at_most_once (i : Intervention c) (s : State c) (a : Answer P E)
    (replays : ∀ t b, (i.actions t).submission = some b → b = a) (n : ℕ) :
    (acceptedDates i s n).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro j hj k hk
  have date (m : ℕ) (hm : m ∈ acceptedDates i s n) : a.date = s.formation.history.length + m := by
    obtain ⟨b, hb, stamped, _⟩ := (Finset.mem_filter.mp hm).2
    exact replays _ _ hb ▸ stamped
  exact Nat.add_left_cancel ((date j hj).symm.trans (date k hk))

theorem residual_after_free_responses (i : Intervention c) (s : State c) (n : ℕ) :
    ((afterResponses i s n).formation.burden : ℝ) =
      (s.formation.burden : ℝ) * (1 / 2 : ℝ) ^ (acceptedDates i s n).card := by
  induction n with
  | zero => simp [afterResponses, acceptedDates]
  | succ n ih =>
    let t := s.formation.history.length + n
    have fresh : n ∉ acceptedDates i s n := by simp [acceptedDates]
    have dates : acceptedDates i s (n + 1) =
        if (i.epoch t).Accepted c t then insert n (acceptedDates i s n) else acceptedDates i s n := by
      simp [acceptedDates, Finset.range_add_one, Finset.filter_insert, t]
    simp only [afterResponses, Intervention.step, Formation.record, response_epochs_elapsed, dates]
    by_cases h : (i.epoch t).Accepted c t
    · simp only [t] at h
      simp [t, h, fresh, ih, pow_succ]
      ring
    · simp [t, h, ih]

theorem fivefold_persists_under_free_responses (i : Intervention c) (start s : State c)
    (free : ∀ t ≥ s.formation.history.length, (i.epoch t).Accepted c t)
    (restored : ∀ w : Work, w.Holds start s) (n : ℕ) :
    ∀ w : Work, w.Holds start (afterResponses i s n) := by
  induction n with
  | zero => exact restored
  | succ n ih =>
    have yes := free _ ((response_epochs_elapsed i s n) ▸ Nat.le_add_right ..)
    intro w
    cases w with
    | repentance =>
      refine ⟨⟨_, _, rfl, yes⟩, ?_⟩
      simp only [afterResponses, Intervention.step, Formation.record, ite_eq_left yes]
      exact (div_le_self zero_le (by norm_num)).trans_lt (ih .repentance).2
    | safety => exact ih .safety
    | pardon => exact ih .pardon
    | healing => exact ih .healing
    | renewal => exact ih .renewal

theorem consummation_of_free_responses (i : Intervention c) (s : State c)
    (unbounded : Tendsto (fun n => (acceptedDates i s n).card) atTop atTop)
    (positive : 0 < s.formation.burden) :
    (∀ n, 0 < (afterResponses i s n).formation.burden) ∧
    Tendsto (fun n => ((afterResponses i s n).formation.burden : ℝ)) atTop (𝓝 0) := by
  have decay := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 : ℝ) / 2 < 1)
  constructor
  · intro n
    change (0 : ℝ) < ((afterResponses i s n).formation.burden : ℝ)
    rw [residual_after_free_responses]
    exact mul_pos (by exact_mod_cast positive) (pow_pos (by norm_num) _)
  · simp_rw [residual_after_free_responses]
    simpa using (decay.comp unbounded).const_mul (s.formation.burden : ℝ)

theorem continued_refusal_preserves_burden (i : Intervention c) (s : State c)
    (refuses : ∀ t a, (i.actions t).submission = some a → ¬ a.terms.assented) (n : ℕ) :
    (afterResponses i s n).formation.burden = s.formation.burden := by
  have empty : acceptedDates i s n = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro k hk
    obtain ⟨a, ha, _, valid⟩ := (Finset.mem_filter.mp hk).2
    exact refuses _ a ha valid.2.2.2.2.assent
  apply NNReal.coe_injective
  rw [residual_after_free_responses, empty]
  simp

/-! ## A common incident and its five interventions -/

inductive Participant
  | victim | offender | steward | assessor
  deriving DecidableEq, Repr

namespace Example

open Participant

def incident : Crisis Participant Unit Unit Unit where
  loss := ⟨⟨offender, victim, ()⟩, (), 3, by decide, ()⟩
  distinct := by decide
  community := {victim, offender, steward, assessor}
  hazardous := {0}
  verdict := {⟨offender, victim, ()⟩}
  baseline _ := 5
  acute p := if p = victim then 2 else 5
  measured := by norm_num

def claim : RemedyClaim Participant Unit Unit Unit Unit :=
  ⟨victim, incident.loss, (), 0⟩

/-- All three units go to this person's claim. Other claims cannot reuse the stock. -/
def shipment : Redress Participant Unit Unit Unit Unit where
  deliveredTo := victim
  good := ()
  quantity := 3
  credit k := if k = claim then 3 else 0
  budget ks := by
    by_cases hk : claim ∈ ks <;> simp [Finset.sum_ite_eq', hk]
  canUse p _ := p = victim
  available p := {a : Unit | p = victim ∧ a = ()}

theorem shipment_repairs_this_loss : EffectiveRedress incident.verdict incident.loss shipment := by
  intro test
  cases test with
  | reachesVictim => rfl
  | addressesDeprivation =>
    exact ⟨rfl, claim, rfl, rfl, by simp [shipment, incident]⟩
  | receivable => rfl
  | condemnsWrong => rfl
  | restoresAgency => exact ⟨rfl, rfl⟩

def datedAnswer (date : ℕ) (assents : Bool) : Answer Participant Unit where
  signer := offender
  date := date
  terms :=
    { facts := {incident.loss.wrong}
      material := {incident.loss.wrong}
      disclosed := {incident.loss.wrong}
      understood := True
      assented := assents = true
      exits := Set.univ
      usable := Set.univ
      reprisals := ∅ }

theorem dated_signature_valid_iff (t : ℕ) (b : Bool) : (datedAnswer t b).Valid incident ↔ b = true := by
  refine ⟨fun h => h.2.2.2.2.assent, fun hb =>
    ⟨rfl, rfl, rfl, rfl, hb, trivial, fun _ h => h, fun _ h => h.2, ⟨(), trivial, trivial⟩, ?_⟩⟩
  simp [datedAnswer]

/-- The opening refusal precedes the first signed acceptance. -/
def answer (assents : Bool) : Answer Participant Unit :=
  datedAnswer (if assents then 1 else 0) assents

@[simp] theorem first_signature_date : (answer true).date = 1 := rfl

theorem signature_valid_iff (b : Bool) : (answer b).Valid incident ↔ b = true :=
  dated_signature_valid_iff _ b

def board : Review Participant :=
  ⟨{offender, steward, assessor}, {victim}, {steward}⟩

theorem board_accountable : board.Accountable incident := by
  have panel : board.panel incident = {steward, assessor} := by
    ext p
    cases p <;> simp [Review.panel, board, incident]
  exact ⟨by simp [panel], by simp [board, incident]⟩

theorem board_withholds_office :
    (Institution.renew incident board).Renewed incident ∧
    (Institution.renew incident board).entrusted = false :=
  review_can_withdraw_office incident board board_accountable (by simp [board, incident])

/-- With the same reviewers and appeal procedure, the office ruling tracks the
candidate's inclusion in the independent assessment of competence. -/
theorem office_ruling_tracks_qualification (skills : Finset Participant) :
    let r := {board with qualified := skills}
    (Institution.renew incident r).Renewed incident ∧
    ((Institution.renew incident r).entrusted = true ↔ offender ∈ skills) := by
  let r := {board with qualified := skills}
  have accountable : r.Accountable incident := board_accountable
  have ruling : (Institution.renew incident r).entrusted = true ↔ r.Eligible incident := by
    simp [Institution.renew]
  exact ⟨⟨accountable, ruling⟩, ruling.trans ⟨fun h => h.2, fun h => ⟨accountable, h⟩⟩⟩

/-- Initially the hazard and a harmless service channel are both open. The offender
retains office under an unreviewed ruling, and the victim has withheld consent. -/
def initial : State incident where
  contact := ⟨{0, 1}, true, true, false, false, false⟩
  seeksVengeance := true
  care := ⟨[], incident.acute, ∅⟩
  formation := ⟨[⟨some (answer false), []⟩], 8⟩
  institution := ⟨⟨∅, ∅, ∅⟩, true⟩

def visit : CareVisit Participant Unit Unit Unit :=
  ⟨3, shipment, 0, 0, 3, 3, fun _ _ => True⟩

def intervention : Intervention incident :=
  ⟨visit, fun t => ⟨some (datedAnswer t true), 0⟩, fun _ => [], board⟩

theorem accepted_at_each_epoch (t : ℕ) : (intervention.epoch t).Accepted incident t :=
  ⟨datedAnswer t true, rfl, rfl, (dated_signature_valid_iff t true).2 rfl⟩

def agenda : List Work := [.safety, .pardon, .healing, .repentance, .renewal]

def outcome (enabled : Work → Bool) : State incident :=
  course intervention initial (agenda.filter enabled)

private theorem outcome_coordinates (f : Work → Bool) : outcome f =
    { contact := if f .safety then initial.contact.protect incident.hazardous else initial.contact
      seeksVengeance := if f .pardon then false else true
      care := if f .healing then (intervention.step initial .healing).care else initial.care
      formation := if f .repentance then (intervention.step initial .repentance).formation
                   else initial.formation
      institution := if f .renewal then Institution.renew incident board else initial.institution } := by
  cases hs : f .safety <;> cases hp : f .pardon <;> cases hh : f .healing <;>
    cases ht : f .repentance <;> cases hr : f .renewal <;>
    simp [outcome, course, agenda, hs, hp, hh, ht, hr, Intervention.step, intervention,
      RelationalResponse.forgive] <;> rfl

private theorem initial_recovery_capacity :
    incident.baseline victim ≤ initial.care.reading victim +
      (min visit.uptake (shipment.credit (visit.claim incident)) : ℕ) := by
  change (5 : ℝ) ≤ 2 + (min 3 (shipment.credit claim) : ℕ)
  norm_num [shipment]

private theorem received_and_recovered : (intervention.step initial .healing).Healed :=
  (healing_independent_of_answer intervention initial (Finset.notMem_empty _) trivial (by decide)
    shipment_repairs_this_loss initial_recovery_capacity intervention.actions).1

/-- With one fewer usable unit the very same shipment arrives, but the reading stops at four. -/
theorem delivery_can_precede_healing :
    let i : Intervention incident := {intervention with visit := {visit with uptake := 2}}
    let s := i.step initial .healing
    (∃ r ∈ s.care.deliveries, EffectiveRedress incident.verdict incident.loss r) ∧ ¬ s.Healed := by
  let i : Intervention incident := {intervention with visit := {visit with uptake := 2}}
  have sent : i.visit.Dispatches (i.actions i.visit.date).contribution := ⟨trivial, by decide⟩
  refine ⟨⟨shipment, ?_, shipment_repairs_this_loss⟩, fun healed => ?_⟩
  · change shipment ∈ (i.step initial .healing).care.deliveries
    have fresh : i.visit.receiptKey incident ∉ initial.care.posted := Finset.notMem_empty _
    simp only [Intervention.step, CareVisit.apply, ite_eq_left (And.intro sent fresh), Care.receive]
    exact List.mem_cons_self ..
  · have bound := ((healing_at_visit_iff i initial rfl (Finset.notMem_empty _) shipment_repairs_this_loss).1 healed).2
    change (5 : ℝ) ≤ 2 + (min 2 (shipment.credit claim) : ℕ) at bound
    norm_num [shipment] at bound

/-- Without independent stock, the very same offer succeeds exactly when the
offender supplies all three units. Refusal to sign can accompany either outcome. -/
theorem unfunded_healing_iff_contribution (units : ℕ) :
    let i : Intervention incident := { intervention with
      visit := {visit with reserve := 0}
      actions := fun t => ⟨some (datedAnswer t false), units⟩ }
    (i.step initial .healing).Healed ↔ 3 ≤ units := by
  let i : Intervention incident := { intervention with
    visit := {visit with reserve := 0}
    actions := fun t => ⟨some (datedAnswer t false), units⟩ }
  have threshold := healing_at_visit_iff i initial rfl (Finset.notMem_empty _) shipment_repairs_this_loss
  change (i.step initial .healing).Healed ↔ _
  apply threshold.trans
  constructor
  · intro h
    simpa using (show 3 ≤ 0 + units from h.1.2)
  · intro funded
    exact ⟨⟨trivial, (Nat.zero_add units).symm ▸ funded⟩, initial_recovery_capacity⟩

private theorem burden_drops : initial.Transformed (intervention.step initial .repentance) := by
  refine ⟨⟨_, _, rfl, accepted_at_each_epoch _⟩, ?_⟩
  change (if (intervention.epoch 1).Accepted incident 1 then (8 : ℝ≥0) / 2 else 8) < 8
  norm_num [accepted_at_each_epoch]

/-- Even with consent, affection, safe contact and pardon already present, a
valid acceptance from zero burden supplies no evidence of subsequent conduct. -/
theorem unobserved_signature_excludes_reconciliation :
    let start : State incident := { initial with
      contact := ⟨∅, true, true, true, true, true⟩
      seeksVengeance := false
      formation := {initial.formation with burden := 0} }
    let s := intervention.step start .repentance
    (intervention.epoch 1).Accepted incident 1 ∧ s.formation.burden = 0 ∧
      incident.loss.wrong ∉ s.response.evidence.changedConduct ∧ ¬ SafeReconciliation s.response := by
  dsimp only
  refine ⟨accepted_at_each_epoch 1, ?_, ?_⟩
  · change (if (intervention.epoch 1).Accepted incident 1 then (0 : ℝ≥0) / 2 else 0) = 0
    simp
  · have absent := no_change_without_observations incident
      ((intervention.step initial .repentance).formation) (by
        intro e he
        change e ∈ [intervention.epoch 1, ⟨some (answer false), []⟩] at he
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl <;> rfl)
    exact ⟨fun h => absent h.2, fun h => absent h.2.2.2.1.2⟩

/-- The same commitment can support reconciliation after a subsequent independent
count falls from one breach to zero over two comparable opportunities. -/
theorem later_observation_can_establish_reconciliation :
    ∃ s : State incident, s.formation.lastAnswer = none ∧ SafeReconciliation s.response := by
  let reading (breaches : Fin 3) : ConductReading Participant Unit :=
    ⟨incident.loss.wrong, assessor, 2, breaches⟩
  let signed : ResponseEpoch Participant Unit := ⟨some (answer true), [reading 1]⟩
  let later : ResponseEpoch Participant Unit := ⟨none, [reading 0]⟩
  let s : State incident := { initial with
    contact := ⟨∅, true, true, true, true, true⟩
    seeksVengeance := false
    formation := (initial.formation.record incident signed).record incident later }
  have changeSeen : s.formation.WitnessedChange incident :=
    ⟨1, 1, 2, Nat.le_refl _, by decide, signed, signed, later, rfl, rfl, rfl,
      ⟨_, rfl, rfl, (signature_valid_iff true).2 rfl⟩,
      reading 1, List.mem_cons_self .., reading 0, List.mem_cons_self .., rfl, rfl,
      by decide, rfl, rfl, by decide⟩
  exact ⟨s, rfl, rfl, rfl, ⟨rfl, rfl⟩, ⟨rfl, changeSeen⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, rfl, rfl⟩

/-- Every subset of the five operations is reachable from the same crisis by
retaining the corresponding steps of the same agenda. -/
theorem exact_profile (f : Work → Bool) (w : Work) :
    w.Holds initial (outcome f) ↔ f w = true := by
  rw [outcome_coordinates]
  cases w with
  | safety =>
    cases h : f .safety <;> simp only [Work.Holds, Bool.false_eq_true, eq_self,
      ite_false, ite_true, iff_false, iff_true]
    · exact fun safe => Bool.noConfusion safe.2.1
    · exact (protection_cuts_exactly_hazardous_routes ..).1
  | pardon =>
    cases h : f .pardon <;> simp [Work.Holds, State.Pardoned, Forgiveness, State.response,
      TruthfulCondemnation, incident]
  | healing =>
    cases h : f .healing <;> simp only [Work.Holds, Bool.false_eq_true, eq_self,
      ite_false, ite_true, iff_false, iff_true]
    · rintro ⟨⟨r, hr, _⟩, _⟩
      exact List.not_mem_nil hr
    · exact received_and_recovered
  | repentance =>
    cases h : f .repentance <;> simp only [Work.Holds, Bool.false_eq_true, eq_self,
      ite_false, ite_true, iff_false, iff_true]
    · exact fun transformed => (lt_irrefl _) transformed.2
    · exact burden_drops
  | renewal =>
    cases h : f .renewal <;> simp only [Work.Holds, Bool.false_eq_true, eq_self,
      ite_false, ite_true, iff_false, iff_true]
    · exact fun renewed => Finset.notMem_empty _ renewed.1.2
    · exact board_withholds_office.1

/-- Each later opportunity has its own dated decision. -/
def trajectory : ℕ → State incident
  | 0 => initial
  | n + 1 => intervention.step (trajectory n) (agenda[n]?.getD .repentance)

/-- The time and stock gate of the visit also generate the dated delivery record. -/
def schedule : DeliverySchedule Participant Unit Unit Unit Unit := intervention.schedule

end Example

open Example

/-- Both outputs are computed again in the counterfactual history. Presence gates
dispatch, and the changed offender can supply any amount of stock or withhold it. -/
def attendedVisit (lives : Participant → MoralHistory) (actions : ℕ → OffenderAction Participant Unit) :
    Intervention incident :=
  { intervention with actions, visit := {visit with present := fun p t => (lives p).state t ≠ .ceased} }

theorem healing_and_receipt_under_every_offender_action (lives : Participant → MoralHistory)
    (present : (lives .victim).state 3 ≠ .ceased) (offenderHistory : MoralHistory)
    (actions : ℕ → OffenderAction Participant Unit) :
    let people := Function.update lives .offender offenderHistory
    let i := attendedVisit people actions
    (i.step initial .healing).Healed ∧ ReceivesClaimAt people claim i.schedule 3 := by
  let people := Function.update lives .offender offenderHistory
  let i := attendedVisit people actions
  have alive : (people .victim).state 3 ≠ .ceased := by
    simpa [people, Function.update_of_ne (by decide : Participant.victim ≠ .offender)] using present
  obtain ⟨healed, sent⟩ := healing_independent_of_answer i initial (Finset.notMem_empty _) alive (by exact Nat.le_refl 3)
    shipment_repairs_this_loss initial_recovery_capacity actions
  exact ⟨healed, rfl, alive, shipment, sent, shipment_repairs_this_loss, by simp [shipment, claim, incident]⟩

/-- Specialize the attended visit to the recorded trajectory and its public receipt. -/
theorem healing_under_every_offender_history (lives : Participant → MoralHistory)
    (present : (lives .victim).state 3 ≠ .ceased) (offenderHistory : MoralHistory) :
    (trajectory 3).Healed ∧ ReceivesClaimAt
      (Function.update lives .offender offenderHistory) claim schedule 3 := by
  let people := Function.update lives .offender offenderHistory
  let i := attendedVisit people intervention.actions
  obtain ⟨healed, recipient, alive, r, sent, effective, paid⟩ :=
    healing_and_receipt_under_every_offender_action lives present offenderHistory intervention.actions
  have dispatch : i.visit.Dispatches (i.actions 3).contribution := ⟨alive, Nat.le_refl 3⟩
  have recorded : visit.Dispatches (intervention.actions 3).contribution := ⟨trivial, by decide⟩
  have sameCare : (i.step initial .healing).care = (trajectory 3).care := by
    change i.visit.apply incident initial.care (i.actions 3).contribution =
      visit.apply incident initial.care (intervention.actions 3).contribution
    have fresh : i.visit.receiptKey incident ∉ initial.care.posted := Finset.notMem_empty _
    have freshRecorded : visit.receiptKey incident ∉ initial.care.posted := Finset.notMem_empty _
    simp only [CareVisit.apply, ite_eq_left (And.intro dispatch fresh), ite_eq_left (And.intro recorded freshRecorded)]
    rfl
  have sameDelivery : i.schedule.delivered 3 = schedule.delivered 3 := by
    change (if 3 = 3 ∧ i.visit.Dispatches _ then [shipment] else []) =
      (if 3 = 3 ∧ visit.Dispatches _ then [shipment] else [])
    simp [dispatch, recorded]
  refine ⟨(healed_iff_delivery_and_baseline _).2 ?_, recipient, alive, r, sameDelivery ▸ sent, effective, paid⟩
  rw [← sameCare]
  exact (healed_iff_delivery_and_baseline _).1 healed

theorem fivefold_redemption_jointly_consistent :
    ∃ path : ℕ → State incident, path 0 = initial ∧
      (∀ n, path (n + 1) = intervention.step (path n) (agenda[n]?.getD .repentance)) ∧
      (∀ w : Work, ¬ w.Holds initial (path 0)) ∧
      (path 1).contact.Protected incident.hazardous ∧
      (∀ n (w : Work), w.Holds initial (path (n + 5))) ∧
      (∀ n, 0 < (path (n + 5)).formation.burden) ∧
      Tendsto (fun n => ((path (n + 5)).formation.burden : ℝ)) atTop (𝓝 0) := by
  have tail_eq (n : ℕ) : trajectory (n + 5) = afterResponses intervention (trajectory 5) n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      change intervention.step (trajectory (n + 5)) .repentance = _
      rw [ih]
      rfl
  have allDates (n : ℕ) : acceptedDates intervention (trajectory 5) n = Finset.range n := by
    ext k
    simp [acceptedDates, accepted_at_each_epoch]
  have positive : 0 < (trajectory 5).formation.burden := by
    change 0 < (if (intervention.epoch 1).Accepted incident 1 then (8 : ℝ≥0) / 2 else 8)
    norm_num [accepted_at_each_epoch]
  have unbounded : Tendsto (fun n => (acceptedDates intervention (trajectory 5) n).card) atTop atTop := by
    simp only [allDates, Finset.card_range]
    exact tendsto_id
  obtain ⟨finite, limit⟩ := consummation_of_free_responses intervention (trajectory 5) unbounded positive

  refine ⟨trajectory, rfl, fun _ => rfl, fun w h => ?_,
    (protection_cuts_exactly_hazardous_routes ..).1, fun n w => ?_, ?_, ?_⟩
  · exact Bool.noConfusion ((exact_profile (fun _ => false) w).1 h)
  · rw [tail_eq n]
    exact fivefold_persists_under_free_responses intervention initial (trajectory 5)
      (fun t _ => accepted_at_each_epoch t) (fun u => (exact_profile (fun _ => true) u).2 rfl) n w

  · intro n
    rw [tail_eq n]
    exact finite n
  · exact limit.congr (fun n => congrArg (fun s : State incident => (s.formation.burden : ℝ))
      (tail_eq n).symm)

/-- Each ordered pair of distinct operations has a reachable separating state. -/
theorem pairwise_independence {u v : Work} (different : u ≠ v) :
    ∃ actions : List Work, u.Holds initial (course intervention initial actions) ∧
      ¬ v.Holds initial (course intervention initial actions) := by
  let f (w : Work) := decide (w = u)
  exact ⟨agenda.filter f, (exact_profile f u).2 (by simp [f]),
    fun h => different (of_decide_eq_true ((exact_profile f v).1 h)).symm⟩

theorem pardon_without_office_eligibility :
    ∃ actions : List Work, let s := course intervention initial actions
      s.Pardoned ∧ s.institution.Renewed incident ∧ ¬ s.institution.report.Eligible incident ∧
      incident.loss.wrong ∉ s.response.evidence.office := by
  refine ⟨[.pardon, .renewal], ⟨rfl, rfl⟩, board_withholds_office.1, ?_, ?_⟩
  · exact fun eligible => (by simp [board, incident] : incident.loss.wrong.offender ∉ board.qualified)
      eligible.2
  · exact fun office => Bool.noConfusion (board_withholds_office.2.symm.trans office.2)

theorem safety_without_forced_reconciliation :
    ∃ actions : List Work, let s := course intervention initial actions
      s.contact.Protected incident.hazardous ∧ 1 ∈ s.contact.routes ∧
      s.contact.consent = false ∧ s.Pardoned ∧ ¬ SafeReconciliation s.response := by
  let s := course intervention initial [.safety, .pardon]
  have safe : s.contact.Protected incident.hazardous := (protection_cuts_exactly_hazardous_routes ..).1
  exact ⟨[.safety, .pardon], safe, by decide, rfl, ⟨rfl, rfl⟩,
    protected_distance_excludes_reconciliation s safe⟩

theorem repentance_without_victim_payment :
    ∃ actions : List Work, let s := course intervention initial actions
      initial.Transformed s ∧ s.care.deliveries = [] ∧
      s.care.reading incident.loss.wrong.victim < incident.baseline incident.loss.wrong.victim ∧
      ¬ s.Healed := by
  refine ⟨[.repentance], burden_drops, rfl, ?_, ?_⟩
  · change (2 : ℝ) < 5
    norm_num
  · rintro ⟨⟨r, member, _⟩, _⟩
    exact List.not_mem_nil member

theorem victim_healing_during_persistent_resistance :
    let declines : Intervention incident := {intervention with actions := fun t => ⟨some (datedAnswer t false), 0⟩}
    ∃ path : ℕ → State incident, path 0 = intervention.step initial .healing ∧
      (∀ n, path (n + 1) = declines.step (path n) .repentance) ∧ ∀ n,
      (path n).Healed ∧ (∃ a, (path n).formation.lastAnswer = some a ∧ ¬ a.terms.assented) ∧
      (path n).formation.burden = initial.formation.burden ∧ ¬ initial.Transformed (path n) := by
  let declines : Intervention incident := {intervention with actions := fun t => ⟨some (datedAnswer t false), 0⟩}
  let repaired := intervention.step initial .healing
  let path := afterResponses declines repaired
  have unchanged (n : ℕ) : (path n).formation.burden = initial.formation.burden := by
    apply continued_refusal_preserves_burden declines repaired
    intro t a ha
    change some (datedAnswer t false) = some a at ha
    cases Option.some.inj ha
    exact Bool.noConfusion
  have care (n : ℕ) : (path n).care = repaired.care := by
    induction n with
    | zero => rfl
    | succ n ih => exact ih
  refine ⟨path, rfl, fun _ => rfl, fun n => ⟨?_, ?_, unchanged n, ?_⟩⟩
  · apply (healed_iff_delivery_and_baseline _).2
    rw [care n]
    exact (healed_iff_delivery_and_baseline _).1 received_and_recovered
  · cases n with
    | zero => exact ⟨_, rfl, Bool.noConfusion⟩
    | succ n => exact ⟨_, rfl, Bool.noConfusion⟩
  · exact fun h => (ne_of_lt h.2) (unchanged n)

end

end DDF.CorruptionAndFormation.RedemptionHealingAndConsummation

