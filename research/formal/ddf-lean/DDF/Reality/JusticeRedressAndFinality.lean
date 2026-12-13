import DDF.Foundations.AgencyChoiceAndIncentives
import DDF.Foundations.DynamicalSystemsAndControl
import Mathlib.Tactic.Positivity

/-!
# Justice, redress and finality

Repair is assessed against a particular injured person's loss. A private release changes
one obligation. A trajectory records one person's continued existence, responses and
liability. The finality results classify models of stated premises, without ranking them.
-/

namespace DDF.Reality.JusticeRedressAndFinality

open DDF.Foundations.AgencyChoiceAndIncentives
open Filter
open scoped Topology

section Repair

variable {Person Event Good Choice Remedy : Type*}

/-- An event identifier distinguishes repeated deeds with the same parties. -/
structure Wrongdoing (Person Event : Type*) where
  offender : Person
  victim : Person
  event : Event
  deriving DecidableEq

/-- The required amount is in units of this good. Choices do not convert into units. -/
structure VictimLoss (Person Event Good Choice : Type*) where
  wrong : Wrongdoing Person Event
  deprivedGood : Good
  required : ℕ
  nonzero : 0 < required
  lostChoice : Choice
  deriving DecidableEq

abbrev Verdict (Person Event : Type*) := Set (Wrongdoing Person Event)

def TruthfulCondemnation (verdict : Verdict Person Event) (wrong : Wrongdoing Person Event) : Prop :=
  wrong ∈ verdict

/-- A serial distinguishes reinstated obligations for the same incident and remedy. -/
abbrev RemedyClaim (Person Event Good Choice Remedy : Type*) :=
  Claim Person (VictimLoss Person Event Good Choice) Remedy

/-- One shipment of one good. Credits for any finite collection of distinct claims
must fit in the stock physically delivered, including credits for different incidents. -/
structure Redress (Person Event Good Choice Remedy : Type*) where
  deliveredTo : Person
  good : Good
  quantity : ℕ
  credit : RemedyClaim Person Event Good Choice Remedy → ℕ
  budget : ∀ claims : Finset _, ∑ c ∈ claims, credit c ≤ quantity
  canUse : Person → Good → Prop
  available : Person → Set Choice

/-- The assessment reads the public verdict separately from the physical shipment. -/
structure DeliverySchedule (Person Event Good Choice Remedy : Type*) where
  verdict : Verdict Person Event
  delivered : ℕ → List (Redress Person Event Good Choice Remedy)

inductive RedressCondition
  | reachesVictim | addressesDeprivation | receivable | condemnsWrong | restoresAgency
  deriving DecidableEq

def RedressCondition.Holds (verdict : Verdict Person Event) (loss : VictimLoss Person Event Good Choice)
    (r : Redress Person Event Good Choice Remedy) : RedressCondition → Prop
  | .reachesVictim => r.deliveredTo = loss.wrong.victim
  | .addressesDeprivation => r.good = loss.deprivedGood ∧ ∃ c,
      c.bearer = loss.wrong.victim ∧ c.wrong = loss ∧ loss.required ≤ r.credit c
  | .receivable => r.canUse loss.wrong.victim loss.deprivedGood
  | .condemnsWrong => TruthfulCondemnation verdict loss.wrong
  | .restoresAgency => loss.lostChoice ∈ r.available loss.wrong.victim

def EffectiveRedress (verdict : Verdict Person Event) (loss : VictimLoss Person Event Good Choice)
    (r : Redress Person Event Good Choice Remedy) : Prop :=
  ∀ c : RedressCondition, c.Holds verdict loss r

theorem two_losses_require_combined_quantity {verdict : Verdict Person Event}
    {a b : VictimLoss Person Event Good Choice} {r : Redress Person Event Good Choice Remedy}
    (distinct : a ≠ b) (first : EffectiveRedress verdict a r) (second : EffectiveRedress verdict b r) :
    a.required + b.required ≤ r.quantity := by
  classical
  obtain ⟨_, c, _, hc, ca⟩ := first .addressesDeprivation
  obtain ⟨_, d, _, hd, db⟩ := second .addressesDeprivation
  have ne : c ≠ d := fun e => distinct (hc.symm.trans ((congrArg Claim.wrong e).trans hd))
  have stock := r.budget {c, d}
  simp [ne] at stock
  omega

/-- A finite community's net gain can coexist with a shortfall for this very victim. -/
theorem aggregate_gain_can_leave_victim_below_floor (loss : VictimLoss Person Event Good Choice)
    {population : Finset Person} (size : 2 ≤ population.card) (included : loss.wrong.victim ∈ population)
    {baseline : Person → ℝ} {floor depth gain : ℝ} (safe : FloorOn population floor baseline)
    (hd : 0 < depth) (hg : 0 < gain) :
    ∃ result : Person → ℝ, result loss.wrong.victim = floor - depth ∧ ¬ FloorOn population floor result ∧
      (∀ p ≠ loss.wrong.victim, baseline p ≤ result p) ∧
      (∑ p ∈ population, result p) = (∑ p ∈ population, baseline p) + gain := by
  obtain ⟨v, hv, others, total⟩ := exists_sacrifice_with_gain size included safe hd hg
  refine ⟨v, hv, fun allSafe => ?_, others, total⟩
  linarith [allSafe _ included]

def deniedCare : VictimLoss Bool Bool Bool Bool :=
  ⟨⟨true, false, false⟩, false, 1, by decide, false⟩

private abbrev CareClaim := RemedyClaim Bool Bool Bool Bool Bool

private def careClaim (loss : VictimLoss Bool Bool Bool Bool) (remedy : Bool) : CareClaim :=
  ⟨loss.wrong.victim, loss, remedy, 0⟩

/-- A shipment whose entire quantity is credited to one occurrence. -/
private def shipment (claim : CareClaim) (recipient good : Bool) (quantity : ℕ)
    (usable choices : Bool → Bool → Prop) : Redress Bool Bool Bool Bool Bool where
  deliveredTo := recipient
  good := good
  quantity := quantity
  credit c := if c = claim then quantity else 0
  budget cs := by
    classical
    by_cases hc : claim ∈ cs <;> simp [Finset.sum_ite_eq', hc]
  canUse := usable
  available := fun p => {a | choices p a}

/-- All thirty-two profiles occur on an actual shipment for the same injury. -/
theorem redress_profiles_realizable (profile : Set RedressCondition) :
    ∃ (schedule : DeliverySchedule Bool Bool Bool Bool Bool), ∃ r, schedule.delivered 0 = [r] ∧ r.quantity = 1 ∧
      ∀ c : RedressCondition, c.Holds schedule.verdict deniedCare r ↔ c ∈ profile := by
  classical
  let key := careClaim deniedCare false
  let r := shipment key (decide (.reachesVictim ∉ profile)) (decide (.addressesDeprivation ∉ profile)) 1
    (fun p g => p = true ∨ g = true ∨ .receivable ∈ profile)
    (fun p a => p = true ∨ a = true ∨ .restoresAgency ∈ profile)
  let schedule : DeliverySchedule Bool Bool Bool Bool Bool :=
    ⟨{w | w.event = true ∨ (w = deniedCare.wrong ∧ .condemnsWrong ∈ profile)}, fun _ => [r]⟩
  refine ⟨schedule, r, rfl, rfl, fun c => ?_⟩
  cases c with
  | addressesDeprivation =>
    constructor
    · rintro ⟨good, _⟩
      simpa [r, shipment, deniedCare] using good
    · intro yes
      exact ⟨by simp [r, shipment, yes, deniedCare], key, rfl, rfl, by simp [r, shipment, deniedCare]⟩
  | _ => simp [RedressCondition.Holds, schedule, r, shipment, TruthfulCondemnation, deniedCare]

theorem effective_redress_possible :
    ∃ (schedule : DeliverySchedule Bool Bool Bool Bool Bool), ∃ r, schedule.delivered 0 = [r] ∧
      EffectiveRedress schedule.verdict deniedCare r := by
  obtain ⟨s, r, sent, _, hr⟩ := redress_profiles_realizable Set.univ
  exact ⟨s, r, sent, fun c => (hr c).2 trivial⟩

theorem each_redress_condition_independent (omitted : RedressCondition) :
    ∃ (schedule : DeliverySchedule Bool Bool Bool Bool Bool), ∃ r, schedule.delivered 0 = [r] ∧ r.quantity = 1 ∧
      (∀ c ≠ omitted, c.Holds schedule.verdict deniedCare r) ∧
      ¬ omitted.Holds schedule.verdict deniedCare r ∧ ¬ EffectiveRedress schedule.verdict deniedCare r := by
  obtain ⟨s, r, sent, stock, hr⟩ := redress_profiles_realizable {c | c ≠ omitted}
  have fails := fun h => (hr omitted).1 h rfl
  exact ⟨s, r, sent, stock, fun c hc => (hr c).2 hc, fails, fun h => fails (h omitted)⟩

abbrev CaseLedger (Person Event Good Choice Remedy : Type*) :=
  Ledger Person (VictimLoss Person Event Good Choice) Remedy

abbrev AssentRecord (Person Event Good Choice Remedy : Type*) :=
  SignedRelease Person (VictimLoss Person Event Good Choice) Remedy
    (VictimLoss Person Event Good Choice) (RemedyClaim Person Event Good Choice Remedy)

structure AccountabilityLedger (Person Event Good Choice Remedy : Type*) where
  accounts : CaseLedger Person Event Good Choice Remedy
  schedule : DeliverySchedule Person Event Good Choice Remedy
  signed : ℕ → Set (AssentRecord Person Event Good Choice Remedy)
  waivable : ℕ → Set (RemedyClaim Person Event Good Choice Remedy)
  accessible : ℕ → Set (RemedyClaim Person Event Good Choice Remedy)

structure WaiverRequest (Person Event Good Choice Remedy : Type*) where
  date : ℕ
  signer : Person
  claim : RemedyClaim Person Event Good Choice Remedy
  alternative : RemedyClaim Person Event Good Choice Remedy

variable (l : AccountabilityLedger Person Event Good Choice Remedy)
  (w v : WaiverRequest Person Event Good Choice Remedy)

/-- Validation reads the available legal power and the signed act at the decision
epoch. The particular alternative must be among the usable exits in those terms. -/
def AccountabilityLedger.policyFor :=
  (⟨l.accounts, {e ∈ l.signed w.date | w.alternative ∈ e.terms.exits ∩ e.terms.usable},
    l.waivable w.date⟩ : ReleasePolicy Person (VictimLoss Person Event Good Choice) Remedy
    (VictimLoss Person Event Good Choice) (RemedyClaim Person Event Good Choice Remedy))

structure ScopedVoluntaryWaiver : Prop where
  certified : (l.policyFor w).Valid w.signer {w.claim}
  victim : w.signer = w.claim.wrong.wrong.victim
  sameBearer : w.alternative.bearer = w.signer
  sameLoss : w.alternative.wrong = w.claim.wrong
  distinctRemedy : w.alternative.remedy ≠ w.claim.remedy
  owedAlternative : w.alternative ∈ l.accounts.owed
  usableAlternative : w.alternative ∈ l.accessible w.date

noncomputable def AccountabilityLedger.release := by
  classical
  exact if h : ScopedVoluntaryWaiver l w then
    {l with accounts := h.certified.release l.accounts} else l

theorem invalid_release_inert (invalid : ¬ ScopedVoluntaryWaiver l w) : l.release w = l := by
  simp [AccountabilityLedger.release, invalid]

theorem release_of_valid (valid : ScopedVoluntaryWaiver l w) :
    l.release w = {l with accounts := l.accounts.discharge {w.claim}} := by
  simp [AccountabilityLedger.release, valid, ReleasePolicy.Valid.release]

theorem valid_release_scope (valid : ScopedVoluntaryWaiver l w) :
    (l.release w).accounts.owed = l.accounts.owed \ {w.claim} := by
  rw [release_of_valid l w valid]
  exact l.accounts.owed_discharge _

theorem release_preserves_accountability (valid : ScopedVoluntaryWaiver l w) :
    (w.signer, w.claim.wrong) ∈ (l.release w).accounts.history ∧
    w.claim ∉ (l.release w).accounts.owed ∧
    w.alternative ∈ (l.release w).accounts.owed ∧ w.alternative ∈ (l.release w).accessible w.date := by
  have holder := valid.certified.holder w.claim rfl
  have recorded := l.accounts.owed_recorded (valid.certified.outstanding (Set.mem_singleton w.claim))
  rw [valid_release_scope l w valid]
  exact ⟨by simpa [AccountabilityLedger.release, valid, ← holder] using recorded,
    fun h => h.2 rfl, ⟨valid.owedAlternative, fun eq => valid.distinctRemedy (congrArg Claim.remedy eq)⟩,
    by simpa [AccountabilityLedger.release, valid] using valid.usableAlternative⟩

theorem cyclic_alternative_blocked (valid : ScopedVoluntaryWaiver l w) (cycle : v.alternative = w.claim) :
    ¬ ScopedVoluntaryWaiver (l.release w) v := by
  intro next
  exact (release_preserves_accountability l w valid).2.1 (cycle ▸ next.owedAlternative)

theorem release_idempotent : (l.release w).release w = l.release w := by
  by_cases h : ScopedVoluntaryWaiver l w
  · apply invalid_release_inert
    intro again
    exact (release_preserves_accountability l w h).2.1 (again.certified.outstanding rfl)
  · simp [invalid_release_inert l w h]

def AccountabilityLedger.threatenAlternative : AccountabilityLedger Person Event Good Choice Remedy :=
  { l with signed := fun t => if t = w.date then
      (fun e => {e with terms := {e.terms with reprisals := insert w.alternative e.terms.reprisals}})
        '' l.signed t else l.signed t }

theorem threatened_alternative_invalid : ¬ ScopedVoluntaryWaiver (l.threatenAlternative w) w := by
  intro h
  obtain ⟨e, ⟨signed, offered, _⟩, _, _, free⟩ := h.certified.approved
  change e ∈ (if w.date = w.date then _ else _) at signed
  rw [ite_eq_left rfl] at signed
  obtain ⟨original, _, rfl⟩ := signed
  exact Agreement.not_free_of_reprisal offered (Set.mem_insert _ _) free

theorem withheld_authority_invalid (denied : w.claim ∉ l.waivable w.date) :
    ¬ ScopedVoluntaryWaiver l w := fun h => denied (h.certified.within rfl)

theorem independent_waiver_survives (hw : ScopedVoluntaryWaiver l w) (hv : ScopedVoluntaryWaiver l v)
    (target : v.claim ≠ w.claim) (alternative : v.alternative ≠ w.claim) :
    ScopedVoluntaryWaiver (l.release w) v := by
  have owed := valid_release_scope l w hw
  refine ⟨⟨?_, ?_, hv.certified.holder, ?_⟩, hv.victim, hv.sameBearer, hv.sameLoss,
    hv.distinctRemedy, owed ▸ ⟨hv.owedAlternative, alternative⟩, ?_⟩
  · simpa [AccountabilityLedger.release, hw, AccountabilityLedger.policyFor] using hv.certified.approved
  · simpa [AccountabilityLedger.release, hw, AccountabilityLedger.policyFor] using hv.certified.within
  · apply Set.singleton_subset_iff.mpr
    exact owed ▸ ⟨hv.certified.outstanding rfl, target⟩
  · simpa [AccountabilityLedger.release, hw] using hv.usableAlternative

/-- Two independently backed releases at a common snapshot can be applied in either order. -/
theorem releases_commute (hw : ScopedVoluntaryWaiver l w) (hv : ScopedVoluntaryWaiver l v)
    (different : v.claim ≠ w.claim) (vw : v.alternative ≠ w.claim) (wv : w.alternative ≠ v.claim) :
    (l.release w).release v = (l.release v).release w := by
  have hwv := independent_waiver_survives l w v hw hv different vw
  have hvw := independent_waiver_survives l v w hv hw different.symm wv
  rw [release_of_valid _ _ hwv, release_of_valid _ _ hvw, release_of_valid _ _ hw, release_of_valid _ _ hv]
  have eq : (l.accounts.discharge {w.claim}).discharge {v.claim} =
      (l.accounts.discharge {v.claim}).discharge {w.claim} := by
    rw [Ledger.discharge_discharge, Ledger.discharge_discharge, Set.union_comm]
  exact congrArg (fun a => {l with accounts := a}) eq

/-- A common record holds case-specific evidence. A contact entry identifies the
parties and the incident to which it is a response. -/
structure RelationalRecord (Person Event : Type*) where
  verdict : Verdict Person Event
  consent : Set (Wrongdoing Person Event)
  changedConduct : Set (Wrongdoing Person Event)
  freeAffection : Set (Wrongdoing Person Event)
  safeContact : Set (Wrongdoing Person Event)
  actualContact : Set (Wrongdoing Person Event)
  access : Set (Wrongdoing Person Event)
  trust : Set (Wrongdoing Person Event)
  office : Set (Wrongdoing Person Event)

structure RelationalResponse {Person Event : Type*} (wrong : Wrongdoing Person Event) where
  seeksVengeance : Bool
  evidence : RelationalRecord Person Event

variable {wrong : Wrongdoing Person Event}

def Forgiveness (r : RelationalResponse wrong) : Prop := r.seeksVengeance = false

def RelationalResponse.forgive (r : RelationalResponse wrong) : RelationalResponse wrong :=
  {r with seeksVengeance := false}

def SafeReconciliation (r : RelationalResponse wrong) : Prop :=
  Forgiveness r ∧ TruthfulCondemnation r.evidence.verdict wrong ∧ wrong ∈ r.evidence.consent ∧
    wrong ∈ r.evidence.changedConduct ∧ wrong ∈ r.evidence.freeAffection ∧
    wrong ∈ r.evidence.safeContact ∧ wrong ∈ r.evidence.actualContact

/-- A frame property of the update. The whole case record includes access, trust and office. -/
theorem forgiveness_preserves_truth_and_boundaries (r : RelationalResponse wrong) :
    Forgiveness r.forgive ∧ r.forgive.evidence = r.evidence := ⟨rfl, rfl⟩

/-- This elimination rule reads the safety requirement for this incident. -/
theorem unsafe_contact_precludes_reconciliation {r : RelationalResponse wrong}
    (danger : wrong ∉ r.evidence.safeContact) : ¬ SafeReconciliation r :=
  fun h => danger h.2.2.2.2.2.1

theorem forgiveness_with_protected_distance (wrong : Wrongdoing Person Event) :
    ∃ r : RelationalResponse wrong, ¬ Forgiveness r ∧ Forgiveness r.forgive ∧
      TruthfulCondemnation r.forgive.evidence.verdict wrong ∧
      wrong ∉ r.forgive.evidence.safeContact ∧ wrong ∉ r.forgive.evidence.actualContact ∧
      wrong ∉ r.forgive.evidence.access ∧ ¬ SafeReconciliation r.forgive := by
  let r : RelationalResponse wrong := ⟨true, ⟨{wrong}, ∅, ∅, ∅, ∅, ∅, ∅, ∅, ∅⟩⟩
  exact ⟨r, Bool.noConfusion, rfl, rfl, id, id, id, unsafe_contact_precludes_reconciliation id⟩

/-- The same people and common record support safe reunion for one incident while
recording actual but unsafe contact for another. -/
theorem safe_reconciliation_possible (a b : Wrongdoing Person Event) (different : b ≠ a) :
    ∃ record : RelationalRecord Person Event,
      SafeReconciliation (⟨false, record⟩ : RelationalResponse a) ∧
      b ∈ record.verdict ∧ b ∈ record.consent ∧ b ∈ record.changedConduct ∧
      b ∈ record.freeAffection ∧ b ∈ record.actualContact ∧ b ∉ record.safeContact ∧
      ¬ SafeReconciliation (⟨false, record⟩ : RelationalResponse b) := by
  let record : RelationalRecord Person Event :=
    ⟨{a, b}, {a, b}, {a, b}, {a, b}, {a}, {a, b}, {a}, {a}, ∅⟩
  have danger : b ∉ record.safeContact := different
  refine ⟨record, ?_, by simp [record], by simp [record], by simp [record], by simp [record],
    by simp [record], danger,
    unsafe_contact_precludes_reconciliation danger⟩
  simp [SafeReconciliation, Forgiveness, TruthfulCondemnation, record]

end Repair

/-! ## Histories of an accountable person

The clock starts in conscious exclusion under judgment. Communion and cessation are
absorbing. Each epoch spent excluded counts as one unit of punitive exposure. This
lower bound matters for proportionality. A freely given answer is additional evidence.
-/

inductive PersonalState
  | excluded | ceased | communion
  deriving DecidableEq

inductive PersonalResponse
  | unrecorded | freelyDeclines | freelyAcceptsInvitation
  deriving DecidableEq

inductive ActAuthor
  | subject | other (identifier : ℕ)
  deriving DecidableEq

/-- Each entry is an act at its index in the personal record. Assessment requires
authorship by the subject, culpability, and the gravity assigned to that act. -/
structure AssessedAct where
  author : ActAuthor
  culpable : Bool
  gravity : ℕ
  deriving DecidableEq

def AssessedAct.liability (act : AssessedAct) : ℕ :=
  if act.author = .subject ∧ act.culpable then act.gravity else 0

/-- Epoch zero is the assessment. A decision window, when finite, includes its last
epoch. Entry after an exercised veto requires an intervening free acceptance. -/
structure MoralHistory where
  state : ℕ → PersonalState
  initiallyExcluded : state 0 = .excluded
  settled : ∀ t u, t ≤ u → state t ≠ .excluded → state u = state t
  response : ℕ → PersonalResponse
  silentAfterCessation : ∀ t, state t = .ceased → response t = .unrecorded
  deadline : Option ℕ
  windowClosed : ∀ d, deadline = some d → ∀ t > d, response t = .unrecorded
  respectsRefusal : ∀ d u, response d = .freelyDeclines → d ≤ u → state u = .communion →
    ∃ v, d < v ∧ v ≤ u ∧ response v = .freelyAcceptsInvitation
  initialDebt : ℕ
  infiniteGravity : Prop
  acts : ℕ → Option AssessedAct

def MoralHistory.increment (h : MoralHistory) (t : ℕ) : ℕ :=
  if h.state t = .excluded then ((h.acts t).map AssessedAct.liability).getD 0 else 0

def MoralHistory.renewedDebt (h : MoralHistory) : ℕ → ℕ
  | 0 => 0
  | t + 1 => h.renewedDebt t + h.increment t

@[simp] theorem MoralHistory.debtStartsAtZero (h : MoralHistory) : h.renewedDebt 0 = 0 := rfl

theorem MoralHistory.debtMonotone (h : MoralHistory) : Monotone h.renewedDebt :=
  monotone_nat_of_le_succ fun _ => Nat.le_add_right _ _

theorem MoralHistory.debtSettled (h : MoralHistory) (t u : ℕ) (htu : t ≤ u)
    (settled : h.state t ≠ .excluded) : h.renewedDebt u = h.renewedDebt t := by
  induction u, htu using Nat.le_induction with
  | base => rfl
  | succ u hu ih => simp [renewedDebt, increment, h.settled t u hu settled, settled, ih]

theorem liability_agrees_of_same_record {h k : MoralHistory} (date : ℕ)
    (record : ∀ t < date, h.state t = k.state t ∧ h.acts t = k.acts t) :
    h.renewedDebt date = k.renewedDebt date := by
  induction date with
  | zero => rfl
  | succ n ih =>
    obtain ⟨hs, ha⟩ := record n (by omega)
    simp [MoralHistory.renewedDebt, MoralHistory.increment, hs, ha,
      ih (fun t ht => record t (by omega))]

def LastingState (h : MoralHistory) (s : PersonalState) : Prop :=
  ∀ᶠ t in atTop, h.state t = s

def PerpetualConsciousExclusion (h : MoralHistory) : Prop := LastingState h .excluded
def TerminalCessation (h : MoralHistory) : Prop := LastingState h .ceased
def EventualReconciliation (h : MoralHistory) : Prop := LastingState h .communion

theorem lasting_state_unique {h : MoralHistory} {s r : PersonalState}
    (hs : LastingState h s) (hr : LastingState h r) : s = r := by
  obtain ⟨t, ht, hu⟩ := (hs.and hr).exists
  exact ht.symm.trans hu

theorem settled_state_lasts {h : MoralHistory} {t : ℕ} (hs : h.state t ≠ .excluded) :
    LastingState h (h.state t) :=
  eventually_atTop.2 ⟨t, fun u hu => h.settled t u hu hs⟩

theorem perpetual_exclusion_iff (h : MoralHistory) :
    PerpetualConsciousExclusion h ↔ ∀ t, h.state t = .excluded := by
  refine ⟨fun he t => ?_, fun allExcluded => Eventually.of_forall allExcluded⟩
  by_contra hn
  exact hn (lasting_state_unique (settled_state_lasts hn) he)

theorem unique_final_state (h : MoralHistory) : ∃! s, LastingState h s := by
  by_cases he : ∀ t, h.state t = .excluded
  · have hs := (perpetual_exclusion_iff h).2 he
    exact ⟨.excluded, hs, fun _ hr => lasting_state_unique hr hs⟩
  · obtain ⟨t, ht⟩ := not_forall.mp he
    have hs := settled_state_lasts ht
    exact ⟨_, hs, fun _ hr => lasting_state_unique hr hs⟩

theorem destiny_trilemma (h : MoralHistory) :
    PerpetualConsciousExclusion h ∨ TerminalCessation h ∨ EventualReconciliation h := by
  obtain ⟨s, hs, _⟩ := unique_final_state h
  cases s <;> simp_all [PerpetualConsciousExclusion, TerminalCessation, EventualReconciliation]

/-- Dropping absorption permits a fourth behavior: the same person alternates forever. -/
theorem reversible_communion_can_escape_trilemma :
    ∃ trajectory : ℕ → PersonalState, (∀ t, trajectory t ≠ .ceased) ∧
      ¬ ∃ s, ∀ᶠ t in atTop, trajectory t = s := by
  let trajectory (t : ℕ) : PersonalState := if t % 2 = 0 then .excluded else .communion
  refine ⟨trajectory, fun t => by unfold trajectory; split <;> decide, ?_⟩
  rintro ⟨s, hs⟩
  obtain ⟨t, tailEq⟩ := eventually_atTop.1 hs
  have even := tailEq (2 * t) (by omega)
  have odd := tailEq (2 * t + 1) (by omega)
  simp only [trajectory, show 2 * t % 2 = 0 by omega, ite_true] at even
  simp only [trajectory, show ¬ (2 * t + 1) % 2 = 0 by omega, ite_false] at odd
  exact PersonalState.noConfusion (even.trans odd.symm)

/-- A finite basis bounds punitive exposure at every epoch by the liability then incurred.
Infinite original gravity is the alternative to having a finite original assessment. -/
def StrictFiniteProportionality (h : MoralHistory) : Prop :=
  h.infiniteGravity ∨ ∀ t, h.state t = .excluded → t + 1 ≤ h.initialDebt + h.renewedDebt (t + 1)

def InfiniteGuiltOrPerpetualRebellion (h : MoralHistory) : Prop :=
  h.infiniteGravity ∨ ∀ bound, ∃ t, bound < h.renewedDebt t

/-- An exercised free refusal that is never reversed in this history. Modal permission to
refuse makes a weaker claim and does not supply an instance of this premise. -/
def IrrevocableLibertarianRefusal (h : MoralHistory) : Prop :=
  ∃ t, h.state t = .excluded ∧ h.response t = .freelyDeclines ∧
    ∀ u > t, h.response u ≠ .freelyAcceptsInvitation

def EffectivePersuasion (h : MoralHistory) : Prop :=
  ∃ t, h.state t = .excluded ∧ h.response t = .freelyAcceptsInvitation ∧
    ∃ u > t, h.state u = .communion

def UniversalEffectivePersuasion {Person : Type*} (lives : Person → MoralHistory) : Prop :=
  ∀ p, EffectivePersuasion (lives p)

/-- Continued sustenance in exclusion has a horizon. At a later time the person either
enjoys communion or no longer exists. The latter discharges the condition on sustenance. -/
def SustenanceRequiresGoodEnd (h : MoralHistory) : Prop :=
  ∀ t, h.state t = .excluded → ∃ u ≥ t, h.state u ≠ .excluded

def UnendingOntologicalSustenance (h : MoralHistory) : Prop := ∀ t, h.state t ≠ .ceased

theorem good_end_iff_no_perpetual_exclusion (h : MoralHistory) :
    SustenanceRequiresGoodEnd h ↔ ¬ PerpetualConsciousExclusion h := by
  rw [perpetual_exclusion_iff]
  constructor
  · intro hg allExcluded
    obtain ⟨u, _, hu⟩ := hg 0 h.initiallyExcluded
    exact hu (allExcluded u)
  · intro hn t _
    obtain ⟨v, hv⟩ := not_forall.mp hn
    refine ⟨max t v, le_max_left .., ?_⟩
    rwa [h.settled v _ (le_max_right ..) hv]

theorem unending_sustenance_iff_no_cessation (h : MoralHistory) :
    UnendingOntologicalSustenance h ↔ ¬ TerminalCessation h := by
  constructor
  · intro hl hc
    obtain ⟨t, ht⟩ := hc.exists
    exact hl t ht
  · intro hn t ht
    have hs := settled_state_lasts (h := h) (t := t) (by simp [ht])
    rw [ht] at hs
    exact hn hs

theorem free_refusal_precludes_reconciliation {h : MoralHistory}
    (hf : IrrevocableLibertarianRefusal h) : ¬ EventualReconciliation h := by
  obtain ⟨t, _, refusal, unreversed⟩ := hf
  intro hr
  obtain ⟨n, joined⟩ := eventually_atTop.1 hr
  let u := max t n
  obtain ⟨v, hv, _, accepts⟩ := h.respectsRefusal t u refusal (le_max_left ..)
    (joined u (le_max_right ..))
  exact unreversed v hv accepts

theorem effective_persuasion_reconciles {h : MoralHistory} (hp : EffectivePersuasion h) :
    EventualReconciliation h := by
  obtain ⟨_, _, _, u, _, hu⟩ := hp
  have hs := settled_state_lasts (h := h) (t := u) (by simp [hu])
  rwa [hu] at hs

theorem universal_persuasion_restores_each {Person : Type*} {lives : Person → MoralHistory}
    (hp : UniversalEffectivePersuasion lives) (p : Person) : EventualReconciliation (lives p) :=
  effective_persuasion_reconciles (hp p)

theorem proportionate_perpetual_exclusion_requires_unbounded_liability {h : MoralHistory}
    (he : PerpetualConsciousExclusion h) (hp : StrictFiniteProportionality h) :
    InfiniteGuiltOrPerpetualRebellion h := by
  rcases hp with inf | bound
  · exact Or.inl inf
  right
  intro b
  let t := h.initialDebt + b
  have ht := bound t ((perpetual_exclusion_iff h).1 he t)
  refine ⟨t + 1, ?_⟩
  dsimp [t] at *
  omega

theorem positive_increment_iff (h : MoralHistory) (t : ℕ) :
    0 < h.increment t ↔ h.state t = .excluded ∧ ∃ a, h.acts t = some a ∧
      a.author = .subject ∧ a.culpable = true ∧ 0 < a.gravity := by
  cases ha : h.acts t with
  | none => simp [MoralHistory.increment, ha]
  | some a =>
    by_cases hs : h.state t = .excluded <;> by_cases own : a.author = .subject <;>
      cases hc : a.culpable <;> simp [MoralHistory.increment, AssessedAct.liability, ha, hs, own, hc]

/-- A finite original assessment and proportionate endless exclusion require actual
culpable acts by this subject at arbitrarily late dates. -/
theorem proportionate_exclusion_requires_later_acts {h : MoralHistory}
    (excluded : PerpetualConsciousExclusion h) (proportionate : StrictFiniteProportionality h)
    (finite : ¬ h.infiniteGravity) (date : ℕ) :
    ∃ t ≥ date, ∃ a, h.acts t = some a ∧ a.author = .subject ∧ a.culpable = true ∧ 0 < a.gravity := by
  have unbounded := (proportionate_perpetual_exclusion_requires_unbounded_liability
    excluded proportionate).resolve_left finite
  by_contra missing
  have zero (t : ℕ) (ht : date ≤ t) : h.increment t = 0 := by
    by_contra hn
    exact missing ⟨t, ht, ((positive_increment_iff h t).1 (Nat.pos_of_ne_zero hn)).2⟩
  have fixed (t : ℕ) (ht : date ≤ t) : h.renewedDebt t = h.renewedDebt date := by
    induction t, ht using Nat.le_induction with
    | base => rfl
    | succ t ht ih => simp [MoralHistory.renewedDebt, zero t ht, ih]
  obtain ⟨t, high⟩ := unbounded (h.renewedDebt date)
  rcases le_total t date with early | late
  · exact high.not_ge (h.debtMonotone early)
  · exact high.ne (fixed t late).symm

theorem finite_liability_refusal_forces_cessation {h : MoralHistory}
    (hp : StrictFiniteProportionality h) (finite : ¬ InfiniteGuiltOrPerpetualRebellion h)
    (hf : IrrevocableLibertarianRefusal h) : TerminalCessation h := by
  rcases destiny_trilemma h with he | hc | hr
  · exact False.elim (finite (proportionate_perpetual_exclusion_requires_unbounded_liability he hp))
  · exact hc
  · exact False.elim (free_refusal_precludes_reconciliation hf hr)

theorem finite_liability_sustenance_forces_reconciliation {h : MoralHistory}
    (hp : StrictFiniteProportionality h) (finite : ¬ InfiniteGuiltOrPerpetualRebellion h)
    (hl : UnendingOntologicalSustenance h) : EventualReconciliation h := by
  rcases destiny_trilemma h with he | hc | hr
  · exact False.elim (finite (proportionate_perpetual_exclusion_requires_unbounded_liability he hp))
  · exact False.elim ((unending_sustenance_iff_no_cessation h).1 hl hc)
  · exact hr

theorem cessation_ends_responses {h : MoralHistory} {d : ℕ} (ends : h.state d = .ceased) :
    ∀ u ≥ d, h.state u = .ceased ∧ h.response u = .unrecorded := by
  intro u hu
  have same := (h.settled d u hu (by simp [ends])).trans ends
  exact ⟨same, h.silentAfterCessation u same⟩

theorem settled_liability_bounded {h : MoralHistory} {s : PersonalState}
    (hs : LastingState h s) (terminal : s ≠ .excluded) : ∃ b, ∀ n, h.renewedDebt n ≤ b := by
  obtain ⟨t, ht⟩ := hs.exists
  refine ⟨h.renewedDebt t, fun n => ?_⟩
  rcases le_total n t with hn | hn
  · exact h.debtMonotone hn
  · exact (h.debtSettled t n hn (ht ▸ terminal)).le

theorem settled_unbounded_liability_iff_infinite_gravity {h : MoralHistory} {s : PersonalState}
    (hs : LastingState h s) (terminal : s ≠ .excluded) :
    InfiniteGuiltOrPerpetualRebellion h ↔ h.infiniteGravity := by
  refine ⟨fun hi => hi.elim id (fun unbounded => ?_), Or.inl⟩
  obtain ⟨b, hb⟩ := settled_liability_bounded hs terminal
  obtain ⟨n, hn⟩ := unbounded b
  exact False.elim ((hb n).not_gt hn)

/-! ## Realizability and entailment

The six premises can be asserted, denied or left open. Exact profiles specify both
truth and falsity. Positive theories below require only the premises they contain.
-/

inductive FinalityAxiom
  | proportionality | unboundedLiability | irrevocableRefusal | effectivePersuasion
  | goodEnd | unendingSustenance
  deriving DecidableEq

def FinalityAxiom.Holds (h : MoralHistory) : FinalityAxiom → Prop
  | .proportionality => StrictFiniteProportionality h
  | .unboundedLiability => InfiniteGuiltOrPerpetualRebellion h
  | .irrevocableRefusal => IrrevocableLibertarianRefusal h
  | .effectivePersuasion => EffectivePersuasion h
  | .goodEnd => SustenanceRequiresGoodEnd h
  | .unendingSustenance => UnendingOntologicalSustenance h

def AxiomProfile (h : MoralHistory) : Set FinalityAxiom := {a | a.Holds h}

open FinalityAxiom

def CompatibleProfile (p : Set FinalityAxiom) : PersonalState → Prop
  | .excluded => unendingSustenance ∈ p ∧ goodEnd ∉ p ∧ effectivePersuasion ∉ p ∧
      (proportionality ∈ p → unboundedLiability ∈ p)
  | .ceased => unendingSustenance ∉ p ∧ goodEnd ∈ p ∧ effectivePersuasion ∉ p ∧
      (unboundedLiability ∈ p → proportionality ∈ p)
  | .communion => unendingSustenance ∈ p ∧ goodEnd ∈ p ∧ irrevocableRefusal ∉ p ∧
      (unboundedLiability ∈ p → proportionality ∈ p)

theorem observed_profile_compatible {h : MoralHistory} {s : PersonalState} (hs : LastingState h s) :
    CompatibleProfile (AxiomProfile h) s := by
  have distinct : ∀ r, s ≠ r → ¬ LastingState h r :=
    fun _ hn hr => hn (lasting_state_unique hs hr)
  have terminalBudget (ht : s ≠ .excluded) (hi : InfiniteGuiltOrPerpetualRebellion h) :
      StrictFiniteProportionality h :=
    Or.inl ((settled_unbounded_liability_iff_infinite_gravity hs ht).1 hi)
  cases s with
  | excluded =>
    exact ⟨(unending_sustenance_iff_no_cessation h).2 (distinct _ (by decide)),
      fun hg => (good_end_iff_no_perpetual_exclusion h).1 hg hs,
      fun hp => distinct _ (by decide) (effective_persuasion_reconciles hp),
      proportionate_perpetual_exclusion_requires_unbounded_liability hs⟩
  | ceased =>
    exact ⟨fun hl => (unending_sustenance_iff_no_cessation h).1 hl hs,
      (good_end_iff_no_perpetual_exclusion h).2 (distinct _ (by decide)),
      fun hp => distinct _ (by decide) (effective_persuasion_reconciles hp),
      terminalBudget (by decide)⟩
  | communion =>
    exact ⟨(unending_sustenance_iff_no_cessation h).2 (distinct _ (by decide)),
      (good_end_iff_no_perpetual_exclusion h).2 (distinct _ (by decide)),
      fun hf => free_refusal_precludes_reconciliation hf hs, terminalBudget (by decide)⟩

/-! The following histories supply the converse to the compatibility test. Repeated
wrongdoing can cover exposure immediately, lag behind it, or be absent altogether. -/

private def horizonHistory (s : PersonalState) (horizon : ℕ) (reply : PersonalResponse)
    (gravity : Prop) (base : ℕ) (renews : Bool) (lag : ℕ) : MoralHistory where
  state t := if t ≤ horizon then .excluded else s
  initiallyExcluded := by simp
  settled t u htu hn := by
    by_cases ht : t ≤ horizon
    · simp [ht] at hn
    · have hu : ¬ u ≤ horizon := fun hh => ht (htu.trans hh)
      simp [ht, hu]
  response t := if t = horizon ∧ ¬ (s = .communion ∧ reply = .freelyDeclines)
    then reply else .unrecorded
  silentAfterCessation t ht := by
    by_cases eq : t = horizon <;> simp_all
  deadline := none
  windowClosed := by simp
  respectsRefusal d u hd _ hu := by
    split at hd
    · rename_i allowed
      split at hu
      · contradiction
      · exact False.elim (allowed.2 ⟨hu, hd⟩)
    · contradiction
  infiniteGravity := gravity
  initialDebt := base
  acts t := if s = .excluded ∧ renews ∧ lag ≤ t then some ⟨.subject, true, 1⟩ else none

private theorem horizon_debt (s k a i b r d t) :
    (horizonHistory s k a i b r d).renewedDebt t =
      if s = .excluded ∧ r = true then t - d else 0 := by
  induction t with
  | zero => simp [MoralHistory.renewedDebt]
  | succ t ih =>
    rw [MoralHistory.renewedDebt, ih]
    by_cases active : s = .excluded ∧ r = true
    · obtain ⟨rfl, rfl⟩ := active
      by_cases past : d ≤ t <;> simp [MoralHistory.increment, horizonHistory,
        AssessedAct.liability, past] <;> omega
    · have idle : ¬ (s = .excluded ∧ r = true ∧ d ≤ t) :=
        fun h => active ⟨h.1, h.2.1⟩
      simp [MoralHistory.increment, horizonHistory, active, idle]

private theorem horizon_lasts (s k a i b r d) : LastingState (horizonHistory s k a i b r d) s :=
  eventually_atTop.2 ⟨k + 1, fun _ ht => ite_eq_right (by omega)⟩

/-- No finite sequence of observations of exclusion, responses and accrued liability
determines the final state. The same prefix extends to each of the three futures. -/
theorem finite_observations_admit_every_destiny (n : ℕ) :
    ∃ lives : PersonalState → MoralHistory, (∀ s, LastingState (lives s) s) ∧
      ∀ s t, t ≤ n → (lives s).state t = .excluded ∧
        (lives s).response t = .unrecorded ∧ (lives s).renewedDebt t = 0 := by
  refine ⟨fun s => horizonHistory s (n + 1) .unrecorded False 0 false 0,
    fun s => horizon_lasts s .., ?_⟩
  intro s t ht
  simp only [horizon_debt]
  simp [horizonHistory, show t ≤ n + 1 by omega]

private theorem horizon_refusal (s k a i b r d) :
    IrrevocableLibertarianRefusal (horizonHistory s k a i b r d) ↔
      a = .freelyDeclines ∧ s ≠ .communion := by
  constructor
  · rintro ⟨t, _, ht, _⟩
    change (if _ then _ else _) = _ at ht
    split at ht
    · rename_i ok
      exact ⟨ht, fun hs => ok.2 ⟨hs, ht⟩⟩
    · contradiction
  · rintro ⟨rfl, hs⟩
    exact ⟨k, by simp [horizonHistory], by simp [horizonHistory, hs],
      fun u hu => by simp [horizonHistory, Nat.ne_of_gt hu]⟩

private theorem horizon_persuasion (s k a i b r d) :
    EffectivePersuasion (horizonHistory s k a i b r d) ↔
      a = .freelyAcceptsInvitation ∧ s = .communion := by
  constructor
  · rintro ⟨t, _, ht, u, _, hu⟩
    change (if _ then _ else _) = _ at ht hu
    split at ht <;> split at hu <;> simp_all
  · rintro ⟨rfl, rfl⟩
    exact ⟨k, by simp [horizonHistory], by simp [horizonHistory], k + 1, by omega,
      by simp [horizonHistory]⟩

/-- Continuations preserve the decision window fixed at assessment, the assessment
itself, and every state, response and dated act observed through the given date. -/
def AgreesThrough (k h : MoralHistory) (date : ℕ) : Prop :=
  k.deadline = h.deadline ∧ k.initialDebt = h.initialDebt ∧ (k.infiniteGravity ↔ h.infiniteGravity) ∧
    ∀ t ≤ date, k.state t = h.state t ∧ k.response t = h.response t ∧ k.acts t = h.acts t

def IrreversibleRefusalAt (h : MoralHistory) (date : ℕ) : Prop :=
  h.state date = .excluded ∧ h.response date = .freelyDeclines ∧
    ∀ k, AgreesThrough k h date → ∀ u > date, k.response u ≠ .freelyAcceptsInvitation

theorem irreversible_refusal_entails_actual_refusal {h date}
    (fixed : IrreversibleRefusalAt h date) : IrrevocableLibertarianRefusal h :=
  ⟨date, fixed.1, fixed.2.1, fixed.2.2 h ⟨rfl, rfl, Iff.rfl, fun _ _ => ⟨rfl, rfl, rfl⟩⟩⟩

theorem final_window_refusal_irreversible {h : MoralHistory} {d : ℕ}
    (window : h.deadline = some d) (excluded : h.state d = .excluded)
    (refuses : h.response d = .freelyDeclines) : IrreversibleRefusalAt h d := by
  refine ⟨excluded, refuses, fun k past u hu => ?_⟩
  rw [k.windowClosed d (past.1.trans window) u hu]
  decide

/-- Free acceptance in epoch one can be followed by admission only in epoch three. -/
private def delayedReunion : MoralHistory where
  state := (horizonHistory .communion 2 .unrecorded False 1 false 0).state
  initiallyExcluded := rfl
  settled := (horizonHistory .communion 2 .unrecorded False 1 false 0).settled
  response t := if t = 0 then .freelyDeclines else if t = 1 then .freelyAcceptsInvitation else .unrecorded
  silentAfterCessation t ht := by
    change (if t ≤ 2 then PersonalState.excluded else .communion) = .ceased at ht
    split at ht <;> contradiction
  deadline := none
  windowClosed := by simp
  respectsRefusal d u hd _ hu := by
    have hd' : d = 0 := by
      split at hd
      · assumption
      · split at hd <;> contradiction
    have hu' : 2 < u := by simpa [horizonHistory, apply_ite] using hu
    exact ⟨1, by omega, by omega, rfl⟩
  initialDebt := 1
  infiniteGravity := False
  acts _ := none

theorem unreversed_refusal_can_admit_a_reconciled_continuation :
    ∃ h k, AgreesThrough k h 0 ∧ IrrevocableLibertarianRefusal h ∧
      k.response 1 = .freelyAcceptsInvitation ∧ k.state 2 = .excluded ∧
      EffectivePersuasion k ∧ ¬ IrrevocableLibertarianRefusal k ∧ ¬ IrreversibleRefusalAt h 0 := by
  let h := horizonHistory .excluded 0 .freelyDeclines False 1 false 0
  have shared : AgreesThrough delayedReunion h 0 := by
    refine ⟨rfl, rfl, Iff.rfl, fun t ht => ?_⟩
    obtain rfl := Nat.eq_zero_of_le_zero ht
    exact ⟨rfl, rfl, rfl⟩
  have persuaded : EffectivePersuasion delayedReunion := ⟨1, rfl, rfl, 3, by decide, rfl⟩
  exact ⟨h, delayedReunion, shared, (horizon_refusal ..).2 ⟨rfl, by decide⟩, rfl, rfl,
    persuaded, fun hf => free_refusal_precludes_reconciliation hf (effective_persuasion_reconciles persuaded),
    fun fixed => fixed.2.2 delayedReunion shared 1 (by decide) rfl⟩

private def lastDecision (s : PersonalState) : MoralHistory :=
  { horizonHistory s 0 .freelyDeclines False 1 false 0 with
    deadline := some 0
    windowClosed := by
      rintro d hd t ht
      obtain rfl : 0 = d := Option.some.inj hd
      simp [horizonHistory, Nat.ne_of_gt ht] }

theorem irreversible_refusal_excludes_communion_in_every_continuation {h : MoralHistory} {d : ℕ}
    (fixed : IrreversibleRefusalAt h d) {k : MoralHistory} (shared : AgreesThrough k h d) :
    ∀ u ≥ d, k.state u ≠ .communion := by
  intro u later joined
  have refuses := (shared.2.2.2 d le_rfl).2.1.trans fixed.2.1
  obtain ⟨v, afterDecision, _, accepts⟩ := k.respectsRefusal d u refuses later joined
  exact fixed.2.2 k shared v afterDecision accepts

theorem irreversible_refusal_allows_distinct_destinies :
    ∃ h k, PerpetualConsciousExclusion h ∧ TerminalCessation k ∧ AgreesThrough k h 0 ∧
      IrreversibleRefusalAt h 0 ∧ IrreversibleRefusalAt k 0 := by
  refine ⟨lastDecision .excluded, lastDecision .ceased, horizon_lasts .excluded 0 .freelyDeclines False 1 false 0,
    horizon_lasts .ceased 0 .freelyDeclines False 1 false 0, ⟨rfl, rfl, Iff.rfl, ?_⟩,
    final_window_refusal_irreversible rfl rfl rfl, final_window_refusal_irreversible rfl rfl rfl⟩
  intro t ht
  obtain rfl := Nat.eq_zero_of_le_zero ht
  exact ⟨rfl, rfl, rfl⟩

private theorem horizon_state_iff (s k a i b r d x) :
    LastingState (horizonHistory s k a i b r d) x ↔ s = x :=
  ⟨lasting_state_unique (horizon_lasts ..), fun he => he ▸ horizon_lasts ..⟩

private theorem horizon_unbounded (s k a i b r d) :
    InfiniteGuiltOrPerpetualRebellion (horizonHistory s k a i b r d) ↔
      i ∨ (s = .excluded ∧ r = true) := by
  simp only [InfiniteGuiltOrPerpetualRebellion, horizon_debt]
  by_cases hn : s = .excluded ∧ r = true
  · have hu : ∀ bound : ℕ, ∃ t : ℕ, bound < t - d :=
      fun bound => ⟨bound + d + 1, by omega⟩
    simp [horizonHistory, hn, hu]
  · simp [horizonHistory, hn]

private theorem horizon_exclusion_proportion (a r d) :
    StrictFiniteProportionality (horizonHistory .excluded 0 a False 0 r d) ↔
      r = true ∧ d = 0 := by
  simp only [StrictFiniteProportionality, horizon_debt]
  simp only [horizonHistory, ite_self, true_and, Nat.zero_add,
    true_implies, false_or]
  constructor
  · intro h
    have h0 := h 0
    cases r <;> simp_all
    omega
  · rintro ⟨rfl, rfl⟩
    simp

private theorem horizon_terminal_proportion (s a i b) (hs : s ≠ .excluded) :
    StrictFiniteProportionality (horizonHistory s 0 a i b false 0) ↔ i ∨ 1 ≤ b := by
  simp only [StrictFiniteProportionality, horizon_debt]
  apply or_congr_right
  constructor
  · intro h
    simpa [horizonHistory] using h 0 (by simp [horizonHistory])
  · intro hb t ht
    cases t <;> simp_all [horizonHistory]

/-- Every admissible signed profile is realized by events and liability on an actual
history. Consequently no additional incompatibilities follow from the six premises. -/
theorem exact_profile_realizability (p : Set FinalityAxiom) (s : PersonalState) :
    (∃ h, LastingState h s ∧ AxiomProfile h = p) ↔ CompatibleProfile p s := by
  classical
  constructor
  · rintro ⟨h, hs, rfl⟩
    exact observed_profile_compatible hs
  · intro hc
    let reply : PersonalResponse :=
      if irrevocableRefusal ∈ p then .freelyDeclines
      else if effectivePersuasion ∈ p then .freelyAcceptsInvitation else .unrecorded
    cases s with
    | excluded =>
      obtain ⟨hl, hg, he, bound⟩ := hc
      let renews := decide (unboundedLiability ∈ p)
      let lag := if proportionality ∈ p then 0 else 1
      refine ⟨horizonHistory .excluded 0 reply False 0 renews lag, horizon_lasts .., ?_⟩
      ext ax
      change ax.Holds _ ↔ _
      cases ax <;> simp only [FinalityAxiom.Holds, horizon_exclusion_proportion,
        horizon_unbounded, horizon_refusal, horizon_persuasion, good_end_iff_no_perpetual_exclusion,
        unending_sustenance_iff_no_cessation, PerpetualConsciousExclusion, TerminalCessation,
        horizon_state_iff] <;> simp_all [renews, lag, reply, apply_ite]
    | ceased =>
      obtain ⟨hl, hg, he, bound⟩ := hc
      refine ⟨horizonHistory .ceased 0 reply (unboundedLiability ∈ p)
        (if proportionality ∈ p then 1 else 0) false 0, horizon_lasts .., ?_⟩
      ext ax
      change ax.Holds _ ↔ _
      cases ax <;> simp only [FinalityAxiom.Holds, horizon_terminal_proportion .ceased _ _ _ (by decide),
        horizon_unbounded, horizon_refusal, horizon_persuasion, good_end_iff_no_perpetual_exclusion,
        unending_sustenance_iff_no_cessation, PerpetualConsciousExclusion, TerminalCessation,
        horizon_state_iff] <;> simp_all [reply, apply_ite]
    | communion =>
      obtain ⟨hl, hg, hf, bound⟩ := hc
      refine ⟨horizonHistory .communion 0 reply (unboundedLiability ∈ p)
        (if proportionality ∈ p then 1 else 0) false 0, horizon_lasts .., ?_⟩
      ext ax
      change ax.Holds _ ↔ _
      cases ax <;> simp only [FinalityAxiom.Holds, horizon_terminal_proportion .communion _ _ _ (by decide),
        horizon_unbounded, horizon_refusal, horizon_persuasion, good_end_iff_no_perpetual_exclusion,
        unending_sustenance_iff_no_cessation, PerpetualConsciousExclusion, TerminalCessation,
        horizon_state_iff] <;> simp_all [reply, apply_ite]

/-- A partly specified worldview may deny some premises while leaving others open. -/
theorem partial_theory_admits_destiny (affirmed denied : Set FinalityAxiom) (s : PersonalState) :
    (∃ h, LastingState h s ∧ affirmed ⊆ AxiomProfile h ∧ Disjoint denied (AxiomProfile h)) ↔
      ∃ p, CompatibleProfile p s ∧ affirmed ⊆ p ∧ Disjoint denied p := by
  constructor
  · rintro ⟨h, hs, ha, hd⟩
    exact ⟨AxiomProfile h, observed_profile_compatible hs, ha, hd⟩
  · rintro ⟨p, hc, ha, hd⟩
    obtain ⟨h, hs, rfl⟩ := (exact_profile_realizability p s).2 hc
    exact ⟨h, hs, ha, hd⟩

/-- Exact feasibility for populations allows different personal histories and outcomes. -/
theorem population_profile_realizability {Person : Type*} (profile : Person → Set FinalityAxiom)
    (destiny : Person → PersonalState) :
    (∃ lives : Person → MoralHistory, ∀ p, LastingState (lives p) (destiny p) ∧
      AxiomProfile (lives p) = profile p) ↔ ∀ p, CompatibleProfile (profile p) (destiny p) := by
  constructor
  · rintro ⟨lives, h⟩ p
    exact (exact_profile_realizability ..).1 ⟨lives p, h p⟩
  · intro h
    exact Classical.axiomOfChoice fun p => (exact_profile_realizability ..).2 (h p)

/-- Asserted premises restrict which states remain open. Unasserted premises are free. -/
def OpenDestiny (required : Set FinalityAxiom) : PersonalState → Prop
  | .excluded => goodEnd ∉ required ∧ effectivePersuasion ∉ required
  | .ceased => unendingSustenance ∉ required ∧ effectivePersuasion ∉ required
  | .communion => irrevocableRefusal ∉ required

private def maximalProfile : PersonalState → Set FinalityAxiom
  | .excluded => {a | a ≠ goodEnd ∧ a ≠ effectivePersuasion}
  | .ceased => {a | a ≠ unendingSustenance ∧ a ≠ effectivePersuasion}
  | .communion => {a | a ≠ irrevocableRefusal}

private theorem maximal_compatible (s : PersonalState) : CompatibleProfile (maximalProfile s) s := by
  cases s <;> simp [CompatibleProfile, maximalProfile]

theorem positive_theory_admits_destiny (required : Set FinalityAxiom) (s : PersonalState) :
    (∃ h, required ⊆ AxiomProfile h ∧ LastingState h s) ↔ OpenDestiny required s := by
  constructor
  · rintro ⟨h, sub, hs⟩
    have hc := observed_profile_compatible hs
    cases s <;> simp only [CompatibleProfile, OpenDestiny] at hc ⊢ <;> grind [Set.Subset]
  · intro ho
    obtain ⟨h, hs, hp⟩ := (exact_profile_realizability ..).2 (maximal_compatible s)
    refine ⟨h, hp ▸ ?_, hs⟩
    cases s <;> simp only [OpenDestiny] at ho <;> intro a ha <;>
      simp only [maximalProfile, Set.mem_ofPred_eq] <;> grind

def ConsistentTheory (required : Set FinalityAxiom) : Prop := ∃ h, required ⊆ AxiomProfile h

def ForcesDestiny (required : Set FinalityAxiom) (s : PersonalState) : Prop :=
  ∀ h, required ⊆ AxiomProfile h → LastingState h s

theorem positive_theory_consistent_iff (required : Set FinalityAxiom) :
    ConsistentTheory required ↔ ¬ (irrevocableRefusal ∈ required ∧ effectivePersuasion ∈ required) ∧
      ¬ (irrevocableRefusal ∈ required ∧ goodEnd ∈ required ∧ unendingSustenance ∈ required) := by
  have hex : ConsistentTheory required ↔ OpenDestiny required .excluded ∨
      OpenDestiny required .ceased ∨ OpenDestiny required .communion := by
    constructor
    · rintro ⟨h, hh⟩
      obtain ⟨s, hs, _⟩ := unique_final_state h
      have ho := (positive_theory_admits_destiny required s).1 ⟨h, hh, hs⟩
      cases s <;> simp_all
    · have witness (s) (hs : OpenDestiny required s) : ConsistentTheory required := by
        obtain ⟨h, hh, _⟩ := (positive_theory_admits_destiny ..).2 hs
        exact ⟨h, hh⟩
      exact fun ho => ho.elim (witness _) (Or.elim · (witness _) (witness _))
  rw [hex]
  unfold OpenDestiny
  tauto

private theorem forces_iff_unique_open (required : Set FinalityAxiom) (s : PersonalState) :
    ForcesDestiny required s ↔
      (OpenDestiny required .excluded → .excluded = s) ∧
      (OpenDestiny required .ceased → .ceased = s) ∧
      (OpenDestiny required .communion → .communion = s) := by
  constructor
  · intro hf
    have unique (r) (hr : OpenDestiny required r) : r = s := by
      obtain ⟨h, sub, hs⟩ := (positive_theory_admits_destiny ..).2 hr
      exact lasting_state_unique hs (hf h sub)
    exact ⟨unique _, unique _, unique _⟩
  · rintro ⟨he, hc, hr⟩ h hh
    obtain ⟨r, hs, _⟩ := unique_final_state h
    have ho := (positive_theory_admits_destiny ..).1 ⟨h, hh, hs⟩
    have eq : r = s := by cases r <;> first | exact he ho | exact hc ho | exact hr ho
    exact eq ▸ hs

theorem forces_exclusion_iff {required : Set FinalityAxiom} (hc : ConsistentTheory required) :
    ForcesDestiny required .excluded ↔ irrevocableRefusal ∈ required ∧ unendingSustenance ∈ required := by
  have := (positive_theory_consistent_iff _).1 hc
  simp [forces_iff_unique_open, OpenDestiny]
  tauto

theorem forces_cessation_iff {required : Set FinalityAxiom} (hc : ConsistentTheory required) :
    ForcesDestiny required .ceased ↔ irrevocableRefusal ∈ required ∧ goodEnd ∈ required := by
  have := (positive_theory_consistent_iff _).1 hc
  simp [forces_iff_unique_open, OpenDestiny]
  tauto

theorem forces_reconciliation_iff {required : Set FinalityAxiom} (hc : ConsistentTheory required) :
    ForcesDestiny required .communion ↔ effectivePersuasion ∈ required ∨
      (goodEnd ∈ required ∧ unendingSustenance ∈ required) := by
  have := (positive_theory_consistent_iff _).1 hc
  simp [forces_iff_unique_open, OpenDestiny]
  tauto

/-- Eventual personal reception by everyone can have arbitrarily late times of reception. -/
theorem universal_restoration_without_common_deadline :
    ∃ lives : ℕ → MoralHistory, UniversalEffectivePersuasion lives ∧
      ¬ ∃ t, ∀ p, (lives p).state t = .communion := by
  refine ⟨fun p => horizonHistory .communion p .freelyAcceptsInvitation False 0 false 0,
    fun p => (horizon_persuasion ..).2 ⟨rfl, rfl⟩, ?_⟩
  rintro ⟨t, ht⟩
  simpa [horizonHistory] using ht t

/-! ## Population histories

An open assessment is a stage in its own right. Only the embedding of personal
postjudgment records carries their absorption law. Restricting a population
preserves the full dated record of each included person. -/

inductive Stage
  | openCase | assessed (state : PersonalState)
  deriving DecidableEq

@[match_pattern] abbrev Stage.torment := Stage.assessed .excluded
@[match_pattern] abbrev Stage.extinct := Stage.assessed .ceased
@[match_pattern] abbrev Stage.communion := Stage.assessed .communion

abbrev History (P : Type*) := P → ℕ → Stage
def Tail (p : ℕ → Prop) : Prop := ∀ᶠ t in atTop, p t
def Settles {P : Type*} (w : History P) (p : P) (s : Stage) : Prop := Tail fun t => w p t = s

def toHistory {P : Type*} (lives : P → MoralHistory) : History P
  | _, 0 => .openCase
  | p, n + 1 => .assessed ((lives p).state n)

theorem settles_toHistory_iff {P : Type*} (lives : P → MoralHistory) (p : P) (s : PersonalState) :
    Settles (toHistory lives) p (.assessed s) ↔ LastingState (lives p) s := by
  constructor
  · intro settled
    obtain ⟨n, hn⟩ := eventually_atTop.1 settled
    exact eventually_atTop.2 ⟨n, fun t ht => Stage.assessed.inj (hn (t + 1) (by omega))⟩
  · intro lasting
    obtain ⟨n, hn⟩ := eventually_atTop.1 lasting
    refine eventually_atTop.2 ⟨n + 1, fun t ht => ?_⟩
    cases t with
    | zero => omega
    | succ t => exact congrArg Stage.assessed (hn t (by omega))

theorem settles_restrict {P Q : Type*} (w : History P) (includePerson : Q → P) (q : Q) (s : Stage) :
    Settles (w ∘ includePerson) q s ↔ Settles w (includePerson q) s := Iff.rfl

section Population
variable {P : Type*}

def Closed (w : History P) : Prop :=
  ∀ p, Settles w p .communion ∨ Settles w p .torment ∨ Settles w p .extinct

def ECT (w : History P) : Prop :=
  (∃ p, Settles w p .torment) ∧ ∀ p, Settles w p .communion ∨ Settles w p .torment

def CI (w : History P) : Prop :=
  (∃ p, Settles w p .extinct) ∧ ∀ p, Settles w p .communion ∨ Settles w p .extinct

def UR (w : History P) : Prop := ∀ p, Settles w p .communion
def Mixed (w : History P) : Prop := (∃ p, Settles w p .torment) ∧ ∃ p, Settles w p .extinct
def ActualLoss (w : History P) : Prop := ∃ p, ¬ Settles w p .communion
def AllEndure (w : History P) : Prop := ∀ p, Tail fun t => w p t ≠ .extinct
def NoEndlessTorment (w : History P) : Prop := ∀ p, ¬ Settles w p .torment

private theorem incompatible_tails {w : History P} {p a b} (ne : a ≠ b)
    (ha : Settles w p a) (hb : Settles w p b) : False := by
  obtain ⟨_, ea, eb⟩ := (ha.and hb).exists
  exact ne (ea.symm.trans eb)

theorem closed_toHistory (lives : P → MoralHistory) : Closed (toHistory lives) := by
  intro p
  simp only [Stage.communion, Stage.torment, Stage.extinct, settles_toHistory_iff]
  rcases destiny_trilemma (lives p) with h | h | h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)
  · exact Or.inl h

private theorem enduring_iff {w : History P} (closed : Closed w) :
    AllEndure w ↔ ∀ p, ¬ Settles w p .extinct := by
  constructor
  · intro live p dead
    obtain ⟨_, alive, extinct⟩ := ((live p).and dead).exists
    exact alive extinct
  · intro none p
    rcases closed p with h | h | h
    · exact h.mono fun _ eq => eq ▸ (by decide : Stage.communion ≠ .extinct)
    · exact h.mono fun _ eq => eq ▸ (by decide : Stage.torment ≠ .extinct)
    · exact False.elim (none p h)

private theorem exclusive_personal_tails (w : History P) (p : P) :
    (Settles w p .communion → ¬ Settles w p .torment) ∧
    (Settles w p .communion → ¬ Settles w p .extinct) ∧
    (Settles w p .torment → ¬ Settles w p .extinct) :=
  ⟨incompatible_tails (by decide), incompatible_tails (by decide), incompatible_tails (by decide)⟩

theorem population_observations_exact {w : History P} (closed : Closed w) :
    (ECT w ↔ ActualLoss w ∧ AllEndure w) ∧ (CI w ↔ ActualLoss w ∧ NoEndlessTorment w) ∧
      (UR w ↔ AllEndure w ∧ NoEndlessTorment w) := by
  rw [enduring_iff closed]
  unfold ECT CI UR ActualLoss NoEndlessTorment
  have exclusive := exclusive_personal_tails w
  unfold Closed at closed
  grind

theorem population_outcomes_exclusive (w : History P) :
    (ECT w → ¬ CI w) ∧ (CI w → ¬ UR w) ∧ (UR w → ¬ ECT w) := by
  have exclusive := exclusive_personal_tails w
  unfold ECT CI UR
  grind

theorem population_trilemma_iff {w : History P} (closed : Closed w) :
    (ECT w ∨ CI w ∨ UR w) ↔ ¬ Mixed w := by
  have exclusive := exclusive_personal_tails w
  unfold ECT CI UR Mixed
  unfold Closed at closed
  grind

theorem population_finality_of_personal_histories (lives : P → MoralHistory) :
    (ECT (toHistory lives) ↔ (∀ p, UnendingOntologicalSustenance (lives p)) ∧
      ∃ p, ¬ SustenanceRequiresGoodEnd (lives p)) ∧
    (CI (toHistory lives) ↔ (∀ p, SustenanceRequiresGoodEnd (lives p)) ∧
      ∃ p, ¬ UnendingOntologicalSustenance (lives p)) ∧
    (UR (toHistory lives) ↔ ∀ p, SustenanceRequiresGoodEnd (lives p) ∧
      UnendingOntologicalSustenance (lives p)) := by
  simp only [ECT, CI, UR, Stage.torment, Stage.extinct, Stage.communion, settles_toHistory_iff,
    good_end_iff_no_perpetual_exclusion, unending_sustenance_iff_no_cessation,
    TerminalCessation, PerpetualConsciousExclusion, not_not]
  have cover := closed_toHistory lives
  have exclusive := exclusive_personal_tails (toHistory lives)
  simp only [Closed, Stage.torment, Stage.extinct, Stage.communion, settles_toHistory_iff] at cover exclusive
  grind

theorem mixed_and_open_population_histories :
    (∃ lives : Bool → MoralHistory, Mixed (toHistory lives) ∧ ¬ (ECT (toHistory lives) ∨
      CI (toHistory lives) ∨ UR (toHistory lives))) ∧
    ∃ w : History Unit, ¬ Closed w ∧ ¬ (ECT w ∨ CI w ∨ UR w) := by
  let lives (p : Bool) := horizonHistory (if p then .excluded else .ceased) 0 .unrecorded False 1 false 0
  have mixed : Mixed (toHistory lives) :=
    ⟨⟨true, (settles_toHistory_iff ..).2 (horizon_lasts ..)⟩,
      ⟨false, (settles_toHistory_iff ..).2 (horizon_lasts ..)⟩⟩
  let w : History Unit := fun _ _ => .openCase
  have openCase : Settles w () .openCase := Eventually.of_forall fun _ => rfl
  have absent (s) : ¬ Settles w () (.assessed s) := incompatible_tails (fun eq => Stage.noConfusion eq) openCase
  exact ⟨⟨lives, mixed, fun h => (population_trilemma_iff (closed_toHistory _)).1 h mixed⟩,
    w, by simp [Closed, absent, Stage.communion, Stage.torment, Stage.extinct],
    by simp [ECT, CI, UR, absent, Stage.communion, Stage.torment, Stage.extinct]⟩

end Population

/-! ## What an outcome means for the injured person

A schedule records actual deliveries at particular epochs. The victim can receive a
delivery only while present. Past reception and future access have different quantifiers.
-/

section Delivery

variable {Person Event Good Choice Remedy : Type*}

def ReceivesRedressAt (lives : Person → MoralHistory) (loss : VictimLoss Person Event Good Choice)
    (schedule : DeliverySchedule Person Event Good Choice Remedy) (t : ℕ) : Prop :=
  (lives loss.wrong.victim).state t ≠ .ceased ∧
    ∃ repair, repair ∈ schedule.delivered t ∧ EffectiveRedress schedule.verdict loss repair

/-- Payment against a particular issuance requires credit to its serial, even when a
later issuance has the same bearer, loss and remedy. Receipt is independent of waiver. -/
def ReceivesClaimAt (lives : Person → MoralHistory) (claim : RemedyClaim Person Event Good Choice Remedy)
    (schedule : DeliverySchedule Person Event Good Choice Remedy) (t : ℕ) : Prop :=
  claim.bearer = claim.wrong.wrong.victim ∧ (lives claim.bearer).state t ≠ .ceased ∧
    ∃ r ∈ schedule.delivered t, EffectiveRedress schedule.verdict claim.wrong r ∧
      claim.wrong.required ≤ r.credit claim

theorem receives_iff_credited_claim {lives : Person → MoralHistory}
    {loss : VictimLoss Person Event Good Choice} {schedule : DeliverySchedule Person Event Good Choice Remedy}
    {t : ℕ} : ReceivesRedressAt lives loss schedule t ↔
      ∃ c, c.wrong = loss ∧ ReceivesClaimAt lives c schedule t := by
  constructor
  · rintro ⟨alive, r, sent, effective⟩
    obtain ⟨_, c, bearer, incident, credit⟩ := effective .addressesDeprivation
    subst loss
    exact ⟨c, rfl, bearer, bearer ▸ alive, r, sent, effective, credit⟩
  · rintro ⟨c, rfl, bearer, alive, r, sent, effective, _⟩
    exact ⟨bearer ▸ alive, r, sent, effective⟩

theorem distinct_claims_on_one_shipment {lives : Person → MoralHistory}
    {schedule : DeliverySchedule Person Event Good Choice Remedy} {t : ℕ} {r}
    {a b : RemedyClaim Person Event Good Choice Remedy}
    (single : schedule.delivered t = [r]) (different : a ≠ b)
    (first : ReceivesClaimAt lives a schedule t) (second : ReceivesClaimAt lives b schedule t) :
    a.wrong.required + b.wrong.required ≤ r.quantity := by
  classical
  obtain ⟨_, _, ra, sentA, _, creditA⟩ := first
  obtain ⟨_, _, rb, sentB, _, creditB⟩ := second
  rw [single, List.mem_singleton] at sentA sentB
  subst ra rb
  have stock := r.budget {a, b}
  simp [different] at stock
  omega

def ContinuingCareFrom (lives : Person → MoralHistory) (loss : VictimLoss Person Event Good Choice)
    (schedule : DeliverySchedule Person Event Good Choice Remedy) (start : ℕ) : Prop :=
  ∀ t ≥ start, ReceivesRedressAt lives loss schedule t

def RecurringRedress (lives : Person → MoralHistory) (loss : VictimLoss Person Event Good Choice)
    (schedule : DeliverySchedule Person Event Good Choice Remedy) : Prop :=
  ∀ horizon, ∃ t ≥ horizon, ReceivesRedressAt lives loss schedule t

theorem continuing_care_recurs {lives : Person → MoralHistory} {loss : VictimLoss Person Event Good Choice}
    {schedule : DeliverySchedule Person Event Good Choice Remedy} {start : ℕ}
    (care : ContinuingCareFrom lives loss schedule start) : RecurringRedress lives loss schedule :=
  fun horizon => ⟨max start horizon, le_max_right .., care _ (le_max_left ..)⟩

theorem omitted_condition_prevents_reception (omitted : RedressCondition) :
    ∃ (lives : Bool → MoralHistory) (schedule : DeliverySchedule Bool Bool Bool Bool Bool) (r : _),
      (lives deniedCare.wrong.victim).state 0 = .excluded ∧ schedule.delivered 0 = [r] ∧
      r.quantity = 1 ∧ (∀ c ≠ omitted, c.Holds schedule.verdict deniedCare r) ∧
      ¬ ReceivesRedressAt lives deniedCare schedule 0 := by
  obtain ⟨s, r, sent, stock, others, _, fails⟩ := each_redress_condition_independent omitted
  refine ⟨fun _ => horizonHistory .excluded 0 .unrecorded False 0 false 0,
    s, r, rfl, sent, stock, others, ?_⟩
  rintro ⟨_, other, delivered, effective⟩
  rw [sent, List.mem_singleton] at delivered
  exact fails (delivered ▸ effective)

theorem release_preserves_reception (l : AccountabilityLedger Person Event Good Choice Remedy)
    (w : WaiverRequest Person Event Good Choice Remedy) (lives : Person → MoralHistory)
    (loss : VictimLoss Person Event Good Choice) (t : ℕ) :
    ReceivesRedressAt lives loss (l.release w).schedule t ↔ ReceivesRedressAt lives loss l.schedule t := by
  classical
  by_cases h : ScopedVoluntaryWaiver l w <;> simp [AccountabilityLedger.release, h]

theorem recurring_redress_requires_victim_continuance {lives : Person → MoralHistory}
    {loss : VictimLoss Person Event Good Choice} {schedule : DeliverySchedule Person Event Good Choice Remedy}
    (care : RecurringRedress lives loss schedule) : UnendingOntologicalSustenance (lives loss.wrong.victim) := by
  apply (unending_sustenance_iff_no_cessation _).2
  intro hc
  obtain ⟨n, hn⟩ := eventually_atTop.1 hc
  obtain ⟨t, ht, alive, _⟩ := care n
  exact alive (hn t ht)

theorem one_effective_delivery_compatible_with_cessation :
    ∃ (lives : Bool → MoralHistory) (schedule : DeliverySchedule Bool Bool Bool Bool Bool), TerminalCessation (lives deniedCare.wrong.victim) ∧
      ReceivesRedressAt lives deniedCare schedule 0 ∧ ¬ RecurringRedress lives deniedCare schedule ∧
      ∀ start, ¬ ContinuingCareFrom lives deniedCare schedule start := by
  obtain ⟨s, repair, sent, hr⟩ := effective_redress_possible
  let lives := fun _ : Bool => horizonHistory .ceased 0 .unrecorded False 1 false 0
  have hc : TerminalCessation (lives deniedCare.wrong.victim) := horizon_lasts ..
  have ends : ¬ RecurringRedress lives deniedCare s := fun care =>
    (unending_sustenance_iff_no_cessation _).1 (recurring_redress_requires_victim_continuance care) hc
  exact ⟨lives, s, hc, ⟨by decide, repair, by simp [sent], hr⟩, ends, fun _ care => ends (continuing_care_recurs care)⟩

theorem recurring_victim_redress_compatible_with_each_offender_destiny (s : PersonalState) :
    ∃ (lives : Bool → MoralHistory) (schedule : DeliverySchedule Bool Bool Bool Bool Bool), LastingState (lives deniedCare.wrong.offender) s ∧
      EventualReconciliation (lives deniedCare.wrong.victim) ∧ RecurringRedress lives deniedCare schedule := by
  obtain ⟨book, repair, _, hr⟩ := effective_redress_possible
  let lives (p : Bool) := horizonHistory (if p then s else .communion) 0 .unrecorded False 1 false 0
  refine ⟨lives, {book with delivered := fun _ => [repair]}, horizon_lasts .., horizon_lasts ..,
    fun n => ⟨n + 1, by omega, ?_, repair, List.mem_singleton_self _, hr⟩⟩
  simp [lives, deniedCare, horizonHistory]

theorem universal_restoration_can_leave_deprivation_unrepaired :
    ∃ (lives : Bool → MoralHistory) (schedule : DeliverySchedule Bool Bool Bool Bool Bool), UniversalEffectivePersuasion lives ∧
      (∀ t, ¬ ReceivesRedressAt lives deniedCare schedule t) ∧
      ∀ t, ∃ repair, repair ∈ schedule.delivered t ∧
        ∀ c ≠ RedressCondition.addressesDeprivation, c.Holds schedule.verdict deniedCare repair := by
  obtain ⟨book, repair, _, _, others, _, fails⟩ := each_redress_condition_independent .addressesDeprivation
  refine ⟨fun _ => horizonHistory .communion 0 .freelyAcceptsInvitation False 1 false 0,
    {book with delivered := fun _ => [repair]}, fun _ => (horizon_persuasion ..).2 ⟨rfl, rfl⟩, ?_,
    fun _ => ⟨repair, List.mem_singleton_self _, others⟩⟩
  rintro t ⟨_, r, eq, hr⟩
  exact fails ((List.mem_singleton.mp eq) ▸ hr)

def repeatedLoss : VictimLoss Bool Bool Bool Bool :=
  {deniedCare with wrong := {deniedCare.wrong with event := true}}

private def unitShipment (loss : VictimLoss Bool Bool Bool Bool) :=
  shipment (careClaim loss false) loss.wrong.victim loss.deprivedGood loss.required
    (fun _ _ => True) (fun _ _ => True)

private theorem unitShipment_effective (loss : VictimLoss Bool Bool Bool Bool) :
    EffectiveRedress Set.univ loss (unitShipment loss) := by
  intro c
  cases c with
  | addressesDeprivation =>
    exact ⟨rfl, careClaim loss false, rfl, rfl, by simp [unitShipment, shipment]⟩
  | _ => first | rfl | trivial

/-- Both wrongs are condemned. Only the credited incident is repaired at each date. -/
theorem repeated_incidents_require_separate_credit :
    ∃ (lives : Bool → MoralHistory) (s : DeliverySchedule Bool Bool Bool Bool Bool),
      deniedCare.wrong ∈ s.verdict ∧ repeatedLoss.wrong ∈ s.verdict ∧
      ReceivesRedressAt lives deniedCare s 0 ∧ ¬ ReceivesRedressAt lives repeatedLoss s 0 ∧
      ReceivesRedressAt lives repeatedLoss s 1 ∧ ¬ ReceivesRedressAt lives deniedCare s 1 := by
  let lives := fun _ : Bool => horizonHistory .excluded 0 .unrecorded False 0 false 0
  let s : DeliverySchedule Bool Bool Bool Bool Bool :=
    ⟨Set.univ, fun t => if t = 0 then [unitShipment deniedCare]
      else if t = 1 then [unitShipment repeatedLoss] else []⟩
  have separate (a b : VictimLoss Bool Bool Bool Bool) (hne : a ≠ b) :
      ¬ EffectiveRedress Set.univ b (unitShipment a) := by
    intro hb
    have bound := two_losses_require_combined_quantity hne (unitShipment_effective a) hb
    change a.required + b.required ≤ a.required at bound
    have positive := b.nonzero
    omega
  refine ⟨lives, s, trivial, trivial, ⟨by decide, _, List.mem_singleton_self _, unitShipment_effective _⟩, ?_,
    ⟨by decide, _, List.mem_singleton_self _, unitShipment_effective _⟩, ?_⟩
  · rintro ⟨_, r, sent, hr⟩
    obtain rfl := List.mem_singleton.mp sent
    exact separate deniedCare repeatedLoss (by decide) hr
  · rintro ⟨_, r, sent, hr⟩
    obtain rfl := List.mem_singleton.mp sent
    exact separate repeatedLoss deniedCare (by decide) hr

structure PublicCorrection (Person Event : Type*) where
  affected : Wrongdoing Person Event → Set Person
  correctedAttribution : Person → Set (Wrongdoing Person Event)
  receivedRecognition : Person → Set (Wrongdoing Person Event)

def Vindicated (verdict : Verdict Person Event) (record : PublicCorrection Person Event)
    (wrong : Wrongdoing Person Event) : Prop :=
  wrong ∈ verdict ∧ (record.affected wrong).Nonempty ∧
    (∀ witness ∈ record.affected wrong, wrong ∈ record.correctedAttribution witness) ∧
    wrong ∈ record.receivedRecognition wrong.victim

/-- The affected audience has heard the correction and the subject has received
recognition. The delivered good still leaves the lost choice unavailable. -/
theorem vindication_can_precede_recovery_of_agency :
    ∃ (record : PublicCorrection Bool Bool) (s : DeliverySchedule Bool Bool Bool Bool Bool) (r : _),
      Vindicated s.verdict record deniedCare.wrong ∧ s.delivered 0 = [r] ∧
      (∀ c ≠ RedressCondition.restoresAgency, c.Holds s.verdict deniedCare r) ∧
      deniedCare.lostChoice ∉ r.available deniedCare.wrong.victim := by
  obtain ⟨s, r, sent, _, others, missing, _⟩ := each_redress_condition_independent .restoresAgency
  let w := deniedCare.wrong
  let record : PublicCorrection Bool Bool :=
    ⟨fun _ => {true}, fun _ => {w}, fun p => if p = w.victim then {w} else ∅⟩
  exact ⟨record, s, r, ⟨others .condemnsWrong (by decide), ⟨true, rfl⟩,
    fun _ _ => rfl, by simp [record, w]⟩, sent, others, missing⟩

theorem two_funded_incidents_can_be_repaired_together :
    ∃ (lives : Bool → MoralHistory) (s : DeliverySchedule Bool Bool Bool Bool Bool) (r : _),
      s.delivered 0 = [r] ∧ r.quantity = 2 ∧
      ReceivesRedressAt lives deniedCare s 0 ∧ ReceivesRedressAt lives repeatedLoss s 0 := by
  let a := careClaim deniedCare false
  let b := careClaim repeatedLoss false
  let r : Redress Bool Bool Bool Bool Bool := {
    deliveredTo := false, good := false, quantity := 2
    credit := fun c => (if c = a then 1 else 0) + (if c = b then 1 else 0)
    budget := by
      intro cs
      classical
      rw [Finset.sum_add_distrib]
      by_cases ha : a ∈ cs <;> by_cases hb : b ∈ cs <;> simp [Finset.sum_ite_eq', ha, hb]
    canUse := fun _ _ => True, available := fun _ => Set.univ }
  let s : DeliverySchedule Bool Bool Bool Bool Bool := ⟨Set.univ, fun t => if t = 0 then [r] else []⟩
  let lives := fun _ : Bool => horizonHistory .excluded 0 .unrecorded False 0 false 0
  have paid (loss : VictimLoss Bool Bool Bool Bool) (v : loss.wrong.victim = false)
      (good : loss.deprivedGood = false) (credit : loss.required ≤ r.credit (careClaim loss false)) :
      ReceivesRedressAt lives loss s 0 := by
    refine ⟨by simp [lives, horizonHistory], r, List.mem_singleton_self _, fun c => ?_⟩
    cases c with
    | reachesVictim => exact v.symm
    | addressesDeprivation => exact ⟨good.symm, careClaim loss false, rfl, rfl, credit⟩
    | _ => trivial
  exact ⟨lives, s, r, rfl, rfl, paid _ rfl rfl (by decide), paid _ rfl rfl (by decide)⟩

inductive RelationalGood (Person : Type*) where
  | communionWith (beloved : Person)

/-- Each entry is an actual meeting. A free invitation and a free acceptance are
dated, directed acts. Both participants must be present at the meeting. -/
structure EncounterRecord (Person : Type*) (lives : Person → MoralHistory) where
  met : ℕ → Set (Person × Person)
  invited : ℕ → Set (Person × Person)
  accepted : ℕ → Set (Person × Person)
  present : ∀ t p q, (p, q) ∈ met t → (lives p).state t ≠ .ceased ∧ (lives q).state t ≠ .ceased

def ReceivesRelationalRedressAt {lives : Person → MoralHistory}
    (encounters : EncounterRecord Person lives) (loss : VictimLoss Person Event (RelationalGood Person) Choice)
    (schedule : DeliverySchedule Person Event (RelationalGood Person) Choice Remedy) (t : ℕ) : Prop :=
  ReceivesRedressAt lives loss schedule t ∧
    match loss.deprivedGood with
    | .communionWith beloved =>
      (beloved, loss.wrong.victim) ∈ encounters.invited t ∧
      (loss.wrong.victim, beloved) ∈ encounters.accepted t ∧
      (loss.wrong.victim, beloved) ∈ encounters.met t

theorem continuing_relational_redress_requires_both_people {lives : Person → MoralHistory}
    {encounters : EncounterRecord Person lives} {loss : VictimLoss Person Event (RelationalGood Person) Choice}
    {schedule : DeliverySchedule Person Event (RelationalGood Person) Choice Remedy} {beloved : Person}
    (promised : loss.deprivedGood = .communionWith beloved)
    (care : ∀ horizon, ∃ t ≥ horizon, ReceivesRelationalRedressAt encounters loss schedule t) :
    UnendingOntologicalSustenance (lives loss.wrong.victim) ∧ UnendingOntologicalSustenance (lives beloved) := by
  constructor
  · apply recurring_redress_requires_victim_continuance (loss := loss) (schedule := schedule)
    intro n
    obtain ⟨t, later, actual, _⟩ := care n
    exact ⟨t, later, actual⟩
  · intro n ceased
    obtain ⟨t, later, _, contact⟩ := care n
    rw [promised] at contact
    exact (encounters.present t _ _ contact.2.2).2 ((cessation_ends_responses ceased t later).1)

private def careAssent (key alt : CareClaim) : AssentRecord Bool Bool Bool Bool Bool where
  signer := key.bearer
  incident := key.wrong
  scope := {key}
  terms := {
    facts := {key.wrong}, material := {key.wrong}, disclosed := {key.wrong}
    understood := True, assented := True, exits := {alt}, usable := {alt}, reprisals := ∅ }
  incidentScoped := by rintro c rfl; rfl

private theorem careAssent_free (key alt : CareClaim) : (careAssent key alt).terms.Free :=
  ⟨trivial, trivial, Set.Subset.rfl, fun _ h => h.2, ⟨alt, rfl, rfl⟩, Set.disjoint_empty _⟩

private def careRequest (loss : VictimLoss Bool Bool Bool Bool) (b : Bool) :
    WaiverRequest Bool Bool Bool Bool Bool :=
  ⟨1, loss.wrong.victim, careClaim loss b, careClaim loss (!b)⟩

private def careAccounts (losses : Set (VictimLoss Bool Bool Bool Bool)) :
    CaseLedger Bool Bool Bool Bool Bool where
  history := {p | p.2 ∈ losses ∧ p.1 = p.2.wrong.victim}
  nextOccurrence := 1
  issued := {c | ∃ loss ∈ losses, ∃ b, c = careClaim loss b}
  discharged := ∅
  recorded := by rintro _ ⟨loss, member, b, rfl⟩; exact ⟨member, rfl⟩
  beforeNext := by rintro _ ⟨loss, _, b, rfl⟩; exact Nat.zero_lt_one
  discharged_issued := Set.empty_subset _

private def careLedger (losses : Set (VictimLoss Bool Bool Bool Bool))
    (schedule : DeliverySchedule Bool Bool Bool Bool Bool) : AccountabilityLedger Bool Bool Bool Bool Bool where
  accounts := careAccounts losses
  schedule := schedule
  signed t := {e | t = 1 ∧ ∃ loss ∈ losses, ∃ b,
    e = careAssent (careClaim loss b) (careClaim loss (!b))}
  waivable _ := (careAccounts losses).issued
  accessible _ := (careAccounts losses).issued

private theorem careRequest_valid {losses} {loss} (member : loss ∈ losses) (schedule) (b : Bool) :
    ScopedVoluntaryWaiver (careLedger losses schedule) (careRequest loss b) := by
  have issued (r : Bool) : careClaim loss r ∈ (careAccounts losses).issued := ⟨loss, member, r, rfl⟩
  have owed (r : Bool) : careClaim loss r ∈ (careAccounts losses).owed := ⟨issued r, Set.notMem_empty _⟩
  let e := careAssent (careClaim loss b) (careClaim loss (!b))
  refine ⟨⟨⟨e, ⟨⟨rfl, loss, member, b, rfl⟩, rfl, rfl⟩, rfl, rfl, careAssent_free ..⟩,
    Set.singleton_subset_iff.mpr (issued b), ?_, Set.singleton_subset_iff.mpr (owed b)⟩,
    rfl, rfl, rfl, ?_, owed _, issued _⟩
  · rintro c rfl
    rfl
  · change (!b) ≠ b
    cases b <;> decide

/-- Two releases by the same victim for distinct events leave both alternative
remedies owed, in either order. Each event has its own signed authority. -/
theorem independent_releases_possible :
    ∃ (l : AccountabilityLedger Bool Bool Bool Bool Bool) (w v : WaiverRequest Bool Bool Bool Bool Bool),
      w.claim.wrong = deniedCare ∧ v.claim.wrong = repeatedLoss ∧
      ScopedVoluntaryWaiver l w ∧ ScopedVoluntaryWaiver l v ∧
      ScopedVoluntaryWaiver (l.release w) v ∧ ScopedVoluntaryWaiver (l.release v) w ∧
      (l.release w).release v = (l.release v).release w ∧
      w.alternative ∈ ((l.release w).release v).accounts.owed ∧
      v.alternative ∈ ((l.release w).release v).accounts.owed := by
  let s : DeliverySchedule Bool Bool Bool Bool Bool := ⟨Set.univ, fun _ => []⟩
  let l := careLedger {deniedCare, repeatedLoss} s
  let w := careRequest deniedCare false
  let v := careRequest repeatedLoss false
  have hw : ScopedVoluntaryWaiver l w := careRequest_valid (Set.mem_insert _ _) s false
  have hv : ScopedVoluntaryWaiver l v := careRequest_valid (by simp) s false
  have wv := independent_waiver_survives l w v hw hv (by decide) (by decide)
  have vw := independent_waiver_survives l v w hv hw (by decide) (by decide)
  have both := releases_commute l w v hw hv (by decide) (by decide) (by decide)
  refine ⟨l, w, v, rfl, rfl, hw, hv, wv, vw, both, ?_,
    (release_preserves_accountability _ _ wv).2.2.1⟩
  rw [both]
  exact (release_preserves_accountability _ _ vw).2.2.1

/-- The victim has two signed options on day one. A failed shipment has actually
arrived. Whichever remedy the victim releases, the other remains accessible and owed. -/
theorem waiver_without_repair_possible :
    ∃ (l : AccountabilityLedger Bool Bool Bool Bool Bool)
      (w v : WaiverRequest Bool Bool Bool Bool Bool) (lives : Bool → MoralHistory),
      w.date = 1 ∧ w.claim.wrong = deniedCare ∧ v.claim = w.alternative ∧ v.alternative = w.claim ∧
      ScopedVoluntaryWaiver l w ∧ ScopedVoluntaryWaiver l v ∧
      w.claim ∉ (l.release w).accounts.owed ∧ w.alternative ∈ (l.release w).accounts.owed ∧
      w.alternative ∈ (l.release w).accessible w.date ∧ ¬ ScopedVoluntaryWaiver (l.release w) v ∧
      ¬ ScopedVoluntaryWaiver (l.release v) w ∧ (l.release w).release v ≠ (l.release v).release w ∧
      ¬ ScopedVoluntaryWaiver l {w with signer := true} ∧
      ¬ ScopedVoluntaryWaiver (l.threatenAlternative w) w ∧
      ¬ ScopedVoluntaryWaiver {l with waivable := fun _ => ∅} w ∧
      TruthfulCondemnation (l.release w).schedule.verdict w.claim.wrong.wrong ∧
      (∃ r, l.schedule.delivered w.date = [r] ∧ r.quantity = 1) ∧
      ∀ t ≤ w.date, (lives w.claim.wrong.wrong.victim).state t = .excluded ∧
        ¬ ReceivesRedressAt lives w.claim.wrong (l.release w).schedule t := by
  obtain ⟨book, r, _, stock, others, _, fails⟩ := each_redress_condition_independent .addressesDeprivation
  let l := careLedger {deniedCare} {book with delivered := fun _ => [r]}
  let w := careRequest deniedCare
  have valid (b : Bool) : ScopedVoluntaryWaiver l (w b) := careRequest_valid rfl _ b
  let lives := fun _ : Bool => horizonHistory .excluded 0 .unrecorded False 0 false 0
  have left := release_preserves_accountability l (w false) (valid false)
  have right := release_preserves_accountability l (w true) (valid true)
  have ab := cyclic_alternative_blocked l (w false) (w true) (valid false) rfl
  have ba := cyclic_alternative_blocked l (w true) (w false) (valid true) rfl
  refine ⟨l, w false, w true, lives, rfl, rfl, rfl, rfl, valid false, valid true, left.2.1,
    left.2.2.1, left.2.2.2, ab, ba, ?_, (fun bad => Bool.noConfusion bad.victim),
    threatened_alternative_invalid l (w false), withheld_authority_invalid _ _ (Set.notMem_empty _), ?_, ⟨r, rfl, stock⟩, ?_⟩
  · rw [invalid_release_inert _ _ ab, invalid_release_inert _ _ ba]
    intro eq
    exact left.2.1 (eq ▸ right.2.2.1)
  · have truth := others .condemnsWrong (by decide)
    rw [release_of_valid _ _ (valid false)]
    exact truth
  · intro t _
    refine ⟨by simp [lives, horizonHistory], ?_⟩
    rw [release_preserves_reception]
    rintro ⟨_, a, sent, ha⟩
    exact fails ((List.mem_singleton.mp sent) ▸ ha)

end Delivery

/-! ## Gift, dated obligations and finite participation -/

structure ServiceHistory (Person Charge : Type*) where
  entrusted : ℕ → Person → Set Charge
  performed : ℕ → Person → Set Charge

variable {Person Charge : Type*}

def HistoricalLoss (h : ServiceHistory Person Charge) (day : ℕ) (p : Person) (d : Charge) : Prop :=
  d ∈ h.entrusted day p ∧ d ∉ h.performed day p

def PreservesPastThrough (later earlier : ServiceHistory Person Charge) (day : ℕ) : Prop :=
  ∀ t ≤ day, later.entrusted t = earlier.entrusted t ∧ later.performed t = earlier.performed t

def ServiceHistory.continueAfter (past future : ServiceHistory Person Charge) (day : ℕ) :
    ServiceHistory Person Charge where
  entrusted t := if t ≤ day then past.entrusted t else future.entrusted t
  performed t := if t ≤ day then past.performed t else future.performed t

theorem arbitrary_continuation_preserves_record (past future : ServiceHistory Person Charge) (day : ℕ) :
    PreservesPastThrough (past.continueAfter future day) past day ∧
    ∀ t > day, (past.continueAfter future day).entrusted t = future.entrusted t ∧
      (past.continueAfter future day).performed t = future.performed t :=
  ⟨fun _ ht => by simp [ServiceHistory.continueAfter, ht],
    fun _ ht => by simp [ServiceHistory.continueAfter, Nat.not_le.mpr ht]⟩

theorem historical_loss_invariant {later earlier : ServiceHistory Person Charge} {day t : ℕ}
    (faithful : PreservesPastThrough later earlier day) (ht : t ≤ day) (p : Person) (d : Charge) :
    HistoricalLoss later t p d ↔ HistoricalLoss earlier t p d := by
  obtain ⟨he, hp⟩ := faithful t ht
  simp only [HistoricalLoss, he, hp]

/-- Count fulfilled occasions of a particular entrustment strictly before the horizon. -/
noncomputable def ServiceHistory.recognizedService (h : ServiceHistory Person Charge)
    (d : Charge) (horizon : ℕ) (p : Person) : ℕ := by
  classical
  exact ((Finset.range horizon).filter fun t => d ∈ h.entrusted t p ∧ d ∈ h.performed t p).card

structure FulfilledCommunity (Person Charge : Type*) where
  gift : Set Person
  history : ServiceHistory Person Charge
  /-- A policy can be tested on counterfactual performance records. -/
  belonging : (Person → ℕ) → Set Person
  vocation : (Person → ℕ) → Person → Set Charge
  participation : Person → ℕ → ℝ

def BelongingByGift (c : FulfilledCommunity Person Charge) : Prop :=
  ∀ performance, c.belonging performance = c.gift

/-- Raising just the candidate's performance changes a denial to admission. -/
def PerformancePurchasedStanding (c : FulfilledCommunity Person Charge) : Prop :=
  ∃ (p : Person) (before after : Person → ℕ), before p < after p ∧
    (∀ q ≠ p, before q = after q) ∧ p ∉ c.belonging before ∧ p ∈ c.belonging after

theorem gift_precludes_purchased_standing {c : FulfilledCommunity Person Charge}
    (gift : BelongingByGift c) : ¬ PerformancePurchasedStanding c := by
  rintro ⟨p, before, after, _, _, denied, admitted⟩
  rw [gift before] at denied
  rw [gift after] at admitted
  exact denied admitted

/-- A normalized example of participation growing from one unit toward two. -/
noncomputable def finiteParticipation (n : ℕ) : ℝ := 2 - 1 / ((n : ℝ) + 1)

theorem finite_participation_strictly_grows : StrictMono finiteParticipation := by
  intro m n h
  apply sub_lt_sub_left
  apply one_div_lt_one_div_of_lt (by positivity)
  exact add_lt_add_left (Nat.cast_lt.mpr h) 1

theorem finite_participation_bounds (n : ℕ) : 1 ≤ finiteParticipation n ∧ finiteParticipation n < 2 := by
  constructor
  · have hm := finite_participation_strictly_grows.monotone (Nat.zero_le n)
    have hz : finiteParticipation 0 = 1 := by norm_num [finiteParticipation]
    rwa [hz] at hm
  · unfold finiteParticipation
    exact sub_lt_self _ (by positivity)

theorem finite_participation_limit : Tendsto finiteParticipation atTop (𝓝 2) := by
  have h := (tendsto_const_nhds (x := (2 : ℝ))).sub
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  unfold finiteParticipation
  simpa only [sub_zero] using h

/-- Strictly positive increments alone permit infinitely many painful epochs under a
finite total budget. Counting each excluded epoch as one unit is a substantive premise. -/
theorem positive_increments_can_have_finite_total :
    ∃ cumulative : ℕ → ℝ, cumulative 0 = 0 ∧ StrictMono cumulative ∧
      (∀ n, cumulative n < 1) ∧ Tendsto cumulative atTop (𝓝 1) := by
  refine ⟨fun n => finiteParticipation n - 1, by norm_num [finiteParticipation],
    fun _ _ h => sub_lt_sub_right (finite_participation_strictly_grows h) _, ?_, ?_⟩
  · intro n
    have bound := (finite_participation_bounds n).2
    exact (sub_lt_iff_lt_add).2 (by norm_num; exact bound)
  · have h := finite_participation_limit.sub (tendsto_const_nhds (x := (1 : ℝ)))
    norm_num at h
    exact h

inductive EntrustedService
  | care | welcome
  deriving DecidableEq

/-- Two neighbors share an obligation. One omitted care on day zero and gives it later. -/
def neighborhoodCare : ServiceHistory Bool EntrustedService where
  entrusted _ _ := {.care}
  performed t p := if p = true ∨ 0 < t then {.care} else ∅

private noncomputable def neighborhood : FulfilledCommunity Bool EntrustedService where
  gift := Set.univ
  history := neighborhoodCare
  belonging _ := Set.univ
  vocation score p := if 0 < score p then {.care} else {.welcome}
  participation _ := finiteParticipation

/-- Both people belong at every level of performance. Dated service determines the new
charge. The person who omitted past care subsequently gives care and receives real work. -/
theorem gift_loss_vocation_and_growth_coexist :
    ∃ c : FulfilledCommunity Bool EntrustedService,
      BelongingByGift c ∧ c.gift = Set.univ ∧ ¬ PerformancePurchasedStanding c ∧
      HistoricalLoss c.history 0 false .care ∧ .care ∈ c.history.performed 1 false ∧
      (let score := c.history.recognizedService .care 1
       score false < score true ∧ c.vocation score false = {.welcome} ∧
         c.vocation score true = {.care} ∧ .care ∉ c.vocation score false ∧
         ∃ counterfactual : ServiceHistory Bool EntrustedService,
           counterfactual.entrusted = c.history.entrusted ∧
           (∀ t q, (t, q) ≠ (0, false) → counterfactual.performed t q = c.history.performed t q) ∧
           let improved := counterfactual.recognizedService .care 1
           score false < improved false ∧ (∀ q ≠ false, improved q = score q) ∧
             c.vocation improved false = {.care}) ∧
      (∀ a b p q, a p = b q → c.vocation a p = c.vocation b q) ∧
      ∀ p, StrictMono (c.participation p) ∧ (∀ n, 1 ≤ c.participation p n ∧ c.participation p n < 2) ∧
        Tendsto (c.participation p) atTop (𝓝 2) := by
  have hg : BelongingByGift neighborhood := fun _ => rfl
  refine ⟨neighborhood, hg, rfl, gift_precludes_purchased_standing hg, ?_, ?_, ?_,
    (fun a b p q eq => by simp [neighborhood, eq]),
    fun _ => ⟨finite_participation_strictly_grows, finite_participation_bounds, finite_participation_limit⟩⟩
  · simp [neighborhood, neighborhoodCare, HistoricalLoss]
  · simp [neighborhood, neighborhoodCare]
  · classical
    let faithful : ServiceHistory Bool EntrustedService :=
      { neighborhoodCare with performed := fun _ _ => {.care} }
    have same (t : ℕ) (q : Bool) (hq : (t, q) ≠ (0, false)) :
        faithful.performed t q = neighborhoodCare.performed t q := by
      cases t <;> cases q <;> simp_all [faithful, neighborhoodCare]
    simp [neighborhood, neighborhoodCare, ServiceHistory.recognizedService, Finset.range_one,
      Finset.filter_singleton]
    exact ⟨faithful, rfl, by simpa [neighborhoodCare] using same, by simp [faithful, neighborhoodCare]⟩

/-- Future agreement alone cannot certify the truth of a reconstructed past. -/
theorem future_agreement_can_hide_historical_loss :
    ∃ h k : ServiceHistory Bool EntrustedService,
      (∀ t > 0, h.performed t = k.performed t) ∧ h.entrusted = k.entrusted ∧
      HistoricalLoss h 0 false .care ∧ ¬ HistoricalLoss k 0 false .care := by
  refine ⟨neighborhoodCare, { neighborhoodCare with performed := fun _ _ => {.care} },
    ?_, rfl, ?_, ?_⟩
  · intro t ht
    funext p
    simp [neighborhoodCare, ht]
  · simp [HistoricalLoss, neighborhoodCare]
  · simp [HistoricalLoss]

/-- Equal observed admission is compatible with a positive price of admission. -/
theorem equal_observed_belonging_can_be_purchased :
    ∃ (gift priced : FulfilledCommunity Bool EntrustedService) (observed : Bool → ℕ),
      BelongingByGift gift ∧ gift.gift = Set.univ ∧ gift.belonging observed = priced.belonging observed ∧
      PerformancePurchasedStanding priced ∧ ¬ BelongingByGift priced := by
  let priced : FulfilledCommunity Bool EntrustedService :=
    { neighborhood with belonging := fun score => {p | 0 < score p} }
  have purchase : PerformancePurchasedStanding priced := by
    refine ⟨false, fun _ => 0, fun p => if p then 0 else 1, by decide, ?_, by decide, by decide⟩
    intro q hq
    cases q <;> simp_all
  exact ⟨neighborhood, priced, fun _ => 1, fun _ => rfl, rfl, by ext; simp [priced, neighborhood],
    purchase, fun hg => gift_precludes_purchased_standing hg purchase⟩

/-- Gift alone does not force differentiated office, previous loss, or increasing capacity. -/
theorem common_gift_with_uniform_static_service :
    ∃ c : FulfilledCommunity Bool EntrustedService, BelongingByGift c ∧ c.gift = Set.univ ∧
      (∀ t p d, ¬ HistoricalLoss c.history t p d) ∧
      (∀ score p q, c.vocation score p = c.vocation score q) ∧
      ∀ p, ¬ StrictMono (c.participation p) := by
  let c : FulfilledCommunity Bool EntrustedService :=
    { neighborhood with
      history := ⟨fun _ _ => {.care}, fun _ _ => {.care}⟩
      vocation := fun _ _ => {.care}
      participation := fun _ _ => 1 }
  refine ⟨c, fun _ => rfl, rfl, ?_, fun _ _ _ => rfl, ?_⟩
  · intro t p d
    simp [HistoricalLoss, c]
  · intro p hm
    have increase := hm (show (0 : ℕ) < 1 by decide)
    exact (lt_irrefl (1 : ℝ)) increase

open DDF.Foundations.DynamicalSystemsAndControl in
/-- The negative well has an actual fold at a positive field. Both derivatives
vanish there and its field satisfies the exact squared threshold. -/
theorem negative_well_fold_realized :
    ∃ h x : ℝ, 0 < h ∧ x < 0 ∧ deriv (V h) x = 0 ∧ deriv (deriv (V h)) x = 0 ∧
      h = 2 / (3 * Real.sqrt 3) ∧ 27 * h ^ 2 = 4 := by
  let x := -(Real.sqrt 3) / 3
  let h := x ^ 3 - x
  have neg : x < 0 := div_neg_of_neg_of_pos (neg_lt_zero.mpr (by positivity)) (by norm_num)
  have sq : x ^ 2 = 1 / 3 := by
    dsimp [x]
    rw [div_pow, neg_sq, Real.sq_sqrt (by norm_num)]
    norm_num
  have station : deriv (V h) x = 0 := by rw [(hasDerivAt_V h x).deriv]; dsimp [h]; ring
  have flat : deriv (deriv (V h)) x = 0 := by rw [(landau_curvature h x).deriv, sq]; norm_num
  have field := negative_fold_field neg station flat
  exact ⟨h, x, field ▸ (by positivity), neg, station, flat, field, fold_field_squared station flat⟩

open DDF.Foundations.DynamicalSystemsAndControl in
/-- The calibrated energy landscape distinguishes a favored outcome from entry into
its well. A negative stationary trajectory persists under a strictly positive field. -/
theorem preference_and_stationary_resistance :
    (V 0 (-1) = -1 / 4 ∧ V 0 1 = -1 / 4 ∧ ∀ x, -1 / 4 ≤ V 0 x) ∧
    (∀ h x, deriv (V h) x = 0 → deriv (deriv (V h)) x = 0 → 27 * h ^ 2 = 4) ∧
    V (21 / 64) 1 < V (21 / 64) (-1) ∧
    IsIntegralCurve (fun _ : ℝ => (-3 / 4 : ℝ)) (fun _ x => -deriv (V (21 / 64)) x) :=
  ⟨zero_field_global_minima, fun _ _ => fold_field_squared, field_breaks_symmetry (by norm_num),
    negative_stationary_at_positive_field⟩

end DDF.Reality.JusticeRedressAndFinality
