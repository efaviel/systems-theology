import DDF.Reality.JusticeRedressAndFinality
import Mathlib

/-!
# Conditions on defensive force

An episode concerns one threat. Its opening evidence determines urgency and gravity.
Available means are assessed for safety and protective effect. A measure's force
classification is fixed independently of its burden. Opening burdens, whole-course
burdens and threatened harms use a common ordinal scale. Only their order matters.

A response records the times at which force is used under this episode's justification.
Neutralization ends that justification. A renewed threat receives a fresh assessment.
-/

namespace DDF.LawAndEthics.ProportionalityNecessityAndSelfDefense

inductive Threat where
  | quiet
  | remote (harm : ℕ)
  | imminent (harm : ℕ)
  | underway (harm : ℕ)
  deriving DecidableEq

def Threat.harm : Threat → ℕ
  | .quiet => 0
  | .remote n | .imminent n | .underway n => n

def Threat.immediate : Threat → Prop
  | .imminent _ | .underway _ => True
  | .quiet | .remote _ => False

def ImminentGraveAttack (graveFloor : ℕ+) (threat : Threat) : Prop :=
  threat.immediate ∧ (graveFloor : ℕ) ≤ threat.harm

class ForceClassification (α : Type*) where
  isForce : α → Prop

structure MeansAssessment (α : Type*) where
  burden : α → ℕ
  available : α → Prop
  safeForProtected : α → Prop
  protects : α → Prop

variable {α : Type*}

def MeansAssessment.Viable (m : MeansAssessment α) (a : α) : Prop :=
  m.available a ∧ m.safeForProtected a ∧ m.protects a

structure Episode (α : Type*) where
  threat : Threat
  means : MeansAssessment α
  /-- An event at time zero means the threat has already been neutralized at opening. -/
  neutralizedAt : ℕ → Prop
  /-- Protective effect of applying this measure on this schedule. -/
  effectiveCourse : α → (ℕ → Prop) → Prop
  /-- Assessed burden of the entire course on the opening harm scale. -/
  courseBurden : α → (ℕ → Prop) → ℕ

variable [ForceClassification α]

/-- A forceful measure with positive opening burden is first used at time zero. -/
structure Response (e : Episode α) where
  measure : α
  usesForce : ForceClassification.isForce measure
  positiveBurden : 0 < e.means.burden measure
  forceAt : ℕ → Prop
  starts : forceAt 0

variable {e : Episode α}

/-- The chosen measure attains the least opening burden among all viable means. -/
def Necessary (r : Response e) : Prop :=
  e.means.Viable r.measure ∧
    ¬ ∃ b, e.means.Viable b ∧ e.means.burden b < e.means.burden r.measure

def Proportionate (r : Response e) : Prop :=
  e.means.burden r.measure ≤ e.threat.harm ∧
    e.courseBurden r.measure r.forceAt ≤ e.threat.harm

def Cessation (r : Response e) : Prop :=
  ∀ stop, e.neutralizedAt stop → ∀ t, stop ≤ t → ¬ r.forceAt t

def PermissibleDefensiveForce (graveFloor : ℕ+) (r : Response e) : Prop :=
  ImminentGraveAttack graveFloor e.threat ∧
    (Necessary r ∧ e.effectiveCourse r.measure r.forceAt) ∧ Proportionate r ∧ Cessation r

/-! ## Least protective burden and the time limit -/

theorem necessary_iff_least_viable (r : Response e) :
    Necessary r ↔ e.means.Viable r.measure ∧
      ∀ b, e.means.Viable b → e.means.burden r.measure ≤ e.means.burden b := by
  constructor
  · rintro ⟨viable, minimal⟩
    exact ⟨viable, fun b hb => le_of_not_gt fun cheaper => minimal ⟨b, hb, cheaper⟩⟩
  · rintro ⟨viable, least⟩
    exact ⟨viable, fun ⟨b, hb, cheaper⟩ => (not_lt_of_ge (least b hb)) cheaper⟩

/-- Ties between viable alternatives are allowed. Their least burden is unique. -/
theorem necessary_measures_have_equal_burden {r s : Response e}
    (hr : Necessary r) (hs : Necessary s) :
    e.means.burden r.measure = e.means.burden s.measure := by
  obtain ⟨vr, lr⟩ := (necessary_iff_least_viable r).mp hr
  obtain ⟨vs, ls⟩ := (necessary_iff_least_viable s).mp hs
  exact le_antisymm (lr _ vs) (ls _ vr)

/-- A course of force occupying precisely the times strictly before a positive end. -/
def Response.until (e : Episode α) (a : α) (ha : 0 < e.means.burden a)
    (finish : ℕ) (positive : 0 < finish) (force : ForceClassification.isForce a) : Response e where
  measure := a
  usesForce := force
  positiveBurden := ha
  forceAt t := t < finish
  starts := positive

/-- Ending exactly at neutralization is sufficient. One extra instant is excessive. -/
theorem cessation_until_iff (a : α) (ha : 0 < e.means.burden a)
    (finish : ℕ) (positive : 0 < finish) (force : ForceClassification.isForce a) :
    Cessation (Response.until e a ha finish positive force) ↔
      ∀ stop, e.neutralizedAt stop → finish ≤ stop := by
  constructor
  · intro ceases stop event
    exact le_of_not_gt (ceases stop event stop le_rfl)
  · intro bound stop event t after
    exact not_lt_of_ge ((bound stop event).trans after)

omit [ForceClassification α] in
/-- Even an infinite menu has a least attained burden if any viable means exist. -/
theorem exists_least_viable (m : MeansAssessment α) (available : ∃ a, m.Viable a) :
    ∃ a, m.Viable a ∧ ∀ b, m.Viable b → m.burden a ≤ m.burden b := by
  classical
  let attained (n : ℕ) := ∃ a, m.Viable a ∧ m.burden a = n
  obtain ⟨b, hb⟩ := available
  have inhabited : ∃ n, attained n := ⟨m.burden b, b, hb, rfl⟩
  obtain ⟨a, ha, cost⟩ := Nat.find_spec inhabited
  refine ⟨a, ha, fun c hc => ?_⟩
  rw [cost]
  exact Nat.find_min' inhabited ⟨c, hc, rfl⟩

/-- A least viable forceful measure must have a protective, proportionate schedule
before neutralization. All viable alternatives participate in the minimum. -/
theorem permissible_response_exists_iff (graveFloor : ℕ+) (e : Episode α) :
    (∃ r : Response e, PermissibleDefensiveForce graveFloor r) ↔
      ImminentGraveAttack graveFloor e.threat ∧ ∃ a,
        e.means.Viable a ∧ (∀ b, e.means.Viable b → e.means.burden a ≤ e.means.burden b) ∧
        ForceClassification.isForce a ∧ 0 < e.means.burden a ∧ e.means.burden a ≤ e.threat.harm ∧
        ∃ active : ℕ → Prop, active 0 ∧ e.effectiveCourse a active ∧
          e.courseBurden a active ≤ e.threat.harm ∧
          ∀ t, active t → ∀ stop, e.neutralizedAt stop → t < stop := by
  constructor
  · rintro ⟨r, grave, ⟨needed, effective⟩, ⟨openingBound, courseBound⟩, ceases⟩
    obtain ⟨viable, least⟩ := (necessary_iff_least_viable r).mp needed
    exact ⟨grave, r.measure, viable, least, r.usesForce, r.positiveBurden, openingBound,
      r.forceAt, r.starts, effective, courseBound, fun t used stop event =>
        lt_of_not_ge fun after => ceases stop event t after used⟩
  · rintro ⟨grave, a, viable, least, force, positive, openingBound,
      active, starts, effective, courseBound, beforeStop⟩
    let r : Response e := ⟨a, force, positive, active, starts⟩
    exact ⟨r, grave, ⟨(necessary_iff_least_viable r).mpr ⟨viable, least⟩, effective⟩,
      ⟨openingBound, courseBound⟩, fun stop event t after used =>
        (beforeStop t used stop event).not_ge after⟩

theorem lesser_safe_means_refute_force (graveFloor : ℕ+) (r : Response e) {b : α}
    (viable : e.means.Viable b) (lesser : e.means.burden b < e.means.burden r.measure) :
    ¬ PermissibleDefensiveForce graveFloor r := by
  rintro ⟨_, needed, _, _⟩
  exact needed.1.2 ⟨b, viable, lesser⟩

theorem force_after_neutralization_refuted (graveFloor : ℕ+) (r : Response e) {stop t : ℕ}
    (neutralized : e.neutralizedAt stop) (after : stop ≤ t) (continued : r.forceAt t) :
    ¬ PermissibleDefensiveForce graveFloor r := by
  rintro ⟨_, _, _, ceases⟩
  exact ceases stop neutralized t after continued

/-! ## Custody, stale assessments and renewed attack -/

structure Observation where
  custodySecured : Bool
  threat : Threat
  deriving DecidableEq

abbrev RiskHistory := ℕ → Observation

def CustodyLoss (h : RiskHistory) (n : ℕ) : Prop :=
  (h n).custodySecured ∧ ¬ (h (n + 1)).custodySecured

/-- A candidate assessment timestamp stays current while the observations remain
unchanged throughout the interval. The review log supplies evidence of performance. -/
def ReviewCurrent (h : RiskHistory) (assessed now : ℕ) : Prop :=
  assessed ≤ now ∧ ∀ t, assessed ≤ t → t ≤ now → h t = h now

/-- At the first observation after loss, only that observation's timestamp is admissible. -/
theorem custody_loss_requires_fresh_reassessment {h : RiskHistory} {n assessed : ℕ}
    (loss : CustodyLoss h n) : ReviewCurrent h assessed (n + 1) ↔ assessed = n + 1 := by
  constructor
  · rintro ⟨prior, stable⟩
    by_contra ne
    have same := stable n (by omega) (Nat.le_succ n)
    exact loss.2 ((congrArg Observation.custodySecured same).symm.trans loss.1)
  · rintro rfl
    exact ⟨le_rfl, fun t lo hi => congrArg h (le_antisymm hi lo)⟩

/-- The log records which assessments were actually performed on this history. -/
def CurrentReview (h : RiskHistory) (performed : ℕ → Prop) (assessed now : ℕ) : Prop :=
  performed assessed ∧ ReviewCurrent h assessed now

/-- Time zero of the renewed episode is the observation at `now`. -/
def PermissibleRenewedDefense (graveFloor : ℕ+) (h : RiskHistory) (performed : ℕ → Prop)
    (assessed now : ℕ) (r : Response e) : Prop :=
  CurrentReview h performed assessed now ∧ e.threat = (h now).threat ∧
    PermissibleDefensiveForce graveFloor r

theorem renewed_defense_after_custody_loss_iff (graveFloor : ℕ+) {h : RiskHistory}
    (performed : ℕ → Prop) {assessed n : ℕ} (loss : CustodyLoss h n) (r : Response e) :
    PermissibleRenewedDefense graveFloor h performed assessed (n + 1) r ↔
      assessed = n + 1 ∧ performed (n + 1) ∧ e.threat = (h (n + 1)).threat ∧
        PermissibleDefensiveForce graveFloor r := by
  have fresh := custody_loss_requires_fresh_reassessment (assessed := assessed) loss
  constructor
  · rintro ⟨⟨logged, current⟩, observed, permitted⟩
    obtain rfl := fresh.mp current
    exact ⟨rfl, logged, observed, permitted⟩
  · rintro ⟨rfl, logged, observed, permitted⟩
    exact ⟨⟨logged, fresh.mpr rfl⟩, observed, permitted⟩

/-- Histories agree on the secured, quiet starting state and on custody at every time. -/
def escapeHistory (afterLoss : Threat) : RiskHistory
  | 0 => ⟨true, .quiet⟩
  | _ + 1 => ⟨false, afterLoss⟩

def peacefulEscape : RiskHistory := escapeHistory .quiet

def renewedAttack (graveFloor : ℕ+) : RiskHistory := escapeHistory (.underway graveFloor)

theorem escape_countermodels (graveFloor : ℕ+) :
    peacefulEscape 0 = renewedAttack graveFloor 0 ∧
    (∀ t, (peacefulEscape t).custodySecured = (renewedAttack graveFloor t).custodySecured) ∧
    CustodyLoss peacefulEscape 0 ∧ CustodyLoss (renewedAttack graveFloor) 0 ∧
    ¬ (¬ (peacefulEscape 1).custodySecured →
      ImminentGraveAttack graveFloor (peacefulEscape 1).threat) ∧
    ImminentGraveAttack graveFloor (renewedAttack graveFloor 1).threat := by
  have escaped : ¬ false = true := by decide
  refine ⟨rfl, fun t => ?_, ⟨rfl, escaped⟩, ⟨rfl, escaped⟩, ?_, trivial, le_rfl⟩
  · cases t <;> rfl
  · intro infer
    exact (infer (by decide)).1

theorem custody_loss_does_not_entail_renewed_attack (graveFloor : ℕ+) :
    ¬ ∀ (h : RiskHistory) (n : ℕ), CustodyLoss h n →
      ImminentGraveAttack graveFloor (h (n + 1)).threat := by
  intro rule
  obtain ⟨_, _, lost, _, peaceful, _⟩ := escape_countermodels graveFloor
  exact peaceful fun _ => rule peacefulEscape 0 lost

section CustodyCases

open DDF.Reality.JusticeRedressAndFinality

structure CustodyCase (Person Event : Type*) where
  detainee : Person
  /-- The recorded wrong for which this person is held at each observation. -/
  heldFor : ℕ → Option (Wrongdoing Person Event)
  threat : ℕ → Threat

variable {Person Event : Type*}

def CustodyCase.history (c : CustodyCase Person Event) : RiskHistory :=
  fun t => ⟨(c.heldFor t).isSome, c.threat t⟩

def CustodyCase.LinkedTo (c : CustodyCase Person Event) (wrong : Wrongdoing Person Event) : Prop :=
  c.detainee = wrong.offender ∧ c.heldFor 0 = some wrong

/-- Even the detainee's identity and full record of detention grounds agree in
two cases with opposite threat observations after custody loss. -/
theorem linked_verdict_and_custody_cannot_classify_attack
    (wrong : Wrongdoing Person Event) (graveFloor : ℕ+) :
    ¬ ∃ classify : Verdict Person Event → Person → (ℕ → Option (Wrongdoing Person Event)) → Prop,
      ∀ (v : Verdict Person Event) (c : CustodyCase Person Event),
        TruthfulCondemnation v wrong → c.LinkedTo wrong → CustodyLoss c.history 0 →
          (classify v c.detainee c.heldFor ↔ ImminentGraveAttack graveFloor (c.threat 1)) := by
  rintro ⟨classify, correct⟩
  let file (afterLoss : Threat) : CustodyCase Person Event :=
    { detainee := wrong.offender
      heldFor := fun | 0 => some wrong | _ + 1 => none
      threat := fun t => (escapeHistory afterLoss t).threat }
  have linked (a : Threat) : (file a).LinkedTo wrong := ⟨rfl, rfl⟩
  have lost (a : Threat) : CustodyLoss (file a).history 0 := ⟨rfl, (by decide : false ≠ true)⟩
  have recorded : TruthfulCondemnation {wrong} wrong := Set.mem_singleton wrong
  have agree (a : Threat) := correct {wrong} (file a) recorded (linked a) (lost a)
  have yes := (agree (.underway graveFloor)).mpr ⟨trivial, le_rfl⟩
  exact ((agree .quiet).mp yes).1

/-- Even with a truthful verdict about a prior wrong and the entire custody history,
no classifier can determine whether a renewed grave attack occurs in every loss case. -/
theorem verdict_and_custody_cannot_classify_attack
    (wrong : Wrongdoing Person Event) (graveFloor : ℕ+) :
    ¬ ∃ classify : Verdict Person Event → (ℕ → Bool) → Prop,
      ∀ (v : Verdict Person Event) (h : RiskHistory), TruthfulCondemnation v wrong →
        CustodyLoss h 0 → (classify v (fun t => (h t).custodySecured) ↔
          ImminentGraveAttack graveFloor (h 1).threat) := by
  rintro ⟨classify, correct⟩
  apply linked_verdict_and_custody_cannot_classify_attack wrong graveFloor
  exact ⟨fun v _ grounds => classify v (fun t => (grounds t).isSome),
    fun v c recorded _ lost => correct v c.history recorded lost⟩

end CustodyCases

/-! ## Independent grounds for refusing permission -/

inductive Safeguard where
  | imminence | necessity | proportionality | cessation
  deriving DecidableEq

def Safeguard.Holds (graveFloor : ℕ+) (r : Response e) : Safeguard → Prop
  | .imminence => ImminentGraveAttack graveFloor e.threat
  | .necessity => Necessary r ∧ e.effectiveCourse r.measure r.forceAt
  | .proportionality => Proportionate r
  | .cessation => Cessation r

theorem permissible_iff_all_safeguards (graveFloor : ℕ+) (r : Response e) :
    PermissibleDefensiveForce graveFloor r ↔ ∀ c : Safeguard, c.Holds graveFloor r := by
  constructor
  · rintro ⟨urgent, needed, bound, stops⟩ c
    cases c <;> assumption
  · intro all
    exact ⟨all .imminence, all .necessity, all .proportionality, all .cessation⟩

namespace Examples

inductive Measure where
  | nonforce | restraint | lethalForce
  deriving DecidableEq

instance : ForceClassification Measure where
  isForce
    | .nonforce => False
    | .restraint | .lethalForce => True

/-- This exclusion holds for every assignment of burdens to these measures. -/
theorem response_measure_ne_nonforce {e : Episode Measure} (r : Response e) :
    r.measure ≠ .nonforce := by
  intro eq
  have force := r.usesForce
  rw [eq] at force
  exact force

/-- The ranks in this finite family witness order comparisons. The nonforce option
is safe and available but ineffective. Restraint protects whenever available. -/
def menu (restraintAvailable : Bool) : MeansAssessment Measure where
  burden
    | .nonforce => 0
    | .restraint => 1
    | .lethalForce => 3
  available
    | .restraint => restraintAvailable
    | _ => True
  safeForProtected _ := True
  protects
    | .nonforce => False
    | _ => True

def episode (profile : Safeguard → Bool) : Episode Measure where
  threat :=
    let harm := if profile .proportionality then 3 else 2
    if profile .imminence then .imminent harm else .remote harm
  means := menu (!(profile .necessity))
  neutralizedAt t := t = 1
  effectiveCourse _ active := active 0
  courseBurden a _ := (menu (!(profile .necessity))).burden a

def response (profile : Safeguard → Bool) : Response (episode profile) :=
  Response.until _ .lethalForce (Nat.zero_lt_succ 2) (if profile .cessation then 1 else 2)
    (by cases h : profile .cessation <;> decide) trivial

/-- Every one of the sixteen combinations occurs, with the same chosen measure
and a genuine neutralization event at time one. -/
theorem realizes_profile (p : Safeguard → Bool) (c : Safeguard) :
    c.Holds 2 (response p) ↔ p c = true := by
  cases c with
  | imminence =>
    cases hu : p .imminence <;> cases hb : p .proportionality <;>
      simp [Safeguard.Holds, ImminentGraveAttack, episode, hu, hb, Threat.immediate, Threat.harm]
  | necessity =>
    change (Necessary (response p) ∧ _) ↔ _
    rw [necessary_iff_least_viable]
    constructor
    · rintro ⟨⟨_, least⟩, _⟩
      cases hn : p .necessity with
      | true => rfl
      | false =>
        have cheaper := least .restraint (by simp [episode, menu, MeansAssessment.Viable, hn])
        exact False.elim ((by decide : ¬ (3 ≤ 1)) cheaper)
    · intro hn
      refine ⟨⟨⟨trivial, trivial, trivial⟩, ?_⟩, (response p).starts⟩
      intro b hb
      cases b with
      | nonforce => exact False.elim hb.2.2
      | restraint => simp [episode, menu, MeansAssessment.Viable, hn] at hb
      | lethalForce => exact le_rfl
  | proportionality =>
    cases hu : p .imminence <;> cases hb : p .proportionality <;>
      simp [Safeguard.Holds, Proportionate, response, Response.until, episode, menu,
        Threat.harm, hu, hb]
  | cessation =>
    refine (cessation_until_iff (e := episode p) .lethalForce (response p).positiveBurden
      (if p .cessation then 1 else 2) (response p).starts trivial).trans ?_
    cases p .cessation <;> simp [episode]

/-- In a single ongoing attack, timely restraint satisfies all four conditions.
Changing only the measure or continuing the same restraint past neutralization
produces two different failures. -/
theorem restraint_and_cessation_comparison :
    ∃ (e : Episode Measure) (timely lethal prolonged : Response e),
      timely.measure = .restraint ∧ lethal.measure = .lethalForce ∧
      prolonged.measure = timely.measure ∧ (∀ t, timely.forceAt t ↔ lethal.forceAt t) ∧
      PermissibleDefensiveForce 2 timely ∧
      Proportionate lethal ∧ ¬ PermissibleDefensiveForce 2 lethal ∧
      Necessary prolonged ∧ e.neutralizedAt 1 ∧ prolonged.forceAt 2 ∧
      ¬ PermissibleDefensiveForce 2 prolonged := by
  let e : Episode Measure :=
    { threat := .underway 3
      means := menu true
      neutralizedAt t := t = 1
      effectiveCourse _ active := active 0
      courseBurden a _ := (menu true).burden a }
  let timely := Response.until e .restraint (Nat.zero_lt_succ 0) 1 (by decide) trivial
  let lethal := Response.until e .lethalForce (Nat.zero_lt_succ 2) 1 (by decide) trivial
  let prolonged := Response.until e .restraint (Nat.zero_lt_succ 0) 3 (by decide) trivial
  have viable : e.means.Viable .restraint := ⟨rfl, trivial, trivial⟩
  have least (b : Measure) (hb : e.means.Viable b) : 1 ≤ e.means.burden b := by
    cases b with
    | nonforce => exact False.elim hb.2.2
    | restraint => exact le_rfl
    | lethalForce => exact (by decide : 1 ≤ 3)
  have stops : Cessation timely := (cessation_until_iff ..).mpr
    fun stop event => le_of_eq (show stop = 1 from event).symm
  have timelyOK : PermissibleDefensiveForce 2 timely :=
    ⟨⟨trivial, Nat.le_succ 2⟩, ⟨(necessary_iff_least_viable timely).mpr ⟨viable, least⟩,
      timely.starts⟩, ⟨by decide, by decide⟩, stops⟩
  exact ⟨e, timely, lethal, prolonged, rfl, rfl, rfl, fun _ => Iff.rfl, timelyOK, ⟨le_rfl, le_rfl⟩,
    lesser_safe_means_refute_force 2 lethal viable (by decide : 1 < 3),
    (necessary_iff_least_viable prolonged).mpr ⟨viable, least⟩, rfl, Nat.lt_succ_self 2,
    force_after_neutralization_refuted 2 prolonged (show e.neutralizedAt 1 from rfl)
      (Nat.le_succ 1) (Nat.lt_succ_self 2)⟩

/-- With no neutralization and unit opening burden for every option, protection
requires restraint at time one. Any use from time two onward exceeds the harm. -/
theorem permission_depends_on_schedule :
    ∃ (e : Episode Measure) (positive : 0 < e.means.burden .restraint),
      (∀ t, ¬ e.neutralizedAt t) ∧ e.means.Viable .nonforce ∧
      (∀ a, e.means.burden a = 1) ∧ ∀ (active : ℕ → Prop) (starts : active 0),
        PermissibleDefensiveForce 2 (⟨.restraint, trivial, positive, active, starts⟩ : Response e) ↔
          active 1 ∧ ¬ ∃ t, 2 ≤ t ∧ active t := by
  classical
  let e : Episode Measure :=
    { threat := .underway 2
      means := ⟨fun _ => 1, fun _ => True, fun _ => True, fun _ => True⟩
      neutralizedAt _ := False
      effectiveCourse _ active := active 1
      courseBurden _ active := if ∃ t, 2 ≤ t ∧ active t then 3 else 1 }
  refine ⟨e, Nat.zero_lt_one, fun _ h => h, ⟨trivial, trivial, trivial⟩, fun _ => rfl, ?_⟩
  intro active starts
  let r : Response e := ⟨.restraint, trivial, Nat.zero_lt_one, active, starts⟩
  have needed : Necessary r := (necessary_iff_least_viable r).mpr
    ⟨⟨trivial, trivial, trivial⟩, fun _ _ => le_rfl⟩
  have bound : Proportionate r ↔ ¬ ∃ t, 2 ≤ t ∧ active t := by
    change (1 ≤ 2 ∧ (if ∃ t, 2 ≤ t ∧ active t then 3 else 1) ≤ 2) ↔ _
    by_cases late : ∃ t, 2 ≤ t ∧ active t <;> simp [late]
  constructor
  · intro permitted
    exact ⟨permitted.2.1.2, bound.mp permitted.2.2.1⟩
  · rintro ⟨protects, ends⟩
    exact ⟨⟨trivial, le_rfl⟩, ⟨needed, protects⟩, bound.mpr ends, fun _ event => event.elim⟩

end Examples

/-- Omitting any one condition strictly enlarges the class of permitted responses. -/
theorem each_safeguard_independent (omitted : Safeguard) :
    ∃ (e : Episode Examples.Measure) (r : Response e),
      (∀ c ≠ omitted, c.Holds 2 r) ∧ ¬ omitted.Holds 2 r ∧
      ¬ PermissibleDefensiveForce 2 r := by
  let p := fun c : Safeguard => decide (c ≠ omitted)
  have fails : ¬ omitted.Holds 2 (Examples.response p) := by
    simp [Examples.realizes_profile, p]
  refine ⟨Examples.episode p, Examples.response p, fun c hc => ?_, fails, ?_⟩
  · exact (Examples.realizes_profile p c).mpr (by simp [p, hc])
  · exact fun permitted => fails ((permissible_iff_all_safeguards ..).mp permitted omitted)

/-- The fully compliant example uses force at zero, reaches neutralization at one,
and uses no force at that or any later instant. -/
theorem permissible_force_realized :
    ∃ (e : Episode Examples.Measure) (r : Response e), PermissibleDefensiveForce 2 r ∧
      r.forceAt 0 ∧ e.neutralizedAt 1 ∧ ∀ t, 1 ≤ t → ¬ r.forceAt t := by
  let p := fun _ : Safeguard => true
  let r := Examples.response p
  have permitted : PermissibleDefensiveForce 2 r :=
    (permissible_iff_all_safeguards ..).mpr fun c => (Examples.realizes_profile p c).mpr rfl
  exact ⟨_, r, permitted, r.starts, rfl, permitted.2.2.2 1 rfl⟩

end DDF.LawAndEthics.ProportionalityNecessityAndSelfDefense
