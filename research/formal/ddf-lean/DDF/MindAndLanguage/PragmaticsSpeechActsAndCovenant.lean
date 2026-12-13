import DDF.Foundations.AgencyChoiceAndIncentives
import DDF.Reality.JusticeRedressAndFinality
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Data.Multiset.Count
import Mathlib.Tactic

/-!
# Speech acts, directed obligations and the logic of trust

The same anticipated performance can be described or undertaken. A multiset records
undertakings, so a second promise has an effect even when the same performance is
already owed. Each performance discharges one matching duty on its due date.
Factual assertions, requests and changes of institutional status have other effects
outside this register.

A signaling game asks when a knowingly false report can induce a false
belief. Nature chooses a fair binary fact. A population reverses its reports with
a known, state-independent probability. A hearer is paid for accuracy and may
randomize after either message. Information is Shannon mutual information in nats.
In a covenant offer the binary fact is the speaker's private plan. A hearer may
act on the report, and entering it in the agreement subjects it to disclosure rules.
-/

namespace DDF.MindAndLanguage.PragmaticsSpeechActsAndCovenant

open DDF.Foundations.AgencyChoiceAndIncentives
open DDF.Reality.JusticeRedressAndFinality

/-- The creditor is part of the identity of a directed duty. -/
structure Duty (Person Action : Type*) where
  debtor : Person
  creditor : Person
  action : Action
  deriving DecidableEq

inductive Content (Person Action : Type*) where
  | predicts (subject : Person) (action : Action)
  | rendered (day : ℕ) (duty : Duty Person Action)
  | intends (outward : Duty Person Action) (returning : Action) (willPerform : Bool)
  deriving DecidableEq

/-- A declarative enacts an institutional action. A covenant specifies each side's act. -/
inductive Act (Person Action : Type*) where
  | assertive (content : Content Person Action) (sworn : Bool)
  | directive (requested : Action)
  | commissive (promised : Action)
  | declarative (enacted : Action)
  | covenant (outward returning : Action)
  deriving DecidableEq

variable {Person Action Exit : Type*}

/-- Each participant's consent concerns this utterance and their own options for declining.
Recognition identifies the force and content presented to each participant. -/
structure Occasion (Person Action Exit : Type*) where
  speaker : Person
  hearer : Person
  competent : Person → Prop
  recognizes : Person → Act Person Action → Prop
  terms : Person → Act Person Action → Agreement (Content Person Action) Exit
  able : Person → Action → Prop
  authority : Person → Action → Prop
  underOath : Person → Prop

namespace Occasion

variable (c : Occasion Person Action Exit)

/-- Only the covenant also calls for the counterparty's free undertaking.
Uptake of a request means understanding it and does not entail compliance. -/
def Licensed : Act Person Action → Prop
  | .assertive _ sworn => sworn = true → c.underOath c.speaker
  | .directive a => c.able c.hearer a
  | .commissive a => c.able c.speaker a
  | .declarative a => c.authority c.speaker a
  | .covenant a b => c.able c.speaker a ∧ c.able c.hearer b ∧
      (c.terms c.hearer (.covenant a b)).Free

/-- Procedural felicity for this two-party institution. Truth and subsequent
performance are separate questions. Free consent includes a usable, unpunished exit. -/
structure Felicitous (f : Act Person Action) : Prop where
  distinct : c.speaker ≠ c.hearer
  speakerCompetent : c.competent c.speaker
  hearerCompetent : c.competent c.hearer
  speakerUptake : c.recognizes c.speaker f
  hearerUptake : c.recognizes c.hearer f
  voluntary : (c.terms c.speaker f).Free
  licensed : c.Licensed f

/-- Apply just the directed-duty effect of the utterance to the existing register. -/
noncomputable def update (f : Act Person Action) (L : Multiset (Duty Person Action)) :
    Multiset (Duty Person Action) := by
  classical
  exact if c.Felicitous f then
    match f with
    | .commissive a => ⟨c.speaker, c.hearer, a⟩ ::ₘ L
    | .covenant a b => ⟨c.speaker, c.hearer, a⟩ ::ₘ ⟨c.hearer, c.speaker, b⟩ ::ₘ L
    | _ => L
  else L

end Occasion

def OwedTo (L : Multiset (Duty Person Action)) (debtor creditor : Person) (a : Action) : Prop :=
  (⟨debtor, creditor, a⟩ : Duty Person Action) ∈ L

namespace Occasion

variable (c : Occasion Person Action Exit) (L : Multiset (Duty Person Action))

/-- The forecast is inert for every prior register. Each valid promise strictly
extends that register, even on repetition. Membership identifies all its creditors. -/
theorem promise_vs_forecast (a : Action) (h : c.Felicitous (.commissive a)) :
    c.update (.assertive (.predicts c.speaker a) false) L = L ∧
    L < c.update (.commissive a) L ∧
    ∀ p q b, OwedTo (c.update (.commissive a) L) p q b ↔
      (p = c.speaker ∧ q = c.hearer ∧ b = a) ∨ OwedTo L p q b := by
  classical
  refine ⟨by simp [update], ?_, ?_⟩
  · simpa [update, h] using Multiset.lt_cons_self L (Duty.mk c.speaker c.hearer a)
  · intro p q b
    simp [OwedTo, update, h, Multiset.mem_cons]

/-- A directed debt and an exact increase in multiplicity, with a forecast
available to the same speaker concerning the very same action. -/
theorem promise_creates_debt [DecidableEq Person] [DecidableEq Action] (a : Action)
    (h : c.Felicitous (.commissive a)) :
    let d := Duty.mk c.speaker c.hearer a
    (c.update (.commissive a) L).count d = L.count d + 1 ∧
    OwedTo (c.update (.commissive a) L) c.speaker c.hearer a ∧
    (¬ OwedTo L c.speaker c.hearer a →
      ¬ OwedTo (c.update (.assertive (.predicts c.speaker a) false) L) c.speaker c.hearer a) := by
  obtain ⟨forecast, _, exactScope⟩ := c.promise_vs_forecast L a h
  refine ⟨by simp [update, h], (exactScope ..).2 (Or.inl ⟨rfl, rfl, rfl⟩), ?_⟩
  rw [forecast]
  exact id

/-- Each party receives exactly one claim against the other, even for identical
actions. All duties to third parties retain their previous multiplicities. -/
theorem covenant_counts [DecidableEq Person] [DecidableEq Action] (a b : Action)
    (h : c.Felicitous (.covenant a b)) :
    let d := Duty.mk c.speaker c.hearer a
    let e := Duty.mk c.hearer c.speaker b
    let after := c.update (.covenant a b) L
    L < after ∧ after.count d = L.count d + 1 ∧ after.count e = L.count e + 1 ∧
      ∀ other, other ≠ d → other ≠ e → after.count other = L.count other := by
  let d := Duty.mk c.speaker c.hearer a
  let e := Duty.mk c.hearer c.speaker b
  have diff : d ≠ e := fun eq => h.distinct (congrArg Duty.debtor eq)
  change L < c.update _ L ∧ _
  simp only [update, ite_eq_left h]
  exact ⟨(Multiset.lt_cons_self L e).trans (Multiset.lt_cons_self _ d),
    by rw [Multiset.count_cons_self, Multiset.count_cons_of_ne diff],
    by rw [Multiset.count_cons_of_ne diff.symm, Multiset.count_cons_self],
    fun other hd he => by rw [Multiset.count_cons_of_ne hd, Multiset.count_cons_of_ne he]⟩

/-- A threat against an offered exit on either side blocks both directions of issue. -/
theorem coerced_covenant_inert (a b : Action) (p : Person) (x : Exit)
    (side : p = c.speaker ∨ p = c.hearer)
    (offered : x ∈ (c.terms p (.covenant a b)).exits)
    (threat : x ∈ (c.terms p (.covenant a b)).reprisals) :
    c.update (.covenant a b) L = L := by
  have blocked := Agreement.not_free_of_reprisal offered threat
  have bad : ¬ c.Felicitous (.covenant a b) := by
    intro h
    rcases side with rfl | rfl
    · exact blocked h.voluntary
    · exact blocked h.licensed.2.2
  simp [update, bad]

end Occasion

/-- Each performance discharges one copy of the same directed duty on that date. -/
structure DutyRecord (Person Action : Type*) where
  due : ℕ → Multiset (Duty Person Action)
  performed : ℕ → Multiset (Duty Person Action)

def DutyRecord.outstanding [DecidableEq Person] [DecidableEq Action]
    (s : DutyRecord Person Action) (t : ℕ) : Multiset (Duty Person Action) :=
  s.due t - s.performed t

/-- A certification of service means that a performance occurred and every copy
due to this creditor on this date was discharged. -/
def serviceHistory [DecidableEq Person] [DecidableEq Action] (s : DutyRecord Person Action) :
    ServiceHistory Person (Person × Action) where
  entrusted t p := {qa | OwedTo (s.due t) p qa.1 qa.2}
  performed t p := {qa | let d : Duty Person Action := ⟨p, qa.1, qa.2⟩
    d ∈ s.performed t ∧ d ∉ s.outstanding t}

theorem historicalLoss_iff_shortfall [DecidableEq Person] [DecidableEq Action]
    (s : DutyRecord Person Action) (t : ℕ) (d : Duty Person Action) :
    HistoricalLoss (serviceHistory s) t d.debtor (d.creditor, d.action) ↔
      (s.performed t).count d < (s.due t).count d := by
  change d ∈ s.due t ∧ ¬ (d ∈ s.performed t ∧ d ∉ s.outstanding t) ↔ _
  simp only [← Multiset.count_pos, DutyRecord.outstanding, Multiset.count_sub]
  omega

/-- With one matching performance, the first promise is discharged. A repetition
of that promise leaves exactly one copy outstanding. -/
theorem repeated_promise_shortfall [DecidableEq Person] [DecidableEq Action]
    (c : Occasion Person Action Exit) (a : Action) (h : c.Felicitous (.commissive a)) (t : ℕ) :
    let d := Duty.mk c.speaker c.hearer a
    let once := c.update (.commissive a) 0
    let twice := c.update (.commissive a) once
    let record (L : Multiset (Duty Person Action)) : DutyRecord Person Action :=
      ⟨fun _ => L, fun _ => {d}⟩
    ¬ HistoricalLoss (serviceHistory (record once)) t d.debtor (d.creditor, d.action) ∧
      HistoricalLoss (serviceHistory (record twice)) t d.debtor (d.creditor, d.action) ∧
      ((record twice).outstanding t).count d = 1 := by
  dsimp only
  simp only [historicalLoss_iff_shortfall _ t ⟨c.speaker, c.hearer, a⟩]
  simp [DutyRecord.outstanding, Occasion.update, h]

/-- A knowable record is a nonempty family of histories containing the actual one.
A sworn certification of performance is perjurious when the speaker knows it is false. -/
def Perjury (c : Occasion Person Action Exit) (day : ℕ) (d : Duty Person Action)
    (actual : ServiceHistory Person (Person × Action))
    (possible : Set (ServiceHistory Person (Person × Action))) : Prop :=
  c.Felicitous (.assertive (.rendered day d) true) ∧ actual ∈ possible ∧
    ∀ h ∈ possible, (d.creditor, d.action) ∉ h.performed day d.debtor

/-- Either promised service may be omitted independently of the other. A later
continuation of the history preserves each breach already incurred on the due date. -/
theorem covenant_breaches [DecidableEq Person] [DecidableEq Action]
    (c : Occasion Person Action Exit) (L : Multiset (Duty Person Action))
    (a b : Action) (h : c.Felicitous (.covenant a b)) (t : ℕ)
    (s : DutyRecord Person Action) (issued : s.due t = c.update (.covenant a b) L)
    (future : ServiceHistory Person (Person × Action)) :
    let d := Duty.mk c.speaker c.hearer a
    let e := Duty.mk c.hearer c.speaker b
    let later := (serviceHistory s).continueAfter future t
    (HistoricalLoss later t c.speaker (c.hearer, a) ↔ (s.performed t).count d < L.count d + 1) ∧
    (HistoricalLoss later t c.hearer (c.speaker, b) ↔ (s.performed t).count e < L.count e + 1) := by
  dsimp only
  have preserved := (arbitrary_continuation_preserves_record (serviceHistory s) future t).1
  obtain ⟨_, hd, he, _⟩ := c.covenant_counts L a b h
  rw [historical_loss_invariant preserved le_rfl, historical_loss_invariant preserved le_rfl]
  rw [historicalLoss_iff_shortfall s t ⟨_, _, a⟩, historicalLoss_iff_shortfall s t ⟨_, _, b⟩,
    issued, hd, he]
  exact ⟨Iff.rfl, Iff.rfl⟩

/-- An oath about the speaker's own covenant performance yields a recorded breach
when the testimony is perjurious. Prior partial performance by others is unrestricted. -/
theorem perjury_about_covenant [DecidableEq Person] [DecidableEq Action]
    (c : Occasion Person Action Exit) (L : Multiset (Duty Person Action))
    (a b : Action) (h : c.Felicitous (.covenant a b)) (t : ℕ)
    (s : DutyRecord Person Action) (issued : s.due t = c.update (.covenant a b) L) (possible)
    (sworn : Perjury c t ⟨c.speaker, c.hearer, a⟩ (serviceHistory s) possible) :
    HistoricalLoss (serviceHistory s) t c.speaker (c.hearer, a) := by
  refine ⟨?_, sworn.2.2 _ sworn.2.1⟩
  simp [serviceHistory, OwedTo, issued, Occasion.update, h, Multiset.mem_cons]

section Witnesses

private def openTerms : Agreement (Content Bool Unit) Unit where
  facts := ∅
  material := ∅
  disclosed := ∅
  understood := True
  assented := True
  exits := Set.univ
  usable := Set.univ
  reprisals := ∅

private def meeting : Occasion Bool Unit Unit where
  speaker := false
  hearer := true
  competent _ := True
  recognizes _ _ := True
  terms _ _ := openTerms
  able _ _ := True
  authority p _ := p = true
  underOath _ := True

private theorem meeting_felicity (f : Act Bool Unit) (lic : meeting.Licensed f) :
    meeting.Felicitous f := by
  have free : openTerms.Free := ⟨trivial, trivial, Set.Subset.rfl, by simp [openTerms],
    ⟨(), trivial, trivial⟩, Set.disjoint_empty _⟩
  exact ⟨by decide, trivial, trivial, trivial, trivial, free, lic⟩

/-- The same competent speaker can forecast, promise and request an action, yet lacks
authority to enact it by declaration. Only the promise issues a directed duty. -/
theorem forecast_promise_countermodel :
    ∃ (c : Occasion Bool Unit Unit) (a : Unit),
      c.Felicitous (.assertive (.predicts c.speaker a) false) ∧
      c.Felicitous (.directive a) ∧ ¬ c.Felicitous (.declarative a) ∧
      c.Felicitous (.commissive a) ∧ OwedTo (c.update (.commissive a) 0) c.speaker c.hearer a ∧
      ¬ OwedTo (c.update (.assertive (.predicts c.speaker a) false) 0) c.speaker c.hearer a ∧
      ¬ OwedTo (c.update (.directive a) 0) c.speaker c.hearer a := by
  have hp := meeting_felicity (.commissive ()) trivial
  obtain ⟨_, debt, forecast⟩ := meeting.promise_creates_debt 0 () hp
  exact ⟨meeting, (), meeting_felicity _ (fun _ => trivial), meeting_felicity _ trivial,
    fun h => Bool.noConfusion h.licensed, hp, debt, forecast (by simp [OwedTo]),
    by simp [Occasion.update, OwedTo]⟩

/-- Both promises are felicitous. Only the hearer performs. With exact knowledge
the speaker commits perjury. With an additional possible history of performance
the same false sworn statement fails the knowledge condition. -/
theorem covenant_perjury_countermodel :
    ∃ (c : Occasion Bool Unit Unit) (h k : ServiceHistory Bool (Bool × Unit)),
      c.Felicitous (.covenant () ()) ∧
      HistoricalLoss h 0 c.speaker (c.hearer, ()) ∧ ¬ HistoricalLoss h 0 c.hearer (c.speaker, ()) ∧
      Perjury c 0 ⟨c.speaker, c.hearer, ()⟩ h {h} ∧
      ¬ Perjury c 0 ⟨c.speaker, c.hearer, ()⟩ h {h, k} := by
  have free := (meeting_felicity (.commissive ()) trivial).voluntary
  have hc := meeting_felicity (.covenant () ()) ⟨trivial, trivial, free⟩
  let due (_ : ℕ) := meeting.update (.covenant () ()) 0
  let record : DutyRecord Bool Unit := ⟨due, fun _ => {⟨true, false, ()⟩}⟩
  let h := serviceHistory record
  let k := {h with performed := fun _ _ => Set.univ}
  have oath := meeting_felicity (.assertive (.rendered 0 ⟨false, true, ()⟩) true) (fun _ => trivial)
  have sworn : Perjury meeting 0 ⟨false, true, ()⟩ h {h} := by
    refine ⟨oath, rfl, ?_⟩
    rintro other rfl
    simp [h, serviceHistory, record]
  refine ⟨meeting, h, k, hc, perjury_about_covenant meeting 0 () () hc 0 record rfl _ sworn,
    ?_, sworn, ?_⟩
  · rw [historicalLoss_iff_shortfall record 0 ⟨_, _, ()⟩]
    simp only [record, due, Occasion.update, ite_eq_left hc]
    decide
  · intro perjury
    exact perjury.2.2 k (by simp) (Set.mem_univ _)

end Witnesses

namespace Signaling

/-- Reversal probabilities and randomized responses both lie in the closed unit interval. -/
abbrev Rate := Set.Icc (0 : ℝ) 1

/-- Joint mass of the fact and report under the uniform prior. -/
noncomputable def joint (p : Rate) (fact report : Bool) : ℝ :=
  (if fact = report then 1 - (p : ℝ) else (p : ℝ)) / 2

noncomputable def factMass (p : Rate) (fact : Bool) : ℝ := ∑ report : Bool, joint p fact report

noncomputable def reportMass (p : Rate) (report : Bool) : ℝ := ∑ fact : Bool, joint p fact report

theorem uniform_marginals (p : Rate) (b : Bool) :
    factMass p b = 1 / 2 ∧ reportMass p b = 1 / 2 := by
  cases b <;> constructor <;> simp [factMass, reportMass, joint] <;> ring

theorem joint_is_probability (p : Rate) :
    (∀ x y, 0 ≤ joint p x y) ∧ (∑ x : Bool, ∑ y : Bool, joint p x y) = 1 := by
  constructor
  · intro x y
    unfold joint
    split <;> exact div_nonneg (by first | exact sub_nonneg.mpr p.2.2 | exact p.2.1) (by norm_num)
  · change (∑ x : Bool, factMass p x) = 1
    simp only [Fintype.sum_bool, (uniform_marginals p _).1]
    norm_num

/-- Shannon's identity H(report) minus the expected conditional entropy H(report | fact).
For a binary variable, the probability of true determines its entire law. -/
noncomputable def mutualInformation (p : Rate) : ℝ :=
  Real.binEntropy (reportMass p true) -
    ∑ x : Bool, factMass p x * Real.binEntropy (joint p x true / factMass p x)

theorem information_formula (p : Rate) :
    mutualInformation p = Real.log 2 - Real.binEntropy (p : ℝ) := by
  have yes : joint p true true / factMass p true = 1 - (p : ℝ) := by
    rw [(uniform_marginals ..).1]
    simp [joint]
  have no : joint p false true / factMass p false = (p : ℝ) := by
    rw [(uniform_marginals ..).1]
    simp [joint]
  simp only [mutualInformation, Fintype.sum_bool, yes, no, Real.binEntropy_one_sub]
  simp only [(uniform_marginals p _).1, (uniform_marginals p _).2]
  rw [show Real.binEntropy (1 / 2) = Real.log 2 by simpa only [one_div] using Real.binEntropy_two_inv]
  ring

/-- The joint law factors precisely at complete noise. The entropy criterion
detects exactly the same point, including both deterministic endpoints. -/
theorem information_and_independence (p : Rate) :
    (mutualInformation p = 0 ↔ (p : ℝ) = 1 / 2) ∧
    ((∀ x y, joint p x y = factMass p x * reportMass p y) ↔ (p : ℝ) = 1 / 2) := by
  constructor
  · rw [information_formula, sub_eq_zero, eq_comm, Real.binEntropy_eq_log_two, one_div]
  · constructor
    · intro h
      have off := h false true
      rw [(uniform_marginals ..).1, (uniform_marginals ..).2] at off
      norm_num [joint] at off
      linarith
    · intro hp x y
      rw [(uniform_marginals ..).1, (uniform_marginals ..).2]
      cases x <;> cases y <;> norm_num [joint, hp]

/-- Increasing the share of reversals strictly erodes information all the way from
perfect fidelity to the noise threshold. -/
theorem information_strictly_falls (p q : Rate) (increase : (p : ℝ) < q)
    (beforeNoise : (q : ℝ) ≤ 1 / 2) : mutualInformation q < mutualInformation p := by
  rw [information_formula, information_formula]
  apply sub_lt_sub_left
  rw [one_div] at beforeNoise
  exact Real.binEntropy_strictMonoOn ⟨p.2.1, increase.le.trans beforeNoise⟩
    ⟨q.2.1, beforeNoise⟩ increase

/-- A randomized hearer chooses a probability of believing true after each report. -/
abbrev Decoder := Bool → Rate

def response (r : Decoder) (report guess : Bool) : ℝ :=
  if guess then (r report : ℝ) else 1 - (r report : ℝ)

noncomputable def accuracy (p : Rate) (r : Decoder) : ℝ :=
  ∑ x : Bool, ∑ y : Bool, joint p x y * response r y x

/-- Positive sensitivity means that saying true increases the hearer's belief in true. -/
def sensitivity (r : Decoder) : ℝ := (r true : ℝ) - (r false : ℝ)

/-- Change in the chance of inducing a false belief when the informed speaker
deliberately reverses the fact instead of reporting it faithfully. -/
def lieGain (r : Decoder) (fact : Bool) : ℝ :=
  response r (!fact) (!fact) - response r fact (!fact)

theorem incentives (p : Rate) (r : Decoder) (fact : Bool) :
    lieGain r fact = sensitivity r ∧
    accuracy p r = 1 / 2 + (1 / 2 - (p : ℝ)) * sensitivity r := by
  constructor
  · cases fact <;> simp [lieGain, response, sensitivity]
  · simp [accuracy, joint, response, sensitivity]
    ring

def literal : Decoder
  | true => ⟨1, by constructor <;> norm_num⟩
  | false => ⟨0, by constructor <;> norm_num⟩

def invert (y : Bool) : Rate := literal (!y)

private theorem sensitivity_bounds (r : Decoder) :
    -1 ≤ sensitivity r ∧ sensitivity r ≤ 1 := by
  unfold sensitivity
  constructor <;> linarith [(r true).2.1, (r false).2.1, (r true).2.2, (r false).2.2]

private theorem extreme_decoders : sensitivity literal = 1 ∧ sensitivity invert = -1 := by
  norm_num [sensitivity, invert, literal]

def BestReply (p : Rate) (r : Decoder) : Prop := ∀ s, accuracy p s ≤ accuracy p r

/-- The entire set of optimal randomized decoders. At a tie both implications
are vacuous, so every decoder is optimal. Away from a tie the slope is forced. -/
theorem bestReply_iff (p : Rate) (r : Decoder) :
    BestReply p r ↔
      ((p : ℝ) < 1 / 2 → sensitivity r = 1) ∧
      (1 / 2 < (p : ℝ) → sensitivity r = -1) := by
  have score (s : Decoder) := (incentives p s true).2
  obtain ⟨lower, upper⟩ := sensitivity_bounds r
  constructor
  · intro best
    constructor
    · intro hp
      have test := best literal
      rw [score, score, extreme_decoders.1] at test
      exact le_antisymm upper (by
        by_contra! h
        nlinarith only [test, mul_pos (sub_pos.mpr hp) (sub_pos.mpr h)])
    · intro hp
      have test := best invert
      rw [score, score, extreme_decoders.2] at test
      exact le_antisymm (by
        by_contra! h
        nlinarith only [test, mul_pos (sub_pos.mpr hp) (sub_pos.mpr h)]) lower
  · rintro ⟨lo, hi⟩ s
    rw [score, score, add_le_add_iff_left]
    rcases lt_trichotomy (p : ℝ) (1 / 2) with hp | hp | hp
    · rw [lo hp]
      exact mul_le_mul_of_nonneg_left (sensitivity_bounds s).2 (sub_nonneg.mpr hp.le)
    · simp [hp]
    · rw [hi hp]
      exact mul_le_mul_of_nonpos_left (sensitivity_bounds s).1 (sub_nonpos.mpr hp.le)

/-- An optimal decoder exists at every reversal rate, including the tie. -/
theorem exists_bestReply (p : Rate) : ∃ r, BestReply p r := by
  by_cases low : (p : ℝ) < 1 / 2
  · exact ⟨literal, (bestReply_iff ..).2
      ⟨fun _ => extreme_decoders.1, fun high => (low.asymm high).elim⟩⟩
  · exact ⟨invert, (bestReply_iff ..).2
      ⟨fun h => (low h).elim, fun _ => extreme_decoders.2⟩⟩

/-- An informed liar strictly benefits against every accuracy-maximizing hearer
exactly when the surrounding population reports truth more often than falsehood. -/
theorem reliable_deception_iff (p : Rate) (fact : Bool) :
    (∀ r, BestReply p r → 0 < lieGain r fact) ↔ (p : ℝ) < 1 / 2 := by
  constructor
  · intro all
    by_contra! hp
    have opt : BestReply p invert := (bestReply_iff ..).2
      ⟨fun h => (not_lt.mpr hp h).elim, fun _ => extreme_decoders.2⟩
    have gain := all invert opt
    rw [(incentives p invert fact).1, extreme_decoders.2] at gain
    linarith
  · intro hp r opt
    rw [(incentives p r fact).1, ((bestReply_iff ..).1 opt).1 hp]
    norm_num

/-- Both a lie and a truthful report occur with positive mass in this population.
Trust is optimal, and deliberate reversal strictly benefits the liar against every
optimal hearer for either value of the private fact. -/
theorem minority_deception_witness :
    ∃ p : Rate, (p : ℝ) = 1 / 4 ∧ BestReply p literal ∧ 0 < mutualInformation p ∧
      ∀ x, 0 < joint p x x ∧ 0 < joint p x (!x) ∧
        ∀ r, BestReply p r → 0 < lieGain r x := by
  let p : Rate := ⟨1 / 4, by constructor <;> norm_num⟩
  have hp : (p : ℝ) = 1 / 4 := rfl
  have low : (p : ℝ) < 1 / 2 := by rw [hp]; norm_num
  have opt := (bestReply_iff p literal).2
    ⟨fun _ => extreme_decoders.1, fun h => (low.asymm h).elim⟩
  refine ⟨p, hp, opt, ?_, fun x => ⟨?_, ?_, (reliable_deception_iff p x).2 low⟩⟩
  · rw [information_formula]
    exact sub_pos.mpr (Real.binEntropy_lt_log_two.mpr (by rw [hp]; norm_num))
  · norm_num [joint, hp]
  · cases x <;> norm_num [joint, hp]

/-- At complete noise a trusting hearer can still be fooled on a chosen occasion.
The opposite hearer is equally accurate. Neither extracts any information. -/
theorem noise_countermodel :
    ∃ p : Rate, (p : ℝ) = 1 / 2 ∧ mutualInformation p = 0 ∧
      (∀ r, BestReply p r ∧ accuracy p r = 1 / 2) ∧
      ∀ x, lieGain literal x = 1 ∧ lieGain invert x = -1 := by
  let p : Rate := ⟨1 / 2, by constructor <;> norm_num⟩
  have hp : (p : ℝ) = 1 / 2 := rfl
  refine ⟨p, hp, (information_and_independence p).1.mpr hp, ?_, ?_⟩
  · intro r
    rw [bestReply_iff, (incentives p r true).2, hp]
    simp
  · intro x
    rw [(incentives p literal x).1, (incentives p invert x).1]
    exact extreme_decoders

/-- A perfectly inverted code still transmits the full entropy of the fair fact.
A hearer who knows the convention decodes every observation correctly. -/
theorem systematic_reversal_countermodel :
    ∃ p : Rate, (p : ℝ) = 1 ∧ mutualInformation p = Real.log 2 ∧
      0 < mutualInformation p ∧ BestReply p invert ∧ accuracy p invert = 1 ∧
      ∀ x, lieGain invert x < 0 := by
  let p : Rate := ⟨1, by constructor <;> norm_num⟩
  have hp : (p : ℝ) = 1 := rfl
  have info : mutualInformation p = Real.log 2 := by simp [information_formula, hp]
  refine ⟨p, hp, info, info ▸ Real.log_pos (by norm_num), ?_, ?_, ?_⟩
  · rw [bestReply_iff, hp, extreme_decoders.2]
    norm_num
  · rw [(incentives p invert true).2, extreme_decoders.2, hp]
    norm_num
  · intro x
    rw [(incentives p invert x).1, extreme_decoders.2]
    norm_num

end Signaling

open Signaling

/-- Compatibility operation on standing agreements. A veto withdraws the hearer's
existing assent. New covenant formation uses `decideOffer` below. -/
noncomputable def Occasion.withAcceptance (c : Occasion Person Action Exit) (accept : Bool) :
    Occasion Person Action Exit := by
  classical
  let terms p f :=
    if p = c.hearer ∧ accept = false then { c.terms p f with assented := False }
    else c.terms p f
  exact { c with terms := terms }

/-- The requirements for free agreement that can be checked before a decision. -/
def ReadyToAssent {F X : Type*} (t : Agreement F X) : Prop :=
  t.understood ∧ t.disclosed ⊆ t.facts ∧ t.material ∩ t.facts ⊆ t.disclosed ∧
    (t.exits ∩ t.usable).Nonempty ∧ Disjoint t.exits t.reprisals

namespace Occasion

variable (c : Occasion Person Action Exit) (a b : Action)

/-- Standing requirements on the participants and the speaker's own undertaking. -/
structure OfferConditions : Prop where
  distinct : c.speaker ≠ c.hearer
  speakerCompetent : c.competent c.speaker
  hearerCompetent : c.competent c.hearer
  speakerUptake : c.recognizes c.speaker (.covenant a b)
  hearerUptake : c.recognizes c.hearer (.covenant a b)
  voluntary : (c.terms c.speaker (.covenant a b)).Free
  outwardAbility : c.able c.speaker a
  returnAbility : c.able c.hearer b

def Eligible : Prop :=
  c.OfferConditions a b ∧ ReadyToAssent (c.terms c.hearer (.covenant a b))

theorem felicitous_covenant_iff :
    c.Felicitous (.covenant a b) ↔ c.Eligible a b ∧ (c.terms c.hearer (.covenant a b)).assented := by
  constructor
  · intro h
    obtain ⟨ha, hb, free⟩ := h.licensed
    exact ⟨⟨⟨h.distinct, h.speakerCompetent, h.hearerCompetent, h.speakerUptake,
      h.hearerUptake, h.voluntary, ha, hb⟩, free.informed, free.truthful, free.complete,
      free.exit, free.noReprisal⟩, free.assent⟩
  · rintro ⟨⟨hc, informed, truthful, complete, exit, safe⟩, assent⟩
    exact ⟨hc.distinct, hc.speakerCompetent, hc.hearerCompetent, hc.speakerUptake, hc.hearerUptake,
      hc.voluntary, hc.outwardAbility, hc.returnAbility, assent, informed, truthful, complete,
      exit, safe⟩

/-- Only the addressed hearer's terms for this ordered pair of actions change. -/
noncomputable def withOfferTerms (t : Agreement (Content Person Action) Exit) :
    Occasion Person Action Exit := by
  classical
  exact { c with terms := fun p f =>
    if p = c.hearer ∧ f = .covenant a b then t else c.terms p f }

theorem withOfferTerms_other (t : Agreement (Content Person Action) Exit) (p : Person)
    (f : Act Person Action) (other : p ≠ c.hearer ∨ f ≠ .covenant a b) :
    (c.withOfferTerms a b t).terms p f = c.terms p f := by
  rcases other with hp | hf <;> simp_all [withOfferTerms]

theorem eligible_withOfferTerms_iff (t : Agreement (Content Person Action) Exit) :
    (c.withOfferTerms a b t).Eligible a b ↔ c.OfferConditions a b ∧ ReadyToAssent t := by
  have conditions : (c.withOfferTerms a b t).OfferConditions a b ↔ c.OfferConditions a b := by
    constructor <;> intro h
    all_goals
      have diff : c.speaker ≠ c.hearer := h.distinct
      exact ⟨diff, h.speakerCompetent, h.hearerCompetent, h.speakerUptake, h.hearerUptake,
        by simpa [withOfferTerms, diff] using h.voluntary, h.outwardAbility, h.returnAbility⟩
  unfold Eligible
  rw [conditions]
  simp [withOfferTerms]

/-- Record a fresh decision even when the addressed hearer previously withheld assent. -/
noncomputable def decideOffer (accept : Bool) : Occasion Person Action Exit :=
  c.withOfferTerms a b { c.terms c.hearer (.covenant a b) with assented := accept = true }

theorem eligible_decideOffer_iff (accept : Bool) :
    (c.decideOffer a b accept).Eligible a b ↔ c.Eligible a b :=
  c.eligible_withOfferTerms_iff a b _

theorem decideOffer_felicitous_iff (accept : Bool) :
    (c.decideOffer a b accept).Felicitous (.covenant a b) ↔ c.Eligible a b ∧ accept = true := by
  rw [felicitous_covenant_iff, decideOffer, eligible_withOfferTerms_iff]
  simp [Eligible, ReadyToAssent, withOfferTerms]

end Occasion

/-- The hearer accepts if persuaded of the speaker's intent to perform. Sum over
both decisions to obtain the probability that reciprocal duties are actually issued.
The register test also applies when exactly the same terms were undertaken earlier. -/
noncomputable def issueChance (c : Occasion Person Action Exit) (L : Multiset (Duty Person Action))
    (a b : Action) (r : Decoder) (report : Bool) : ℝ := by
  classical
  exact ∑ accept : Bool, response r report accept *
    (if L < (c.decideOffer a b accept).update (.covenant a b) L then 1 else 0)

open scoped Classical in
/-- The register grows exactly on an eligible offer's accepting branch. -/
theorem issueChance_formula (c : Occasion Person Action Exit) (L : Multiset (Duty Person Action))
    (a b : Action) (r : Decoder) (report : Bool) :
    issueChance c L a b r report = if c.Eligible a b then response r report true else 0 := by
  classical
  have grows (accept : Bool) :
      L < (c.decideOffer a b accept).update (.covenant a b) L ↔ c.Eligible a b ∧ accept = true := by
    rw [← c.decideOffer_felicitous_iff]
    by_cases h : (c.decideOffer a b accept).Felicitous (.covenant a b)
    · exact iff_of_true (((c.decideOffer a b accept).covenant_counts L a b h).1) h
    · simp [Occasion.update, h]
  by_cases h : c.Eligible a b <;> simp [issueChance, grows, h]

theorem issueChance_of_eligible (c : Occasion Person Action Exit) (L : Multiset (Duty Person Action))
    (a b : Action) (h : c.Eligible a b) (r : Decoder) (report : Bool) :
    issueChance c L a b r report = response r report true := by
  simp [issueChance_formula, h]

theorem issueChance_mem_unitInterval (c : Occasion Person Action Exit) (L : Multiset (Duty Person Action))
    (a b : Action) (r : Decoder) (report : Bool) : issueChance c L a b r report ∈ Rate := by
  by_cases h : c.Eligible a b
  · rw [issueChance_of_eligible c L a b h]
    exact (r report).2
  · simp [issueChance_formula, h, Rate]

theorem issueChance_eq (c : Occasion Person Action Exit) (L : Multiset (Duty Person Action))
    (a b : Action) (h : c.Felicitous (.covenant a b)) (r : Decoder) (report : Bool) :
    issueChance c L a b r report = response r report true :=
  issueChance_of_eligible c L a b ((c.felicitous_covenant_iff a b).1 h).1 r report

/-- For a signal outside the agreement's disclosures, eligibility suffices to
identify the formation threshold before the hearer has decided. -/
theorem bad_faith_covenant_of_eligible (c : Occasion Person Action Exit) (L : Multiset (Duty Person Action))
    (a b : Action) (available : c.Eligible a b) (p : Rate) :
    (∀ r, BestReply p r → issueChance c L a b r false < issueChance c L a b r true) ↔
      (p : ℝ) < 1 / 2 := by
  rw [← reliable_deception_iff p false]
  simp only [issueChance_of_eligible c L a b available, lieGain, Bool.not_false, sub_pos]

/-- Specialization for a standing offer with assent already on record. -/
theorem bad_faith_covenant (c : Occasion Person Action Exit) (L : Multiset (Duty Person Action))
    (a b : Action) (available : c.Felicitous (.covenant a b)) (p : Rate) :
    (∀ r, BestReply p r → issueChance c L a b r false < issueChance c L a b r true) ↔
      (p : ℝ) < 1 / 2 :=
  bad_faith_covenant_of_eligible c L a b ((c.felicitous_covenant_iff a b).1 available).1 p

/-- The speaker's private intention concerns their performance of this reciprocal offer. -/
structure CovenantOffer (Person Action Exit : Type*) where
  occasion : Occasion Person Action Exit
  outward : Action
  returning : Action
  privatePlan : Bool

namespace CovenantOffer

variable (o : CovenantOffer Person Action Exit)

def planClaim (bit : Bool) : Content Person Action :=
  .intends ⟨o.occasion.speaker, o.occasion.hearer, o.outward⟩ o.returning bit

/-- The private plan determines which of the two plan claims is true. The
hearer's prior disclosures are retained. An entry adds the reported claim to them. -/
def hearerTerms (entry : Option Bool) : Agreement (Content Person Action) Exit :=
  let t := o.occasion.terms o.occasion.hearer (.covenant o.outward o.returning)
  { t with
    facts := insert (o.planClaim o.privatePlan) (t.facts \ Set.range o.planClaim)
    disclosed := match entry with
      | none => t.disclosed
      | some report => insert (o.planClaim report) t.disclosed }

noncomputable def present (entry : Option Bool) : Occasion Person Action Exit :=
  o.occasion.withOfferTerms o.outward o.returning (o.hearerTerms entry)

theorem planClaim_true_iff (entry : Option Bool) (bit : Bool) :
    o.planClaim bit ∈ (o.hearerTerms entry).facts ↔ bit = o.privatePlan := by
  constructor
  · rintro (eq | ⟨_, outside⟩)
    · exact (Content.intends.inj eq).2.2
    · exact (outside ⟨bit, rfl⟩).elim
  · rintro rfl
    exact Set.mem_insert _ _

/-- A recorded report must be true. It can complete an incomplete disclosure
precisely when it supplies every previously missing material truth. -/
theorem recorded_disclosure_iff (report : Bool) :
    let prior := o.hearerTerms none
    let t := o.hearerTerms (some report)
    (t.disclosed ⊆ t.facts ∧ t.material ∩ t.facts ⊆ t.disclosed) ↔
      report = o.privatePlan ∧ prior.disclosed ⊆ prior.facts ∧
      ∀ x ∈ prior.material ∩ prior.facts, x ∉ prior.disclosed → x = o.planClaim report := by
  dsimp only
  constructor
  · rintro ⟨truth, complete⟩
    refine ⟨(o.planClaim_true_iff _ _).1 (truth (Set.mem_insert _ _)),
      fun _ hx => truth (Set.mem_insert_of_mem _ hx), ?_⟩
    intro x hx missing
    exact (Set.mem_insert_iff.mp (complete hx)).resolve_right missing
  · rintro ⟨correct, truth, fills⟩
    constructor
    · rintro x (rfl | hx)
      · exact (o.planClaim_true_iff _ _).2 correct
      · exact truth hx
    · intro x hx
      by_cases known : x ∈ (o.hearerTerms none).disclosed
      · exact Set.mem_insert_of_mem _ known
      · exact Or.inl (fills x hx known)

/-- Adding a report to otherwise eligible terms preserves eligibility exactly for
an accurate report. This includes the case where the hearer has yet to assent. -/
theorem eligible_recorded_iff (report : Bool)
    (eligible : (o.present none).Eligible o.outward o.returning) :
    (o.present (some report)).Eligible o.outward o.returning ↔ report = o.privatePlan := by
  obtain ⟨hc, informed, truth, complete, exit, safe⟩ :=
    (o.occasion.eligible_withOfferTerms_iff ..).1 eligible
  rw [present, Occasion.eligible_withOfferTerms_iff]
  constructor
  · rintro ⟨_, _, accurate, full, _, _⟩
    exact ((o.recorded_disclosure_iff report).1 ⟨accurate, full⟩).1
  · intro correct
    have disclosure := (o.recorded_disclosure_iff report).2
      ⟨correct, truth, fun _ hx missing => (missing (complete hx)).elim⟩
    exact ⟨hc, informed, disclosure.1, disclosure.2, exit, safe⟩

/-- If the plan is material, leaving its true value undisclosed already prevents
formation, including when the report is heard outside the formal agreement. -/
theorem undisclosed_material_plan_ineligible
    (material : o.planClaim o.privatePlan ∈ (o.hearerTerms none).material)
    (missing : o.planClaim o.privatePlan ∉ (o.hearerTerms none).disclosed) :
    ¬ (o.present none).Eligible o.outward o.returning := by
  intro h
  have ready := ((o.occasion.eligible_withOfferTerms_iff ..).1 h).2
  exact missing (ready.2.2.1 ⟨material, (o.planClaim_true_iff none _).2 rfl⟩)

/-- The decoder hears the report in both cases. The institution checks its
content as a disclosure exactly when it is entered into the hearer's terms. -/
noncomputable def formationChance (L : Multiset (Duty Person Action))
    (recorded : Bool) (r : Decoder) (report : Bool) : ℝ :=
  issueChance (o.present (if recorded then some report else none)) L o.outward o.returning r report

theorem false_disclosure_blocks_issue (L : Multiset (Duty Person Action)) (r : Decoder)
    (report : Bool) (wrong : report ≠ o.privatePlan) : o.formationChance L true r report = 0 := by
  have blocked : ¬ (o.present (some report)).Eligible o.outward o.returning := by
    intro h
    have ready := ((o.occasion.eligible_withOfferTerms_iff ..).1 h).2
    exact wrong ((o.recorded_disclosure_iff report).1 ⟨ready.2.1, ready.2.2.1⟩).1
  simp [formationChance, issueChance_formula, blocked]

/-- For a speaker planning to default, the false signal strictly improves formation
against every optimal hearer exactly when it stays outside the disclosures, the
remaining terms qualify, and truthful reports are in the majority. -/
theorem bad_faith_formation_iff (L : Multiset (Duty Person Action)) (recorded : Bool)
    (defaulting : o.privatePlan = false) (p : Rate) :
    (∀ r, BestReply p r → o.formationChance L recorded r false < o.formationChance L recorded r true) ↔
      recorded = false ∧ (o.present none).Eligible o.outward o.returning ∧ (p : ℝ) < 1 / 2 := by
  obtain ⟨best, optimal⟩ := exists_bestReply p
  cases recorded with
  | false =>
    by_cases eligible : (o.present none).Eligible o.outward o.returning
    · simpa [formationChance, eligible] using
        bad_faith_covenant_of_eligible (o.present none) L o.outward o.returning eligible p
    · simp [formationChance, issueChance_formula, eligible, not_forall, Exists.intro best optimal]
  | true =>
    simp only [Bool.true_eq_false, false_and, iff_false]
    intro gain
    have profitable := gain best optimal
    rw [o.false_disclosure_blocks_issue L best true (by simp [defaulting])] at profitable
    have nonneg : 0 ≤ o.formationChance L true best false :=
      (issueChance_mem_unitInterval (o.present (some false)) L o.outward o.returning best false).1
    exact nonneg.not_gt profitable

end CovenantOffer

/-- Without prior hearer assent, an always-accepting decoder forms the eligible
offer after either informal report. Entering the false report blocks issue even
for this decoder. -/
theorem pending_offer_witness :
    ∃ o : CovenantOffer Bool Unit Unit,
      let c := o.present none
      let accepts : Decoder := fun _ => literal true
      o.privatePlan = false ∧ ¬ (c.terms c.hearer (.covenant o.outward o.returning)).assented ∧
        c.Eligible o.outward o.returning ∧
        (∀ report, o.formationChance 0 false accepts report = 1) ∧
        o.formationChance 0 true accepts true = 0 := by
  let pending := meeting.decideOffer () () false
  let o : CovenantOffer Bool Unit Unit := ⟨pending, (), (), false⟩
  have free := (meeting_felicity (.commissive ()) trivial).voluntary
  have hc := meeting_felicity (.covenant () ()) ⟨trivial, trivial, free⟩
  have ready := ((meeting.felicitous_covenant_iff () ()).1 hc).1
  have eligible : (o.present none).Eligible o.outward o.returning := by
    apply (o.occasion.eligible_withOfferTerms_iff ..).2
    refine ⟨((meeting.eligible_decideOffer_iff () () false).2 ready).1, ?_⟩
    simp [ReadyToAssent, o, pending, CovenantOffer.hearerTerms, Occasion.decideOffer,
      Occasion.withOfferTerms, meeting, openTerms]
  refine ⟨o, rfl, ?_, eligible, ?_,
    o.false_disclosure_blocks_issue 0 (fun _ => literal true) true (by decide)⟩
  · simp [o, pending, CovenantOffer.present, CovenantOffer.hearerTerms, Occasion.decideOffer,
      Occasion.withOfferTerms, meeting]
  · intro report
    exact (issueChance_of_eligible _ 0 _ _ eligible (fun _ => literal true) report).trans rfl

/-- The binary fact at issue in a certification is whether this particular service
was rendered to its creditor by its debtor on the date in question. -/
noncomputable def performanceBit (h : ServiceHistory Person (Person × Action))
    (t : ℕ) (d : Duty Person Action) : Bool := by
  classical
  exact decide ((d.creditor, d.action) ∈ h.performed t d.debtor)

/-- In the signaling game, a perjured affirmation communicates the opposite of the
known service record. Its advantage over a truthful denial, against every optimal
hearer, is strictly positive exactly on the truth-majority side of the threshold. -/
theorem perjured_affirmation (c : Occasion Person Action Exit) (t : ℕ) (d : Duty Person Action)
    (h : ServiceHistory Person (Person × Action)) (possible) (sworn : Perjury c t d h possible)
    (p : Rate) :
    performanceBit h t d = false ∧
    ((∀ r, BestReply p r →
      response r (performanceBit h t d) true < response r true true) ↔ (p : ℝ) < 1 / 2) := by
  have denied := sworn.2.2 h sworn.2.1
  have bit : performanceBit h t d = false := by simp [performanceBit, denied]
  refine ⟨bit, ?_⟩
  rw [bit, ← reliable_deception_iff p false]
  simp [lieGain, sub_pos]

/-- A defaulting debtor can seek a benefit paid on the creditor's reliance and pay
a fixed cost for falsely affirming performance. Compare this payoff with a truthful
report of the same history. Strict profit against every optimal creditor requires
both a truth-majority convention and a benefit exceeding the cost of deception. -/
theorem profitable_concealment_of_breach (h : ServiceHistory Person (Person × Action))
    (t : ℕ) (d : Duty Person Action) (breach : HistoricalLoss h t d.debtor (d.creditor, d.action))
    (p : Rate) {benefit cost : ℝ} (positive : 0 < benefit) (nonneg : 0 ≤ cost) :
    (∀ r, BestReply p r →
      benefit * response r (performanceBit h t d) true < benefit * response r true true - cost) ↔
      (p : ℝ) < 1 / 2 ∧ cost < benefit := by
  have bit : performanceBit h t d = false := by simp [performanceBit, breach.2]
  have profitable (r : Decoder) :
      (benefit * response r (performanceBit h t d) true < benefit * response r true true - cost) ↔
      cost < benefit * sensitivity r := by
    rw [bit]
    change (benefit * (r false : ℝ) < benefit * (r true : ℝ) - cost) ↔
      cost < benefit * ((r true : ℝ) - (r false : ℝ))
    rw [mul_sub]
    constructor <;> intro hlt <;> linarith
  simp only [profitable]
  constructor
  · intro gain
    have low := (reliable_deception_iff p false).1 fun r opt => by
      rw [(incentives p r false).1]
      exact pos_of_mul_pos_right (nonneg.trans_lt (gain r opt)) positive.le
    have literalOpt := (bestReply_iff p literal).2
      ⟨fun _ => Signaling.extreme_decoders.1, fun high => (low.asymm high).elim⟩
    have premium := gain literal literalOpt
    simpa only [Signaling.extreme_decoders.1, mul_one] using And.intro low premium
  · rintro ⟨low, premium⟩ r opt
    simpa only [((bestReply_iff p r).1 opt).1 low, mul_one] using premium

end DDF.MindAndLanguage.PragmaticsSpeechActsAndCovenant
