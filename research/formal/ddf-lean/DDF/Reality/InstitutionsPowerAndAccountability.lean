import DDF.Foundations.AgencyChoiceAndIncentives
import DDF.Foundations.ResourceAllocationAndFairness
import DDF.Foundations.CausalGraphsAndProvenance
import Mathlib.Basic.NNReal.Basic
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Finset.Union

/-!
# Entrusted power, safeguarding, and real access

The units of analysis are a review for a beneficiary, a person's outstanding
claim, a hazard at an intake time, and a decision that can be replayed.
Guarantees quantify over the routes or decisions available in the given model.
-/

namespace DDF.Reality.InstitutionsPowerAndAccountability

open DDF.Foundations
open AgencyChoiceAndIncentives (Lever Review)
open ResourceAllocationAndFairness (Pipeline)
open CausalGraphsAndProvenance
open scoped BigOperators NNReal

/-! ## Review under adverse exercise of power -/

abbrev ReviewLever := Lever

namespace ReviewLever
export DDF.Foundations.AgencyChoiceAndIncentives.Lever (budget evidence retaliation)
end ReviewLever

/-- The available routes for one case and the gates that can disable each route. -/
structure ReviewRoutes (Route Gate : Type*) where
  eligible : Set Route
  exposure : Route → Set Gate

namespace ReviewRoutes

variable {Route Gate : Type*} (q : ReviewRoutes Route Gate)

def Available (closed : Set Gate) : Prop :=
  ∃ i ∈ q.eligible, Disjoint (q.exposure i) closed

def Robust : Prop := ∀ closed, q.Available closed

/-- Closing every gate at once tests whether a single end-to-end route survives. -/
theorem robust_iff_protected_route :
    q.Robust ↔ ∃ i ∈ q.eligible, q.exposure i = ∅ := by
  constructor
  · intro h
    obtain ⟨i, hi, survives⟩ := h Set.univ
    exact ⟨i, hi, by simpa using survives⟩
  · rintro ⟨i, hi, empty⟩ closed
    exact ⟨i, hi, empty ▸ disjoint_bot_left⟩

end ReviewRoutes

/-- The roster and rights for one case. Principals and investigators share an
actor identity. Eligibility records qualifications and conflicts specific to the
case, principal and beneficiary. A family of cases can use different rosters. -/
structure EntrustedInstitution (Actor Beneficiary : Type*) where
  commissioned : Actor → Beneficiary → Finset Actor
  eligible : Actor → Beneficiary → Actor → Prop
  exposure : Actor → Beneficiary → Actor → Set ReviewLever

namespace EntrustedInstitution

variable {A B : Type*} (g : EntrustedInstitution A B) (p : A) (b : B)

def routes : ReviewRoutes A ReviewLever :=
  ⟨↑(g.commissioned p b), g.exposure p b⟩

def independentRoutes : ReviewRoutes A ReviewLever :=
  { g.routes p b with eligible := {i | i ∈ g.commissioned p b ∧ g.eligible p b i ∧ p ≠ i} }

abbrev ReviewAvailable := (g.routes p b).Available

def OperationallyRobust : Prop := (g.routes p b).Robust

def IndependentAccountability : Prop := (g.independentRoutes p b).Robust

def SelfPolicing : Prop :=
  g.ReviewAvailable p b ∅ ∧ ∃ closed, ¬ g.ReviewAvailable p b closed

def ControlsEveryRoute (lever : ReviewLever) : Prop :=
  (g.commissioned p b).Nonempty ∧ ∀ i ∈ g.commissioned p b, lever ∈ g.exposure p b i

abbrev BudgetControl := g.ControlsEveryRoute p b .budget
abbrev EvidenceControl := g.ControlsEveryRoute p b .evidence
abbrev RetaliationChannel := g.ControlsEveryRoute p b .retaliation

theorem independent_iff_protected_route :
    g.IndependentAccountability p b ↔
      ∃ i ∈ g.commissioned p b, g.eligible p b i ∧ p ≠ i ∧ g.exposure p b i = ∅ := by
  rw [IndependentAccountability, ReviewRoutes.robust_iff_protected_route]
  exact ⟨fun ⟨i, ⟨hi, eligible, apart⟩, free⟩ => ⟨i, hi, eligible, apart, free⟩,
    fun ⟨i, hi, eligible, apart, free⟩ => ⟨i, ⟨hi, eligible, apart⟩, free⟩⟩

theorem operationallyRobust_iff_protected_route :
    g.OperationallyRobust p b ↔ ∃ i ∈ g.commissioned p b, g.exposure p b i = ∅ :=
  (g.routes p b).robust_iff_protected_route

theorem independent_implies_operationallyRobust (h : g.IndependentAccountability p b) :
    g.OperationallyRobust p b := by
  obtain ⟨i, hi, _, _, free⟩ := (g.independent_iff_protected_route p b).1 h
  exact (g.operationallyRobust_iff_protected_route p b).2 ⟨i, hi, free⟩

/-- The game uses the institution's effective rights for this beneficiary. -/
def reviewGame (i : A) (apart : p ≠ i) : Review A :=
  ⟨p, i, apart, fun a j => g.exposure a b j⟩

theorem independent_iff_exists_robust_review :
    g.IndependentAccountability p b ↔ ∃ i ∈ g.commissioned p b,
      g.eligible p b i ∧ ∃ apart : p ≠ i, (g.reviewGame p b i apart).RobustTruthful := by
  rw [g.independent_iff_protected_route]
  exact ⟨fun ⟨i, hi, elig, apart, free⟩ =>
    ⟨i, hi, elig, apart, (Review.robustTruthful_iff_controls_empty _).2 free⟩,
    fun ⟨i, hi, elig, apart, truthful⟩ =>
    ⟨i, hi, elig, apart, (Review.robustTruthful_iff_controls_empty _).1 truthful⟩⟩

theorem selfPolicing_iff_exposed_routes :
    g.SelfPolicing p b ↔ (g.commissioned p b).Nonempty ∧
      ∀ i ∈ g.commissioned p b, (g.exposure p b i).Nonempty := by
  classical
  have baseline : g.ReviewAvailable p b ∅ ↔ (g.commissioned p b).Nonempty := by
    simp [ReviewAvailable, ReviewRoutes.Available, routes, Finset.Nonempty]
  have veto : (∃ closed, ¬ g.ReviewAvailable p b closed) ↔ ¬ g.OperationallyRobust p b :=
    not_forall.symm
  rw [SelfPolicing, baseline, veto, g.operationallyRobust_iff_protected_route]
  simp [Set.nonempty_iff_ne_empty]

/-- A veto hits every commissioned route. Actual control also requires a route to exist. -/
theorem veto_iff_hits_every_route (closed : Set ReviewLever) :
    ¬ g.ReviewAvailable p b closed ↔
      ∀ i ∈ g.commissioned p b, ∃ l, l ∈ g.exposure p b i ∧ l ∈ closed := by
  classical
  simp [ReviewAvailable, routes, ReviewRoutes.Available, Set.not_disjoint_iff]

theorem single_lever_veto {l : ReviewLever} (h : g.ControlsEveryRoute p b l) :
    ¬ g.ReviewAvailable p b {l} := by
  rintro ⟨i, hi, hd⟩
  exact Set.disjoint_left.mp hd (h.2 i hi) rfl

theorem control_collapses_accountability
    (h : g.BudgetControl p b ∨ g.EvidenceControl p b ∨ g.RetaliationChannel p b) :
    g.SelfPolicing p b ∧ ¬ g.IndependentAccountability p b := by
  obtain ⟨l, hl⟩ : ∃ l, g.ControlsEveryRoute p b l := by
    rcases h with h | h | h
    · exact ⟨.budget, h⟩
    · exact ⟨.evidence, h⟩
    · exact ⟨.retaliation, h⟩
  obtain ⟨i, hi⟩ := hl.1
  refine ⟨⟨⟨i, hi, disjoint_bot_right⟩, {l}, g.single_lever_veto p b hl⟩, ?_⟩
  intro independent
  obtain ⟨j, hj, _, _, empty⟩ := (g.independent_iff_protected_route p b).1 independent
  exact Set.eq_empty_iff_forall_notMem.mp empty l (hl.2 j hj)

def pairedReview (first second : Set ReviewLever) : EntrustedInstitution (Option Bool) Unit where
  commissioned := fun _ _ => {some true, some false}
  eligible := fun _ _ _ => True
  exposure := fun _ _ i => if i = some true then first else second

theorem each_lever_alone_can_capture (l : ReviewLever) :
    (pairedReview {l} {l}).SelfPolicing none () ∧
      ¬ (pairedReview {l} {l}).ReviewAvailable none () {l} := by
  have control : (pairedReview {l} {l}).ControlsEveryRoute none () l := by
    simp [ControlsEveryRoute, pairedReview]
  exact ⟨(selfPolicing_iff_exposed_routes ..).2
    ⟨control.1, fun i hi => ⟨l, control.2 i hi⟩⟩, single_lever_veto _ _ _ control⟩

theorem independent_bypass (exposed : Set ReviewLever) :
    (pairedReview exposed ∅).IndependentAccountability none () := by
  apply (independent_iff_protected_route ..).2
  exact ⟨some false, by simp [pairedReview], trivial, by decide, rfl⟩

theorem mixed_capture_without_common_lever :
    let g := pairedReview {.budget} {.evidence}
    g.SelfPolicing none () ∧ ¬ ∃ l, g.ControlsEveryRoute none () l := by
  dsimp only
  constructor
  · apply (selfPolicing_iff_exposed_routes ..).2
    refine ⟨⟨some true, by decide⟩, fun i _ => ?_⟩
    by_cases h : i = some true <;> simp [pairedReview, h]
  · rintro ⟨l, _, controls⟩
    have hb : l = .budget := controls (some true) (by decide)
    have he : l = .evidence := controls (some false) (by decide)
    simp [hb] at he

theorem split_routes_tolerate_single_interventions :
    let g := pairedReview {.budget} {.evidence}
    (∀ l, g.ReviewAvailable none () {l}) ∧ ¬ g.ReviewAvailable none () {.budget, .evidence} := by
  refine ⟨?_, ?_⟩
  · intro l
    cases l with
    | budget => exact ⟨some false, by simp [routes, pairedReview], by simp [routes, pairedReview]⟩
    | evidence => exact ⟨some true, by simp [routes, pairedReview], by simp [routes, pairedReview]⟩
    | retaliation => exact ⟨some true, by simp [routes, pairedReview], by simp [routes, pairedReview]⟩
  · apply (veto_iff_hits_every_route ..).2
    intro i _
    by_cases h : i = some true <;> simp [pairedReview, h]

theorem self_review_fails_independence (onlySelf : g.commissioned p b = {p}) :
    ¬ g.IndependentAccountability p b := by
  intro independent
  obtain ⟨i, hi, _, apart, _⟩ := (g.independent_iff_protected_route p b).1 independent
  exact apart (Finset.mem_singleton.mp (onlySelf ▸ hi)).symm

theorem empty_roster_has_no_control (empty : g.commissioned p b = ∅) (l : ReviewLever) :
    ¬ g.ControlsEveryRoute p b l := fun h => h.1.ne_empty empty

end EntrustedInstitution

/-! ## Authority, ballots, and what people are owed -/

structure PublicStandard (Office Voter Bearer : Type*) where
  authorized : Finset Office
  electorate : Finset Voter
  owed : Bearer → ℝ≥0

structure PublicDecision (Office Voter Bearer : Type*) where
  issuer : Office
  supporters : Finset Voter
  received : Bearer → ℝ≥0

variable {O V B : Type*}

def LegalValidity (s : PublicStandard O V B) (d : PublicDecision O V B) : Prop :=
  d.issuer ∈ s.authorized

def MajorityApproval [DecidableEq V] (s : PublicStandard O V B) (d : PublicDecision O V B) :
    Prop := s.electorate.card < 2 * (s.electorate ∩ d.supporters).card

/-- Substantive justice for a distribution with specified claims. -/
def SubstantiveJustice (s : PublicStandard O V B) (d : PublicDecision O V B) : Prop :=
  ∀ b, s.owed b ≤ d.received b

def equalClaims : PublicStandard Bool (Fin 3) Bool :=
  ⟨{true}, {0, 1, 2}, fun _ => 1⟩

/-- All eight truth profiles occur under one public standard. Every decision
distributes the same two units, and every ballot has dissent. -/
theorem civic_judgments_jointly_independent (valid majority just : Bool) :
    ∃ d : PublicDecision Bool (Fin 3) Bool,
      (LegalValidity equalClaims d ↔ valid = true) ∧
      (MajorityApproval equalClaims d ↔ majority = true) ∧
      (SubstantiveJustice equalClaims d ↔ just = true) ∧
      d.received true + d.received false = 2 ∧
      0 < (equalClaims.electorate ∩ d.supporters).card ∧
      (equalClaims.electorate ∩ d.supporters).card < equalClaims.electorate.card := by
  let amount (b : Bool) : ℝ≥0 := if just then 1 else if b then 2 else 0
  refine ⟨⟨valid, if majority then {0, 1} else {0}, amount⟩, ?_, ?_, ?_, ?_, ?_⟩
  · simp [LegalValidity, equalClaims]
  · cases majority <;> dsimp [MajorityApproval, equalClaims] <;> decide
  · cases just <;> simp [SubstantiveJustice, equalClaims, amount, Bool.forall_bool]
  · cases just <;> norm_num [amount]
  · cases majority <;> dsimp <;> decide

/-! ## Release authority at a named ledger -/

section LedgerRelease

open AgencyChoiceAndIncentives (Claim Ledger ReleasePolicy)

variable {Id Person Wrong Remedy Fact Exit : Type*}

/-- Each ledger address has its own signing snapshot and register of signed acts.
The authority for the recorded scope is checked at the certificate's origin. -/
structure LedgerBoundCertificate
    (policies : Id → ReleasePolicy Person Wrong Remedy Fact Exit) where
  origin : Id
  signer : Person
  scope : Set (Claim Person Wrong Remedy)
  valid : (policies origin).Valid signer scope

namespace LedgerBoundCertificate

variable {policies : Id → ReleasePolicy Person Wrong Remedy Fact Exit}
  (cert : LedgerBoundCertificate policies) [DecidableEq Id]

/-- Presenting a certificate updates the origin's current balance in the directory. -/
def release (ledgers : Id → Ledger Person Wrong Remedy) : Id → Ledger Person Wrong Remedy :=
  Function.update ledgers cert.origin (cert.valid.release (ledgers cert.origin))

theorem owed_at_origin (ledgers : Id → Ledger Person Wrong Remedy) (c : Claim Person Wrong Remedy) :
    c ∈ (cert.release ledgers cert.origin).owed ↔ c ∈ (ledgers cert.origin).owed ∧ c ∉ cert.scope := by
  rw [release, Function.update_self]
  exact cert.valid.mem_owed_release_iff _ _

theorem foreign_ledger_preserved (ledgers : Id → Ledger Person Wrong Remedy)
    {other : Id} (distinct : other ≠ cert.origin) : cert.release ledgers other = ledgers other :=
  Function.update_of_ne distinct ..

/-- Even a collision on bearer, wrong, remedy and occurrence discharges only the
origin's copy. The two signing snapshots may have identical contents. -/
theorem matching_claim_survives {other : Id} (distinct : other ≠ cert.origin)
    {c : Claim Person Wrong Remedy} (covered : c ∈ cert.scope)
    (matching : c ∈ (policies other).atSigning.owed) :
    let ledgers := fun id => (policies id).atSigning
    c ∈ (ledgers cert.origin).owed ∧ c ∉ (cert.release ledgers cert.origin).owed ∧
      c ∈ (cert.release ledgers other).owed := by
  dsimp only
  exact ⟨cert.valid.outstanding covered, fun h => ((cert.owed_at_origin _ c).1 h).2 covered,
    (cert.foreign_ledger_preserved _ distinct).symm ▸ matching⟩

end LedgerBoundCertificate

end LedgerRelease

/-! ## Complaint-dependent correction and protection -/

structure ReportingSystem (Issue : Type*) where
  reportable : Set Issue
  inspected : Set Issue

namespace ReportingSystem

variable {X : Type*} (s : ReportingSystem X)

/-- Coverage may extend to infinitely many case identifiers. Each docket is finite. -/
noncomputable def observed (faults : Finset X) : Finset X := by
  classical exact faults.filter (· ∈ s.reportable ∪ s.inspected)

@[simp] theorem mem_observed {x : X} {faults : Finset X} :
    x ∈ s.observed faults ↔ x ∈ faults ∧ x ∈ s.reportable ∪ s.inspected := by
  classical simp [observed]

def EnforcedSilence : Prop := s.reportable = ∅

def CounterfeitHarmony (faults : Finset X) : Prop := faults.Nonempty ∧ s.observed faults = ∅

def suppress (blocked : Set X) : ReportingSystem X :=
  { s with reportable := s.reportable \ blocked }

/-- Suppression erases exactly the blocked issues that inspection cannot see. -/
theorem suppression_effect (faults : Finset X) (blocked : Set X) :
    (↑((s.suppress blocked).observed faults) : Set X) =
      (↑(s.observed faults) : Set X) \ (blocked \ s.inspected) := by
  ext x
  simp only [Set.mem_sdiff, Finset.mem_coe, mem_observed, Set.mem_union, suppress]
  tauto

theorem closing_reporting_creates_counterfeit_harmony {faults : Finset X} (present : faults.Nonempty)
    (reportable : (↑faults : Set X) ⊆ s.reportable) (uninspected : Disjoint (↑faults : Set X) s.inspected) :
    s.observed faults = faults ∧ (s.suppress s.reportable).EnforcedSilence ∧
      (s.suppress s.reportable).CounterfeitHarmony faults := by
  refine ⟨Finset.ext fun x => ⟨fun h => (s.mem_observed.mp h).1,
    fun hx => s.mem_observed.mpr ⟨hx, Or.inl (reportable hx)⟩⟩, ?_, present, ?_⟩
  · simp [suppress, EnforcedSilence]
  · apply Finset.eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨hf, visible⟩ := (s.suppress s.reportable).mem_observed.mp hx
    exact Set.disjoint_left.mp uninspected hf (by simpa [suppress] using visible)

/-- Full channel coverage recovers each finite docket exactly. -/
theorem observed_eq_self_of_coverage (cover : ∀ x, x ∈ s.reportable ∪ s.inspected) (a : Finset X) :
    s.observed a = a := by
  ext x
  simp [cover x]

theorem observation_injective_iff :
    Function.Injective s.observed ↔ ∀ x, x ∈ s.reportable ∪ s.inspected := by
  constructor
  · intro hinj x
    by_contra hx
    have same : s.observed {x} = s.observed ∅ := by
      ext y
      simp only [mem_observed, Finset.mem_singleton, Finset.notMem_empty, false_and, iff_false]
      rintro ⟨rfl, visible⟩
      exact hx visible
    exact (Finset.singleton_nonempty x).ne_empty (hinj same)
  · intro cover a b hab
    simpa only [s.observed_eq_self_of_coverage cover] using hab

theorem unrestricted_intake_recovers_every_docket (faults : Finset ℕ) :
    (ReportingSystem.mk Set.univ ∅).observed faults = faults :=
  observed_eq_self_of_coverage _ (fun x => Or.inl (Set.mem_univ x)) faults

/-- For each response protocol, a silent hidden incident and an empty docket
force the same action. Exact targeting in both worlds is impossible. -/
theorem silence_blocks_signal_driven_response {faults : Finset X} (present : faults.Nonempty)
    (silent : s.EnforcedSilence) (unseen : Disjoint (↑faults : Set X) s.inspected) :
    s.CounterfeitHarmony faults ∧ ∀ respond : Finset X → Finset X,
      respond (s.observed ∅) ≠ ∅ ∨ respond (s.observed faults) ≠ faults := by
  have hidden : s.observed faults = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨hf, visible⟩ := s.mem_observed.mp hx
    exact Set.disjoint_left.mp unseen hf (by simpa [show s.reportable = ∅ from silent] using visible)
  refine ⟨⟨present, hidden⟩, fun respond => ?_⟩
  have clean : s.observed ∅ = ∅ := Finset.ext fun x => by simp
  rw [hidden, clean]
  by_cases quiet : respond ∅ = ∅
  · exact Or.inr (quiet.trans_ne present.ne_empty.symm)
  · exact Or.inl quiet

theorem no_exact_response_to_hidden_issue {x : X} (hidden : x ∉ s.reportable ∪ s.inspected) :
    ¬ ∃ respond : Finset X → Finset X, ∀ faults, respond (s.observed faults) = faults := by
  rintro ⟨respond, recovers⟩
  exact hidden ((s.observation_injective_iff.mp (Function.LeftInverse.injective recovers)) x)

theorem inspection_breaks_counterfeit_harmony {x : X} {faults : Finset X}
    (affected : x ∈ faults) (audited : x ∈ s.inspected) :
    x ∈ s.observed faults ∧ ¬ s.CounterfeitHarmony faults := by
  have visible := s.mem_observed.mpr ⟨affected, Or.inr audited⟩
  exact ⟨visible, fun h => (Finset.nonempty_iff_ne_empty.mp ⟨x, visible⟩) h.2⟩

theorem same_fault_under_silence_and_inspection :
    let closed : ReportingSystem Unit := ⟨∅, ∅⟩
    let audited : ReportingSystem Unit := ⟨∅, {()}⟩
    closed.EnforcedSilence ∧ audited.EnforcedSilence ∧
      closed.CounterfeitHarmony {()} ∧ audited.observed {()} = {()} := by
  refine ⟨rfl, rfl, ⟨Finset.singleton_nonempty _, ?_⟩, ?_⟩ <;> ext x <;> simp

end ReportingSystem

/-! ## Filed allegations and evidentiary review -/

inductive ReportIntent
  | sincere | deceptive
  deriving DecidableEq

inductive IntakeDisposition
  | pending | substantiated | refuted | mistaken | fabricated
  deriving DecidableEq

/-- Distinct filings can allege the same issue. A filing records neither the truth
of the allegation nor the intent of the person who filed it. -/
structure ReportIntake (Report Issue : Type*) where
  filed : Finset Report
  issue : Report → Issue

/-- Fact findings concern the issue. Evidence about intent concerns an individual
filing. In either column an absent finding leaves the question open. -/
structure IntakeEvidence (Report Issue : Type*) where
  fault : Issue → Option Bool
  intent : Report → Option ReportIntent

namespace ReportIntake

variable {R X : Type*} (i : ReportIntake R X) (s : ReportingSystem X)

/-- This is the filing channel. An open desk can receive a false allegation and
can have no filing about a real fault. Inspection is a separate source. -/
noncomputable def received : Finset R := by
  classical exact i.filed.filter (fun r => i.issue r ∈ s.reportable)

@[simp] theorem mem_received {r : R} :
    r ∈ i.received s ↔ r ∈ i.filed ∧ i.issue r ∈ s.reportable := by
  classical simp [received]

/-- A refutation by itself settles only the allegation. Classifying the filing
as mistaken or fabricated also requires an affirmative finding about intent. -/
def disposition (e : IntakeEvidence R X) (r : R) : IntakeDisposition :=
  match e.fault (i.issue r) with
  | none => .pending
  | some true => .substantiated
  | some false => match e.intent r with
    | none => .refuted
    | some .sincere => .mistaken
    | some .deceptive => .fabricated

noncomputable def review (e : IntakeEvidence R X) (r : R) : Option IntakeDisposition := by
  classical exact if r ∈ i.received s then some (i.disposition e r) else none

theorem fabricated_iff (e : IntakeEvidence R X) (r : R) :
    i.review s e r = some .fabricated ↔
      r ∈ i.received s ∧ e.fault (i.issue r) = some false ∧ e.intent r = some .deceptive := by
  classical
  by_cases filed : r ∈ i.received s
  · cases hf : e.fault (i.issue r) with
    | none => simp [review, filed, disposition, hf]
    | some b =>
      cases b <;> cases hi : e.intent r with
      | none => simp [review, filed, disposition, hf, hi]
      | some purpose => cases purpose <;> simp [review, filed, disposition, hf, hi]
  · simp [review, filed]

/-- These hypotheses relate recorded findings to independent facts about the
world. Incomplete investigations can satisfy both soundness conditions. -/
theorem fabricated_sound (e : IntakeEvidence R X) (r : R)
    (actualFault : X → Bool) (actualIntent : R → ReportIntent)
    (faultSound : ∀ x b, e.fault x = some b → actualFault x = b)
    (intentSound : ∀ report purpose, e.intent report = some purpose → actualIntent report = purpose)
    (finding : i.review s e r = some .fabricated) :
    actualFault (i.issue r) = false ∧ actualIntent r = .deceptive := by
  obtain ⟨_, refuted, knowing⟩ := (i.fabricated_iff s e r).1 finding
  exact ⟨faultSound _ _ refuted, intentSound _ _ knowing⟩

/-- Withhold the evidence of intent for a refuted allegation, keeping the
same filing and the same factual finding. The review records a bare refutation. -/
theorem refuted_without_intent (e : IntakeEvidence R X) {r : R} (filed : r ∈ i.received s)
    (refuted : e.fault (i.issue r) = some false) :
    i.review s {e with intent := fun _ => none} r = some .refuted := by
  classical simp [review, filed, disposition, refuted]

/-- Two filers allege the same absent fault in different states of mind. A third
reports a real fault. Another real fault goes unfiled even with unrestricted intake. -/
theorem mixed_intake_with_unreported_fault :
    let desk : ReportingSystem (Fin 3) := ⟨Set.univ, ∅⟩
    ∃ (i : ReportIntake (Fin 3) (Fin 3)) (fault : Fin 3 → Bool) (intent : Fin 3 → ReportIntent),
      let e : IntakeEvidence (Fin 3) (Fin 3) := ⟨some ∘ fault, some ∘ intent⟩
      i.issue 1 = i.issue 2 ∧ fault (i.issue 0) = true ∧ fault (i.issue 1) = false ∧
        i.review desk e 0 = some .substantiated ∧ i.review desk e 1 = some .mistaken ∧
        i.review desk e 2 = some .fabricated ∧ fault 2 = true ∧
        ∀ r ∈ i.received desk, i.issue r ≠ 2 := by
  classical
  let i : ReportIntake (Fin 3) (Fin 3) := ⟨Finset.univ, fun r => if r = 0 then 0 else 1⟩
  let fault (x : Fin 3) := decide (x ≠ 1)
  let intent (r : Fin 3) := if r = 2 then ReportIntent.deceptive else .sincere
  refine ⟨i, fault, intent, ?_⟩
  simp [review, disposition, i, fault, intent]
  intro r
  split <;> decide

end ReportIntake

/-! ## Triage as a lattice of simultaneous obligations -/

inductive CareLane
  | relational | medical | clinical | safeguarding | civil
  deriving DecidableEq

inductive TriageSignal
  | ordinaryStrain | medicalEmergency | acuteClinicalRisk | coerciveDanger | civilDuty
  deriving DecidableEq

/-- A signal denotes an assessed condition. In particular, civil duty is an
input from the competent jurisdiction. The map addresses dispatch priority. -/
def protectiveIndication : TriageSignal → Finset CareLane
  | .ordinaryStrain => ∅
  | .medicalEmergency => {.medical}
  | .acuteClinicalRisk => {.clinical}
  | .coerciveDanger => {.safeguarding}
  | .civilDuty => {.civil}

namespace Triage

variable {Signal Lane : Type*} [DecidableEq Lane]

def required (indication : Signal → Finset Lane) (signals : Finset Signal) : Finset Lane :=
  signals.biUnion indication

theorem required_union [DecidableEq Signal] (indication : Signal → Finset Lane) (a b : Finset Signal) :
    required indication (a ∪ b) = required indication a ∪ required indication b := by
  ext lane
  simp only [required, Finset.mem_biUnion, Finset.mem_union]
  grind

/-- All starts recorded strictly before a tick, including expired handoffs. -/
def priorDispatch (dispatch : ℕ → Finset Lane) : ℕ → Finset Lane
  | 0 => ∅
  | t + 1 => priorDispatch dispatch t ∪ dispatch t

/-- An active lane continues across a tick boundary unless the episode or its
handoff expires there. A new episode on the same lane can start immediately. -/
def continuing (requests expires : ℕ → Finset Lane) : ℕ → Finset Lane
  | 0 => ∅
  | t + 1 => requests t \ expires (t + 1)

/-- Only a dispatch made during an active request can carry forward. -/
def carried (requests dispatch expires : ℕ → Finset Lane) : ℕ → Finset Lane
  | 0 => ∅
  | t + 1 => (carried requests dispatch expires t ∪ dispatch t) ∩ continuing requests expires (t + 1)

def NonDelaying (indication : Signal → Finset Lane) (alerts : ℕ → Finset Signal)
    (dispatch : ℕ → Finset Lane) (expires : ℕ → Finset Lane := fun _ => ∅) : Prop :=
  let requests := fun t => required indication (alerts t)
  ∀ t, requests t ⊆ carried requests dispatch expires t ∪ dispatch t

theorem nonDelaying_iff_outstanding_now (indication : Signal → Finset Lane)
    (alerts : ℕ → Finset Signal) (dispatch expires : ℕ → Finset Lane) :
    let requests := fun t => required indication (alerts t)
    NonDelaying indication alerts dispatch expires ↔
      ∀ t, requests t \ carried requests dispatch expires t ⊆ dispatch t := by
  dsimp only [NonDelaying]
  simp only [Finset.subset_iff, Finset.mem_sdiff, Finset.mem_union]
  grind

/-- Fresh starts required at episode onset, after a lapse, or upon expiry. -/
def dispatchNew (requests : ℕ → Finset Lane) (expires : ℕ → Finset Lane := fun _ => ∅)
    (t : ℕ) : Finset Lane := requests t \ continuing requests expires t

/-- The onset schedule is the pointwise least safe schedule. The converse uses
induction to establish that every continuing request actually has a live start. -/
theorem nonDelaying_iff_covers_fresh_starts (indication : Signal → Finset Lane)
    (alerts : ℕ → Finset Signal) (dispatch expires : ℕ → Finset Lane) :
    let requests := fun t => required indication (alerts t)
    NonDelaying indication alerts dispatch expires ↔ ∀ t, dispatchNew requests expires t ⊆ dispatch t := by
  let requests := fun t => required indication (alerts t)
  change (∀ t, requests t ⊆ carried requests dispatch expires t ∪ dispatch t) ↔ _
  constructor
  · intro safe t lane fresh
    obtain ⟨needed, new⟩ := Finset.mem_sdiff.mp fresh
    rcases Finset.mem_union.mp (safe t needed) with old | started
    · cases t with
      | zero => exact (Finset.notMem_empty _ old).elim
      | succ k => exact (new (Finset.mem_inter.mp old).2).elim
    · exact started
  · intro starts t
    induction t with
    | zero =>
      intro lane due
      exact Finset.mem_union_right _ (starts 0 (Finset.mem_sdiff.mpr ⟨due, Finset.notMem_empty _⟩))
    | succ k ih =>
      intro lane due
      by_cases ongoing : lane ∈ continuing requests expires (k + 1)
      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨ih (Finset.mem_sdiff.mp ongoing).1, ongoing⟩)
      · exact Finset.mem_union_right _ (starts _ (Finset.mem_sdiff.mpr ⟨due, ongoing⟩))

theorem immediate_dispatch_is_safe (indication : Signal → Finset Lane)
    (alerts : ℕ → Finset Signal) (companion : ℕ → Finset Lane) (expires : ℕ → Finset Lane := fun _ => ∅) :
    NonDelaying indication alerts (fun t => required indication (alerts t) ∪ companion t) expires :=
  fun _ _ due => Finset.mem_union_right _ (Finset.mem_union_left _ due)

theorem dispatchNew_is_safe (indication : Signal → Finset Lane) (alerts : ℕ → Finset Signal)
    (expires : ℕ → Finset Lane := fun _ => ∅) :
    NonDelaying indication alerts (dispatchNew (fun t => required indication (alerts t)) expires) expires :=
  (nonDelaying_iff_covers_fresh_starts ..).2 fun _ => Finset.Subset.rfl

theorem dispatchNew_preserves_prefix (requests : ℕ → Finset Lane) (t : ℕ)
    (expires : ℕ → Finset Lane := fun _ => ∅) :
    priorDispatch (dispatchNew requests expires) t = priorDispatch requests t := by
  induction t with
  | zero => rfl
  | succ k ih =>
    have earlier : continuing requests expires k ⊆ priorDispatch requests k := by
      cases k with
      | zero => exact Finset.Subset.rfl
      | succ k => exact Finset.sdiff_subset.trans Finset.subset_union_right
    simp only [priorDispatch, ih, dispatchNew]
    ext lane
    simp only [Finset.mem_union, Finset.mem_sdiff]
    grind [Finset.subset_iff.mp earlier]

/-- A supplied violating tick refutes safety. -/
theorem missed_dispatch_violates_safety {indication : Signal → Finset Lane}
    {alerts : ℕ → Finset Signal} {dispatch expires : ℕ → Finset Lane} {t : ℕ} {s : Signal}
    {lane : Lane} (alert : s ∈ alerts t) (needed : lane ∈ indication s)
    (outstanding : lane ∉ carried (fun k => required indication (alerts k)) dispatch expires t)
    (deferred : lane ∉ dispatch t) : ¬ NonDelaying indication alerts dispatch expires := by
  intro safe
  exact (Finset.mem_union.mp (safe t (Finset.mem_biUnion.mpr ⟨s, alert, needed⟩))).elim outstanding deferred

/-- An unsafe schedule has a first missed tick and a specific unserved lane there. -/
theorem first_missed_dispatch {indication : Signal → Finset Lane}
    {alerts : ℕ → Finset Signal} {dispatch expires : ℕ → Finset Lane}
    (failure : ¬ NonDelaying indication alerts dispatch expires) :
    let requests := fun t => required indication (alerts t)
    ∃ t, (∀ k < t, requests k ⊆ carried requests dispatch expires k ∪ dispatch k) ∧
      ∃ lane ∈ requests t, lane ∉ carried requests dispatch expires t ∧ lane ∉ dispatch t := by
  classical
  let requests := fun t => required indication (alerts t)
  let covered := fun t => carried requests dispatch expires t ∪ dispatch t
  have miss : ∃ t, ¬ requests t ⊆ covered t := not_forall.mp failure
  refine ⟨Nat.find miss, fun k hk => not_not.mp (Nat.find_min miss hk), ?_⟩
  obtain ⟨lane, due, absent⟩ := Finset.not_subset.mp (Nat.find_spec miss)
  exact ⟨lane, due, fun h => absent (Finset.mem_union_left _ h), fun h => absent (Finset.mem_union_right _ h)⟩

/-- Prior dispatch cannot satisfy a new alert after a quiet tick, or a renewed
episode whose predecessor was served immediately before expiry. -/
theorem fresh_medical_alert_requires_dispatch :
    let start : ℕ → Finset CareLane := fun t => if t = 0 then {.medical} else ∅
    let emergency : Finset TriageSignal := {.medicalEmergency}
    (¬ NonDelaying protectiveIndication (fun t => if t = 0 then ∅ else emergency) start) ∧
    (¬ NonDelaying protectiveIndication (fun _ => emergency) start (fun t => if t = 1 then {.medical} else ∅)) := by
  constructor <;> exact missed_dispatch_violates_safety (t := 1) (s := .medicalEmergency)
    (lane := .medical) (by decide) (by decide) (by decide) (by decide)

/-- Late referral meets every lane in the example by the next tick. The
prefix violation remains even if the later service is comprehensive. -/
theorem counsel_first_boundary :
    let ordinary : ℕ → Finset TriageSignal := fun _ => {.ordinaryStrain}
    let crisis : ℕ → Finset TriageSignal := fun _ => {.medicalEmergency, .acuteClinicalRisk,
      .coerciveDanger, .civilDuty}
    let delayed : ℕ → Finset CareLane := fun t =>
      if t = 0 then {.relational} else {.medical, .clinical, .safeguarding, .civil}
    NonDelaying protectiveIndication ordinary (fun _ => {.relational}) ∧
      ¬ NonDelaying protectiveIndication crisis delayed ∧
      required protectiveIndication (crisis 0) ⊆ delayed 1 := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · intro t
    simp [required, protectiveIndication]
  · exact missed_dispatch_violates_safety (t := 0) (s := .medicalEmergency)
      (lane := .medical) (by decide) (by decide) (by decide) (by decide)
  · decide

end Triage

/-! ## Conservation through entitlement, allocation, and delivery -/

/-- A portfolio keeps the Foundation pipeline for each beneficiary separately. -/
structure ProvisionPipeline (Bearer : Type*) where
  ofPortfolio ::
  atBearer : Bearer → Pipeline ℝ

def provisionEquiv (B : Type*) : ProvisionPipeline B ≃ (B → Pipeline ℝ) where
  toFun := ProvisionPipeline.atBearer
  invFun := ProvisionPipeline.ofPortfolio
  left_inv _ := rfl
  right_inv _ := rfl

namespace ProvisionPipeline

variable {X : Type*} (p : ProvisionPipeline X)

abbrev entitled (b : X) := (p.atBearer b).entitled
abbrev allocated (b : X) := (p.atBearer b).allocated
abbrev delivered (b : X) := (p.atBearer b).delivered

abbrev nonnegative (b : X) := (p.atBearer b).delivered_nonneg
abbrev funded (b : X) := (p.atBearer b).delivered_le_allocated
abbrev authorized (b : X) := (p.atBearer b).allocated_le_entitled

/-- Assemble the bearer-indexed pipelines from three accounting columns. -/
def mk (entitled allocated delivered : X → ℝ) (nonnegative : ∀ i, 0 ≤ delivered i)
    (funded : ∀ i, delivered i ≤ allocated i) (authorized : ∀ i, allocated i ≤ entitled i) :
    ProvisionPipeline X :=
  ⟨fun i => ⟨entitled i, allocated i, delivered i, nonnegative i, funded i, authorized i⟩⟩

def WithinBudget (cohort : Finset X) (budget : ℝ) : Prop :=
  (Pipeline.aggregate cohort p.atBearer).allocated ≤ budget

def FullyReached (b : X) : Prop := p.entitled b ≤ p.delivered b

theorem full_delivery_iff_total (cohort : Finset X) :
    (∀ b ∈ cohort, p.FullyReached b) ↔
      ∑ b ∈ cohort, p.delivered b = ∑ b ∈ cohort, p.entitled b := by
  refine Iff.trans ?_ (Pipeline.full_delivery_iff_total cohort p.atBearer)
  exact ⟨fun served i hi => (p.atBearer i).delivered_le_entitled.antisymm (served i hi),
    fun paid i hi => (paid i hi).ge⟩

theorem bearer_receipt_lower_bound [DecidableEq X] (cohort : Finset X) {b : X} (hb : b ∈ cohort) :
    (∑ i ∈ cohort, p.delivered i) - (∑ i ∈ cohort.erase b, p.entitled i) ≤ p.delivered b :=
  Pipeline.bearer_receipt_lower_bound p.atBearer hb

theorem bearer_receipt_bound_attainable [DecidableEq X] (claim : X → ℝ) (h : ∀ i, 0 ≤ claim i)
    (cohort : Finset X) {b : X} (hb : b ∈ cohort) {receipt : ℝ}
    (lo : 0 ≤ receipt) (hi : receipt ≤ claim b) :
    ∃ p : ProvisionPipeline X, p.entitled = claim ∧ p.allocated = claim ∧
      p.delivered b = receipt ∧
      (∑ i ∈ cohort, p.delivered i) - (∑ i ∈ cohort.erase b, claim i) = receipt := by
  obtain ⟨portfolio, fixed, paid, balance⟩ :=
    Pipeline.bearer_receipt_bound_attainable hb claim h receipt lo hi
  exact ⟨⟨portfolio⟩, funext fun i => (fixed i).1, funext fun i => (fixed i).2, paid, balance⟩

def faithfulDelivery (claim : X → ℝ) (h : ∀ b, 0 ≤ claim b) : ProvisionPipeline X :=
  ⟨fun i => Pipeline.full (claim i) (h i)⟩

/-- Friction and allocation draw on the same budget. Entitlements remain fixed
for every bearer, including those outside this service cohort. -/
theorem full_service_with_friction_iff (claim fee : X → ℝ) (h : ∀ b, 0 ≤ claim b)
    (cohort : Finset X) (budget : ℝ) (hf : ResourceAllocationAndFairness.FloorOn cohort 0 fee) :
    ResourceAllocationAndFairness.BudgetFeasible cohort claim fee budget ↔
      ∃ q : ProvisionPipeline X, q.entitled = claim ∧ (∀ b ∈ cohort, q.FullyReached b) ∧
        ∑ b ∈ cohort, (q.allocated b + fee b) ≤ budget := by
  constructor
  · intro feasible
    refine ⟨faithfulDelivery claim h, rfl, fun _ _ => le_rfl, ?_⟩
    change ∑ i ∈ cohort, (claim i + fee i) ≤ budget
    rw [Finset.sum_add_distrib]
    exact ((ResourceAllocationAndFairness.budgetFeasible_iff ..).1 feasible).2.2
  · rintro ⟨q, rfl, served, funds⟩
    apply (ResourceAllocationAndFairness.full_service_with_friction_iff cohort q.entitled fee budget
      (fun i _ => h i) hf).2
    exact ⟨q.atBearer, fun i hi => ⟨rfl, (q.atBearer i).delivered_le_entitled.antisymm (served i hi)⟩, funds⟩

theorem full_delivery_feasible_iff (claim : X → ℝ) (h : ∀ b, 0 ≤ claim b)
    (cohort : Finset X) (budget : ℝ) :
    (∃ q : ProvisionPipeline X, q.entitled = claim ∧ q.WithinBudget cohort budget ∧
      ∀ b ∈ cohort, q.FullyReached b) ↔ ∑ b ∈ cohort, claim b ≤ budget := by
  constructor
  · rintro ⟨q, rfl, funds, served⟩
    apply (ResourceAllocationAndFairness.full_delivery_feasible_iff cohort q.entitled budget
      (fun i _ => h i)).1
    exact ⟨q.atBearer, fun i hi => ⟨rfl, (q.atBearer i).delivered_le_entitled.antisymm (served i hi)⟩, funds⟩
  · intro money
    exact ⟨faithfulDelivery claim h, rfl, money, fun _ _ => le_rfl⟩

def MostVulnerable (risk : X → ℝ) (cohort : Finset X) (b : X) : Prop :=
  b ∈ cohort ∧ ∀ i ∈ cohort, i ≠ b → risk i < risk b

/-- Two comparable periods for the same people, budget, entitlements, and
risk ranking. Higher utilization coexists with complete exclusion of the
highest-risk bearer even as funding for that very bearer increases. -/
theorem utilization_gain_can_exclude_most_vulnerable (u : ℝ) (hu : 0 < u) :
    ∃ before after : ProvisionPipeline Bool,
      let cohort : Finset Bool := {true, false}
      MostVulnerable (fun b => if b then 1 else 0) cohort true ∧
      before.entitled = after.entitled ∧ 0 < after.entitled true ∧
      before.WithinBudget cohort (5 * u) ∧ after.WithinBudget cohort (5 * u) ∧
      (∑ i ∈ cohort, before.allocated i) = (∑ i ∈ cohort, after.allocated i) ∧
      (∑ i ∈ cohort, before.delivered i) < (∑ i ∈ cohort, after.delivered i) ∧
      before.allocated true < after.allocated true ∧ after.allocated true = after.entitled true ∧
      0 < before.delivered true ∧ after.delivered true = 0 := by
  let claim (b : Bool) := if b then 2 * u else 4 * u
  let before : ProvisionPipeline Bool := mk claim (fun b => if b then u else 4 * u) (fun _ => u)
    (fun _ => hu.le) (fun b => by cases b <;> simp; linarith)
    (fun b => by cases b <;> simp [claim]; linarith)
  let after : ProvisionPipeline Bool := mk claim (fun b => if b then 2 * u else 3 * u)
    (fun b => if b then 0 else 3 * u) (fun b => by cases b <;> simp; linarith)
    (fun b => by cases b <;> simp; linarith) (fun b => by cases b <;> simp [claim]; linarith)
  refine ⟨before, after, ?_⟩
  norm_num [MostVulnerable, before, after, WithinBudget, Pipeline.aggregate, mk,
    entitled, delivered, allocated, claim, Bool.forall_bool]
  exact ⟨hu, by linarith, by linarith, by linarith, by linarith, by linarith, hu⟩

end ProvisionPipeline

/-! ## The decision that can recur after an appeal -/

/-- The footprint of a single adjudicated question. Each listed record or rule
can supply the operative answer on some allowed replay. A retained archive and
a raw input that can never determine the answer fall outside this footprint. -/
structure DecisionFootprint (Record Rule : Type*) where
  consulted : Finset Record
  active : Finset Rule

namespace DecisionFootprint

variable {R K V : Type*} (f : DecisionFootprint R K)

def operative : Finset (R ⊕ K) := f.consulted.disjSum f.active

def PossibleDecision (evaluate : R ⊕ K → V) (outcome : V) : Prop :=
  ∃ source ∈ f.operative, evaluate source = outcome

/-- Every possible replay agrees on the outcome. -/
def ReplayAgreement (evaluate : R ⊕ K → V) (warranted : V) : Prop :=
  ∀ outcome, f.PossibleDecision evaluate outcome → outcome = warranted

/-- A reliable decision has an operative witness as well as universal agreement. -/
def ReliableDecision (evaluate : R ⊕ K → V) (warranted : V) : Prop :=
  f.PossibleDecision evaluate warranted ∧ f.ReplayAgreement evaluate warranted

theorem reliable_iff_live_and_agrees (evaluate : R ⊕ K → V) (warranted : V) :
    f.ReliableDecision evaluate warranted ↔
      f.operative.Nonempty ∧ ∀ source ∈ f.operative, evaluate source = warranted := by
  constructor
  · rintro ⟨⟨s, hs, _⟩, agree⟩
    exact ⟨⟨s, hs⟩, fun i hi => agree _ ⟨i, hi, rfl⟩⟩
  · rintro ⟨⟨s, hs⟩, same⟩
    exact ⟨⟨s, hs, same s hs⟩, fun _ ⟨i, hi, hit⟩ => hit ▸ same i hi⟩

theorem empty_footprint_has_no_reliable_decision (empty : f.operative = ∅)
    (evaluate : R ⊕ K → V) (outcome : V) : ¬ f.ReliableDecision evaluate outcome :=
  fun h => ((f.reliable_iff_live_and_agrees ..).1 h).1.ne_empty empty

theorem reliable_decision_unique {evaluate : R ⊕ K → V} {a b : V}
    (ha : f.ReliableDecision evaluate a) (hb : f.ReliableDecision evaluate b) : a = b :=
  hb.2 a ha.1

def staleSources [DecidableEq V] (evaluate : R ⊕ K → V) (warranted : V) : Finset (R ⊕ K) :=
  f.operative.filter fun source => evaluate source ≠ warranted

theorem reliable_iff_no_stale [DecidableEq V] (evaluate : R ⊕ K → V) (warranted : V) :
    f.ReliableDecision evaluate warranted ↔ f.operative.Nonempty ∧ f.staleSources evaluate warranted = ∅ := by
  rw [f.reliable_iff_live_and_agrees]
  simp [staleSources, Finset.filter_eq_empty_iff]

section Repair

variable [DecidableEq R] [DecidableEq K]

/-- A successful correction changes the selected inputs on this question and
preserves the answers of all other inputs. -/
def repairResult (warranted : V) (evaluate : R ⊕ K → V) (patch : Finset (R ⊕ K)) :
    R ⊕ K → V := fun source => if source ∈ patch then warranted else evaluate source

theorem residual_stale_after_repair [DecidableEq V] (evaluate : R ⊕ K → V)
    (warranted : V) (patch : Finset (R ⊕ K)) :
    f.staleSources (repairResult warranted evaluate patch) warranted =
      f.staleSources evaluate warranted \ patch := by
  ext source
  by_cases h : source ∈ patch <;> simp [staleSources, repairResult, h]

theorem reliable_after_repair_iff [DecidableEq V] (evaluate : R ⊕ K → V)
    (warranted : V) (patch : Finset (R ⊕ K)) :
    f.ReliableDecision (repairResult warranted evaluate patch) warranted ↔
      f.operative.Nonempty ∧ f.staleSources evaluate warranted ⊆ patch := by
  rw [reliable_iff_no_stale, residual_stale_after_repair, Finset.sdiff_eq_empty_iff_subset]

theorem successive_repairs (warranted : V) (evaluate : R ⊕ K → V) (a b : Finset (R ⊕ K)) :
    repairResult warranted (repairResult warranted evaluate a) b =
      repairResult warranted evaluate (a ∪ b) := by
  funext source
  by_cases ha : source ∈ a <;> by_cases hb : source ∈ b <;> simp [repairResult, ha, hb]

/-- A finite correction history at a stable footprint has an exact residual,
including repeated patches, empty patches, and edits to inactive archives. -/
theorem residual_stale_after_history [DecidableEq V] (evaluate : R ⊕ K → V)
    (warranted : V) (batches : List (Finset (R ⊕ K))) :
    f.staleSources (batches.foldl (repairResult warranted) evaluate) warranted =
      f.staleSources evaluate warranted \ batches.foldr (· ∪ ·) ∅ := by
  induction batches generalizing evaluate with
  | nil => simp
  | cons patch rest ih =>
    simp only [List.foldl_cons, List.foldr_cons, ih, residual_stale_after_repair]
    ext source
    simp only [Finset.mem_sdiff, Finset.mem_union]
    tauto

/-- Retiring a dependency is an alternative to changing its contents. New
routes must be included in the new footprint before applying this result. -/
theorem stale_after_restriction [DecidableEq V] (next : DecisionFootprint R K)
    (restricts : next.operative ⊆ f.operative) (evaluate : R ⊕ K → V) (warranted : V) :
    next.staleSources evaluate warranted = next.operative ∩ f.staleSources evaluate warranted := by
  ext source
  simp only [staleSources, Finset.mem_filter, Finset.mem_inter]
  exact ⟨fun h => ⟨h.1, restricts h.1, h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩

/-- The primary record and an active rule both deny a warranted award.
Either partial repair leaves a possible denial. Repairing both permits a
reliable award while an inactive archived record still says no. -/
theorem partial_repair_can_award_and_still_deny :
    let f : DecisionFootprint Bool Unit := ⟨{true}, {()}⟩
    let deny : Bool ⊕ Unit → Bool := fun _ => false
    let recordFix : Finset (Bool ⊕ Unit) := {.inl true}
    let ruleFix : Finset (Bool ⊕ Unit) := {.inr ()}
    let both := repairResult true deny (recordFix ∪ ruleFix)
    f.PossibleDecision (repairResult true deny recordFix) true ∧
      f.PossibleDecision (repairResult true deny recordFix) false ∧
      f.PossibleDecision (repairResult true deny ruleFix) false ∧
      f.ReliableDecision both true ∧ both (.inl false) = false := by
  dsimp only
  refine ⟨⟨.inl true, by decide, by decide⟩, ⟨.inr (), by decide, by decide⟩,
    ⟨.inl true, by decide, by decide⟩, ?_, by decide⟩
  apply (reliable_after_repair_iff ..).2
  exact ⟨⟨.inl true, by decide⟩, by decide⟩

end Repair

/-- A source correction leaves a consulted replica able to repeat its old
decision. Delivering the correction along the dependency path makes the
warranted outcome attainable at that same replica. Other routes may disagree. -/
theorem replay_across_replica_repair {Site Record : Type*} [DecidableEq Site]
    (footprint : DecisionFootprint Site K) (graph : RankedDAG Site)
    (rule : DataLineage.DecisionRule Site Record V) (store : Site → Record)
    (rules : K → V) (source : Site) (value : Record) (warranted : V)
    (consulted : rule.consult ∈ footprint.consulted) (path : graph.Pos source rule.consult)
    (stale : rule.run store ≠ warranted) (correct : rule.interpret value = warranted) :
    let corrected := Function.update store source value
    let evaluate := fun (records : Site → Record) => Sum.elim (rule.interpret ∘ records) rules
    (footprint.PossibleDecision (evaluate corrected) (rule.run store) ∧
      ¬ footprint.ReliableDecision (evaluate corrected) warranted) ∧
      ∃ final, DataLineage.Propagation graph source corrected rule.consult final ∧
        footprint.PossibleDecision (evaluate final) warranted := by
  dsimp only
  have active : Sum.inl rule.consult ∈ footprint.operative := Finset.inl_mem_disjSum.mpr consulted
  obtain ⟨_, ⟨final, propagated⟩, delivered, _⟩ :=
    DataLineage.stale_replica_repair graph rule store source value warranted path stale correct
  have apart := ((graph.pos_iff_reach_ne ..).1 path).2.symm
  have replay : footprint.PossibleDecision
      (Sum.elim (rule.interpret ∘ Function.update store source value) rules) (rule.run store) :=
    ⟨.inl rule.consult, active, DataLineage.run_update_elsewhere rule store apart value⟩
  exact ⟨⟨replay, fun reliable => stale (reliable.2 _ replay)⟩,
    final, propagated, .inl rule.consult, active, delivered final propagated⟩

end DecisionFootprint

/-- Posting the verdict of every attainable replay fixes allocation at the
warranted award. The operative witness supplies a verdict to post. -/
theorem allocation_eq_of_reliable_award {R K : Type*} (f : DecisionFootprint R K)
    {evaluate : R ⊕ K → ℝ} {award : ℝ} (won : f.ReliableDecision evaluate award)
    {allocation : ℝ} (posted : ∀ verdict, f.PossibleDecision evaluate verdict → allocation = verdict) :
    allocation = award := posted award won.1

/-- The accounting interval alone permits every receipt from zero to the
allocation, inclusive, for a claim fully funded at the specified amount. -/
theorem receipt_range_at_allocation (amount receipt : ℝ) :
    (∃ p : Pipeline ℝ, p.entitled = amount ∧ p.allocated = amount ∧ p.delivered = receipt) ↔
      0 ≤ receipt ∧ receipt ≤ amount := by
  constructor
  · rintro ⟨p, _, allocated, rfl⟩
    exact ⟨p.delivered_nonneg, p.delivered_le_allocated.trans_eq allocated⟩
  · rintro ⟨lo, hi⟩
    exact ⟨⟨amount, amount, receipt, lo, hi, le_rfl⟩, rfl, rfl, rfl⟩

/-- Even when finance posts every attainable verdict, any receipt in the
accounting interval is possible. The forward bound uses the posted verdict
without presupposing the beneficiary's entitlement equals the award. -/
theorem receipt_range_after_reliable_award {R K : Type*} (f : DecisionFootprint R K)
    {evaluate : R ⊕ K → ℝ} {award : ℝ} (won : f.ReliableDecision evaluate award) (receipt : ℝ) :
    (∃ p : ProvisionPipeline Unit,
      (∀ verdict, f.PossibleDecision evaluate verdict → p.allocated () = verdict) ∧
      p.delivered () = receipt) ↔ 0 ≤ receipt ∧ receipt ≤ award := by
  constructor
  · rintro ⟨p, posted, rfl⟩
    exact ⟨(p.atBearer ()).delivered_nonneg, (p.atBearer ()).delivered_le_allocated.trans_eq
      (allocation_eq_of_reliable_award f won posted)⟩
  · intro bounds
    obtain ⟨entry, _, allocated, paid⟩ := (receipt_range_at_allocation award receipt).2 bounds
    exact ⟨⟨fun _ => entry⟩, fun v possible => allocated.trans (won.2 v possible).symm, paid⟩

/-- A rival architecture aggregates three inputs before issuing any decision. -/
def quorumVerdict (a b c : Bool) : Bool := (a && b) || (a && c) || (b && c)

theorem quorum_tolerates_stale_minority (a b c warranted : Bool)
    (agree : (a = warranted ∧ b = warranted) ∨ (a = warranted ∧ c = warranted) ∨
      (b = warranted ∧ c = warranted)) : quorumVerdict a b c = warranted := by
  cases a <;> cases b <;> cases c <;> cases warranted <;> simp_all [quorumVerdict]

/-! ## Receipt through a declared delivery network -/

/-- The directory lists candidate channels per claim and the offices whose
closure disables each channel. It is available before anyone attempts delivery. -/
structure DeliveryNetwork (Obligation Channel Office : Type*) where
  routes : Obligation → ReviewRoutes Channel Office

namespace DeliveryNetwork

variable {C R O : Type*} (n : DeliveryNetwork C R O)

/-- At least one channel is registered and each registered channel needs this office. -/
def SoleOffice (c : C) (office : O) : Prop :=
  (n.routes c).eligible.Nonempty ∧ ∀ r ∈ (n.routes c).eligible, office ∈ (n.routes c).exposure r

/-- At one visit, record the attempted deliveries whose channel is registered,
whose required offices are open, and whose recipient accepts delivery. -/
noncomputable def receipts (closed : Set O) (accepts : C → R → Bool)
    (attempts : List (C × R)) : List (C × R) := by
  classical
  exact attempts.filter fun (c, r) => decide (r ∈ (n.routes c).eligible ∧
    Disjoint ((n.routes c).exposure r) closed ∧ accepts c r = true)

theorem mem_receipts {closed : Set O} {accepts : C → R → Bool} {attempts : List (C × R)}
    {c : C} {r : R} :
    (c, r) ∈ n.receipts closed accepts attempts ↔ (c, r) ∈ attempts ∧
      r ∈ (n.routes c).eligible ∧ Disjoint ((n.routes c).exposure r) closed ∧ accepts c r = true := by
  classical simp [receipts]

end DeliveryNetwork

/-- The roster and its dependencies witness the sole-office premise independently
of uptake and of the attempt history. Closing that office prevents every receipt
for the claim, even if other claims at the same visit are delivered. -/
theorem IndependentNetworkSoleRoute {C R O : Type*} (n : DeliveryNetwork C R O)
    {c : C} {office : O} (sole : n.SoleOffice c office) {closed : Set O} (blocked : office ∈ closed)
    (accepts : C → R → Bool) (attempts : List (C × R)) :
    ¬ ∃ r, (c, r) ∈ n.receipts closed accepts attempts := by
  rintro ⟨r, receipt⟩
  obtain ⟨_, registered, clear, _⟩ := n.mem_receipts.mp receipt
  exact Set.disjoint_left.mp clear (sole.2 r registered) blocked

/-- A registered bypass refutes the sole-office condition even before it is
tried. One accepted attempt on it delivers with that office still closed. -/
theorem DeliveryNetwork.bypass_delivers {C R O : Type*} (n : DeliveryNetwork C R O)
    {c : C} {office : O} {r : R} (registered : r ∈ (n.routes c).eligible)
    (bypass : office ∉ (n.routes c).exposure r) :
    ¬ n.SoleOffice c office ∧ (c, r) ∈ n.receipts {office} (fun _ _ => true) [(c, r)] := by
  refine ⟨fun sole => bypass (sole.2 r registered), n.mem_receipts.mpr ⟨by simp, registered, ?_, rfl⟩⟩
  exact Set.disjoint_singleton_right.mpr bypass

/-- With all channels tried individually and accepted, the sole-office condition
has an observable test. At least one trial delivers with every office open, and
closing just the named office defeats every trial. -/
theorem DeliveryNetwork.soleOffice_iff_single_attempts {C R O : Type*} (n : DeliveryNetwork C R O)
    (c : C) (office : O) :
    n.SoleOffice c office ↔
      (∃ r, (c, r) ∈ n.receipts ∅ (fun _ _ => true) [(c, r)]) ∧
      ∀ r, (c, r) ∉ n.receipts {office} (fun _ _ => true) [(c, r)] := by
  constructor
  · intro sole
    obtain ⟨r, registered⟩ := sole.1
    refine ⟨⟨r, n.mem_receipts.mpr ⟨by simp, registered, disjoint_bot_right, rfl⟩⟩, ?_⟩
    intro route receipt
    exact IndependentNetworkSoleRoute n sole (Set.mem_singleton office) _ _ ⟨route, receipt⟩
  · rintro ⟨⟨r, openReceipt⟩, closed⟩
    refine ⟨⟨r, (n.mem_receipts.mp openReceipt).2.1⟩, ?_⟩
    intro route registered
    by_contra bypass
    exact closed route (n.bypass_delivers registered bypass).2

end DDF.Reality.InstitutionsPowerAndAccountability
