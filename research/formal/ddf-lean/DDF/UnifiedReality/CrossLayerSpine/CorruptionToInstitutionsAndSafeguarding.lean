import DDF.CorruptionAndFormation.InstitutionalSinAndStructuralCapture
import DDF.Interop.SubgamePerfectInstitutionGames
import DDF.Meta.SafeguardingFormalVerificationSuite
import DDF.Interop.CausalDoCalculusAndIdentifiability

/-!
# Institutional capture and independent safeguarding

A board votes on releasing evidence. A reporter in a separate sequential inquiry
anticipates the response to filing. Both games below read the same protocol.
The board game represents a failure of a universal operating guarantee as a
discretionary veto. The inquiry pays a sanction only through a commissioned,
eligible reviewer distinct from the principal who can act under the budget
and retaliation closures.

The institutional intervention replaces the protocol while holding the members,
their reputational price, the docket and the inquiry preferences fixed.
-/

namespace DDF.UnifiedReality.CrossLayerSpine.CorruptionToInstitutionsAndSafeguarding

set_option autoImplicit false

open DDF.Foundations.AgencyChoiceAndIncentives (Lever Review)
open DDF.Foundations.AgencyChoiceAndIncentives.Review (Filing)
open DDF.Reality.InstitutionsPowerAndAccountability (EntrustedInstitution)
open DDF.CorruptionAndFormation.InstitutionalSinAndStructuralCapture
open DDF.Interop.SubgamePerfectInstitutionGames
open Whistleblowing
open DDF.Meta.SafeguardingFormalVerificationSuite
open DDF.Interop.CausalDoCalculusAndIdentifiability (OrderedModel)
open scoped NNReal BigOperators

noncomputable section

/-- A budget or evidence veto has a concrete witness at the dispatched desk.
The model exposes retaliation when protection can be delayed on a first report. -/
def exposure (p : SafeguardingProtocol) (r : Reviewer) : Set Lever :=
  {l | match l with
    | .budget => ∃ cost docs gates, (p.resourceDesk r cost docs gates).availableFunds < cost
    | .evidence => ∃ cost docs gates, ∃ d ∈ docs,
        ReviewMaterial.primary d ∉ (p.resourceDesk r cost docs gates).accessible
    | .retaliation => ¬ Contract.SingleReport p.protectNow}

/-- The principal is entered on the conflict docket before assignment. Only
an outside reviewer absent from that docket is delegated independent authority. -/
def reviewOffice (p : SafeguardingProtocol) : EntrustedInstitution Reviewer (Finset Reviewer) where
  commissioned a cases := {p.refer (insert a cases)}
  eligible a cases r := ∃ k, r = .external k ∧ r ∉ insert a cases
  exposure _ _ r := exposure p r

def assigned (p : SafeguardingProtocol) (cases : Finset Reviewer) : Reviewer :=
  p.refer (insert .leadership cases)

/-- In the board game a missing intake guarantee allows a corroborator to be
required. A missing civil filing guarantee allows referral to be withheld. -/
def votingCharter (p : SafeguardingProtocol) (cases : Finset Reviewer) : Charter := by
  classical
  let r := assigned p cases
  exact {
    extraRequired := if Contract.SingleReport p.protectNow then 0 else 1
    documents := if .evidence ∈ exposure p r then .implicatedOffice else .direct
    funding := if .budget ∈ exposure p r then .implicated else .independent
    authority := if (reviewOffice p).eligible .leadership cases r then .independent else .implicated
    referral := if Contract.MandatoryReporting p.reportToAuthority then .mandatory else .discretionary }

structure IntakeReadout where
  protectedNow : Bool
  delivery : ReviewDelivery

/-- Run the intake rule and the assigned desk on the supplied evidence and gates. -/
def readIntake (p : SafeguardingProtocol) (cases : Finset Reviewer)
    (reports witnesses originals : Finset ℕ) (cost : ℝ≥0) (gates : Finset Lever) : IntakeReadout where
  protectedNow := p.protectNow reports witnesses
  delivery := p.resourceDesk (assigned p cases) cost originals gates

/-- A charter guarantee applies to the actual intake and desk inputs. When a
guarantee fails, the board's fixed veto rule models discretion. The protocol's
own operations determine what happens on any individual request. -/
theorem votingCharter_guarantees (p : SafeguardingProtocol) (cases : Finset Reviewer)
    (reports witnesses originals : Finset ℕ) (cost : ℝ≥0) (gates : Finset Lever) :
    let c := votingCharter p cases
    let intake := readIntake p cases reports witnesses originals cost gates
    (c.extraRequired = 0 → reports.Nonempty → intake.protectedNow = true) ∧
      (c.documents = .direct → ∀ d ∈ originals, .primary d ∈ intake.delivery.accessible) ∧
      (c.funding = .independent → cost ≤ intake.delivery.availableFunds) := by
  classical
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · intro charter nonempty
    by_cases h : Contract.SingleReport p.protectNow
    · exact h reports witnesses nonempty
    · simp [votingCharter, h] at charter
  · intro direct d hd
    by_contra missing
    have veto : .evidence ∈ exposure p (assigned p cases) := ⟨cost, originals, gates, d, hd, missing⟩
    simp [votingCharter, veto] at direct
  · intro funded
    by_contra short
    have veto : .budget ∈ exposure p (assigned p cases) := ⟨cost, originals, gates, lt_of_not_ge short⟩
    simp [votingCharter, veto] at funded

/-- On one corroborator the modeled board threshold passes, while the faulty
protocol declines protection on the very same intake. -/
theorem faulty_charter_one_corroborator (cases : Finset Reviewer) :
    let n := { firstNotice with corroborators := 1 }
    (votingCharter faultyAlternatives cases).protectsNow n = true ∧
      (readIntake faultyAlternatives cases {n.lead} {0} n.primary 1 ∅).protectedNow = false := by
  have fails : ¬ Contract.SingleReport faultyAlternatives.protectNow := faulty_alternatives_violate_each 0
  exact ⟨by simp [Charter.protectsNow, votingCharter, fails], rfl⟩

/-- Collection requires an eligible, conflict-free route surviving both gates. -/
def independentPenalty (p : SafeguardingProtocol) (cases : Finset Reviewer) : ℝ := by
  classical
  exact if ((reviewOffice p).independentRoutes .leadership cases).Available
    {.budget, .retaliation} then 2 else 0

/-- Subgame perfection in the inquiry with the independent review sanction. -/
def ReportingEquilibrium (p : SafeguardingProtocol) (cases : Finset Reviewer)
    (s : Profile inquiry) : Prop :=
  IsSPNE (utility (independentPenalty p cases)) inquiry s

private theorem exposure_empty {p : SafeguardingProtocol}
    (protect : Invariant p 0) (desk : Invariant p 2) (r : Reviewer) : exposure p r = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro l h
  cases l with
  | budget =>
    obtain ⟨cost, docs, gates, shortfall⟩ := h
    exact shortfall.not_ge (desk r cost docs gates).1
  | evidence =>
    obtain ⟨cost, docs, gates, d, hd, missing⟩ := h
    exact missing ((desk r cost docs gates).2 d hd)
  | retaliation => exact h protect

/-- The same named desk is commissioned, conflict-free and capable of recording
the true adverse fact under every permitted exercise of the principal's rights. -/
theorem assigned_review_is_independent {p : SafeguardingProtocol} (cases : Finset Reviewer)
    (protect : Invariant p 0) (route : Invariant p 1) (desk : Invariant p 2) :
    (reviewOffice p).IndependentAccountability .leadership cases ∧
      ∃ k, assigned p cases = .external k ∧ Reviewer.external k ∉ insert .leadership cases ∧
        ∃ apart : Reviewer.leadership ≠ .external k,
          ((reviewOffice p).reviewGame .leadership cases (.external k) apart).RobustTruthful := by
  obtain ⟨k, sent, clear⟩ := route (insert .leadership cases) (Or.inl (Finset.mem_insert_self ..))
  have apart : Reviewer.leadership ≠ .external k := Reviewer.noConfusion
  have free := exposure_empty protect desk (.external k)
  constructor
  · apply ((reviewOffice p).independent_iff_protected_route .leadership cases).2
    exact ⟨.external k, by simp [reviewOffice, sent], ⟨k, rfl, clear⟩, apart, free⟩
  · exact ⟨k, sent, clear, apart, (Review.robustTruthful_iff_controls_empty _).2 free⟩

theorem installed_charter_breaks_capture {p : SafeguardingProtocol} (safe : AllTwelve p)
    (cases : Finset Reviewer) : (votingCharter p cases).BreaksCapture := by
  obtain ⟨_, k, sent, clear, _⟩ := assigned_review_is_independent cases (safe 0) (safe 1) (safe 2)
  have eligible : (reviewOffice p).eligible .leadership cases (assigned p cases) :=
    ⟨k, sent, sent ▸ clear⟩
  have free := exposure_empty (safe 0) (safe 2) (assigned p cases)
  apply (breaksCapture_iff_four_safeguards _).2
  simp [Charter.FourSafeguards, Charter.IndependentMandate, votingCharter, free, eligible,
    show Contract.SingleReport p.protectNow from safe 0,
    show Contract.MandatoryReporting p.reportToAuthority from safe 6]

/-- One unit of authorized funding and one named original suffice to exhibit
both vetoes at every desk of the captured protocol. -/
private theorem captured_vetoes (r : Reviewer) :
    Lever.budget ∈ exposure faultyAlternatives r ∧ Lever.evidence ∈ exposure faultyAlternatives r := by
  constructor
  · refine ⟨1, {0}, {.budget}, ?_⟩
    exact zero_lt_one
  · refine ⟨1, {0}, {.evidence}, 0, Finset.mem_singleton_self _, ?_⟩
    change ReviewMaterial.primary 0 ∉ ({.oralSummary} : Finset ReviewMaterial)
    decide

theorem captured_protocol_equilibrium (cases : Finset Reviewer) (s : Profile inquiry) :
    ReportingEquilibrium faultyAlternatives cases s ↔ s = silencePlan := by
  have blocked : ¬ ((reviewOffice faultyAlternatives).independentRoutes .leadership cases).Available
      {.budget, .retaliation} := by
    rintro ⟨r, _, survives⟩
    exact Set.disjoint_left.mp survives ((captured_vetoes r).1) (by simp)
  simp only [ReportingEquilibrium, independentPenalty, ite_eq_right blocked]
  exact spne_iff_silence_of_low_penalty (by norm_num) s

theorem resourced_protocol_equilibrium {p : SafeguardingProtocol} (cases : Finset Reviewer)
    (protect : Invariant p 0) (route : Invariant p 1) (desk : Invariant p 2) (s : Profile inquiry) :
    ReportingEquilibrium p cases s ↔ s = disclosurePlan := by
  have independent := (assigned_review_is_independent cases protect route desk).1
  simp only [ReportingEquilibrium, independentPenalty, ite_eq_left (independent _)]
  exact spne_iff_disclosure_of_high_penalty (by norm_num) s

/-- A fully resourced principal commissioned to review itself can transmit the
case, but cannot collect the independent sanction. -/
theorem self_review_equilibrium (cases : Finset Reviewer) :
    let p := { referenceProtocol with refer := fun _ => .leadership }
    collectible (reviewOffice p) .leadership cases = 2 ∧
      independentPenalty p cases = 0 ∧
      ∀ s, ReportingEquilibrium p cases s ↔ s = silencePlan := by
  intro p
  have free := exposure_empty (p := p) (reference_satisfies_all 0)
    (reference_satisfies_all 2) .leadership
  have transmits : (reviewOffice p).ReviewAvailable .leadership cases {.budget, .retaliation} := by
    refine ⟨.leadership, Finset.mem_singleton_self _, ?_⟩
    change Disjoint (exposure p .leadership) _
    rw [free]
    exact disjoint_bot_left
  have blocked : ¬ ((reviewOffice p).independentRoutes .leadership cases).Available
      {.budget, .retaliation} := by
    rintro ⟨r, ⟨commissioned, _, apart⟩, _⟩
    exact apart (Finset.mem_singleton.mp commissioned).symm
  have zero : independentPenalty p cases = 0 := ite_eq_right blocked
  refine ⟨ite_eq_left transmits, zero, fun s => ?_⟩
  rw [ReportingEquilibrium, zero]
  exact spne_iff_silence_of_low_penalty (by norm_num) s

/-- Every vote profile has the same optimal continuation once the charter
breaks capture. Processing the nonempty primary file rules out withholding.
Every individual vote deviation then leaves the director's payoff unchanged. -/
theorem independent_board_equilibrium_iff {V : Type*} [DecidableEq V] (b : Board V)
    {p : Charter} (robust : p.BreaksCapture) (n : Notice) {credit effort loss : ℝ}
    (cost : 0 < effort) (gain : effort < credit) (penalty : 0 ≤ loss)
    (votes : Finset V) (r : Response) :
    b.Equilibrium p n credit effort loss votes r ↔ r = fun _ => .file := by
  have unique (m : OfficeMove) (a : Filing) (best : BestReply (p.payoff n m credit effort loss) a) :
      a = .file := by
    cases a with
    | file => rfl
    | withhold =>
      have full := (robust n m credit effort loss cost gain penalty .withhold best).1
      have lead : n.lead ∈ p.processed n m .withhold := full ▸ Finset.mem_insert_self _ _
      exact (Finset.notMem_empty _ lead).elim
  have files (m : OfficeMove) : BestReply (p.payoff n m credit effort loss) .file := by
    obtain ⟨a, best⟩ := exists_bestReply (p.payoff n m credit effort loss)
    exact unique m a best ▸ best
  have same (s : Finset V) (i : V) : b.utility p n s (fun _ => .file) i =
      b.harmAverted i - b.R_protect := by
    let m := officeDecision n (b.opens s)
    have full := (robust n m credit effort loss cost gain penalty .file (files m)).1
    have lead : n.lead ∈ p.processed n m .file := full ▸ Finset.mem_insert_self _ _
    exact ite_eq_left lead
  constructor
  · intro h
    exact funext fun v => unique _ _ (h.1 v)
  · rintro rfl
    exact ⟨fun _ => files _, fun i _ => (same _ i).trans_le (same _ i).symm.le⟩

section BoardIntervention

variable {V : Type*} [DecidableEq V] (b : Board V) (cases : Finset Reviewer) (n : Notice)
variable {credit effort loss : ℝ} (cost : 0 < effort) (gain : effort < credit) (penalty : 0 ≤ loss)

include cost gain penalty

/-- The empty consent set provides existence. Every equilibrium suppresses the
lead, even though every seated member strictly values averting harm. -/
theorem pressured_board_suppresses (pressure : ∀ i ∈ b.seats, b.harmAverted i < b.R_protect) :
    let p := votingCharter faultyAlternatives cases
    b.Equilibrium p n credit effort loss ∅ pursueIfOpen ∧
      ∀ votes r, b.Equilibrium p n credit effort loss votes r →
        b.opens votes = false ∧ r (b.opens votes) = .withhold ∧
        p.processed n (officeDecision n (b.opens votes)) (r (b.opens votes)) = ∅ := by
  intro p
  have gate : p.documents = .implicatedOffice := by
    simp [p, votingCharter, (captured_vetoes _).2]
  refine ⟨(b.suppression_and_zero_price_release p n gate cost gain penalty pressure).1, ?_⟩
  intro votes r eqm
  obtain ⟨closed, rfl⟩ := (b.captured_equilibrium_iff p n gate cost gain penalty pressure _ _).1 eqm
  exact ⟨closed, by rw [closed]; rfl, by rw [closed]; rfl⟩

end BoardIntervention

/-- Observations on the notice and the commissioned desk. The caller supplies
the filing slot and the participation history for that case. -/
structure CaseIntake (p : SafeguardingProtocol) (cases : Finset Reviewer) (n : Notice) : Prop where
  firstReport : ∀ witnesses, p.protectNow {n.lead} witnesses = true
  externalReview : ∃ k, assigned p cases = .external k ∧ Reviewer.external k ∉ insert .leadership cases ∧
    (∀ cost gates, cost ≤ (p.resourceDesk (.external k) cost n.primary gates).availableFunds ∧
      ∀ d ∈ n.primary, .primary d ∈ (p.resourceDesk (.external k) cost n.primary gates).accessible) ∧
    ∃ apart : Reviewer.leadership ≠ .external k,
      ((reviewOffice p).reviewGame .leadership cases (.external k) apart).RobustTruthful
  duringPause : ∀ (policy : DiscretionaryPolicy) (due : FilingEvent) privacy consent
      (choices : ℕ → ℕ → ParticipationStep),
    (choices due.caseId due.tick).contact = ∅ → (choices due.caseId due.tick).disclosure = ∅ →
    p.reportToAuthority.dispatch policy due (if n.civilDuty then .mandatory else .discretionary)
        privacy consent = (if n.civilDuty || policy due privacy consent then some due else none) ∧
      (p.engage (choices due.caseId) due.tick).contact = ∅ ∧
      (p.engage (choices due.caseId) due.tick).disclosure = ∅

abbrev VerifiedIntake := CaseIntake

def caseIntakeChecks : Finset (Fin 12) := {0, 1, 2, 3, 6}

/-- These five checks suffice on every docket, for either civil-duty status. -/
theorem case_intake_of_checks {p : SafeguardingProtocol}
    (pass : ∀ i ∈ caseIntakeChecks, Invariant p i) (cases : Finset Reviewer) (n : Notice) :
    CaseIntake p cases n := by
  have protect := pass 0 (by decide)
  have desk := pass 2 (by decide)
  obtain ⟨k, sent, clear, review⟩ :=
    (assigned_review_is_independent cases protect (pass 1 (by decide)) desk).2
  refine ⟨fun w => protect {n.lead} w (Finset.singleton_nonempty _),
    ⟨k, sent, clear, fun cost gates => desk (.external k) cost n.primary gates, review⟩, ?_⟩
  intro policy due privacy consent choices contact pause
  obtain ⟨hc, hd⟩ := pass 3 (by decide) (choices due.caseId) due.tick
  refine ⟨?_, Finset.subset_empty.mp (contact ▸ hc), Finset.subset_empty.mp (pause ▸ hd)⟩
  have filing : Contract.MandatoryReporting p.reportToAuthority := pass 6 (by decide)
  cases n.civilDuty <;> simp [filing.outcome]

theorem verified_intake_of_safe {p : SafeguardingProtocol} (safe : AllTwelve p)
    (cases : Finset Reviewer) (n : Notice) : VerifiedIntake p cases n :=
  case_intake_of_checks (fun i _ => safe i) cases n

/-- Each omission changes an observation on the same first notice. The docket
includes the fixed external reviewer used by the faulty assignment rule. -/
private theorem missing_case_check {i : Fin 12} (hi : i ∈ caseIntakeChecks) :
    ¬ CaseIntake (countermodel i) {.external 0} firstNotice := by
  intro intake
  simp only [caseIntakeChecks, Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl
  · exact Bool.noConfusion (show false = true from intake.firstReport ∅)
  · obtain ⟨k, sent, clear, _⟩ := intake.externalReview
    change Reviewer.external 0 = .external k at sent
    have conflict : Reviewer.external 0 ∈ insert .leadership ({.external 0} : Finset Reviewer) := by
      decide
    exact clear (sent ▸ conflict)
  · obtain ⟨k, _, _, resources, _⟩ := intake.externalReview
    have original := (resources 0 {.evidence}).2 0 (Finset.mem_insert_self ..)
    exact (by decide : ReviewMaterial.primary 0 ∉ ({.oralSummary} : Finset ReviewMaterial)) original
  · have contact := (intake.duringPause consentBasedPolicy ⟨0, 0⟩ .confidential .withheld
      (fun _ _ => ⟨∅, ∅⟩) rfl rfl).2.1
    exact (by decide : ({.visit} : Finset ContactChannel) ≠ ∅) contact
  · have filing := (intake.duringPause consentBasedPolicy ⟨0, 0⟩ .confidential .withheld
      (fun _ _ => ⟨∅, ∅⟩) rfl rfl).1
    exact (by decide : none ≠ some (FilingEvent.mk 0 0)) filing

/-- A checklist guarantees intake on every docket exactly when it includes
the five case checks. The converse uses failed observations of single omissions. -/
theorem intake_audit_iff_complete (checks : Finset (Fin 12)) :
    (∀ q, (∀ i ∈ checks, Invariant q i) → ∀ cases n, CaseIntake q cases n) ↔
      caseIntakeChecks ⊆ checks := by
  constructor
  · intro certify i hi
    by_contra missing
    have pass (j) (hj : j ∈ checks) : Invariant (countermodel i) j :=
      (countermodel_exact i j).2 (fun eq => missing (eq ▸ hj))
    exact missing_case_check hi (certify _ pass _ _)
  · intro covers q pass
    exact case_intake_of_checks (fun i hi => pass i (covers hi))

/-- Even on every docket, successful intake can coexist with conditional care. -/
theorem case_intake_without_unconditional_care :
    (∀ cases n, CaseIntake (countermodel 11) cases n) ∧ ¬ Invariant (countermodel 11) 11 := by
  refine ⟨case_intake_of_checks (fun i hi => (countermodel_exact 11 i).2 ?_), ?_⟩
  · rintro rfl
    exact (by decide : (11 : Fin 12) ∉ caseIntakeChecks) hi
  · exact fun h => (countermodel_exact 11 11).1 h rfl

/-- Strategic success alone cannot certify the full protocol. Omitting any
contract outside intake, assignment and resources can preserve the unique
reporting equilibrium while the omitted contract actually fails. -/
theorem disclosure_can_coexist_with_failure (i : Fin 12) (h₀ : i ≠ 0) (h₁ : i ≠ 1) (h₂ : i ≠ 2)
    (cases : Finset Reviewer) :
    (∀ j, Invariant (countermodel i) j ↔ j ≠ i) ∧
      (∀ s, ReportingEquilibrium (countermodel i) cases s ↔ s = disclosurePlan) := by
  exact ⟨countermodel_exact i, resourced_protocol_equilibrium cases
    ((countermodel_exact i 0).2 h₀.symm) ((countermodel_exact i 1).2 h₁.symm)
    ((countermodel_exact i 2).2 h₂.symm)⟩

/-! ## Selection into institutional reform

The adoption decision is the second vertex in a finite ordered causal model.
A downstream outcome can depend on baseline, prompt dispatch and residual
noise. We feed the dispatch selected by backward induction into that response.
-/

/-- Prompt dispatch on the path selected by backward induction. -/
def dispatchBit (p : SafeguardingProtocol) (cases : Finset Reviewer) : Bool := by
  classical
  let u := utility (independentPenalty p cases)
  exact decide (Timely (outcome inquiry (backwardInduction u inquiry)))

theorem dispatch_under_installation {p : SafeguardingProtocol} (safe : AllTwelve p)
    (cases : Finset Reviewer) (install : Bool) :
    dispatchBit (if install then p else faultyAlternatives) cases = install := by
  classical
  let chosen (q : SafeguardingProtocol) :=
    backwardInduction (utility (independentPenalty q cases)) inquiry
  have optimal (q) : ReportingEquilibrium q cases (chosen q) := backward_induction_is_spne _ _
  cases install with
  | false =>
    have closed := (captured_protocol_equilibrium cases _).1 (optimal faultyAlternatives)
    change decide (Timely (outcome inquiry (chosen faultyAlternatives))) = false
    apply decide_eq_false
    rw [closed, timely_iff_protected]
    decide
  | true =>
    have openCase := (resourced_protocol_equilibrium cases (safe 0) (safe 1) (safe 2) _).1 (optimal p)
    change decide (Timely (outcome inquiry (chosen p))) = true
    exact decide_eq_true ((timely_iff_protected _).2 (openCase ▸ rfl))

open DDF.Interop.CausalDoCalculusAndIdentifiability.Examples (simpson simpson_rates)

/-- Adoption is recorded as assigned, including when selection depends on
baseline. Only the input to the downstream response is replaced by play. -/
def auditModel {U E : Type*} [Fintype U] [Fintype E] (M : OrderedModel Bool U E)
    (p : SafeguardingProtocol) (cases : Finset Reviewer) : OrderedModel Bool U E :=
  let timely := fun x : Bool => dispatchBit (if x then p else faultyAlternatives) cases
  { M with response := match M.response with
      | .mediated f => .mediated (fun x e => f (timely x) e)
      | .both f => .both (fun z x e => f z (timely x) e) }

theorem audit_model_eq_of_safe {U E : Type*} [Fintype U] [Fintype E] (M : OrderedModel Bool U E)
    {p : SafeguardingProtocol} (safe : AllTwelve p) (cases : Finset Reviewer) :
    auditModel M p cases = M := by
  cases M with
  | mk upstream residual baseline assign response =>
    cases response <;> simp [auditModel, dispatch_under_installation safe]

/-- The installation contrast is the baseline-weighted change in the response
kernel between prompt and suppressed dispatch. -/
theorem audit_risk_contrast {U E : Type*} [Fintype U] [Fintype E] (M : OrderedModel Bool U E)
    {p : SafeguardingProtocol} (safe : AllTwelve p) (cases : Finset Reviewer) (y : Bool) :
    let A := auditModel M p cases
    A.doRisk true y - A.doRisk false y =
      ∑ z, M.prior z * (M.kernel z true y - M.kernel z false y) := by
  rw [audit_model_eq_of_safe M safe cases]
  simp only [OrderedModel.doRisk_eq_sum, mul_sub, Finset.sum_sub_distrib]

/-- A strict increase in one positive-mass stratum gives a positive contrast
when every positive-mass stratum has a weak increase. -/
theorem audit_risk_contrast_pos {U E : Type*} [Fintype U] [Fintype E] (M : OrderedModel Bool U E)
    {p : SafeguardingProtocol} (safe : AllTwelve p) (cases : Finset Reviewer) (y : Bool)
    (mono : ∀ z, 0 < M.prior z → M.kernel z false y ≤ M.kernel z true y)
    (improves : ∃ z, 0 < M.prior z ∧ M.kernel z false y < M.kernel z true y) :
    let A := auditModel M p cases
    0 < A.doRisk true y - A.doRisk false y := by
  dsimp only
  rw [audit_risk_contrast M safe cases y]
  apply Finset.sum_pos'
  · intro z _
    have mass : 0 ≤ M.prior z := M.prior_mass z ▸ M.upstream.prob_nonneg _
    rcases mass.eq_or_lt with zero | pos
    · simp [← zero]
    · exact mul_nonneg mass (sub_nonneg.mpr (mono z pos))
  · obtain ⟨z, pos, strict⟩ := improves
    exact ⟨z, Finset.mem_univ _, mul_pos pos (sub_pos.mpr strict)⟩

/-- With baseline overlap, identical observational tables identify the effect
of installation even if a rival model has different latent state spaces. -/
theorem audit_risk_identified {U E U' E' : Type*} [Fintype U] [Fintype E] [Fintype U'] [Fintype E']
    (M : OrderedModel Bool U E) (N : OrderedModel Bool U' E') {p : SafeguardingProtocol}
    (safe : AllTwelve p) (cases : Finset Reviewer) (x y : Bool) (overlap : M.Overlap x)
    (same : ∀ z t v, (auditModel M p cases).joint z t v = N.joint z t v) :
    (auditModel M p cases).doRisk x y = N.doRisk x y ∧
      N.doRisk x y = ∑ z, M.conditional z x y * M.prior z := by
  rw [audit_model_eq_of_safe M safe cases] at same ⊢
  have identified := M.identifiable N same x y overlap
  exact ⟨identified, identified.symm.trans (M.backdoor_adjustment x y overlap)⟩

/-- A downstream endpoint can be confounded even when protection in the game
is deterministic. The pooled risk difference is negative and the causal risk
difference is positive, with the same assignment and residual law. -/
theorem audit_risk_reversal {p : SafeguardingProtocol} (safe : AllTwelve p) (cases : Finset Reviewer) :
    let M := auditModel simpson p cases
    M.crude true true - M.crude false true = -(1 / 8) ∧
      M.doRisk true true - M.doRisk false true = 1 / 4 := by
  rw [audit_model_eq_of_safe simpson safe cases]
  obtain ⟨a, b, c, d⟩ := simpson_rates
  dsimp only
  rw [a, b, c, d]
  norm_num

/-- Replacing the protocol on the same docket changes the full contingent
reporting plan and makes the board's vote immaterial to processing the file.
All twelve contracts hold together. Completeness of the audit and the modeled
downstream causal contrast are separate conclusions of the intervention. -/
theorem CaptureBreakingArchitectureTheorem {V : Type*} [DecidableEq V] (b : Board V)
    (pressure : ∀ i ∈ b.seats, b.harmAverted i < b.R_protect)
    (cases : Finset Reviewer) (n : Notice) {credit effort loss : ℝ}
    (cost : 0 < effort) (gain : effort < credit) (penalty : 0 ≤ loss)
    {p : SafeguardingProtocol} (safe : AllTwelve p) :
    let before := votingCharter faultyAlternatives cases
    let after := votingCharter p cases
    (∀ i ∈ b.seats, 0 < b.harmAverted i ∧ b.harmAverted i < b.R_protect) ∧
    (b.Equilibrium before n credit effort loss ∅ pursueIfOpen ∧
      ∀ votes r, b.Equilibrium before n credit effort loss votes r →
        b.opens votes = false ∧ r (b.opens votes) = .withhold ∧
        before.processed n (officeDecision n (b.opens votes)) (r (b.opens votes)) = ∅) ∧
    (∀ s, (ReportingEquilibrium faultyAlternatives cases s ↔ s = silencePlan) ∧
      (ReportingEquilibrium p cases s ↔ s = disclosurePlan)) ∧
    (¬ Timely (outcome inquiry silencePlan) ∧ Timely (outcome inquiry disclosurePlan)) ∧
    after.BreaksCapture ∧
    (∀ votes r, b.Equilibrium after n credit effort loss votes r ↔ r = fun _ => .file) ∧
    CaseIntake p cases n ∧
    (∀ checks, (∀ q, (∀ i ∈ checks, Invariant q i) → ∀ docket notice, CaseIntake q docket notice) ↔
      caseIntakeChecks ⊆ checks) ∧
    (∀ checks, (∀ q, (∀ i ∈ checks, Invariant q i) → AllTwelve q) ↔ checks = Finset.univ) ∧
    (let M := auditModel simpson p cases
     M.crude true true - M.crude false true = -(1 / 8) ∧
       M.doRisk true true - M.doRisk false true = 1 / 4) := by
  have robust := installed_charter_breaks_capture safe cases
  exact ⟨fun i hi => ⟨b.cares i hi, pressure i hi⟩,
    pressured_board_suppresses b cases n cost gain penalty pressure,
    fun s => ⟨captured_protocol_equilibrium cases s,
      resourced_protocol_equilibrium cases (safe 0) (safe 1) (safe 2) s⟩,
    ⟨fun h => (by decide : outcome inquiry silencePlan ≠ .safeguarded) ((timely_iff_protected _).1 h),
      (timely_iff_protected _).2 rfl⟩,
    robust, independent_board_equilibrium_iff b robust n cost gain penalty,
    verified_intake_of_safe safe cases n, intake_audit_iff_complete, checklist_sufficient_iff_complete,
    audit_risk_reversal safe cases⟩

/-- A concrete replacement attains the result on every docket, including the
off-path response to retaliation. Neither regime needs a choice of equilibrium. -/
theorem reference_installation (cases : Finset Reviewer) (n : Notice) :
    VerifiedIntake referenceProtocol cases n ∧
      (∃! s, ReportingEquilibrium faultyAlternatives cases s) ∧
      (∃! s, ReportingEquilibrium referenceProtocol cases s) ∧
      outcome inquiry silencePlan ≠ outcome inquiry disclosurePlan := by
  have before := captured_protocol_equilibrium cases
  have after := resourced_protocol_equilibrium cases (reference_satisfies_all 0)
    (reference_satisfies_all 1) (reference_satisfies_all 2)
  exact ⟨verified_intake_of_safe reference_satisfies_all cases n,
    ⟨silencePlan, (before _).2 rfl, fun s hs => (before s).1 hs⟩,
    ⟨disclosurePlan, (after _).2 rfl, fun s hs => (after s).1 hs⟩, by decide⟩

end

open Lean in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let scope := `DDF.UnifiedReality.CrossLayerSpine.CorruptionToInstitutionsAndSafeguarding
  let owned := (← getEnv).constants.map₂.toList.filter fun (n, _) =>
    scope.isPrefixOf (privateToUserName n)
  unless owned.any (fun (n, _) => n == ``CaptureBreakingArchitectureTheorem) do
    throwError "The architecture theorem is absent from the dependency audit"
  for (n, _) in owned do
    let extra := (← collectAxioms n).filter fun dep => !allowed.contains dep
    unless extra.isEmpty do throwError "{n} uses additional logical dependencies {extra}"
  logInfo m!"Checked logical dependencies of {owned.length} declarations."

end DDF.UnifiedReality.CrossLayerSpine.CorruptionToInstitutionsAndSafeguarding
