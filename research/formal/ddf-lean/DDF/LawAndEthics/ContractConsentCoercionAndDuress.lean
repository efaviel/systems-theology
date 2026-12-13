import DDF.Foundations.AgencyChoiceAndIncentives
import DDF.Reality.InstitutionsPowerAndAccountability

/-!
# Voluntary consent, duress, and mandatory safeguarding

Consent is assessed for a particular person and proposal. The age threshold and
developmental ability are inputs for that decision. An outward response can
record assent even when it has no power to authorize the act.

The reporting model starts after a reporting threshold has been met for a duty
holder. Its unit is a notice about one case addressed to one recipient. Legal
and moral duties may extend beyond their common safeguarding requirements.
-/

namespace DDF.LawAndEthics.ContractConsentCoercionAndDuress

open DDF.Foundations.AgencyChoiceAndIncentives (Agreement)
open DDF.Reality.InstitutionsPowerAndAccountability (ReportingSystem)

inductive Purpose
  | ordinary | sexual | exploitative
  deriving DecidableEq

/-- Applicable legal thresholds for the decision. -/
structure CapacityPolicy where
  majority : ℕ
  minimumAge : Purpose → ℕ

/-- The person's age and ability to weigh the choice under the applicable policy. -/
structure CapacityProfile extends policy : CapacityPolicy where
  age : ℕ
  canDecide : Purpose → Prop

def DecisionCapacity (p : CapacityProfile) (k : Purpose) : Prop :=
  p.minimumAge k ≤ p.age ∧ p.canDecide k

theorem not_decisionCapacity_iff (p : CapacityProfile) (k : Purpose) :
    ¬ DecisionCapacity p k ↔ p.age < p.minimumAge k ∨ ¬ p.canDecide k := by
  rw [← not_le]
  by_cases age : p.minimumAge k ≤ p.age <;> simp [DecisionCapacity, age]

/-- A response at the time authorization is sought. Withdrawal supersedes an
earlier affirmation. Physical resistance is resistance to the proposed act. -/
structure Response where
  verbalYes : Bool
  otherAffirmation : Bool
  physicalResistance : Bool
  withdrawn : Bool
  deriving DecidableEq

def Response.Affirms (r : Response) : Prop :=
  (r.verbalYes = true ∨ r.otherAffirmation = true) ∧
    r.physicalResistance = false ∧ r.withdrawn = false

/-- The identifier distinguishes separate offers with identical terms. The facts,
materiality, and purpose describe the offer to every party. Terms of any purpose
can be exploitative, including terms of a sexual proposal. -/
structure Proposal (Fact : Type*) where
  offerId : ℕ
  purpose : Purpose
  facts : Set Fact
  material : Set Fact
  exploitativeTerms : Prop

def Proposal.Exploitative {Fact : Type*} (p : Proposal Fact) : Prop :=
  p.purpose = .exploitative ∨ p.exploitativeTerms

/-- Each party receives a proposal and has their own response, disclosure,
comprehension, refusal options, and exposure to pressure. -/
structure Decision (Fact Exit Resource : Type*) extends proposal : Proposal Fact where
  person : CapacityProfile
  response : Response
  disclosed : Set Fact
  understood : Prop
  exits : Set Exit
  usable : Set Exit
  reprisals : Set Exit
  threatened : Prop
  controls : Set Resource
  conditioned : Set Resource

variable {Fact Exit Resource : Type*}

/-- Evaluate the common terms using this party's evidence of informed assent. -/
def Decision.terms (d : Decision Fact Exit Resource) : Agreement Fact Exit where
  facts := d.facts
  material := d.material
  disclosed := d.disclosed
  understood := d.understood
  assented := d.response.Affirms
  exits := d.exits
  usable := d.usable
  reprisals := d.reprisals

/-- Enter the response as evidence of assent to these particular terms. -/
def Decision.record (d : Decision Fact Exit Resource) (r : Response) : Decision Fact Exit Resource :=
  { d with response := r }

theorem Decision.terms_record (d : Decision Fact Exit Resource) (r : Response) :
    (d.record r).terms = { d.terms with assented := r.Affirms } := rfl

/-- Free agreement supplies truthful material disclosure, comprehension, assent,
a usable refusal option, and freedom from retaliation on every offered exit. -/
structure ValidConsent (d : Decision Fact Exit Resource) : Prop where
  capacity : DecisionCapacity d.person d.purpose
  free : d.terms.Free
  proper : ¬ d.proposal.Exploitative
  noThreat : ¬ d.threatened
  noExploitation : Disjoint d.controls d.conditioned

/-- A purpose classified as exploitative already excludes valid consent. -/
theorem ValidConsent.legitimate {d : Decision Fact Exit Resource} (h : ValidConsent d) :
    d.purpose ≠ .exploitative := fun kind => h.proper (Or.inl kind)

/-- An exact response test with the substantive circumstances held fixed. -/
theorem valid_after_record_iff (d : Decision Fact Exit Resource) (r : Response) :
    ValidConsent (d.record r) ↔ r.Affirms ∧
      ValidConsent (d.record ⟨true, false, false, false⟩) := by
  constructor
  · intro h
    exact ⟨h.free.assent, { h with free := { h.free with assent := ⟨Or.inl rfl, rfl, rfl⟩ } }⟩
  · rintro ⟨affirmed, h⟩
    exact { h with free := { h.free with assent := affirmed } }

/-- For fixed capacity and power relations, changing the disclosure and the
recipient's comprehension gives an exact inclusion test. Disclosing every
material true fact supplies the least adequate disclosure under inclusion. -/
theorem valid_with_revised_disclosure_iff {d : Decision Fact Exit Resource} (h : ValidConsent d)
    (disclosed : Set Fact) (understood : Prop) :
    ValidConsent ({ d with disclosed := disclosed, understood := understood })
      ↔ understood ∧ d.terms.material ∩ d.terms.facts ⊆ disclosed ∧ disclosed ⊆ d.terms.facts := by
  constructor
  · intro revised
    exact ⟨revised.free.informed, revised.free.complete, revised.free.truthful⟩
  · rintro ⟨informed, complete, truthful⟩
    exact { h with free := { h.free with informed, complete, truthful } }

/-- Either kind of incapacity defeats every possible outward response. -/
theorem incapacity_excludes_all_responses (d : Decision Fact Exit Resource) :
    (d.person.age < d.person.minimumAge d.purpose ∨ ¬ d.person.canDecide d.purpose) →
      ∀ r, ¬ ValidConsent (d.record r) := by
  exact fun incapacity _ h => (not_decisionCapacity_iff ..).2 incapacity h.capacity

/-- Exploitative terms defeat every response regardless of the proposal's purpose. -/
theorem exploitative_terms_exclude_all_responses (d : Decision Fact Exit Resource)
    (exploitation : d.exploitativeTerms) : ∀ r, ¬ ValidConsent (d.record r) :=
  fun _ h => h.proper (Or.inr exploitation)

/-- Under an applicable adult threshold, or when developmental capacity for the
sexual decision is absent, a minor's response authorizes neither proposal.
Quantification includes verbal acquiescence with no physical resistance. -/
theorem child_compliance_cannot_authorize (d : Decision Fact Exit Resource)
    (minor : d.person.age < d.person.majority)
    (limit : d.person.majority ≤ d.person.minimumAge .sexual ∨ ¬ d.person.canDecide .sexual) :
    ∀ r : Response,
      ¬ ValidConsent (({ d with purpose := .sexual }).record r) ∧
      ¬ ValidConsent (({ d with purpose := .exploitative }).record r) := by
  intro r
  constructor
  · apply incapacity_excludes_all_responses
    exact limit.imp (fun floor => lt_of_lt_of_le minor floor) id
  · exact fun h => h.legitimate rfl

/-- Pressure may be a threat, a reprisal attached to an offered refusal, or the
use of actual authority to condition an independently owed good on assent. -/
def Duress (d : Decision Fact Exit Resource) : Prop :=
  d.threatened ∨ (d.terms.exits ∩ d.terms.reprisals).Nonempty ∨
    (d.controls ∩ d.conditioned).Nonempty

/-- Binding here means mutual valid consent to one offer at the time of decision. -/
structure BindingAgreement {Party : Type*} (parties : Set Party)
    (decisions : Party → Decision Fact Exit Resource) : Prop where
  nonempty : parties.Nonempty
  consent : ∀ p ∈ parties, ValidConsent (decisions p)
  common : ∃ offer : Proposal Fact, ∀ p ∈ parties, (decisions p).proposal = offer

/-- Any two required parties agree on the identity, purpose, and substantive terms. -/
theorem BindingAgreement.same_proposal {Party : Type*} {parties : Set Party}
    {d : Party → Decision Fact Exit Resource} (h : BindingAgreement parties d)
    {p q : Party} (hp : p ∈ parties) (hq : q ∈ parties) : (d p).proposal = (d q).proposal := by
  obtain ⟨_, same⟩ := h.common
  exact (same p hp).trans (same q hq).symm

/-- Conflicting purposes or factual terms rule out a contract even if both
parties individually gave valid consent. -/
theorem proposal_mismatch_precludes_binding {Party : Type*} {parties : Set Party}
    {d : Party → Decision Fact Exit Resource} {p q : Party} (hp : p ∈ parties) (hq : q ∈ parties)
    (mismatch : (d p).purpose ≠ (d q).purpose ∨ (d p).terms.facts ≠ (d q).terms.facts) :
    ¬ BindingAgreement parties d := by
  intro h
  have same := h.same_proposal hp hq
  exact mismatch.elim (fun diff => diff (congrArg Proposal.purpose same))
    (fun diff => diff (congrArg Proposal.facts same))

/-- For two parties, equality of their proposals is the exact additional
condition beyond their individual consents. -/
theorem two_party_binding_iff (d : Bool → Decision Fact Exit Resource) :
    BindingAgreement Set.univ d ↔ ValidConsent (d false) ∧ ValidConsent (d true) ∧
      (d false).proposal = (d true).proposal := by
  constructor
  · intro h
    exact ⟨h.consent false trivial, h.consent true trivial, h.same_proposal trivial trivial⟩
  · rintro ⟨left, right, same⟩
    refine ⟨⟨false, trivial⟩, ?_, (d true).proposal, ?_⟩
    · rintro (_ | _) _ <;> assumption
    · rintro (_ | _) _
      · exact same
      · rfl

/-- A single affected party defeats the agreement, even when every party has
manifested assent. Each means of coercion supplies its own obstruction. -/
theorem duress_voids_agreement {Party : Type*} {parties : Set Party}
    {decisions : Party → Decision Fact Exit Resource}
    (affected : ∃ p ∈ parties, Duress (decisions p)) : ¬ BindingAgreement parties decisions := by
  intro binding
  obtain ⟨p, hp, pressure⟩ := affected
  have h := binding.consent p hp
  rcases pressure with threat | ⟨e, offered, reprisal⟩ | ⟨g, control, condition⟩
  · exact h.noThreat threat
  · exact Agreement.not_free_of_reprisal offered reprisal h.free
  · exact Set.disjoint_left.mp h.noExploitation control condition

/-- Add reprisals and conditional demands to an existing negotiation. -/
def Decision.addPressure (d : Decision Fact Exit Resource) (reprisals : Set Exit)
    (demands : Set Resource) : Decision Fact Exit Resource :=
  { d with reprisals := d.reprisals ∪ reprisals, conditioned := d.conditioned ∪ demands }

/-- From a valid starting point the precise failure boundary is contact with
either an offered exit or a resource within the proposer's actual control. -/
theorem valid_after_pressure_iff {d : Decision Fact Exit Resource} (h : ValidConsent d)
    (reprisals : Set Exit) (demands : Set Resource) :
    ValidConsent (d.addPressure reprisals demands) ↔
      Disjoint d.terms.exits reprisals ∧ Disjoint d.controls demands := by
  have free := Agreement.free_add_reprisals_iff h.free reprisals
  constructor
  · intro pressured
    exact ⟨free.mp pressured.free, (Set.disjoint_union_right.mp pressured.noExploitation).2⟩
  · rintro ⟨safeExit, safeAuthority⟩
    exact { h with free := free.mpr safeExit
                   noExploitation := Set.disjoint_union_right.mpr ⟨h.noExploitation, safeAuthority⟩ }

/-- At agreement level, tolerance of new pressure is the intersection of the
individual tolerances. The affected parties can have different refusal options. -/
theorem binding_after_pressure_iff {Party : Type*} {parties : Set Party}
    {d : Party → Decision Fact Exit Resource} (binding : BindingAgreement parties d)
    (reprisals : Party → Set Exit) (demands : Party → Set Resource) :
    BindingAgreement parties (fun p => (d p).addPressure (reprisals p) (demands p)) ↔
      ∀ p ∈ parties, Disjoint (d p).terms.exits (reprisals p) ∧
        Disjoint (d p).controls (demands p) := by
  constructor
  · intro pressured p hp
    exact (valid_after_pressure_iff (binding.consent p hp) ..).mp (pressured.consent p hp)
  · intro safe
    exact ⟨binding.nonempty,
      fun p hp => (valid_after_pressure_iff (binding.consent p hp) ..).mpr (safe p hp),
      binding.common⟩

section Witnesses

/-- A finite negotiation has one true material fact, an available refusal, and
a proposer with control of a resource. The offer is for a sexual decision. -/
private def sampleDecision (age : ℕ) : Decision Unit Unit Unit where
  proposal := { offerId := 0, purpose := .sexual, facts := Set.univ, material := Set.univ,
                exploitativeTerms := False }
  person := { age := age, majority := 18, minimumAge := fun _ => 18, canDecide := fun _ => True }
  response := ⟨false, false, false, false⟩
  disclosed := Set.univ
  understood := True
  exits := Set.univ
  usable := Set.univ
  reprisals := ∅
  threatened := False
  controls := Set.univ
  conditioned := ∅

private def acquiescence : Response := ⟨true, false, false, false⟩

private theorem adult_example : ValidConsent ((sampleDecision 18).record acquiescence) := by
  refine ⟨⟨le_rfl, trivial⟩, ?_, fun h => h.elim (by decide) id, id, Set.disjoint_empty _⟩
  exact ⟨⟨Or.inl rfl, rfl, rfl⟩, trivial, Set.Subset.rfl, fun _ h => h.1,
    ⟨(), trivial, trivial⟩, Set.disjoint_empty _⟩

/-- With identical terms and the same unresisting verbal yes, the adult and
minor assessments differ. Even the minor meets every free-agreement test. -/
theorem child_and_adult_same_response :
    ∃ (adult child : Decision Unit Unit Unit) (r : Response),
      r.verbalYes = true ∧ r.physicalResistance = false ∧ adult.terms = child.terms ∧
      adult.purpose = .sexual ∧ child.purpose = .sexual ∧
      adult.person.majority ≤ adult.person.age ∧ child.person.age < child.person.majority ∧ (child.record r).terms.Free ∧
      ValidConsent (adult.record r) ∧ ¬ ValidConsent (child.record r) := by
  refine ⟨sampleDecision 18, sampleDecision 17, acquiescence, rfl, rfl, rfl, rfl, rfl,
    le_rfl, by decide, adult_example.free, adult_example, ?_⟩
  apply incapacity_excludes_all_responses
  exact Or.inl (by decide)

/-- No rule that sees only the response can classify all sexual decisions,
even if it is promised that the underlying free-agreement test passed. -/
theorem no_response_only_classifier :
    ¬ ∃ classify : Response → Prop, ∀ (d : Decision Unit Unit Unit) (r : Response),
      d.purpose = .sexual → (d.record r).terms.Free →
        (classify r ↔ ValidConsent (d.record r)) := by
  rintro ⟨classify, correct⟩
  obtain ⟨a, c, r, _, _, terms, ha, hc, _, _, free, valid, invalid⟩ :=
    child_and_adult_same_response
  have same : (a.record r).terms = (c.record r).terms := by simp only [Decision.terms_record, terms]
  have yes := (correct a r ha (same ▸ free)).mpr valid
  exact invalid ((correct c r hc free).mp yes)

/-- In a two-party contract only one party faces an improper demand. Both
parties still meet the free-agreement test and the other consent stays valid. -/
theorem authority_exploitation_voids_two_party_contract :
    ∃ before after : Bool → Decision Unit Unit Unit,
      BindingAgreement Set.univ before ∧ ValidConsent (after false) ∧
      (∀ p, (before p).terms = (after p).terms ∧ (after p).terms.Free ∧ ¬ (after p).threatened) ∧
      (before true).controls.Nonempty ∧ Duress (after true) ∧ ¬ BindingAgreement Set.univ after := by
  let adult := (sampleDecision 18).record acquiescence
  let pressured : Decision Unit Unit Unit := { adult with conditioned := Set.univ }
  let after : Bool → Decision Unit Unit Unit := fun p => if p then pressured else adult
  have pressure : Duress (after true) := Or.inr (Or.inr ⟨(), trivial, trivial⟩)
  refine ⟨fun _ => adult, after, (two_party_binding_iff _).2 ⟨adult_example, adult_example, rfl⟩,
    adult_example, ?_, ⟨(), trivial⟩, pressure, duress_voids_agreement ⟨true, trivial, pressure⟩⟩
  intro p
  cases p <;> exact ⟨rfl, adult_example.free, id⟩

end Witnesses

/-! ## Mandatory reporting and the scope of confidentiality -/

inductive Norm
  | legal | moral
  deriving DecidableEq

/-- The two hazard sets contain cases meeting the applicable reporting threshold
for this duty holder. The designated recipient is the addressee of the required notice.
The additional duties allow the two standards to require different notices. -/
structure Safeguarding (Case Recipient : Type*) where
  imminentDanger : Set Case
  childAbuse : Set Case
  designated : Case → Recipient
  additional : Norm → Set (Case × Recipient)

variable {Case Recipient Notice : Type*}

/-- A set of promised confidences is compatible when some set of notices
covers the reporting duty and keeps those confidences. -/
def Compatible (required sealed : Set Notice) : Prop :=
  ∃ sent : Set Notice, required ⊆ sent ∧ Disjoint sent sealed

/-- All jointly keepable parts of a promise, ordered by inclusion. In
particular, removing exactly the mandatory notices gives the greatest one. -/
theorem compatible_subpromise_iff (required promised part : Set Notice) :
    part ⊆ promised ∧ Compatible required part ↔ part ⊆ promised \ required := by
  constructor
  · rintro ⟨within, sent, covers, keeps⟩ n hn
    exact ⟨within hn, fun duty => Set.disjoint_left.mp keeps (covers duty) hn⟩
  · intro h
    exact ⟨fun _ hn => (h hn).1, required, Set.Subset.rfl,
      Set.disjoint_left.mpr fun _ duty hn => (h hn).2 duty⟩

/-- A compliant plan fulfills the mandatory duties and keeps every confidence
that can coexist with them. -/
def Compliant (required promised sent : Set Notice) : Prop :=
  required ⊆ sent ∧ Disjoint sent (promised \ required)

/-- The admissible plans form an exact interval. Extra disclosures are possible
only outside the promised scope. The lower endpoint always realizes compliance. -/
theorem compliant_iff_bounds (required promised sent : Set Notice) :
    Compliant required promised sent ↔ required ⊆ sent ∧ sent ⊆ required ∪ promisedᶜ := by
  classical
  constructor
  · rintro ⟨covers, keeps⟩
    refine ⟨covers, fun n hn => ?_⟩
    by_cases duty : n ∈ required
    · exact Or.inl duty
    · exact Or.inr fun sealed => Set.disjoint_left.mp keeps hn ⟨sealed, duty⟩
  · rintro ⟨covers, bounds⟩
    refine ⟨covers, Set.disjoint_left.mpr ?_⟩
    intro n sentNotice withheld
    exact (bounds sentNotice).elim withheld.2 (fun outside => outside withheld.1)

/-- Under a blanket promise every compliant plan sends exactly what is owed. -/
theorem compliant_blanket_iff (required sent : Set Notice) :
    Compliant required Set.univ sent ↔ sent = required := by
  rw [compliant_iff_bounds]
  simp only [Set.compl_univ, Set.union_empty]
  exact ⟨fun h => Set.Subset.antisymm h.2 h.1, fun h => h ▸ ⟨Set.Subset.rfl, Set.Subset.rfl⟩⟩

namespace Safeguarding

variable (s : Safeguarding Case Recipient)

/-- Both standards require the designated notice whenever either trigger holds. -/
def required (basis : Norm) : Set (Case × Recipient) :=
  {n | (n.1 ∈ s.imminentDanger ∨ n.1 ∈ s.childAbuse) ∧ n.2 = s.designated n.1} ∪
    s.additional basis

/-- For each standard, literal blanket silence is impossible and the compliant
blanket plan exists uniquely. Every such plan includes the designated notice. -/
theorem mandatory_safeguarding_overrides_blanket {c : Case}
    (trigger : c ∈ s.imminentDanger ∨ c ∈ s.childAbuse) :
    ∀ basis : Norm,
      ¬ Compatible (s.required basis) Set.univ ∧
      (∃! sent, Compliant (s.required basis) Set.univ sent) ∧
      ∀ sent, Compliant (s.required basis) Set.univ sent → (c, s.designated c) ∈ sent := by
  intro basis
  have duty : (c, s.designated c) ∈ s.required basis := Or.inl ⟨trigger, rfl⟩
  refine ⟨?_, ⟨s.required basis, (compliant_blanket_iff ..).2 rfl,
    fun _ h => (compliant_blanket_iff ..).1 h⟩, fun _ h => h.1 duty⟩
  rintro ⟨sent, covers, silent⟩
  exact Set.disjoint_left.mp silent (covers duty) (Set.mem_univ _)

/-- To keep a subpromise under both standards one must carve out the union of
their duties. The union itself is a single reporting plan witnessing feasibility. -/
theorem jointly_keepable_iff (promised part : Set (Case × Recipient)) :
    part ⊆ promised ∧ (∀ basis, Compatible (s.required basis) part) ↔
      part ⊆ promised \ (s.required .legal ∪ s.required .moral) := by
  constructor
  · rintro ⟨within, keep⟩ n hn
    have outside (basis : Norm) := ((compatible_subpromise_iff _ _ _).1 ⟨within, keep basis⟩ hn).2
    exact ⟨within hn, fun h => h.elim (outside .legal) (outside .moral)⟩
  · intro h
    obtain ⟨within, sent, covers, keeps⟩ := (compatible_subpromise_iff _ _ _).2 h
    refine ⟨within, fun basis => ⟨sent, ?_, keeps⟩⟩
    cases basis with
    | legal => exact fun _ duty => covers (Or.inl duty)
    | moral => exact fun _ duty => covers (Or.inr duty)

/-- At intake, suppressing the enforceable portion of a promise preserves every
mandatory notice on the docket visible through reporting or inspection. -/
theorem mandatory_intake_iff (basis : Norm) (system : ReportingSystem (Case × Recipient))
    (promised : Set (Case × Recipient)) (docket : Finset (Case × Recipient))
    {n : Case × Recipient} (duty : n ∈ s.required basis) :
    n ∈ (system.suppress (promised \ s.required basis)).observed docket ↔
      n ∈ docket ∧ (n ∈ system.reportable ∨ n ∈ system.inspected) := by
  simp [ReportingSystem.mem_observed, ReportingSystem.suppress, duty]

/-- At intake, suppressing the enforceable portion of a promise preserves every
mandatory notice on a finite docket if the reporting channel originally accepted it. -/
theorem mandatory_intake_survives (basis : Norm) (system : ReportingSystem (Case × Recipient))
    (promised : Set (Case × Recipient)) (docket : Finset (Case × Recipient))
    (openChannel : s.required basis ⊆ system.reportable) :
    ∀ n ∈ docket, n ∈ s.required basis →
      n ∈ (system.suppress (promised \ s.required basis)).observed docket := by
  intro n filed duty
  exact (s.mandatory_intake_iff basis system promised docket duty).2 ⟨filed, Or.inl (openChannel duty)⟩

end Safeguarding

/-- Two independent triggers and a private case share one duty holder. A legal
notice to a second recipient distinguishes the two norms. A blanket promise
protects the private case and the abuse report from unrelated disclosure. -/
theorem targeted_reporting_example :
    ∃ (s : Safeguarding (Fin 3) Bool) (legal moral : Set (Fin 3 × Bool)),
      (0 : Fin 3) ∈ s.imminentDanger \ s.childAbuse ∧
      (1 : Fin 3) ∈ s.childAbuse \ s.imminentDanger ∧
      Compliant (s.required .legal) Set.univ legal ∧ Compliant (s.required .moral) Set.univ moral ∧
      (0, true) ∈ legal ∩ moral ∧ (1, true) ∈ legal ∩ moral ∧
      (0, false) ∈ legal \ moral ∧ (1, false) ∉ legal ∪ moral ∧
      ∀ recipient, (2, recipient) ∉ legal ∪ moral := by
  let s : Safeguarding (Fin 3) Bool :=
    { imminentDanger := {0}, childAbuse := {1}, designated := fun _ => true
      additional := fun basis => match basis with
        | .legal => {(0, false)}
        | .moral => ∅ }
  refine ⟨s, s.required .legal, s.required .moral, ?_, ?_,
    (compliant_blanket_iff ..).2 rfl, (compliant_blanket_iff ..).2 rfl, ?_, ?_, ?_, ?_, ?_⟩
  all_goals dsimp only [s, Safeguarding.required]
  all_goals decide

open Lean in
run_cmd do
  let scope := `DDF.LawAndEthics.ContractConsentCoercionAndDuress
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let declarations := (← getEnv).constants.map₂.toList.filter fun (name, _) =>
    scope.isPrefixOf (privateToUserName name)
  unless declarations.any (fun (name, _) => name == ``targeted_reporting_example) do
    throwError "Missing final theorem in dependency check"
  for (name, _) in declarations do
    let unexpected := (← collectAxioms name).filter (!allowed.contains ·)
    unless unexpected.isEmpty do throwError "{name} depends on {unexpected}"

end DDF.LawAndEthics.ContractConsentCoercionAndDuress
