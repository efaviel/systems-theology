import DDF.Reality.JusticeRedressAndFinality
import DDF.CorruptionAndFormation.RedemptionHealingAndConsummation

/-!
# Public sanctions, personal restitution and safe participation

A proceeding records findings, sanctions, acknowledgments and completed transfers.
Each incident has a balance in units of its compensable loss. Restitution and
independent support can settle that balance while protective measures continue.

A mediation screen checks signatures for the particular proposal, assessed venue
hazards and case-wide bars. An incident file can record several findings for one act.
-/

namespace DDF.LawAndEthics.RestorativeVsRetributiveJurisprudence

open DDF.Reality.JusticeRedressAndFinality (Wrongdoing)
open DDF.Foundations.AgencyChoiceAndIncentives (Agreement)
open DDF.CorruptionAndFormation.RedemptionHealingAndConsummation
  (Contact protection_cuts_exactly_hazardous_routes)

section Accounts

variable {P E : Type*}

/-- One compensable balance per offender, beneficiary and occurrence. Gross receipts
and the portions applied to outstanding balances are recorded in the same units. -/
structure Accounts (P E : Type*) where
  findings : Finset (Wrongdoing P E)
  acknowledged : Finset (Wrongdoing P E)
  custody : P → ℕ
  treasury : ℕ
  finesPaid : P → ℕ
  restitutionPaid : P → ℕ
  received : Wrongdoing P E → ℕ
  applied : Wrongdoing P E → ℕ
  owed : Wrongdoing P E → ℕ

/-- A completed personal transfer, with its observed endpoints checked against
the incident. Each delivery entry represents a distinct completed transfer. -/
structure RestitutionReceipt (w : Wrongdoing P E) where
  payer : P
  recipient : P
  amount : ℕ
  fromLiable : payer = w.offender
  toBeneficiary : recipient = w.victim
  distinct : payer ≠ recipient

theorem no_self_restitution {w : Wrongdoing P E} (same : w.offender = w.victim) :
    IsEmpty (RestitutionReceipt w) :=
  ⟨fun r => r.distinct (r.fromLiable.trans (same.trans r.toBeneficiary.symm))⟩

inductive Action (P E : Type*)
  | enterFinding (wrong : Wrongdoing P E)
  | acknowledge (wrong : Wrongdoing P E)
  | serveCustody (wrong : Wrongdoing P E) (days : ℕ)
  | payStateFine (wrong : Wrongdoing P E) (amount : ℕ)
  | deliverRestitution (claim : Wrongdoing P E) (receipt : RestitutionReceipt claim)
  | deliverSupport (claim : Wrongdoing P E) (amount : ℕ)

variable [DecidableEq P] [DecidableEq E]

/-- Gross delivery recognized for this claim. Personal attribution requires a
prior finding. Independent support can reach the beneficiary before adjudication. -/
def Action.credit (w : Wrongdoing P E) (findings : Finset (Wrongdoing P E)) : Action P E → ℕ
  | .deliverRestitution claim receipt => if w = claim ∧ claim ∈ findings then receipt.amount else 0
  | .deliverSupport claim amount => if w = claim then amount else 0
  | _ => 0

def Accounts.opening (balances : Wrongdoing P E → ℕ) : Accounts P E :=
  ⟨∅, ∅, fun _ => 0, 0, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, balances⟩

def Accounts.post (s : Accounts P E) (a : Action P E) : Accounts P E :=
  let t := match a with
    | .enterFinding w => {s with findings := insert w s.findings}
    | .acknowledge w => {s with acknowledged := insert w s.acknowledged}
    | .serveCustody w days =>
      {s with custody := Function.update s.custody w.offender (s.custody w.offender + days)}
    | .payStateFine w n =>
      {s with treasury := s.treasury + n,
              finesPaid := Function.update s.finesPaid w.offender (s.finesPaid w.offender + n)}
    | .deliverRestitution w r =>
      let paid := s.restitutionPaid r.payer + a.credit w s.findings
      {s with restitutionPaid := Function.update s.restitutionPaid r.payer paid}
    | .deliverSupport .. => s
  {t with received := fun w => s.received w + a.credit w s.findings,
          applied := fun w => s.applied w + min (s.owed w) (a.credit w s.findings),
          owed := fun w => s.owed w - a.credit w s.findings}

def Accounts.run (s : Accounts P E) (actions : List (Action P E)) : Accounts P E :=
  actions.foldl Accounts.post s

/-- A raw history can describe a sanction even if the proceeding lacked authority.
Authorization checks the finding for that incident at the time of each entry. -/
def Action.Authorized (s : Accounts P E) : Action P E → Prop
  | .acknowledge w | .serveCustody w _ | .payStateFine w _ | .deliverRestitution w _ =>
    w ∈ s.findings
  | .enterFinding _ | .deliverSupport .. => True

def AuthorizedHistory (s : Accounts P E) : List (Action P E) → Prop
  | [] => True
  | a :: rest => a.Authorized s ∧ AuthorizedHistory (s.post a) rest

theorem authorized_entry_at {s : Accounts P E} (before after : List (Action P E)) (a : Action P E)
    (authorized : AuthorizedHistory s (before ++ a :: after)) : a.Authorized (s.run before) := by
  induction before generalizing s with
  | nil => exact authorized.1
  | cons first rest ih => exact ih authorized.2

def delivered (w : Wrongdoing P E) (s : Accounts P E) : List (Action P E) → ℕ
  | [] => 0
  | a :: rest => a.credit w s.findings + delivered w (s.post a) rest

private theorem owed_after_post (s : Accounts P E) (a : Action P E) (w : Wrongdoing P E) :
    (s.post a).owed w = s.owed w - a.credit w s.findings := rfl

theorem balance_after_history (s : Accounts P E) (actions : List (Action P E)) (w : Wrongdoing P E) :
    (s.run actions).owed w = s.owed w - delivered w s actions := by
  induction actions generalizing s with
  | nil => simp [Accounts.run, delivered]
  | cons a rest ih =>
    change ((s.post a).run rest).owed w = s.owed w - (a.credit w s.findings + delivered w (s.post a) rest)
    rw [ih, owed_after_post, Nat.sub_sub]

/-- Even for overpayment, gross receipts count the whole recognized transfer and
applied credit counts exactly the debt retired by this history. -/
theorem gross_and_applied_after_history (s : Accounts P E) (actions : List (Action P E))
    (w : Wrongdoing P E) :
    (s.run actions).received w = s.received w + delivered w s actions ∧
    (s.run actions).applied w = s.applied w + min (s.owed w) (delivered w s actions) ∧
    s.owed w - (s.run actions).owed w = min (s.owed w) (delivered w s actions) := by
  induction actions generalizing s with
  | nil => simp [Accounts.run, delivered]
  | cons a rest ih =>
    obtain ⟨gross, applied, _⟩ := ih (s.post a)
    change ((s.post a).run rest).received w = _ ∧ ((s.post a).run rest).applied w = _ ∧
      s.owed w - ((s.post a).run rest).owed w = _
    rw [gross, applied, balance_after_history]
    simp only [delivered, Accounts.post]
    omega

/-- A positive receipt is witnessed at its actual position in the history. -/
theorem positive_delivery_iff_receipt (actions : List (Action P E)) (w : Wrongdoing P E)
    (s : Accounts P E) :
    0 < delivered w s actions ↔ ∃ before a after, actions = before ++ a :: after ∧
      0 < a.credit w (s.run before).findings := by
  induction actions generalizing s with
  | nil => simp [delivered]
  | cons a rest ih =>
    constructor
    · intro pos
      by_cases first : 0 < a.credit w s.findings
      · exact ⟨[], a, rest, rfl, first⟩
      · rw [delivered] at pos
        obtain ⟨before, entry, after, eq, receipt⟩ := (ih (s.post a)).mp (by omega)
        exact ⟨a :: before, entry, after, congrArg (List.cons a) eq, receipt⟩
    · rintro ⟨before, entry, after, eq, receipt⟩
      cases before with
      | nil =>
        cases eq
        exact Nat.add_pos_left receipt _
      | cons head tail =>
        obtain ⟨rfl, restEq⟩ := List.cons.inj eq
        have pos := (ih (s.post a)).mpr ⟨tail, entry, after, restEq, receipt⟩
        exact Nat.add_pos_right _ pos

theorem reduction_and_discharge (s : Accounts P E) (actions : List (Action P E)) (w : Wrongdoing P E)
    (unpaid : 0 < s.owed w) :
    ((s.run actions).owed w < s.owed w ↔ ∃ before a after, actions = before ++ a :: after ∧
      0 < a.credit w (s.run before).findings) ∧
    ((s.run actions).owed w = 0 ↔ s.owed w ≤ delivered w s actions) := by
  rw [balance_after_history, ← positive_delivery_iff_receipt]
  omega

theorem unpaid_without_victim_delivery (s : Accounts P E) (actions : List (Action P E))
    (w : Wrongdoing P E) (unpaid : 0 < s.owed w)
    (noReceipt : ∀ before a after, actions = before ++ a :: after → a.credit w (s.run before).findings = 0) :
    (s.run actions).owed w = s.owed w ∧ 0 < (s.run actions).owed w := by
  have none : ¬ 0 < delivered w s actions := by
    intro h
    obtain ⟨before, a, after, eq, pos⟩ := (positive_delivery_iff_receipt actions w s).mp h
    simp [noReceipt before a after eq] at pos
  rw [balance_after_history]
  omega

/-- Even a receipt for the same beneficiary cannot retire another incident's debt. -/
theorem restitution_is_claim_specific (s : Accounts P E) (w other : Wrongdoing P E)
    (r : RestitutionReceipt w) (different : other ≠ w) :
    (s.post (.deliverRestitution w r)).owed other = s.owed other ∧
    (w ∉ s.findings → (s.post (.deliverRestitution w r)).owed w = s.owed w) := by
  constructor
  · simp [Accounts.post, Action.credit, different]
  · intro missing
    simp [Accounts.post, Action.credit, missing]

theorem sanctions_can_leave_full_claim (w other : Wrongdoing P E) (apart : w ≠ other)
    (debt days fine aid : ℕ) (openClaim : 0 < debt) :
    let s : Accounts P E := Accounts.opening (fun claim => if claim = w then debt else 0)
    let actions := [Action.enterFinding w, .acknowledge w, .serveCustody w days,
      .payStateFine w fine, .deliverSupport other aid]
    let t := s.run actions
    AuthorizedHistory s actions ∧ w ∈ t.findings ∧ w ∈ t.acknowledged ∧
      t.custody w.offender = days ∧ t.treasury = fine ∧ t.finesPaid w.offender = fine ∧
      t.owed w = debt ∧ 0 < t.owed w := by
  simpa [AuthorizedHistory, Action.Authorized, Accounts.run, Accounts.post, Accounts.opening,
    Action.credit, apart] using openClaim

/-- Both sources contribute positive amounts. Only the liable payer's own
completed transfer appears on that payer's personal restitution record. -/
theorem support_completes_partial_restitution (w : Wrongdoing P E) (personal aid : ℕ)
    (needsSupport : 0 < aid) (distinct : w.offender ≠ w.victim) (contributes : 0 < personal) :
    let r : RestitutionReceipt w := ⟨w.offender, w.victim, personal, rfl, rfl, distinct⟩
    let s := (Accounts.opening (fun claim => if claim = w then personal + aid else 0)).post (.enterFinding w)
    let t := s.post (.deliverRestitution w r)
    let u := t.post (.deliverSupport w aid)
    0 < t.applied w ∧ t.owed w = aid ∧ 0 < t.owed w ∧ u.owed w = 0 ∧
      u.applied w = personal + aid ∧ u.restitutionPaid w.offender = personal ∧ u.treasury = 0 := by
  simp [Accounts.post, Accounts.opening, Action.credit, contributes, needsSupport]

end Accounts

section Mediation

inductive Hazard
  | coercion | violence | powerAsymmetry
  deriving DecidableEq

/-- Each assessment identifies the contact routes on which that ongoing
condition exposes the victim. The venue for a proposed meeting is assessed
independently of what either party signs. -/
abbrev RiskScreen := Hazard → Finset ℕ

def dangerousRoutes (r : RiskScreen) : Finset ℕ :=
  r .coercion ∪ r .violence ∪ r .powerAsymmetry

theorem dangerous_iff_flagged (r : RiskScreen) (venue : ℕ) :
    venue ∈ dangerousRoutes r ↔ ∃ cause, venue ∈ r cause := by
  simp only [dangerousRoutes, Finset.mem_union]
  constructor
  · rintro ((h | h) | h)
    · exact ⟨.coercion, h⟩
    · exact ⟨.violence, h⟩
    · exact ⟨.powerAsymmetry, h⟩
  · rintro ⟨cause, h⟩
    cases cause <;> tauto

inductive Attendance
  | protectedDistance | meeting
  deriving DecidableEq

/-- Both procedures close the same previously identified dangerous channels.
Convening then opens the designated venue to direct contact. -/
def Attendance.routes (a : Attendance) (b : Contact) (r : RiskScreen) (venue : ℕ) : Finset ℕ :=
  let baseline := (b.protect (dangerousRoutes r)).routes
  match a with
  | .protectedDistance => baseline
  | .meeting => insert venue baseline

def exposure (a : Attendance) (b : Contact) (r : RiskScreen) (venue : ℕ) : Finset ℕ :=
  (a.routes b r venue) ∩ dangerousRoutes r

/-- The increase in exposure can be measured from the routes actually opened. -/
theorem exposure_by_procedure (b : Contact) (r : RiskScreen) (venue : ℕ) :
    exposure .protectedDistance b r venue = ∅ ∧
    exposure .meeting b r venue = (if venue ∈ dangerousRoutes r then {venue} else ∅) := by
  have closed := (protection_cuts_exactly_hazardous_routes b (dangerousRoutes r)).1.1
  have empty := Finset.disjoint_iff_inter_eq_empty.mp closed
  refine ⟨empty, ?_⟩
  simp only [exposure, Attendance.routes, Finset.inter_insert, empty, Finset.insert_empty]

/-- A compulsory meeting at a flagged venue strictly increases the number of
dangerous routes open to the victim and fails the disjointness safety test. -/
theorem mandatory_meeting_violates_safety (b : Contact) (r : RiskScreen)
    (venue : ℕ) (cause : Hazard) (ongoing : venue ∈ r cause) :
    (exposure .protectedDistance b r venue).card < (exposure .meeting b r venue).card ∧
    ¬ Disjoint (Attendance.meeting.routes b r venue) (dangerousRoutes r) := by
  have hv := (dangerous_iff_flagged r venue).mpr ⟨cause, ongoing⟩
  obtain ⟨apart, together⟩ := exposure_by_procedure b r venue
  rw [ite_eq_left hv] at together
  refine ⟨by simp [apart, together], fun safe => ?_⟩
  have empty : exposure .meeting b r venue = ∅ := Finset.disjoint_iff_inter_eq_empty.mp safe
  simp [together] at empty

variable {P E Exit : Type*}

/-- A proposal fixes both parties, the proceeding and the particular venue. -/
structure Proposal (P E : Type*) where
  incident : Wrongdoing P E
  venue : ℕ
  distinct : incident.offender ≠ incident.victim
  deriving DecidableEq

/-- The signed record identifies the signer and the proposal covered by assent. -/
structure SignedAgreement (P E Exit : Type*) where
  signer : P
  proposal : Proposal P E
  agreement : Agreement (Proposal P E) Exit

def ConsentTo (party : P) (q : Proposal P E) (signed : SignedAgreement P E Exit) : Prop :=
  signed.signer = party ∧ signed.proposal = q ∧ q ∈ signed.agreement.material ∧
    q ∈ signed.agreement.disclosed ∧ signed.agreement.Free

/-- The two signatures may be submitted in either order. A case-wide bar for
ongoing abuse or coercion applies to every venue in the proceeding. -/
def MayConvene (a b : SignedAgreement P E Exit) (r : RiskScreen)
    (barred : Set (Wrongdoing P E)) (q : Proposal P E) : Prop :=
  ((ConsentTo q.incident.victim q a ∧ ConsentTo q.incident.offender q b) ∨
   (ConsentTo q.incident.victim q b ∧ ConsentTo q.incident.offender q a)) ∧
    q.incident ∉ barred ∧ q.venue ∉ dangerousRoutes r

noncomputable def screened (a b : SignedAgreement P E Exit) (r : RiskScreen)
    (barred : Set (Wrongdoing P E)) (q : Proposal P E) : Attendance := by
  classical
  exact if MayConvene a b r barred q then .meeting else .protectedDistance

/-- The decision is independent of signature order and excludes assessed hazards. -/
theorem screened_spec (a b : SignedAgreement P E Exit) (contact : Contact) (r : RiskScreen)
    (barred : Set (Wrongdoing P E)) (q : Proposal P E) :
    (screened a b r barred q = .meeting ↔ MayConvene a b r barred q) ∧
    screened a b r barred q = screened b a r barred q ∧
    exposure (screened a b r barred q) contact r q.venue = ∅ := by
  classical
  have swap : MayConvene b a r barred q ↔ MayConvene a b r barred q := by
    unfold MayConvene
    tauto
  obtain ⟨apart, together⟩ := exposure_by_procedure contact r q.venue
  by_cases h : MayConvene a b r barred q
  · simp [screened, swap, h, together, h.2.2]
  · simp [screened, swap, h, apart]

/-- Actual hazards may differ from assessed hazards. Coverage suffices for the
routes left open by the procedure to be disjoint from actual danger. -/
theorem screened_safe_of_coverage (a b : SignedAgreement P E Exit) (contact : Contact)
    (r : RiskScreen) (barred : Set (Wrongdoing P E)) (q : Proposal P E) (actualDanger : Finset ℕ)
    (covered : actualDanger ⊆ dangerousRoutes r) :
    Disjoint ((screened a b r barred q).routes contact r q.venue) actualDanger := by
  have safe := (screened_spec a b contact r barred q).2.2
  exact (Finset.disjoint_iff_inter_eq_empty.mpr safe).mono_right covered

theorem case_bar_blocks_every_venue (q : Proposal P E) (barred : Set (Wrongdoing P E))
    (ongoing : q.incident ∈ barred) (a b : SignedAgreement P E Exit) (r : RiskScreen) (venue : ℕ) :
    screened a b r barred {q with venue} = .protectedDistance := by
  simp [screened, MayConvene, ongoing]

theorem reprisal_blocks_both_orders (threatened other : SignedAgreement P E Exit) (exit : Exit)
    (offered : exit ∈ threatened.agreement.exits) (reprisal : exit ∈ threatened.agreement.reprisals)
    (r : RiskScreen) (barred : Set (Wrongdoing P E)) (q : Proposal P E) :
    screened threatened other r barred q = .protectedDistance ∧
    screened other threatened r barred q = .protectedDistance := by
  have fails := Agreement.not_free_of_reprisal offered reprisal
  simp [screened, MayConvene, ConsentTo, fails]

def terms (signer : P) (q : Proposal P E) (assent : Bool) : SignedAgreement P E Unit where
  signer := signer
  proposal := q
  agreement := {
    facts := {q}, disclosed := {q}, material := {q}, understood := True,
    assented := assent = true, exits := Set.univ, usable := Set.univ, reprisals := ∅ }

private theorem terms_free_iff (signer : P) (q : Proposal P E) (assent : Bool) :
    (terms signer q assent).agreement.Free ↔ assent = true := by
  exact ⟨fun h => h.assent, fun h =>
    ⟨h, trivial, fun _ hx => hx, fun _ hx => hx.1, ⟨(), trivial, trivial⟩, by simp [terms]⟩⟩

private theorem consent_to_terms (signer party : P) (signed proposed : Proposal P E) (assent : Bool) :
    ConsentTo party proposed (terms signer signed assent) ↔
      signer = party ∧ signed = proposed ∧ assent = true := by
  simp only [ConsentTo, terms_free_iff]
  change (_ ∧ _ ∧ proposed ∈ ({signed} : Set _) ∧ proposed ∈ ({signed} : Set _) ∧ _) ↔ _
  simp [eq_comm (a := proposed) (b := signed), terms]

/-- A change of venue requires fresh assent from each signer, even with a clear
screen and no case-wide bar. Fresh signatures do authorize the second venue. -/
theorem changed_venue_requires_fresh_assent (q : Proposal P E) (venue : ℕ) (changed : venue ≠ q.venue) :
    let next := {q with venue}
    let v := terms q.incident.victim q true
    let o := terms q.incident.offender q true
    let v' := terms q.incident.victim next true
    let o' := terms q.incident.offender next true
    let clear : RiskScreen := fun _ => ∅
    screened v o clear ∅ q = .meeting ∧ screened v o clear ∅ next = .protectedDistance ∧
      screened v' o clear ∅ next = .protectedDistance ∧ screened v o' clear ∅ next = .protectedDistance ∧
      screened v' o' clear ∅ next = .meeting := by
  have different : q ≠ {q with venue} := fun h => changed (congrArg Proposal.venue h).symm
  simp [screened, MayConvene, consent_to_terms, different, dangerousRoutes]

/-- At the clear venue both parties' assent is decisive. Even freshly signed
terms for the flagged venue cannot override its hazard. -/
theorem consent_profiles_and_hazard_veto (q : Proposal P E) (v o : Bool) (cause : Hazard) (b : Contact) :
    let clear := {q with venue := 0}
    let flagged := {q with venue := 1}
    ∃ r : RiskScreen,
      (screened (terms q.incident.victim clear v) (terms q.incident.offender clear o)
        r ∅ clear = .meeting ↔ v = true ∧ o = true) ∧
      (∀ h, 1 ∈ r h ↔ h = cause) ∧
      screened (terms q.incident.victim flagged true) (terms q.incident.offender flagged true)
        r ∅ flagged = .protectedDistance ∧
      (exposure .protectedDistance b r 1).card < (exposure .meeting b r 1).card := by
  let r : RiskScreen := fun h => if h = cause then {1} else ∅
  have clear : 0 ∉ dangerousRoutes r := by
    rw [dangerous_iff_flagged]
    rintro ⟨h, hh⟩
    by_cases eq : h = cause <;> simp [r, eq] at hh
  have flagged : 1 ∈ r cause := by simp [r]
  have danger := (dangerous_iff_flagged r 1).mpr ⟨cause, flagged⟩
  refine ⟨r, (screened_spec _ _ b r ∅ _).1.trans ?_, ?_, ?_,
    (mandatory_meeting_violates_safety b r 1 cause flagged).1⟩
  · simp [MayConvene, consent_to_terms, clear, q.distinct]
  · intro h
    by_cases eq : h = cause <;> simp [r, eq]
  · simp [screened, MayConvene, danger]

end Mediation

section Protection

variable {P E : Type*}

inductive SevereAct
  | violentAssault | sexualAssault
  deriving DecidableEq

inductive Finding
  | severe (act : SevereAct)
  | coercive
  deriving DecidableEq

abbrev IncidentFile (P E : Type*) := Finset (Wrongdoing P E × Finding)

def Occurred (f : IncidentFile P E) (p v : P) (i : E) : Prop :=
  ∃ label, (⟨p, v, i⟩, label) ∈ f

/-- One severe act suffices even if other occurrences also appear in the file. -/
def SingleSevereAct (f : IncidentFile P E) (p v : P) : Prop :=
  ∃ i act, (⟨p, v, i⟩, Finding.severe act) ∈ f

def Repeated (f : IncidentFile P E) (p v : P) : Prop :=
  ∃ i j, i ≠ j ∧ Occurred f p v i ∧ Occurred f p v j

/-- The two findings concern distinct occurrences for the same ordered pair. -/
def CoercivePattern (f : IncidentFile P E) (p v : P) : Prop :=
  ∃ i j, i ≠ j ∧ (⟨p, v, i⟩, Finding.coercive) ∈ f ∧ (⟨p, v, j⟩, Finding.coercive) ∈ f

def Protects (f : IncidentFile P E) (p v : P) : Prop :=
  SingleSevereAct f p v ∨ CoercivePattern f p v

/-- Adding evidence preserves a protective finding and its original witnesses. -/
theorem protection_monotone {f g : IncidentFile P E} (more : f ⊆ g) (p v : P) :
    Protects f p v → Protects g p v := by
  rintro (⟨i, act, h⟩ | ⟨i, j, distinct, hi, hj⟩)
  · exact Or.inl ⟨i, act, more h⟩
  · exact Or.inr ⟨i, j, distinct, more hi, more hj⟩

/-- Even several labels on the same act cannot meet a repetition requirement.
Every policy with repetition as a necessary condition therefore misses this case. -/
theorem single_occurrence_defeats_repetition_gate (gate : IncidentFile P E → P → P → Prop)
    (requiresRepeat : ∀ f p v, gate f p v → Repeated f p v) (f : IncidentFile P E)
    (w : Wrongdoing P E) (act : SevereAct) (severe : (w, Finding.severe act) ∈ f)
    (onlyEvent : ∀ i, Occurred f w.offender w.victim i → i = w.event) :
    Protects f w.offender w.victim ∧ ¬ gate f w.offender w.victim := by
  refine ⟨Or.inl ⟨w.event, act, severe⟩, fun h => ?_⟩
  obtain ⟨i, j, ne, hi, hj⟩ := requiresRepeat _ _ _ h
  exact ne ((onlyEvent i hi).trans (onlyEvent j hj).symm)

variable [DecidableEq P] [DecidableEq E]

/-- For either assault classification the counterexample uses a single actual
incident, even when that incident is also recorded as coercive. -/
theorem isolated_assault_counterexample (w : Wrongdoing P E) (act : SevereAct) :
    let f : IncidentFile P E := {(w, .severe act), (w, .coercive)}
    Protects f w.offender w.victim ∧ ¬ Repeated f w.offender w.victim := by
  apply single_occurrence_defeats_repetition_gate Repeated (fun _ _ _ h => h) _ w act (by simp)
  rintro i ⟨label, h⟩
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h
  rcases h with h | h <;> exact congrArg Wrongdoing.event h.1

/-- The other ground is independently necessary. Two coercive occurrences
can warrant protection without either occurrence being classified as severe. -/
theorem pattern_without_severe_act (p v : P) (i j : E) (distinct : i ≠ j) :
    let f : IncidentFile P E := {(⟨p, v, i⟩, .coercive), (⟨p, v, j⟩, .coercive)}
    Protects f p v ∧ Repeated f p v ∧ ¬ SingleSevereAct f p v := by
  dsimp only
  refine ⟨Or.inr ⟨i, j, distinct, by simp, by simp⟩,
    ⟨i, j, distinct, ⟨.coercive, by simp⟩, ⟨.coercive, by simp⟩⟩, ?_⟩
  rintro ⟨k, act, h⟩
  simp at h

end Protection

/-- A fine equal to the debt leaves it outstanding until the fund delivers aid.
For this proceeding the protective finding grounds a case-wide bar, including
at a new venue for which both parties give fresh assent. -/
theorem support_at_protected_distance (b : Contact) :
    let w : Wrongdoing Bool ℕ := ⟨true, false, 0⟩
    let q : Proposal Bool ℕ := ⟨w, 1, by decide⟩
    let f : IncidentFile Bool ℕ := {(w, .severe .sexualAssault), (w, .coercive)}
    let barred := {incident | incident = w ∧ Protects f w.offender w.victim}
    let s := Accounts.opening (fun claim => if claim = w then 7 else 0)
    let sanctions := [Action.enterFinding w, .serveCustody w 3, .payStateFine w 7]
    let t := s.run sanctions
    let u := t.post (.deliverSupport w 7)
    ∃ r : RiskScreen, 1 ∈ r .violence ∧ Protects f w.offender w.victim ∧
      ¬ Repeated f w.offender w.victim ∧ AuthorizedHistory s sanctions ∧ w ∈ t.findings ∧
      t.treasury = 7 ∧ t.owed w = 7 ∧ u.owed w = 0 ∧ u.applied w = 7 ∧
      u.restitutionPaid w.offender = 0 ∧ w ∉ u.acknowledged ∧
      (∀ venue, let next := {q with venue}
        screened (terms w.victim next true) (terms w.offender next true) r barred next = .protectedDistance) ∧
      (exposure .protectedDistance b r 1).card < (exposure .meeting b r 1).card := by
  intro w q f barred s sanctions t u
  obtain ⟨r, _, flags, _, strict⟩ := consent_profiles_and_hazard_veto q true true .violence b
  obtain ⟨eligible, isolated⟩ := isolated_assault_counterexample w .sexualAssault
  refine ⟨r, (flags .violence).mpr rfl, eligible, isolated,
    by simp [s, sanctions, AuthorizedHistory, Action.Authorized, Accounts.opening, Accounts.post], by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, ?_, strict⟩
  intro venue
  exact case_bar_blocks_every_venue q barred ⟨rfl, eligible⟩ _ _ r venue

end DDF.LawAndEthics.RestorativeVsRetributiveJurisprudence
