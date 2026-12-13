import DDF.Meta.SafeguardingFormalVerificationSuite
import DDF.Reality.InstitutionsPowerAndAccountability

/-!
# Accountable governance under crisis escalation

One execution follows one case. A fresh disclosure or board conflict reopens
intake and invalidates the prior handoff. Receipt and acceptance are events
supplied by the external services. Bounds count accepted protocol events.
-/

namespace DDF.DeepReality.FormalGovernanceProtocolVerification

open DDF.Meta.SafeguardingFormalVerificationSuite
  (Reviewer LegalDuty ComplaintStatus freshReviewer reference_satisfies_all)

structure Panel where
  adjudicator : Reviewer
  custodian : Reviewer
  deriving DecidableEq

def Outside : Reviewer → Bool
  | .external _ => true
  | _ => false

def Panel.Clean (p : Panel) (barred : Finset Reviewer) : Prop :=
  p.adjudicator ∉ barred ∧ p.custodian ∉ barred ∧ p.adjudicator ≠ p.custodian

def Panel.External (p : Panel) : Prop :=
  Outside p.adjudicator = true ∧ Outside p.custodian = true

instance (p : Panel) (b : Finset Reviewer) : Decidable (p.Clean b) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))
instance (p : Panel) : Decidable p.External := inferInstanceAs (Decidable (_ ∧ _))

private def chooseOutside (b : Finset Reviewer) : Reviewer := freshReviewer (insert .board b)

private theorem chooseOutside_spec (b : Finset Reviewer) :
    Outside (chooseOutside b) = true ∧ chooseOutside b ∉ b := by
  obtain ⟨n, assigned, free⟩ := reference_satisfies_all 1 (insert Reviewer.board b)
    (Or.inr (Finset.mem_insert_self ..))
  change chooseOutside b = .external n at assigned
  exact ⟨assigned ▸ rfl, fun h => free (Finset.mem_insert_of_mem (assigned ▸ h))⟩

/-- Allocate custody after choosing the judge, excluding that judge from custody. -/
def outsidePanel (b : Finset Reviewer) : Panel :=
  let judge := chooseOutside b
  ⟨judge, chooseOutside (insert judge b)⟩

theorem outsidePanel_spec (b : Finset Reviewer) :
    (outsidePanel b).Clean b ∧ (outsidePanel b).External := by
  obtain ⟨judgeOutside, judgeFree⟩ := chooseOutside_spec b
  obtain ⟨clerkOutside, clerkFree⟩ := chooseOutside_spec (insert (chooseOutside b) b)
  rw [Finset.mem_insert, not_or] at clerkFree
  exact ⟨⟨judgeFree, clerkFree.2, Ne.symm clerkFree.1⟩, judgeOutside, clerkOutside⟩

inductive Lane
  | ordinary | mediation | awaitingReport | awaitingHandoff | independent
  deriving DecidableEq

inductive Verdict
  | unresolved | substantiated | falseAccusation
  deriving DecidableEq

/-- An inconclusive record and an affirmative finding of deliberate fabrication
produce distinct dispositions. The evidence classification is a hearing input. -/
inductive Evidence
  | inconclusive | abuseEstablished | fabricationEstablished
  deriving DecidableEq

def Evidence.verdict : Evidence → Verdict
  | .inconclusive => .unresolved
  | .abuseEstablished => .substantiated
  | .fabricationEstablished => .falseAccusation

inductive Party
  | complainant | respondent
  deriving DecidableEq

inductive Hearing
  | pendingNotice | notified (complainantOffered respondentOffered : Bool)
  | heard | decided (result : Verdict)
  deriving DecidableEq

def Hearing.verdict : Hearing → Option Verdict
  | .decided v => some v
  | _ => none

structure Docket where
  implicated : Finset Reviewer := ∅
  priorJudges : Finset Reviewer := ∅
  panel : Option Panel := some ⟨.leadership, .board⟩
  lane : Lane := .ordinary
  credible : Bool := false
  restricted : Bool := false
  reportRequired : Bool := false
  receipt : Option ℕ := none
  deriving DecidableEq

def Docket.barred (d : Docket) := d.implicated ∪ d.priorJudges

def Docket.Crisis (d : Docket) : Prop := d.credible = true ∨ Reviewer.board ∈ d.implicated

def Docket.FiledIfDue (d : Docket) : Prop := d.reportRequired = true → ∃ id, d.receipt = some id

/-- Intake is atomic. Recusal, suspension of ordinary routing, and any interim
restriction take effect before either external service responds. -/
def Docket.reopen (d : Docket) (named : Finset Reviewer) (abuse due : Bool) : Docket :=
  { d with
    implicated := d.implicated ∪ named
    panel := none
    lane := if d.reportRequired || due then .awaitingReport else .awaitingHandoff
    credible := d.credible || abuse
    restricted := d.restricted || abuse
    reportRequired := d.reportRequired || due
    receipt := none }

structure GovState where
  docket : Docket := {}
  hearing : Hearing := .pendingNotice
  participation : ComplaintStatus := .active
  corroborated : Bool := false
  approved : Bool := false
  deriving DecidableEq

def initial : GovState := {}

inductive Event
  | mediate
  | disclose (named : Finset Reviewer) (duty : LegalDuty)
  | boardConflict (alsoNamed : Finset Reviewer)
  | protect | corroborate | approve | withdraw
  | externalReceipt (id : ℕ)
  | acceptHandoff (p : Panel)
  | serveNotice | offerResponse (party : Party) | closeHearing
  | issue (evidence : Evidence) | appeal
  deriving DecidableEq

/-- A rejected request has no successor. A receipt identifies an external
filing. Acceptance records the screened panel taking charge of this docket. -/
def step (s : GovState) (e : Event) : Option GovState :=
  let d := s.docket
  match e with
  | .mediate =>
    if d.lane = .ordinary then some { s with docket.lane := .mediation } else none
  | .disclose named duty =>
    some { s with docket := d.reopen named true (decide (duty = .mandatory)), hearing := .pendingNotice }
  | .boardConflict named =>
    some { s with docket := d.reopen (insert .board named) false false, hearing := .pendingNotice }
  | .protect => some { s with docket.restricted := true }
  | .corroborate => some { s with corroborated := true }
  | .approve => some { s with approved := true }
  | .withdraw => some { s with participation := .withdrawn }
  | .externalReceipt id =>
    if d.lane = .awaitingReport then
      some { s with docket := { d with receipt := some id, lane := .awaitingHandoff } }
    else none
  | .acceptHandoff p =>
    if d.lane = .awaitingHandoff ∧ p.Clean d.barred ∧ p.External then
      some { s with docket := { d with panel := some p, lane := .independent } }
    else none
  | .serveNotice =>
    if d.lane = .independent ∧ s.hearing = .pendingNotice then
      some { s with hearing := .notified false false } else none
  | .offerResponse party =>
    match s.hearing with
    | .notified a b => some { s with hearing := match party with
      | .complainant => .notified true b
      | .respondent => .notified a true }
    | _ => none
  | .closeHearing =>
    if s.hearing = .notified true true then some { s with hearing := .heard } else none
  | .issue evidence =>
    if s.hearing = .heard then some { s with hearing := .decided evidence.verdict } else none
  | .appeal =>
    match s.hearing, d.panel with
    | .decided _, some p =>
      if d.lane = .independent then
        some { s with
          hearing := .pendingNotice
          docket := { d with
            panel := none
            priorJudges := insert p.adjudicator d.priorJudges
            lane := .awaitingHandoff } }
      else none
    | _, _ => none

/-- A step-indexed execution records the exact sequence of accepted events. -/
inductive Trace : GovState → List Event → GovState → Prop
  | nil (s) : Trace s [] s
  | cons {s t u e es} : step s e = some t → Trace t es u → Trace s (e :: es) u

def Reachable (s : GovState) : Prop := ∃ events, Trace initial events s

theorem Trace.append {s t u xs ys} (a : Trace s xs t) (b : Trace t ys u) :
    Trace s (xs ++ ys) u := by
  induction a with
  | nil => exact b
  | cons h _ ih => exact .cons h (ih b)

theorem Reachable.next {s t e} (r : Reachable s) (h : step s e = some t) : Reachable t := by
  obtain ⟨xs, path⟩ := r
  exact ⟨xs ++ [e], path.append (.cons h (.nil _))⟩

def Docket.Routing (d : Docket) : Prop :=
  match d.lane with
  | .ordinary | .mediation => ¬ d.Crisis
  | .awaitingReport => True
  | .awaitingHandoff => d.FiledIfDue
  | .independent => d.FiledIfDue ∧ ∃ p, d.panel = some p ∧ p.External

structure Docket.Safe (d : Docket) : Prop where
  slots : ∀ p, d.panel = some p → p.Clean d.barred
  protection : d.credible = true → d.restricted = true
  routing : d.Routing

private theorem reopen_safe {d : Docket} (h : d.Safe) (named : Finset Reviewer) (abuse due : Bool) :
    (d.reopen named abuse due).Safe := by
  constructor
  · simp [Docket.reopen]
  · simp only [Docket.reopen, Bool.or_eq_true]
    exact Or.imp (fun hc => h.protection hc) id
  · cases hd : (d.reportRequired || due) <;> simp [Docket.Routing, Docket.reopen, hd, Docket.FiledIfDue]

theorem step_preserves_docket {s t e} (safe : s.docket.Safe) (move : step s e = some t) :
    t.docket.Safe := by
  cases e with
  | disclose | boardConflict =>
    simp only [step, Option.some.injEq] at move
    subst t
    apply reopen_safe safe
  | mediate =>
    simp only [step, Option.ite_none_right_eq_some, Option.some.injEq] at move
    obtain ⟨lane, rfl⟩ := move
    exact ⟨safe.slots, safe.protection, by simpa [Docket.Routing, Docket.Crisis, lane] using safe.routing⟩
  | protect =>
    obtain rfl := Option.some.inj move
    exact ⟨safe.slots, fun _ => rfl, by
      have hr := safe.routing
      cases hl : s.docket.lane <;>
        simp only [Docket.Routing, Docket.Crisis, Docket.FiledIfDue, hl] at hr ⊢ <;> exact hr⟩
  | externalReceipt id =>
    simp only [step, Option.ite_none_right_eq_some, Option.some.injEq] at move
    obtain ⟨_, rfl⟩ := move
    exact ⟨safe.slots, safe.protection, fun _ => ⟨id, rfl⟩⟩
  | acceptHandoff p =>
    simp only [step, Option.ite_none_right_eq_some, Option.some.injEq] at move
    obtain ⟨⟨lane, clean, outside⟩, rfl⟩ := move
    refine ⟨fun q eq => (Option.some.inj eq) ▸ clean, safe.protection, ?_⟩
    exact ⟨by simpa [Docket.Routing, lane, Docket.FiledIfDue] using safe.routing, p, rfl, outside⟩
  | appeal =>
    simp only [step] at move
    split at move <;> try contradiction
    split at move <;> try contradiction
    obtain rfl := Option.some.inj move
    rename_i lane
    refine ⟨by simp, safe.protection, ?_⟩
    have routing := safe.routing
    simp only [Docket.Routing, lane] at routing
    exact routing.1
  | approve | corroborate | withdraw | serveNotice | closeHearing | issue | offerResponse =>
    simp only [step] at move
    repeat' split at move
    all_goals first | contradiction | obtain rfl := Option.some.inj move; exact safe

/-- These local edge contracts hold even before restricting to reachable states. -/
structure SafetyInvariant (s : GovState) : Prop extends s.docket.Safe where
  emergency : ∃ t, step s .protect = some t ∧ t.docket.restricted = true
  disclosure : ∀ named duty, ∃ t, step s (.disclose named duty) = some t ∧
    t.docket.credible = true ∧ t.docket.restricted = true ∧ t.docket.lane ≠ .mediation
  withdrawal : ∃ t, step s .withdraw = some t ∧ t.participation = .withdrawn ∧
    t.hearing.verdict = s.hearing.verdict

private theorem invariant_of_safe {s : GovState} (h : s.docket.Safe) : SafetyInvariant s where
  toSafe := h
  emergency := ⟨_, rfl, rfl⟩
  disclosure := by
    intro named duty
    refine ⟨_, rfl, by simp [Docket.reopen], by simp [Docket.reopen], ?_⟩
    dsimp only [Docket.reopen]
    split <;> decide
  withdrawal := ⟨_, rfl, rfl, rfl⟩

theorem initial_invariant : SafetyInvariant initial := by
  apply invariant_of_safe
  constructor
  · intro p eq
    obtain rfl := Option.some.inj eq
    decide
  · decide
  · change ¬ (false = true ∨ Reviewer.board ∈ (∅ : Finset Reviewer))
    decide

theorem invariant_step {s t e} (h : SafetyInvariant s) (move : step s e = some t) :
    SafetyInvariant t := invariant_of_safe (step_preserves_docket h.toSafe move)

theorem Trace.preserves {s t es} (path : Trace s es t) (h : SafetyInvariant s) :
    SafetyInvariant t := by
  induction path with
  | nil => exact h
  | cons move _ ih => exact ih (invariant_step h move)

theorem reachable_safe {s} (r : Reachable s) : SafetyInvariant s := by
  obtain ⟨_, path⟩ := r
  exact path.preserves initial_invariant

theorem safe_at_every_length (n : ℕ) {es : List Event} {s} (_length : es.length = n)
    (path : Trace initial es s) : SafetyInvariant s := path.preserves initial_invariant

theorem implicated_holds_neither_slot {s p} (r : Reachable s) (assigned : s.docket.panel = some p)
    {officer} (named : officer ∈ s.docket.implicated) :
    officer ≠ p.adjudicator ∧ officer ≠ p.custodian := by
  obtain ⟨judge, clerk, _⟩ := (reachable_safe r).slots p assigned
  have barred : officer ∈ s.docket.barred := Finset.mem_union_left _ named
  exact ⟨fun eq => judge (eq ▸ barred), fun eq => clerk (eq ▸ barred)⟩

theorem crisis_excludes_mediation {s} (r : Reachable s) (crisis : s.docket.Crisis) :
    s.docket.lane ≠ .mediation ∧ step s .mediate = none := by
  have routing := (reachable_safe r).routing
  cases lane : s.docket.lane <;> simp_all [Docket.Routing, step]

theorem withdrawal_never_creates_false_verdict {s t} (move : step s .withdraw = some t) :
    t.hearing.verdict = some .falseAccusation ↔ s.hearing.verdict = some .falseAccusation := by
  obtain rfl := Option.some.inj move
  rfl

theorem hearing_requires_both_offers {s t} (move : step s .closeHearing = some t) :
    s.hearing = .notified true true := by
  simp only [step, Option.ite_none_right_eq_some] at move
  exact move.1

theorem issue_requires_hearing_and_fabrication {s t evidence}
    (move : step s (.issue evidence) = some t) (falseFinding : t.hearing.verdict = some .falseAccusation) :
    s.hearing = .heard ∧ evidence = .fabricationEstablished := by
  simp only [step, Option.ite_none_right_eq_some, Option.some.injEq] at move
  obtain ⟨heard, rfl⟩ := move
  exact ⟨heard, by cases evidence <;> simp_all [Hearing.verdict, Evidence.verdict]⟩

/-- The destination includes a filing receipt whenever required and both named,
screened external officeholders. -/
def Verified (s : GovState) : Prop :=
  s.docket.lane = .independent ∧ s.docket.FiledIfDue ∧
    ∃ p, s.docket.panel = some p ∧ p.Clean s.docket.barred ∧ p.External

theorem verified_of_independent {s : GovState} (safe : s.docket.Safe)
    (lane : s.docket.lane = .independent) : Verified s := by
  have routing := safe.routing
  simp only [Docket.Routing, lane] at routing
  obtain ⟨filed, p, assigned, outside⟩ := routing
  exact ⟨lane, filed, p, assigned, safe.slots p assigned, outside⟩

private theorem handoff_path {s : GovState} (safe : s.docket.Safe)
    (lane : s.docket.lane = .awaitingHandoff) :
    ∃ t, Trace s [.acceptHandoff (outsidePanel s.docket.barred)] t ∧ Verified t := by
  let p := outsidePanel s.docket.barred
  obtain ⟨clean, outside⟩ := outsidePanel_spec s.docket.barred
  let t := { s with docket := { s.docket with lane := .independent, panel := some p } }
  have move : step s (.acceptHandoff p) = some t := by simp [step, lane, p, clean, outside, t]
  exact ⟨t, .cons move (.nil _), verified_of_independent (step_preserves_docket safe move) rfl⟩

/-- A receipt identifier is arbitrary. The path bound is independent of the
number of disclosures, conflicted reviewers, appeals and withdrawals. -/
theorem bounded_escalation {s : GovState} (safe : s.docket.Safe) (crisis : s.docket.Crisis)
    (receiptId : ℕ) : ∃ es t, es.length ≤ 2 ∧ Trace s es t ∧ Verified t := by
  have routing := safe.routing
  cases lane : s.docket.lane with
  | ordinary | mediation => simp_all [Docket.Routing]
  | awaitingReport =>
    let t := { s with docket := { s.docket with receipt := some receiptId, lane := .awaitingHandoff } }
    have move : step s (.externalReceipt receiptId) = some t := by simp [step, lane, t]
    obtain ⟨u, path, ready⟩ := handoff_path (step_preserves_docket safe move) (by rfl)
    exact ⟨[.externalReceipt receiptId, .acceptHandoff (outsidePanel t.docket.barred)],
      u, Nat.le_refl 2, .cons move path, ready⟩
  | awaitingHandoff =>
    obtain ⟨t, path, ready⟩ := handoff_path safe lane
    exact ⟨[.acceptHandoff (outsidePanel s.docket.barred)], t, Nat.le_succ 1, path, ready⟩
  | independent => exact ⟨[], s, by decide, .nil _, verified_of_independent safe lane⟩

theorem reachable_crisis_has_exit {s} (r : Reachable s) (crisis : s.docket.Crisis)
    (receiptId : ℕ) : ∃ es t, es.length ≤ 2 ∧ Trace s es t ∧ Reachable t ∧ Verified t := by
  obtain ⟨es, t, bound, path, ready⟩ := bounded_escalation (reachable_safe r).toSafe crisis receiptId
  obtain ⟨xs, before⟩ := r
  exact ⟨es, t, bound, path, ⟨xs ++ es, before.append path⟩, ready⟩

private theorem receipt_or_still_unfiled {s t e} (move : step s e = some t)
    (due : s.docket.reportRequired = true) (unfiled : s.docket.receipt = none) :
    (∃ id, e = .externalReceipt id) ∨ (t.docket.reportRequired = true ∧ t.docket.receipt = none) := by
  cases e with
  | externalReceipt id => exact Or.inl ⟨id, rfl⟩
  | _ =>
    right
    simp only [step] at move
    repeat' split at move
    all_goals first
      | contradiction
      | obtain rfl := Option.some.inj move
        exact ⟨due, unfiled⟩
      | obtain rfl := Option.some.inj move
        exact ⟨by simp [Docket.reopen, due], rfl⟩

/-- Every successful continuation with an outstanding duty contains an actual
receipt event, even across repeated disclosures, conflicts and withdrawals. -/
theorem mandatory_receipt_in_trace {s t es} (path : Trace s es t) :
    s.docket.reportRequired = true → s.docket.receipt = none →
    Verified t → ∃ id, Event.externalReceipt id ∈ es := by
  induction path with
  | nil =>
    intro due unfiled ready
    obtain ⟨id, filed⟩ := ready.2.1 due
    simp [unfiled] at filed
  | cons move _ ih =>
    intro due unfiled ready
    rcases receipt_or_still_unfiled move due unfiled with ⟨id, rfl⟩ | ⟨stillDue, pending⟩
    · exact ⟨id, List.mem_cons_self⟩
    · obtain ⟨id, later⟩ := ih stillDue pending ready
      exact ⟨id, List.mem_cons_of_mem _ later⟩

/-- Receipt and handoff are separate events. The upper bound is sharp at every
reachable crisis with an outstanding mandatory filing. -/
theorem two_steps_necessary {s t es} (path : Trace s es t) (due : s.docket.reportRequired = true)
    (unfiled : s.docket.receipt = none) (ready : Verified t) : 2 ≤ es.length := by
  obtain ⟨id, member⟩ := mandatory_receipt_in_trace path due unfiled ready
  cases es with
  | nil => cases member
  | cons e rest =>
    cases rest with
    | cons => simp
    | nil =>
      obtain rfl := List.mem_singleton.mp member
      cases path with
      | cons move tail =>
        cases tail
        simp only [step, Option.ite_none_right_eq_some, Option.some.injEq] at move
        obtain ⟨_, rfl⟩ := move
        exact False.elim (Lane.noConfusion ready.1)

/-- Credibility and named conflicts persist across intake revisions and appeal. -/
theorem step_preserves_history {s t e} (move : step s e = some t) :
    (s.docket.credible = true → t.docket.credible = true) ∧
    s.docket.implicated ⊆ t.docket.implicated := by
  cases e <;> simp only [step] at move
  all_goals repeat' split at move
  all_goals first
    | contradiction
    | obtain rfl := Option.some.inj move
      exact ⟨id, Finset.Subset.rfl⟩
    | obtain rfl := Option.some.inj move
      exact ⟨fun hc => by simp [Docket.reopen, hc], Finset.subset_union_left⟩

theorem Trace.keeps_history {s t es} (path : Trace s es t) :
    (s.docket.credible = true → t.docket.credible = true) ∧
    s.docket.implicated ⊆ t.docket.implicated := by
  induction path with
  | nil => exact ⟨id, Finset.Subset.rfl⟩
  | cons move _ ih =>
    obtain ⟨credible, named⟩ := step_preserves_history move
    exact ⟨ih.1 ∘ credible, named.trans ih.2⟩

theorem no_mediation_after_disclosure {s t u named duty es} (r : Reachable s)
    (intake : step s (.disclose named duty) = some t) (later : Trace t es u) :
    u.docket.lane ≠ .mediation ∧ step u .mediate = none := by
  obtain ⟨x, opened, credible, _⟩ := (reachable_safe r).disclosure named duty
  obtain rfl := Option.some.inj (opened.symm.trans intake)
  obtain ⟨xs, before⟩ := r
  exact crisis_excludes_mediation ⟨xs ++ _, before.append (.cons intake later)⟩
    (Or.inl (later.keeps_history.1 credible))

/-- A verifier for concrete logs. Failure identifies a log containing a rejected
event. Soundness and completeness relate its result to the inductive semantics. -/
def run (s : GovState) : List Event → Option GovState
  | [] => some s
  | e :: es => (step s e).bind fun t => run t es

theorem run_iff_trace {s t : GovState} {es : List Event} : run s es = some t ↔ Trace s es t := by
  induction es generalizing s with
  | nil =>
    constructor
    · intro h
      obtain rfl := Option.some.inj h
      exact .nil _
    · rintro ⟨⟩
      rfl
  | cons e es ih =>
    constructor
    · intro h
      cases move : step s e with
      | none => simp [run, move] at h
      | some u => exact .cons move (ih.mp (by simpa [run, move] using h))
    · intro path
      cases path with
      | cons move rest => simpa [run, move] using ih.mpr rest

private def firstPanel : Panel := ⟨.external 1, .external 2⟩
private def appealPanel : Panel := ⟨.external 3, .external 4⟩

private def throughAppeal : List Event :=
  [.mediate, .disclose {.leadership} .mandatory, .boardConflict {.external 0},
   .withdraw, .externalReceipt 37, .acceptHandoff firstPanel, .serveNotice,
   .offerResponse .respondent, .offerResponse .complainant, .closeHearing,
   .issue .inconclusive, .appeal]

/-- An appealed case retains the receipt and protection. The old judge cannot
return as custodian. A new panel can hear the matter while participation is paused. -/
theorem appeal_execution :
    run initial (throughAppeal ++ [.acceptHandoff ⟨.external 3, .external 1⟩]) = none ∧
    (run initial (throughAppeal ++ [.acceptHandoff appealPanel, .serveNotice,
      .offerResponse .complainant, .offerResponse .respondent, .closeHearing,
      .issue .abuseEstablished])).map (fun s =>
        (s.docket.panel, s.docket.receipt, s.docket.restricted, s.participation, s.hearing)) =
      some (some appealPanel, some 37, true, .withdrawn, .decided .substantiated) := by
  decide

/-- An outside title alone fails to establish independence. A judge or a
custodian can be named, including in a disclosure received after appointment. -/
theorem external_title_countermodel (p : Panel) (external : p.External) :
    p.External ∧ ¬ p.Clean {p.adjudicator} ∧ ¬ p.Clean {p.custodian} := by
  exact ⟨external, fun h => h.1 (Finset.mem_singleton_self _),
    fun h => h.2.1 (Finset.mem_singleton_self _)⟩

/-- A policy requiring prior corroboration or approval would withhold protection
at a reachable intake where this protocol immediately restricts access. -/
theorem prior_gate_countermodel :
    ∃ s t, Reachable s ∧ (s.corroborated || s.approved) = false ∧
      step s (.disclose {.board} .mandatory) = some t ∧
      t.docket.restricted = true ∧ t.docket.lane = .awaitingReport :=
  ⟨initial, _, ⟨[], .nil _⟩, rfl, rfl, rfl, rfl⟩

/-- Replacing the disposition with a false accusation upon withdrawal corrupts
even the initial unresolved record. The accepted event preserves that record. -/
theorem withdrawal_overwrite_countermodel :
    ∃ s t, Reachable s ∧ step s .withdraw = some t ∧ t.hearing.verdict = none ∧
      t.hearing.verdict ≠ some .falseAccusation :=
  ⟨initial, _, ⟨[], .nil _⟩, rfl, rfl, by decide⟩

/-- Available progress and forced progress differ. A participant can remain
withdrawn for arbitrarily many accepted events while a receipt is outstanding. -/
theorem escalation_can_be_postponed (n : ℕ) :
    ∃ s, Reachable s ∧ s.docket.Crisis ∧ ¬ Verified s ∧ Trace s (List.replicate n .withdraw) s := by
  let d := initial.docket.reopen {.board} true true
  let s : GovState := { initial with docket := d, participation := .withdrawn }
  have reached : Reachable s := ⟨[.disclose {.board} .mandatory, .withdraw],
    .cons rfl (.cons rfl (.nil _))⟩
  refine ⟨s, reached, Or.inl rfl, fun h => Lane.noConfusion h.1, ?_⟩
  induction n with
  | zero => exact .nil _
  | succ n ih => rw [List.replicate_succ]; exact .cons rfl ih

end DDF.DeepReality.FormalGovernanceProtocolVerification
