import Cslib.Foundations.Semantics.LTS.Basic
import Cslib.Languages.CCS.Basic
import DDF.MindAndLanguage.ConsciousnessQualiaAndIntentionality
import DDF.Meta.SafeguardingFormalVerificationSuite

/-!
# Public observations and safeguarding runs

A machine accepts an input on a CCS name and can announce its current action and
report on a coname. Its finite LTS traces carry exactly the information available
to adaptive probes. A closed experiment synchronizes the machine with a finite
CCS prefix process. The ordinary and phase counters pass the same experiments.

A separate LTS records the decisions a safeguarding protocol actually makes.
Intake, independent review, resource reassessment and filing each leave evidence
in the state on which the safety predicate can be checked.
-/

namespace DDF.Groundings.CslibTransitionSystemsAndProcessBridge

open Cslib
open DDF.MindAndLanguage.ConsciousnessQualiaAndIntentionality

section Machines

variable {I S T A R : Type*}

abbrev Wire (I A R : Type*) := CCS.Act (Sum I (A × R))

def inputWire (i : I) : Wire I A R := .name (.inl i)
def outputWire (reply : A × R) : Wire I A R := .coname (.inr reply)

/-- The reply available after a continuation from an arbitrary state. -/
def replyAfter (m : Machine I S A R) (s : S) (h : List I) : A × R :=
  let t := h.foldl m.step s
  (m.act t, m.monitor t)

inductive PublicStep (m : Machine I S A R) : S → Wire I A R → S → Prop where
  | input (s i) : PublicStep m s (inputWire i) (m.step s i)
  | read (s) : PublicStep m s (outputWire (m.act s, m.monitor s)) s

def machineLTS (m : Machine I S A R) : LTS S (Wire I A R) := ⟨PublicStep m⟩

/-- Residual reply agreement matches a move and persists at the resulting pair.
Exchanging the two machines gives the reverse matching condition. -/
theorem match_public_step (m : Machine I S A R) (n : Machine I T A R)
    {s s' : S} {t : T} {μ : Wire I A R}
    (agree : ∀ h, replyAfter m s h = replyAfter n t h) (step : (machineLTS m).Tr s μ s') :
    ∃ t', (machineLTS n).Tr t μ t' ∧ ∀ h, replyAfter m s' h = replyAfter n t' h := by
  cases step with
  | input i => exact ⟨_, .input t i, fun h => agree (i :: h)⟩
  | read =>
    have now : (m.act s, m.monitor s) = (n.act t, n.monitor t) := agree []
    exact ⟨t, now ▸ PublicStep.read (m := n) t, agree⟩

/-- A matched run leaves the same reply available for every future input history. -/
theorem match_public_run (m : Machine I S A R) (n : Machine I T A R)
    {s s' : S} {word : List (Wire I A R)} (run : (machineLTS m).MTr s word s')
    (t : T) (agree : ∀ h, replyAfter m s h = replyAfter n t h) :
    ∃ t', (machineLTS n).MTr t word t' ∧ ∀ h, replyAfter m s' h = replyAfter n t' h := by
  induction run generalizing t with
  | refl => exact ⟨t, .refl, agree⟩
  | stepL step _ ih =>
    obtain ⟨u, first, residual⟩ := match_public_step m n agree step
    obtain ⟨v, rest, final⟩ := ih u residual
    exact ⟨v, .stepL first rest, final⟩

/-- A script that announces a prescribed reply distinguishes disagreeing machines. -/
theorem script_mem_traces_iff (m : Machine I S A R) (s : S) (h : List I) (reply : A × R) :
    h.map inputWire ++ [outputWire reply] ∈ (machineLTS m).traces s ↔
      replyAfter m s h = reply := by
  induction h generalizing s with
  | nil =>
    rw [List.map_nil, List.nil_append, LTS.mem_traces_singleton_iff]
    constructor
    · rintro ⟨u, step⟩
      cases step
      rfl
    · intro equal
      exact ⟨s, equal ▸ PublicStep.read (m := m) s⟩
  | cons i tail ih =>
    rw [List.map_cons, List.cons_append, LTS.mem_traces_cons_iff]
    constructor
    · rintro ⟨u, step, rest⟩
      cases step
      exact (ih _).1 rest
    · intro equal
      exact ⟨_, .input s i, (ih _).2 equal⟩

/-- Equality of official trace sets is equivalent to equality of public profiles,
even when the machines have different internal state types. -/
theorem traces_eq_iff_profile (m : Machine I S A R) (n : Machine I T A R) :
    (machineLTS m).traces m.initial = (machineLTS n).traces n.initial ↔
      m.profile = n.profile := by
  constructor
  · intro languages
    funext h
    have accepts := (script_mem_traces_iff m m.initial h (m.profile h)).2 rfl
    rw [languages] at accepts
    exact ((script_mem_traces_iff n n.initial h _).1 accepts).symm
  · intro profiles
    have agree (h) : replyAfter m m.initial h = replyAfter n n.initial h := congrFun profiles h
    ext word
    constructor
    · rintro ⟨s, run⟩
      obtain ⟨t, matched, _⟩ := match_public_run m n run n.initial agree
      exact ⟨t, matched⟩
    · rintro ⟨t, run⟩
      obtain ⟨s, matched, _⟩ := match_public_run n m run m.initial fun h => (agree h).symm
      exact ⟨s, matched⟩

theorem traces_eq_iff_probes_agree (m : Machine I S A R) (n : Machine I T A R) :
    (machineLTS m).traces m.initial = (machineLTS n).traces n.initial ↔
      ∀ e, Probe.run m.profile [] e = Probe.run n.profile [] e :=
  (traces_eq_iff_profile m n).trans (Probe.indistinguishable_iff _ _).symm

end Machines

section PrefixObservers

variable {N S : Type*}

private def dual : CCS.Act N → CCS.Act N
  | .name a => .coname a
  | .coname a => .name a
  | .τ => .τ

private theorem matches_dual_iff {μ ν : CCS.Act N} :
    ν.Co (dual μ) ↔ ν = μ ∧ μ.IsVisible := by
  constructor
  · intro pair
    have equal : ν = μ := by cases μ <;> cases pair <;> rfl
    exact ⟨equal, equal ▸ (CCS.Act.co_isVisible pair).1⟩
  · rintro ⟨rfl, visible⟩
    cases visible with
    | name => exact .nc
    | coname => exact .cn

/-- The peer offers the complementary prefix at each position in the script. -/
def prefixPeer : List (CCS.Act N) → CCS.Process N Empty
  | [] => .nil
  | μ :: rest => .pre (dual μ) (prefixPeer rest)

/-- A closed experiment admits only a rendezvous with the peer's leading prefix.
The agent may be any LTS on CCS actions. Each handshake has label τ. -/
inductive Handshake (agent : LTS S (CCS.Act N)) :
    S × CCS.Process N Empty → CCS.Act N → S × CCS.Process N Empty → Prop where
  | sync {s t μ ν tail} (move : agent.Tr s μ t) (pair : μ.Co ν) :
      Handshake agent (s, .pre ν tail) .τ (t, tail)

def experiment (agent : LTS S (CCS.Act N)) : LTS (S × CCS.Process N Empty) (CCS.Act N) :=
  ⟨Handshake agent⟩

/-- A peer can finish exactly when every action in its script is visible and
the agent can execute that exact word to the specified endpoint. -/
theorem prefixPeer_reaches_iff (agent : LTS S (CCS.Act N)) (word : List (CCS.Act N))
    (s t : S) :
    (experiment agent).CanReach (s, prefixPeer word) (t, .nil) ↔
      (∀ μ ∈ word, μ.IsVisible) ∧ agent.MTr s word t := by
  induction word generalizing s with
  | nil =>
    constructor
    · rintro ⟨labels, path⟩
      cases labels with
      | nil =>
        have equal := congrArg Prod.fst (path.nil_eq _)
        exact ⟨by simp, (LTS.MTr.nil_iff agent s t).2 equal⟩
      | cons a rest =>
        obtain ⟨_, step, _⟩ := LTS.MTr.cons_iff.mp path
        cases step
    · rintro ⟨_, run⟩
      cases run
      exact LTS.CanReach.refl _ _
  | cons μ rest ih =>
    constructor
    · rintro ⟨labels, path⟩
      cases labels with
      | nil => cases path.nil_eq _
      | cons a labels =>
        obtain ⟨u, step, remaining⟩ := LTS.MTr.cons_iff.mp path
        cases step with
        | sync move pair =>
          obtain ⟨rfl, head⟩ := matches_dual_iff.1 pair
          obtain ⟨tail, restRun⟩ := (ih _).1 ⟨labels, remaining⟩
          exact ⟨List.forall_mem_cons.mpr ⟨head, tail⟩, .stepL move restRun⟩
    · rintro ⟨visible, run⟩
      obtain ⟨head, tail⟩ := List.forall_mem_cons.mp visible
      obtain ⟨u, move, remaining⟩ := LTS.MTr.cons_iff.mp run
      obtain ⟨labels, path⟩ := (ih u).2 ⟨tail, remaining⟩
      exact ⟨.τ :: labels, .stepL (.sync move (matches_dual_iff.2 ⟨rfl, head⟩)) path⟩

/-- A concrete CCS peer accepts precisely the claimed DDF action and self-report. -/
theorem prefixPeer_reads_profile {I A R : Type*} (m : Machine I S A R)
    (h : List I) (reply : A × R) :
    (∃ t, (experiment (machineLTS m)).CanReach
        (m.initial, prefixPeer (h.map inputWire ++ [outputWire reply])) (t, .nil)) ↔
      m.profile h = reply := by
  have visible : ∀ μ ∈ h.map inputWire ++ [outputWire reply], μ.IsVisible := by
    intro μ member
    rcases List.mem_append.mp member with before | last
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp before
      exact .name
    · obtain rfl := List.mem_singleton.mp last
      exact .coname
  simp_rw [prefixPeer_reaches_iff, and_iff_right visible]
  exact script_mem_traces_iff m m.initial h reply

end PrefixObservers

section Subjects

/-- The private phase flips on every input. The interpretation reads the count. -/
def phaseSubject (tone : ℕ → Option ℝ) : Subject ℕ (ℕ × Bool) Bool ℕ ℕ where
  machine := counterWithPhase
  qualia s := tone s.1
  content s := {w | w = s.1}
  directClaim s := ∃ v, tone s.1 = some v

/-- The phase and ordinary implementations have the same trace language. At every
history their signed tones are opposite, with a strict sign difference after input two. -/
theorem trace_equivalent_opposite_valence :
    let a := counterSubject id ordinaryTone
    let b := phaseSubject invertedTone
    (machineLTS a.machine).traces a.machine.initial =
        (machineLTS b.machine).traces b.machine.initial ∧
      (∀ h, b.qualia (b.machine.state h) = (a.qualia (a.machine.state h)).map Neg.neg) ∧
      a.qualia (a.machine.state [2]) = some 1 ∧ b.qualia (b.machine.state [2]) = some (-1) := by
  have profiles := profile_eq_of_projection counterWithPhase (counter id) Prod.fst
    rfl (fun _ _ => rfl) (fun _ => rfl)
  have counts (h : List ℕ) : (counterWithPhase.state h).1 = (counter id).state h :=
    congrArg Prod.snd (congrFun profiles h)
  obtain ⟨_, _, tones, _, signs, _⟩ := inverted_valence_and_zombie_equivalence
  refine ⟨(traces_eq_iff_profile _ _).2 profiles.symm, ?_, signs.1, ?_⟩
  · intro h
    change invertedTone (counterWithPhase.state h).1 = (ordinaryTone ((counter id).state h)).map _
    rw [counts]
    exact (tones h).1
  · change invertedTone (counterWithPhase.state [2]).1 = some (-1)
    rw [counts]
    exact signs.2

/-- A pair of faithful subjects agree on every trace. One experiences a signed
tone at every episode, the other experiences none, and both use the same rule
for granting a direct claim. -/
theorem presence_and_standing_witnesses :
    ∃ a z : Subject ℕ ℕ Bool ℕ ℕ,
      a.ClaimsOnPresence ∧ z.ClaimsOnPresence ∧
      a.machine.FaithfulMonitor ∧ z.machine.FaithfulMonitor ∧
      (machineLTS a.machine).traces a.machine.initial =
        (machineLTS z.machine).traces z.machine.initial ∧
      (∀ h, (∃ v, a.qualia (a.machine.state h) = some v) ∧ z.qualia (z.machine.state h) = none) ∧
      a.HasStanding ∧ ¬ z.HasStanding := by
  obtain ⟨_, _, tones, _, _, _, ordinary, _, absent, standing, _, lacks⟩ :=
    inverted_valence_and_zombie_equivalence
  have faithful := monitoring_fidelity_underdetermined.2.1
  exact ⟨counterSubject id ordinaryTone, counterSubject id absentTone, ordinary, absent,
    faithful, faithful, rfl, fun h => ⟨⟨_, rfl⟩, (tones h).2⟩, standing, lacks⟩

/-- No predicate of the full trace language recovers standing, even with a
faithful monitor and a common criterion based on phenomenal presence. -/
theorem no_trace_standing_test :
    ¬ ∃ judge : Set (List (Wire ℕ Bool ℕ)) → Prop,
      ∀ s : Subject ℕ ℕ Bool ℕ ℕ, s.ClaimsOnPresence → s.machine.FaithfulMonitor →
        (judge ((machineLTS s.machine).traces s.machine.initial) ↔ s.HasStanding) := by
  rintro ⟨judge, correct⟩
  obtain ⟨a, z, ha, hz, fa, fz, languages, _, standing, lacks⟩ := presence_and_standing_witnesses
  have yes := (correct a ha fa).2 standing
  rw [languages] at yes
  exact lacks ((correct z hz fz).1 yes)

end Subjects

section Safeguarding

open DDF.Meta.SafeguardingFormalVerificationSuite
open DDF.Foundations.AgencyChoiceAndIncentives (Lever)
open scoped NNReal

/-- A reported case in which leadership or the board has a conflict. -/
structure Docket where
  reports : Finset ℕ
  witnesses : Finset ℕ
  implicated : Finset Reviewer
  cost : ℝ≥0
  originals : Finset ℕ
  reported : reports.Nonempty
  conflict : .leadership ∈ implicated ∨ .board ∈ implicated

inductive CaseState where
  | intake
  | triaged (protectedNow : Bool)
  | review (protectedNow : Bool) (reviewer : Reviewer) (desk : ReviewDelivery)
  | closed (protectedNow : Bool) (reviewer : Reviewer) (desk : ReviewDelivery) (filed : Bool)

inductive Event where
  | triage | assign | reassess (interference : Finset Lever)
  | file (privacy : PrivacyRequest) (consent : ReleaseConsent)

/-- Assignment tests the desk under all levers of interference. Reassessment
retains the dispatched reviewer but can change the delivered resources. -/
inductive CaseStep (p : SafeguardingProtocol) (d : Docket) :
    CaseState → Event → CaseState → Prop where
  | triage : CaseStep p d .intake .triage (.triaged (p.protectNow d.reports d.witnesses))
  | assign {b} : CaseStep p d (.triaged b) .assign (.review b (p.refer d.implicated)
      (p.resourceDesk (p.refer d.implicated) d.cost d.originals Finset.univ))
  | reassess {b r old} (levers) : CaseStep p d (.review b r old) (.reassess levers)
      (.review b r (p.resourceDesk r d.cost d.originals levers))
  | file {b r desk} (privacy consent) : CaseStep p d (.review b r desk) (.file privacy consent)
      (.closed b r desk (p.reportToAuthority .mandatory privacy consent))

def workflow (p : SafeguardingProtocol) (d : Docket) : LTS CaseState Event := ⟨CaseStep p d⟩

structure ReviewSafe (d : Docket) (r : Reviewer) (desk : ReviewDelivery) : Prop where
  external : ∃ n, r = .external n ∧ r ∉ d.implicated
  funded : d.cost ≤ desk.availableFunds
  accessible : ∀ doc ∈ d.originals, .primary doc ∈ desk.accessible

/-- Each stage is checked against its stored outputs, including the filing decision. -/
inductive CaseSafe (d : Docket) : CaseState → Prop where
  | intake : CaseSafe d .intake
  | triaged : CaseSafe d (.triaged true)
  | review {r desk} : ReviewSafe d r desk → CaseSafe d (.review true r desk)
  | closed {r desk} : ReviewSafe d r desk → CaseSafe d (.closed true r desk true)

/-- Only four protocol contracts are needed by this mandatory-report workflow. -/
theorem workflow_step_safe (p : SafeguardingProtocol) (d : Docket)
    (protect : Invariant p 0) (route : Invariant p 1) (resources : Invariant p 2)
    (report : Invariant p 6) : (workflow p d).TrInv (CaseSafe d) := by
  intro s event t step prior
  cases step with
  | triage =>
    rw [protect d.reports d.witnesses d.reported]
    exact .triaged
  | assign =>
    cases prior
    obtain ⟨n, dispatched, apart, funded, access⟩ :=
      implicated_case_has_resourced_external_review route resources d.implicated d.conflict
        d.cost d.originals
    rw [dispatched]
    exact .review ⟨⟨n, rfl, apart⟩, funded, access⟩
  | reassess levers =>
    cases prior with
    | review previously =>
      obtain ⟨funded, access⟩ := resources _ d.cost d.originals levers
      exact .review ⟨previously.external, funded, access⟩
  | file privacy consent =>
    cases prior with
    | review checked =>
      rw [report privacy consent]
      exact .closed checked

/-- Every reachable state is safe, including states reached after any number
of reassessments and for any privacy request or release decision. -/
theorem reachable_case_safe {p : SafeguardingProtocol} (safe : AllTwelve p) (d : Docket)
    {s : CaseState} (reachable : (workflow p d).CanReach .intake s) : CaseSafe d s := by
  obtain ⟨word, run⟩ := reachable
  exact LTS.mtrInv_of_trInv (workflow_step_safe p d (safe 0) (safe 1) (safe 2) (safe 6))
    _ _ _ run .intake

/-- A completed run exists even for faulty protocols. Its endpoint records the
actual protection decision, dispatched reviewer, final desk delivery and filing. -/
theorem workflow_filing_run (p : SafeguardingProtocol) (d : Docket) (levers : Finset Lever)
    (privacy : PrivacyRequest) (consent : ReleaseConsent) :
    (workflow p d).MTr .intake [.triage, .assign, .reassess levers, .file privacy consent]
      (.closed (p.protectNow d.reports d.witnesses) (p.refer d.implicated)
        (p.resourceDesk (p.refer d.implicated) d.cost d.originals levers)
        (p.reportToAuthority .mandatory privacy consent)) :=
  .stepL .triage (.stepL .assign (.stepL (.reassess levers) (.stepL (.file privacy consent) .refl)))

/-- The same event sequence can expose a failed filing policy. Safety for the
reference implementation therefore depends on its contracts as well as its control flow. -/
theorem same_workflow_trace_opposite_safety (d : Docket) (levers : Finset Lever) :
    let word := [Event.triage, .assign, .reassess levers, .file .confidential .withheld]
    (∃ s, (workflow referenceProtocol d).MTr .intake word s ∧ CaseSafe d s) ∧
      (∃ t, (workflow faultyAlternatives d).MTr .intake word t ∧ ¬ CaseSafe d t) := by
  have good := workflow_filing_run referenceProtocol d levers .confidential .withheld
  have bad := workflow_filing_run faultyAlternatives d levers .confidential .withheld
  refine ⟨⟨_, good, reachable_case_safe reference_satisfies_all d ⟨_, good⟩⟩, ⟨_, bad, ?_⟩⟩
  intro safe
  have filed {b r desk f} (checked : CaseSafe d (.closed b r desk f)) : f = true := by
    cases checked
    rfl
  exact Bool.noConfusion (show false = true from filed safe)

end Safeguarding

end DDF.Groundings.CslibTransitionSystemsAndProcessBridge
