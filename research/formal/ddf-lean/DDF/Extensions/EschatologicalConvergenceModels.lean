import DDF.Foundations.DynamicalSystemsAndControl
import DDF.Reality.JusticeRedressAndFinality
import Mathlib.Data.Finset.Lattice.Fold

/-!
# Finite arrival, persuasion, cessation, and persistent bifurcation

A target has an entrance time and may also have an absorption law. A deadline
binds every subsequent observation of every member of a specified population.
The deterministic theory computes its least possible value from entrance times.
A branching example tests the scope of natural-valued certificates.

The population model runs a countdown for each individual. Its observable record
distinguishes an affirmative response, a persistent refusal, and the disappearance
of the capacity to respond. Time zero is the initial observation, and a response
at time `d` takes effect at time `d + 1`.
-/

namespace DDF.Extensions.EschatologicalConvergenceModels

open Filter Function
open scoped Topology
open DDF.Reality.JusticeRedressAndFinality

section Arrival

variable {X P : Type*} {f : X → X} {A : Set X} {x : X}

/-- Some finite iterate enters the target. -/
def Hits (f : X → X) (A : Set X) (x : X) : Prop := ∃ n : ℕ, f^[n] x ∈ A

/-- Edges point from the successor back to its unresolved predecessor, as
required by well-founded induction. Transitions out of the target are ignored. -/
def UnresolvedStep (f : X → X) (A : Set X) (y x : X) : Prop := x ∉ A ∧ y = f x

noncomputable def firstHit (h : Hits f A x) : ℕ := by
  classical
  exact Nat.find h

theorem firstHit_spec (h : Hits f A x) :
    f^[firstHit h] x ∈ A ∧ ∀ n, f^[n] x ∈ A → firstHit h ≤ n := by
  classical
  exact ⟨Nat.find_spec h, fun _ => Nat.find_min' h⟩

theorem firstHit_zero_iff (h : Hits f A x) : firstHit h = 0 ↔ x ∈ A := by
  constructor
  · intro e
    simpa [e] using (firstHit_spec h).1
  · intro hx
    exact Nat.eq_zero_of_le_zero ((firstHit_spec h).2 0 hx)

/-- Before entry the least remaining time falls by exactly one step. -/
theorem firstHit_step (h : Hits f A x) (next : Hits f A (f x)) (outside : x ∉ A) :
    firstHit h = firstHit next + 1 := by
  have upper := (firstHit_spec h).2 (firstHit next + 1) ((firstHit_spec next).1)
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (fun e => outside ((firstHit_zero_iff h).1 e))
  have hit := (firstHit_spec h).1
  rw [hk, iterate_succ_apply] at hit
  have lower := (firstHit_spec next).2 k hit
  omega

/-- Accessibility is the local certificate, so states outside the chosen basin
need no termination assumption. -/
theorem accessible_iff_hits : Acc (UnresolvedStep f A) x ↔ Hits f A x := by
  constructor
  · intro acc
    induction acc with
    | intro x _ ih =>
      by_cases hx : x ∈ A
      · exact ⟨0, hx⟩
      · obtain ⟨n, hn⟩ := ih (f x) ⟨hx, rfl⟩
        exact ⟨n + 1, hn⟩
  · rintro ⟨n, hit⟩
    induction n generalizing x with
    | zero => exact .intro _ (fun _ edge => (edge.1 hit).elim)
    | succ n ih =>
      exact .intro _ (fun _ ⟨_, e⟩ => e ▸ ih (x := f x) hit)

/-- In deterministic discrete time, finite entry from every state is equivalent
to well-founded descent along unresolved transitions. -/
theorem wellFounded_iff_hits :
    WellFounded (UnresolvedStep f A) ↔ ∀ x, Hits f A x :=
  ⟨fun wf x => accessible_iff_hits.mp (wf.apply x),
    fun hits => ⟨fun x => accessible_iff_hits.mpr (hits x)⟩⟩

/-- Every strictly decreasing natural certificate bounds the actual first entry.
The first-entry clock itself attains the bound at every state. -/
theorem firstHit_le_rank (rank : X → ℕ) (drops : ∀ x, x ∉ A → rank (f x) < rank x) :
    ∀ x, ∃ h : Hits f A x, firstHit h ≤ rank x := by
  have wf : WellFounded (UnresolvedStep f A) :=
    Subrelation.wf (fun {_ _} ⟨hx, e⟩ => e ▸ drops _ hx) (measure rank).wf
  have hits := wellFounded_iff_hits.mp wf
  intro x
  refine ⟨hits x, ?_⟩
  induction x using wf.induction with
  | h x ih =>
    by_cases hx : x ∈ A
    · rw [(firstHit_zero_iff _).2 hx]
      exact Nat.zero_le _
    · have bound := ih (f x) ⟨hx, rfl⟩
      rw [firstHit_step _ (hits (f x)) hx]
      exact Nat.succ_le_of_lt (lt_of_le_of_lt bound (drops x hx))

/-- An inclusive common deadline for the population with initial states `start`. -/
def Deadline (f : X → X) (A : Set X) (start : P → X) (N : ℕ) : Prop :=
  ∀ p t, N ≤ t → f^[t] (start p) ∈ A

theorem mem_iterate_iff_firstHit_le (closed : Set.MapsTo f A A) (h : Hits f A x) (t : ℕ) :
    f^[t] x ∈ A ↔ firstHit h ≤ t := by
  refine ⟨(firstHit_spec h).2 t, fun ht => ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht
  rw [Nat.add_comm, iterate_add_apply]
  exact closed.iterate k (firstHit_spec h).1

theorem deadline_iff_firstHit_bounded (closed : Set.MapsTo f A A) (start : P → X)
    (hits : ∀ p, Hits f A (start p)) (N : ℕ) :
    Deadline f A start N ↔ ∀ p, firstHit (hits p) ≤ N := by
  refine ⟨fun h p => (firstHit_spec _).2 N (h p N le_rfl), fun bound p t ht => ?_⟩
  exact (mem_iterate_iff_firstHit_le closed (hits p) t).2 ((bound p).trans ht)

/-- The maximum of individual entrance times is the sharp deadline, including
the empty population, whose least deadline is zero. -/
theorem finite_deadline_exact [Fintype P] (closed : Set.MapsTo f A A) (start : P → X)
    (hits : ∀ p, Hits f A (start p)) (N : ℕ) :
    Deadline f A start N ↔ Finset.univ.sup (fun p => firstHit (hits p)) ≤ N := by
  rw [deadline_iff_firstHit_bounded closed start hits, Finset.sup_le_iff]
  simp

/-- Two alternating states enter the same singleton within one tick, but every
proposed deadline has a population member outside at that very tick. -/
theorem alternating_entry_without_absorption :
    (∀ b : Bool, ∃ t ≤ 1, Bool.not^[t] b = true) ∧
    (∀ t, ∃ b : Bool, Bool.not^[t] b = false) ∧
    ¬ ∃ N, Deadline Bool.not {true} id N := by
  have onto : Surjective Bool.not := fun b => ⟨!b, Bool.not_not b⟩
  refine ⟨?_, fun t => onto.iterate t false, ?_⟩
  · intro b
    cases b
    · exact ⟨1, le_rfl, rfl⟩
    · exact ⟨0, by decide, rfl⟩
  · rintro ⟨N, h⟩
    obtain ⟨b, hb⟩ := onto.iterate N false
    have impossible : Bool.not^[N] b = true := h b N le_rfl
    simp [hb] at impossible

/-- A weak natural rank can stay positive forever, even with an absorbing,
inhabited target and with zero rank exactly on the target. -/
theorem weak_rank_can_stall :
    let f := fun x : ℕ => min x 1
    (∀ x, f x ≤ x) ∧ f 2 < 2 ∧ f 0 = 0 ∧ ¬ Hits f {0} 1 := by
  refine ⟨fun _ => min_le_left _ _, by decide, rfl, ?_⟩
  rintro ⟨n, h⟩
  have fixed := iterate_fixed (f := fun x : ℕ => min x 1) (x := 1) (by decide) n
  exact Nat.one_ne_zero (fixed.symm.trans h)

/-- The half-life map has a fixed zero target. A positive orbit strictly
decreases to zero without a finite entrance, so strict real descent alone
cannot certify well-founded persuasion. -/
theorem halving_without_entry :
    let f := fun x : ℝ => (1 / 2 : ℝ) * x
    f 0 = 0 ∧ StrictAnti (fun n : ℕ => f^[n] 1) ∧
      Tendsto (fun n : ℕ => f^[n] 1) atTop (𝓝 0) ∧
      (∀ n : ℕ, 0 < f^[n] 1) ∧ ¬ WellFounded (UnresolvedStep f {0}) := by
  let f := fun x : ℝ => (1 / 2 : ℝ) * x
  have orbit (n : ℕ) : f^[n] 1 = (1 / 2 : ℝ) ^ n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [iterate_succ_apply']
      change 1 / 2 * f^[n] 1 = _
      rw [ih, pow_succ, mul_comm]
  have pos (n : ℕ) : 0 < f^[n] 1 := by rw [orbit]; positivity
  refine ⟨by norm_num [f], strictAnti_nat_of_succ_lt (fun n => ?_), ?_, pos, ?_⟩
  · rw [orbit, orbit, pow_succ]
    exact mul_lt_of_lt_one_right (by positivity) (by norm_num)
  · change Tendsto (fun n : ℕ => f^[n] 1) atTop (𝓝 0)
    simp only [orbit]
    exact DDF.Foundations.DynamicalSystemsAndControl.tendsto_reliability_zero
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
  · intro wf
    obtain ⟨n, hn⟩ := wellFounded_iff_hits.mp wf 1
    exact (pos n).ne' hn

end Arrival

section Branching

variable {X : Type*} {R : X → X → Prop}

/-- A finite path, indexed by its start, exact number of transitions, and finish.
The relation uses the same orientation as `UnresolvedStep`. -/
inductive Walk (R : X → X → Prop) : X → ℕ → X → Prop
  | stop (x) : Walk R x 0 x
  | step {x y z n} : R y x → Walk R y n z → Walk R x (n + 1) z

def BoundedFrom (R : X → X → Prop) (x : X) : Prop :=
  ∃ B : ℕ, ∀ n y, Walk R x n y → n ≤ B

theorem rank_bounds_walk (rank : X → ℕ) (drop : ∀ ⦃y x⦄, R y x → rank y < rank x)
    {x y n} (path : Walk R x n y) : n + rank y ≤ rank x := by
  induction path with
  | stop => simp
  | step edge _ ih =>
    have h := drop edge
    omega

/-- Finite branching upgrades well-foundedness to a uniform path-length bound
at each fixed start. The bound can still vary across the population. -/
theorem boundedFrom_of_finite_branching (wf : WellFounded R)
    (finite : ∀ x, {y | R y x}.Finite) (x : X) : BoundedFrom R x := by
  classical
  induction x using wf.induction with
  | h x ih =>
    let _ := (finite x).fintype
    let bound (y : {y // R y x}) := (ih y.val y.property).choose
    refine ⟨Finset.univ.sup bound + 1, fun n z path => ?_⟩
    cases path with
    | stop => exact Nat.zero_le _
    | @step _ y _ k edge rest =>
      let child : {y // R y x} := ⟨y, edge⟩
      have below : k ≤ bound child := (ih y edge).choose_spec k z rest
      exact Nat.succ_le_succ (below.trans (Finset.le_sup (Finset.mem_univ child)))

inductive Dialogue
  | offer
  | remaining (rounds : ℕ)

/-- At a single offer an agent may choose any finite number of remaining rounds. -/
inductive ReplyStep : Dialogue → Dialogue → Prop
  | choose (n) : ReplyStep (.remaining n) .offer
  | count (n) : ReplyStep (.remaining n) (.remaining (n + 1))

theorem replyStep_wellFounded : WellFounded ReplyStep := by
  have accessible (n : ℕ) : Acc ReplyStep (.remaining n) := by
    induction n with
    | zero => exact .intro _ (fun _ edge => by cases edge)
    | succ n ih => exact .intro _ (fun _ edge => by cases edge; exact ih)
  constructor
  intro x
  cases x with
  | remaining n => exact accessible n
  | offer => exact .intro _ (fun _ edge => by cases edge; apply accessible)

/-- Every positive duration is realized from the very same offer to the same
terminal state. No natural rank can decrease along every permitted reply. -/
theorem unbounded_wellFounded_offer :
    (∀ n, Walk ReplyStep .offer (n + 1) (.remaining 0)) ∧
    ¬ BoundedFrom ReplyStep .offer ∧
    ¬ ∃ r : Dialogue → ℕ, ∀ ⦃y x⦄, ReplyStep y x → r y < r x := by
  have countdown (n : ℕ) : Walk ReplyStep (.remaining n) n (.remaining 0) := by
    induction n with
    | zero => exact .stop _
    | succ n ih => exact .step (.count n) ih
  have path (n : ℕ) := Walk.step (.choose n) (countdown n)
  refine ⟨path, ?_, ?_⟩
  · rintro ⟨B, bounds⟩
    exact (Nat.not_succ_le_self B) (bounds _ _ (path B))
  · rintro ⟨r, drop⟩
    have impossible := rank_bounds_walk r drop (path (r .offer))
    omega

end Branching

section Population

variable {P : Type*}

/-- Waiting and committed refusal have different transition rules despite
presenting the same unresolved observation. Absence is represented by `none`. -/
inductive Position (P : Type*)
  | waiting (person : P) (remaining : ℕ)
  | joined (person : P)
  | refusing (person : P)

def endpoint (p : P) : PersonalState → Option (Position P)
  | .communion => some (.joined p)
  | .excluded => some (.refusing p)
  | .ceased => none

/-- One clock tick. The policy is consulted only at the last waiting state. -/
def routeStep (outcome : P → PersonalState) : Option (Position P) → Option (Position P)
  | some (.waiting p (n + 1)) => some (.waiting p n)
  | some (.waiting p 0) => endpoint p (outcome p)
  | s => s

def observe : Option (Position P) → PersonalState
  | some (.joined _) => .communion
  | none => .ceased
  | _ => .excluded

/-- The exact microstate at every tick, including the last opportunity to reply. -/
theorem route_orbit (outcome : P → PersonalState) (p : P) (d t : ℕ) :
    (routeStep outcome)^[t] (some (.waiting p d)) =
      if t ≤ d then some (.waiting p (d - t)) else endpoint p (outcome p) := by
  induction t generalizing d with
  | zero => simp
  | succ t ih =>
    rw [iterate_succ_apply]
    cases d with
    | zero =>
      have fixed : routeStep outcome (endpoint p (outcome p)) = endpoint p (outcome p) := by
        cases outcome p <;> rfl
      simpa [routeStep] using iterate_fixed fixed t
    | succ d => simpa only [routeStep, Nat.succ_le_succ_iff, Nat.succ_sub_succ_eq_sub] using ih d

def starts (delay : P → ℕ) (p : P) : Option (Position P) := some (.waiting p (delay p))

def joinedSet (P : Type*) : Set (Option (Position P)) := {s | observe s = .communion}

theorem route_observation (outcome : P → PersonalState) (delay : P → ℕ) (p : P) (t : ℕ) :
    observe ((routeStep outcome)^[t] (starts delay p)) =
      if t ≤ delay p then .excluded else outcome p := by
  rw [starts, route_orbit]
  split
  · rfl
  · cases outcome p <;> rfl

/-- Each accepting agent's personal clock is exact even in a population whose
other members may never enter the target. -/
theorem route_firstHit (outcome : P → PersonalState) (delay : P → ℕ) (p : P) :
    (Hits (routeStep outcome) (joinedSet P) (starts delay p) ↔ outcome p = .communion) ∧
      ∀ h : Hits (routeStep outcome) (joinedSet P) (starts delay p), firstHit h = delay p + 1 := by
  have atTime (t : ℕ) : (routeStep outcome)^[t] (starts delay p) ∈ joinedSet P ↔
      outcome p = .communion ∧ delay p < t := by
    change observe _ = .communion ↔ _
    rw [route_observation]
    by_cases early : t ≤ delay p <;> simp [early, Nat.lt_of_not_ge, Nat.not_lt_of_ge]
  refine ⟨⟨fun ⟨n, hn⟩ => ((atTime n).1 hn).1,
    fun hp => ⟨delay p + 1, (atTime _).2 ⟨hp, Nat.lt_succ_self _⟩⟩⟩, fun h => ?_⟩
  obtain ⟨dest, late⟩ := (atTime _).1 (firstHit_spec h).1
  exact le_antisymm ((firstHit_spec h).2 _ ((atTime _).2 ⟨dest, Nat.lt_succ_self _⟩)) late

/-- A common deadline requires both the correct destination and enough ticks
for every last reply to take effect. Both conditions are sufficient. -/
theorem route_deadline_iff (outcome : P → PersonalState) (delay : P → ℕ) (N : ℕ) :
    Deadline (routeStep outcome) (joinedSet P) (starts delay) N ↔
      ∀ p, outcome p = .communion ∧ delay p < N := by
  constructor
  · intro h p
    have atN : observe ((routeStep outcome)^[N] (starts delay p)) = .communion := h p N le_rfl
    rw [route_observation] at atN
    split at atN
    · contradiction
    · exact ⟨atN, by omega⟩
  · intro h p t ht
    change observe _ = .communion
    have late : ¬ t ≤ delay p := by have := (h p).2; omega
    simp [route_observation, late, (h p).1]

/-- An infinite population can share an exact finite deadline. All agents wait
through tick `d` and the whole population enters together one tick later. -/
theorem common_delay_exact (d N : ℕ) :
    Deadline (routeStep fun _ : ℕ => .communion) (joinedSet ℕ)
      (starts fun _ => d) N ↔ d + 1 ≤ N := by
  rw [route_deadline_iff]
  exact ⟨fun h => (h 0).2, fun h _ => ⟨rfl, h⟩⟩

private def answer : PersonalState → PersonalResponse
  | .communion => .freelyAcceptsInvitation
  | .excluded => .freelyDeclines
  | .ceased => .unrecorded

/-- A dated decision record with a single response opportunity and an open
decision window. The transition formula is certified by `route_observation`. -/
def decisionRecord (s : PersonalState) (d : ℕ) : MoralHistory where
  state t := if t ≤ d then .excluded else s
  initiallyExcluded := by simp
  settled t u htu ht := by
    by_cases early : t ≤ d
    · simp [early] at ht
    · simp [early, show ¬ u ≤ d by omega]
  response t := if t = d then answer s else .unrecorded
  silentAfterCessation t hs := by
    by_cases e : t = d
    · simp [e] at hs
    · simp [e]
  deadline := none
  windowClosed := by simp
  respectsRefusal t u refusal _ joined := by
    by_cases e : t = d
    · cases s <;> simp_all [answer]
    · simp [e] at refusal
  initialDebt := 0
  infiniteGravity := False
  acts _ := none

/-- Read the current reply from the dynamical state. Only a live agent at the
decision point can issue a recorded answer. -/
def readReply (outcome : P → PersonalState) : Option (Position P) → PersonalResponse
  | some (.waiting p 0) => answer (outcome p)
  | _ => .unrecorded

/-- Both observable fields of the dated record are readings of the same orbit. -/
theorem record_reads_orbit (outcome : P → PersonalState) (delay : P → ℕ) (p : P) (t : ℕ) :
    let state := (routeStep outcome)^[t] (starts delay p)
    let record := decisionRecord (outcome p) (delay p)
    record.state t = observe state ∧ record.response t = readReply outcome state := by
  refine ⟨(route_observation ..).symm, ?_⟩
  change (if t = delay p then answer (outcome p) else .unrecorded) = readReply outcome _
  rw [starts, route_orbit]
  rcases lt_trichotomy t (delay p) with early | last | late
  · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.sub_pos_of_lt early).ne'
    simp [early.ne, early.le, hk, readReply]
  · simp [last, readReply]
  · cases outcome p <;> simp [late.ne', Nat.not_le_of_gt late, endpoint, readReply]

/-- The measured permanent state uniquely identifies the selected branch. -/
theorem record_lasts_iff (s r : PersonalState) (d : ℕ) :
    LastingState (decisionRecord s d) r ↔ s = r := by
  have lasts : LastingState (decisionRecord s d) s :=
    eventually_atTop.2 ⟨d + 1, fun t ht => by simp [decisionRecord, show ¬ t ≤ d by omega]⟩
  exact ⟨lasting_state_unique lasts, fun e => e ▸ lasts⟩

/-- An affirmative response during exclusion identifies exactly the trajectories
that subsequently enter communion. -/
theorem record_persuasion_iff (s : PersonalState) (d : ℕ) :
    EffectivePersuasion (decisionRecord s d) ↔ s = .communion := by
  refine ⟨fun hp => (record_lasts_iff ..).1 (effective_persuasion_reconciles hp), ?_⟩
  rintro rfl
  exact ⟨d, by simp [decisionRecord], by simp [decisionRecord, answer], d + 1,
    Nat.lt_succ_self _, by simp [decisionRecord]⟩

/-- Even the entire state trajectory can agree across two histories that differ
on effective persuasion. The affirmative response is independent evidence. -/
theorem same_states_without_assent (d : ℕ) :
    let accepted := decisionRecord .communion d
    ∃ silent : MoralHistory, silent.state = accepted.state ∧
      EffectivePersuasion accepted ∧ EventualReconciliation silent ∧
      (∀ t, silent.response t = .unrecorded) ∧ ¬ EffectivePersuasion silent := by
  let accepted := decisionRecord .communion d
  let silent : MoralHistory := { accepted with
    response := fun _ => .unrecorded
    silentAfterCessation := fun _ _ => rfl
    windowClosed := fun _ _ _ _ => rfl
    respectsRefusal := by simp }
  refine ⟨silent, rfl, (record_persuasion_iff ..).2 rfl, (record_lasts_iff ..).2 rfl,
    fun _ => rfl, ?_⟩
  rintro ⟨_, _, reply, _⟩
  contradiction

/-- Arbitrarily late accepted invitations yield accessible initial states with
genuine persuasion records, and defeat every common deadline. -/
theorem persuasion_without_common_deadline :
    let f := routeStep (fun _ : ℕ => .communion)
    (∀ p, Acc (UnresolvedStep f (joinedSet ℕ)) (starts id p)) ∧
      UniversalEffectivePersuasion (fun p : ℕ => decisionRecord .communion p) ∧
      ¬ ∃ N, Deadline f (joinedSet ℕ) (starts id) N := by
  refine ⟨fun p => accessible_iff_hits.2 ⟨p + 1, ?_⟩,
    fun p => (record_persuasion_iff _ p).2 rfl, ?_⟩
  · change observe _ = .communion
    rw [route_observation]
    simp
  · rintro ⟨N, h⟩
    exact (Nat.lt_irrefl N) (((route_deadline_iff _ _ N).1 h N).2)

/-- Cessation has an exact entrance time. No living state, including a committed
refuser, counts as absent. -/
theorem route_ceased_iff (outcome : P → PersonalState) (delay : P → ℕ) (p : P) (t : ℕ) :
    (routeStep outcome)^[t] (starts delay p) = none ↔ delay p < t ∧ outcome p = .ceased := by
  rw [starts, route_orbit]
  by_cases early : t ≤ delay p
  · simp [early, Nat.not_lt_of_ge early]
  · cases outcome p <;> simp [early, Nat.lt_of_not_ge early, endpoint]

/-- Observed disappearance fixes the future microstate, precludes effective
persuasion, and ends recorded responses from that tick onward. -/
theorem cessation_absorbs_and_silences {outcome : P → PersonalState} {delay : P → ℕ} {p t}
    (ended : (routeStep outcome)^[t] (starts delay p) = none) :
    (∀ u ≥ t, (routeStep outcome)^[u] (starts delay p) = none ∧
      (decisionRecord (outcome p) (delay p)).response u = .unrecorded) ∧
    ¬ EffectivePersuasion (decisionRecord (outcome p) (delay p)) := by
  obtain ⟨late, dead⟩ := (route_ceased_iff ..).1 ended
  have seen : (decisionRecord (outcome p) (delay p)).state t = .ceased := by
    simp [decisionRecord, Nat.not_le_of_gt late, dead]
  exact ⟨fun u hu => ⟨(route_ceased_iff ..).2 ⟨late.trans_le hu, dead⟩,
    (cessation_ends_responses seen u hu).2⟩,
    fun hp => by have h := (record_persuasion_iff ..).1 hp; simp [dead] at h⟩

/-- For an arbitrary time-independent update with a single absent state, two
consecutive absent readings certify the entire absent tail. -/
theorem absence_tail_iff_next {X : Type*} (f : Option X → Option X) {x t}
    (absent : f^[t] x = none) : (∀ u ≥ t, f^[u] x = none) ↔ f^[t + 1] x = none := by
  refine ⟨fun tail => tail _ (Nat.le_succ _), fun next u hu => ?_⟩
  have fixed : f none = none := by simpa only [iterate_succ_apply', absent] using next
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hu
  rw [Nat.add_comm, iterate_add_apply, absent, iterate_fixed fixed]

/-- Starting alive, an agent disappears at every odd tick and returns at every
even tick. Arbitrarily late observations of absence can all miss the returns. -/
theorem recurrent_absence_without_cessation :
    ∃ f : Option Unit → Option Unit,
      (∀ n : ℕ, f^[2 * n] (some ()) = some () ∧ f^[2 * n + 1] (some ()) = none) ∧
      ¬ ∃ N, ∀ t ≥ N, f^[t] (some ()) = none := by
  let f : Option Unit → Option Unit := fun s => if s.isSome then none else some ()
  have cycle (n : ℕ) : f^[2 * n] (some ()) = some () ∧ f^[2 * n + 1] (some ()) = none := by
    induction n with
    | zero => exact ⟨rfl, rfl⟩
    | succ n ih =>
      have back : f^[2 * (n + 1)] (some ()) = some () := by
        rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega, iterate_succ_apply', ih.2]
        rfl
      exact ⟨back, by rw [iterate_succ_apply', back]; rfl⟩
  refine ⟨f, cycle, ?_⟩
  rintro ⟨N, h⟩
  have noReturn := h (2 * N) (by omega)
  rw [(cycle N).1] at noReturn
  contradiction

/-- Two lasting living outcomes, each actually occupied, with the entire
population sustained. Each individual has their own stabilization time. -/
def PersistentBifurcation (lives : P → MoralHistory) : Prop :=
  (∀ p, UnendingOntologicalSustenance (lives p)) ∧
    (∃ p, EventualReconciliation (lives p)) ∧ ∃ p, PerpetualConsciousExclusion (lives p)

theorem bifurcation_iff (outcome : P → PersonalState) (delay : P → ℕ) :
    PersistentBifurcation (fun p => decisionRecord (outcome p) (delay p)) ↔
      (∀ p, outcome p ≠ .ceased) ∧ (∃ p, outcome p = .communion) ∧ ∃ p, outcome p = .excluded := by
  simp only [PersistentBifurcation, unending_sustenance_iff_no_cessation, TerminalCessation,
    EventualReconciliation, PerpetualConsciousExclusion, record_lasts_iff]

/-- The two living branches have different recorded responses at the same
decision epoch and different permanent microstates thereafter. -/
theorem persistent_split_realized (d : ℕ) :
    let outcome := fun p : Bool => if p then PersonalState.communion else .excluded
    let lives := fun p => decisionRecord (outcome p) d
    PersistentBifurcation lives ∧ EffectivePersuasion (lives true) ∧
      IrrevocableLibertarianRefusal (lives false) ∧
      ∀ t > d, (routeStep outcome)^[t] (some (.waiting true d)) = some (.joined true) ∧
        (routeStep outcome)^[t] (some (.waiting false d)) = some (.refusing false) := by
  refine ⟨(bifurcation_iff _ _).2 ⟨fun b => by cases b <;> decide,
    ⟨true, rfl⟩, ⟨false, rfl⟩⟩, (record_persuasion_iff ..).2 rfl, ?_, ?_⟩
  · refine ⟨d, by simp [decisionRecord], by simp [decisionRecord, answer], fun u hu => ?_⟩
    simp [decisionRecord, Nat.ne_of_gt hu]
  · intro t ht
    simp [route_orbit, Nat.not_le_of_gt ht, endpoint]

/-- Everyone can leave exclusion on schedule even when one person ceases and
another accepts. No date then puts the whole population in communion. -/
theorem ending_exclusion_by_cessation (d : ℕ) :
    let outcome := fun p : Bool => if p then PersonalState.communion else .ceased
    let lives := fun p => decisionRecord (outcome p) d
    (∀ p t, d < t → (lives p).state t ≠ .excluded) ∧
      (routeStep outcome)^[d + 1] (some (.waiting false d)) = none ∧
      TerminalCessation (lives false) ∧ EffectivePersuasion (lives true) ∧
      ¬ ∃ N, Deadline (routeStep outcome) (joinedSet Bool) (starts fun _ => d) N := by
  refine ⟨?_, (route_ceased_iff _ (fun _ => d) false _).2 ⟨Nat.lt_succ_self _, rfl⟩,
    (record_lasts_iff ..).2 rfl, (record_persuasion_iff ..).2 rfl, ?_⟩
  · intro p t ht
    cases p <;> simp [decisionRecord, Nat.not_le_of_gt ht]
  · rintro ⟨N, h⟩
    have impossible := ((route_deadline_iff _ _ N).1 h false).1
    contradiction

/-- Observing both living basins fails to establish universal sustenance when
the population includes a third, ceased individual. -/
theorem two_living_basins_with_cessation (d : ℕ) :
    let lives := fun s : PersonalState => decisionRecord s d
    (∃ p, EventualReconciliation (lives p)) ∧ (∃ q, PerpetualConsciousExclusion (lives q)) ∧
      (∃ r, TerminalCessation (lives r)) ∧ ¬ PersistentBifurcation lives := by
  refine ⟨⟨.communion, (record_lasts_iff ..).2 rfl⟩, ⟨.excluded, (record_lasts_iff ..).2 rfl⟩,
    ⟨.ceased, (record_lasts_iff ..).2 rfl⟩, fun h => ?_⟩
  exact ((bifurcation_iff id (fun _ => d)).1 h).1 .ceased rfl

/-- For every finite observation horizon, all four regimes can produce identical
dated records up to that horizon on the same countable population. -/
theorem four_regimes_agree_through (H : ℕ) :
    let d := H + 1
    let slow := fun p : ℕ => d + p
    let accept := fun _ : ℕ => PersonalState.communion
    let split := fun p : ℕ => if p = 0 then PersonalState.communion else .excluded
    (∀ p, let baseline := decisionRecord .communion d
      AgreesThrough (decisionRecord .communion (slow p)) baseline H ∧
      AgreesThrough (decisionRecord .ceased d) baseline H ∧
      AgreesThrough (decisionRecord (split p) d) baseline H) ∧
    Deadline (routeStep accept) (joinedSet ℕ) (starts fun _ => d) (d + 1) ∧
    (∀ p, Acc (UnresolvedStep (routeStep accept) (joinedSet ℕ)) (starts slow p) ∧
      EffectivePersuasion (decisionRecord .communion (slow p))) ∧
    (¬ ∃ N, Deadline (routeStep accept) (joinedSet ℕ) (starts slow) N) ∧
    (∀ p : ℕ, ∀ t > d, (routeStep (fun _ => .ceased))^[t] (some (.waiting p d)) = none) ∧
    PersistentBifurcation (fun p => decisionRecord (split p) d) := by
  have agree {d e : ℕ} (hd : H < d) (he : H < e) (s r : PersonalState) :
      AgreesThrough (decisionRecord s d) (decisionRecord r e) H := by
    refine ⟨rfl, rfl, Iff.rfl, fun t ht => ?_⟩
    have td := ht.trans_lt hd
    have te := ht.trans_lt he
    simp [decisionRecord, td.le, te.le, td.ne, te.ne]
  dsimp only
  refine ⟨fun p => ⟨agree (by omega) (by omega) ..,
    agree (by omega) (by omega) .., agree (by omega) (by omega) ..⟩,
    (common_delay_exact ..).2 le_rfl, ?_, ?_, ?_, ?_⟩
  · intro p
    exact ⟨accessible_iff_hits.2 ((route_firstHit ..).1.2 rfl), (record_persuasion_iff ..).2 rfl⟩
  · rintro ⟨N, h⟩
    have late := ((route_deadline_iff _ _ N).1 h N).2
    omega
  · intro p t ht
    exact (route_ceased_iff _ (fun _ => H + 1) p t).2 ⟨ht, rfl⟩
  · apply (bifurcation_iff _ _).2
    refine ⟨fun p => ?_, ⟨0, rfl⟩, ⟨1, rfl⟩⟩
    split <;> decide

end Population

end DDF.Extensions.EschatologicalConvergenceModels
