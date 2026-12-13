import DDF.UnifiedReality.QuantumAndRelativity.QuantumHistorySelection
import Mathlib.Algebra.Group.Action.Option
import Mathlib.Algebra.Group.Action.Prod
import Lean.Util.CollectAxioms

/-!
# Q10. The scroll, the worthy opener and the actuality of history

What if the sealed scroll of Revelation 5 and 6 contains the mechanism by
which history becomes actual? Could it describe the full structure of
permissible histories and opening its seals exercise the Lamb's unique
authority to realize one? What distinguishes revealing, authorizing and
selecting? Does a unique worthy actor supply what symmetric possibilities
cannot?

## A proposed reading

The strongest reading I can defend is a commission that takes effect in
stages. The writing is already on both sides when John weeps. The crisis
is that nobody can take the next step with it. The Lamb receives the
scroll from the enthroned one. John hears a victory announced and sees
the standing Lamb bearing the marks of slaughter. The song grounds his
worthiness in the costly rescue of people across nations (5:1-10). On
this reading the rescue gives the executor a relation to the very people
whose cries the exercise of that authority must answer. Giving the office
to a nameless tie breaker would lose the reason the vision gives for it.

There is a timing problem for the strongest speculation. If opening the
first seal brings *every* event into being later in ordinary time, how
can the Lamb's already accomplished victory ground his right to open it?
The fifth opening also discloses people already slain. They receive robes
and are told to wait (6:9-11). Here disclosure of a past wrong, a present
gift and a future settlement occur in one scene. A strictly prospective
mechanism would govern the continuation of a history already under way.
An atemporal grounding of the whole history would need a different account
of dependence. Neither the order of John's visions nor a proof below
establishes such a metaphysics.

The summons and bounded grants of power in 6:1-8 make execution a live
possibility. The third scene even distinguishes what may be affected from
what must be spared. A grant with a boundary still leaves room for many
particular acts. The sixth scene ends in a question about who can stand.
The seventh opening comes only in 8:1 and is followed by silence. Counting
the seals as seven binary choices would import a code the text never gives.
An already settled decree progressively disclosed to John remains possible.
No verse here specifies a catalogue of all possible worlds.

## What the mathematics adds

Imagine the writing specifies which directives are lawful, what may follow
each and what counts as fulfilment. Revealing gives a witness access to
a record. Authorizing changes which actions may proceed. Selecting settles
one continuation. If a personal commitment supplies a real distinction
between continuations, include it in the state and test what symmetries
remain. A unique credential preserved under relabeling is fixed already
(`unique_bearer_fixed`, `credential_iff`). It cannot alone resolve a tie.
This is compatible with the office being indispensable for any lawful
execution. The dynamics begin from the standpoint of an authorized opener.

`Scroll.Invariant.govern_iff` and `Scroll.Invariant.history_iff` extend
DDF's `QuantumHistorySelection.selector_iff` to a finite succession of
openings. Starting at the end, keep only lawful directives with at least
one response and with every response still viable. Each retained choice
must be fixed under the symmetries of its current data. To settle the
entire sequence, require additionally that all responses to the chosen
directive agree at each stage. The local tests are necessary and sufficient.
One policy can cover every viable state at every finite horizon. This
uses classical choice. It assumes deterministic covariance, the specified
information at each stage, and a guarantee across all permitted replies.
It yields no physical collapse law and makes no assumption that the
Lamb learns the contents at the same pace as John. A run distinguishes
only the directives and states represented here. A more detailed notion
of history needs a finer state space.

The two-petitioner example produces a surprise. With balances 2 and 1
and only the current balances visible, *every* covariant policy settling
the entire order must serve the smaller first. Serving the larger creates
a tie at the next stage. Retain the original ledger and the larger can
go first (`Petition.forced_first_attained`, `memory_permits_larger_first`).
The old inscription contains no future choice. It preserves a distinction
which the course of events would otherwise erase. This suggests a role
for a scroll beyond a list of futures. It could preserve whose claims and
whose acts matter when later appearances have become interchangeable.
That suggestion is an interpretive bridge. The model has serial service
and two names. Revelation never requires such scheduling.

With equal positive balances, a single directive policy can ensure every
claim is met while leaving the order open. Even two distinct inscriptions
can yield the same final report (`Petition.fulfilled_but_order_open`).
The exact criteria are `Petition.govern_iff` and `Petition.history_iff`.
Thus sovereign fulfilment and a uniquely specified microhistory can come
apart. To test the stronger reading, identify a textual detail that binds
an earlier claim to one later act while excluding a rival act with the
same end. Then vary the retained record and allow simultaneous responses.
If distinct permitted histories still survive, the additional work must
come from an act of election or a further law. This analysis does not
infer an actual choice from the existence of a rule that could make one.

Primary text consulted, NABRE, Revelation 5:1-14, 6:1-17 and 8:1-2.

* https://bible.usccb.org/bible/revelation/5
* https://bible.usccb.org/bible/revelation/6
* https://bible.usccb.org/bible/revelation/8
-/

namespace DDF.Explorations.Q10

open DDF.UnifiedReality.QuantumAndRelativity.QuantumHistorySelection

section Authority

variable (G : Type*) [Group G] {S A Person : Type*}
  [MulAction G S] [MulAction G A] [MulAction G Person]

/-- If worthiness is preserved by the symmetries of the stated data, the
unique worthy bearer is already fixed by every symmetry of those data.
An additional personal intention need not satisfy this premise. -/
theorem unique_bearer_fixed (worthy : S → Person → Prop)
    (one : ∀ s, ∃! p, worthy s p)
    (respects : ∀ (g : G) s p, worthy s p → worthy (g • s) (g • p))
    {s : S} {p : Person} (hp : worthy s p) (g : G) (hs : g • s = s) :
    g • p = p :=
  (one s).unique (hs ▸ respects g s p hp) hp

/-- A certificate naming the unique worthy executor neither removes nor
creates a choice of effect. This concerns a credential with no further
action on the transitions. It does not assume that all agency is like it. -/
theorem credential_iff (worthy : S → Person → Prop) (allowed : S → A → Prop)
    (one : ∀ s, ∃! p, worthy s p)
    (respects : ∀ (g : G) s p, worthy s p → worthy (g • s) (g • p)) :
    (∃ f : S → Person × A, (∀ s, worthy s (f s).1 ∧ allowed s (f s).2) ∧
      ∀ (g : G) s, f (g • s) = g • f s) ↔
    (∃ f : S → A, (∀ s, allowed s (f s)) ∧ ∀ (g : G) s, f (g • s) = g • f s) := by
  constructor
  · rintro ⟨f, valid, cov⟩
    exact ⟨fun s => (f s).2, fun s => (valid s).2, fun g s => congrArg Prod.snd (cov g s)⟩
  · rintro ⟨f, valid, cov⟩
    choose who ok using fun s => (one s).exists
    refine ⟨fun s => (who s, f s), fun s => ⟨ok s, valid s⟩, fun g s => ?_⟩
    exact Prod.ext ((one _).unique (ok _) (respects g s _ (ok s))) (cov g s)

end Authority

/-- A state may contain the whole disclosed past. A permitted directive can
leave more than one continuation open. No field of this structure is a
selected outcome, an actual run, or a proof that a run ends well. -/
structure Scroll (S A : Type*) where
  may : S → A → Prop
  next : S → A → S → Prop
  goal : S → Prop

/-- At a stage with n further stages to follow, the directive depends on
the current state. The outer none allows an undefined policy off its domain. -/
abbrev Policy (S A : Type*) := ℕ → S → Option A

namespace Scroll

variable {S A : Type*} (R : Scroll S A)

/-- Nonempty response is necessary. A blocked act cannot win vacuously. -/
def Ready (future : S → Prop) (s : S) (a : A) : Prop :=
  R.may s a ∧ (∃ t, R.next s a t) ∧ ∀ t, R.next s a t → future t

/-- Every response must still lead to the goal in the allotted horizon. -/
def Wins (f : Policy S A) : ℕ → S → Prop
  | 0, s => R.goal s
  | n+1, s => ∃ a, f n s = some a ∧ R.Ready (Wins f n) s a

/-- A history records the directives and every succeeding state. -/
def Run (f : Policy S A) : ℕ → S → List (A × S) → Prop
  | 0, _, xs => xs = []
  | n+1, s, xs => ∃ a t tail, f n s = some a ∧ R.may s a ∧ R.next s a t ∧
      Run f n t tail ∧ xs = (a,t) :: tail

theorem run_exists (f : Policy S A) (n : ℕ) (s : S) (win : R.Wins f n s) :
    ∃ xs, R.Run f n s xs := by
  induction n generalizing s with
  | zero => exact ⟨[], rfl⟩
  | succ n ih =>
    obtain ⟨a, pick, may, ⟨t, step⟩, more⟩ := win
    obtain ⟨tail, run⟩ := ih t (more t step)
    exact ⟨_, a, t, tail, pick, may, step, run, rfl⟩

/-- Test the same transitions using only acts whose possible replies agree.
This filter is computed before any policy or history is supplied. -/
def decisive : Scroll S A where
  may s a := R.may s a ∧ ∀ t u, R.next s a t → R.next s a u → t = u
  next := R.next
  goal := R.goal

/-- An exact reduction from unique full history to a local test on acts.
Winning matters. A second history might otherwise simply get stuck. -/
theorem decisive_iff (f : Policy S A) (n : ℕ) (s : S) :
    R.decisive.Wins f n s ↔ R.Wins f n s ∧ ∃! xs, R.Run f n s xs := by
  induction n generalizing s with
  | zero => exact ⟨fun h => ⟨h, [], rfl, fun _ e => e⟩, fun h => h.1⟩
  | succ n ih =>
    constructor
    · rintro ⟨a, pick, ⟨may, det⟩, ⟨t, step⟩, more⟩
      refine ⟨⟨a, pick, may, ⟨t, step⟩, fun u hu => ((ih u).mp (more u hu)).1⟩, ?_⟩
      obtain ⟨tail, run, unique⟩ := ((ih t).mp (more t step)).2
      refine ⟨(a,t) :: tail, ⟨a, t, tail, pick, may, step, run, rfl⟩, ?_⟩
      rintro _ ⟨b, u, ys, pick', _, step', run', rfl⟩
      have hab := Option.some.inj (pick'.symm.trans pick)
      subst b
      have hut := det u t step' step
      subst u
      rw [unique _ run']
    · rintro ⟨⟨a, pick, may, live, more⟩, unique⟩
      have liftRun (t : S) (ht : R.next s a t) (xs) (hx : R.Run f n t xs) :
          R.Run f (n+1) s ((a,t) :: xs) := ⟨a, t, xs, pick, may, ht, hx, rfl⟩
      refine ⟨a, pick, ⟨may, ?_⟩, live, ?_⟩
      · intro t u ht hu
        obtain ⟨xs, hx⟩ := R.run_exists f n t (more t ht)
        obtain ⟨ys, hy⟩ := R.run_exists f n u (more u hu)
        have eq := unique.unique (liftRun t ht xs hx) (liftRun u hu ys hy)
        exact congrArg Prod.snd (List.cons.inj eq).1
      · intro t ht
        obtain ⟨xs, hx⟩ := R.run_exists f n t (more t ht)
        refine (ih t).mpr ⟨more t ht, xs, hx, fun ys hy => ?_⟩
        exact (List.cons.inj (unique.unique (liftRun t ht ys hy) (liftRun t ht xs hx))).2

section Symmetry

variable (G : Type*) [Group G] [MulAction G S] [MulAction G A]

/-- Relabelings must preserve the full dynamics, not just a probability. -/
structure Invariant : Prop where
  license : ∀ (g : G) s a, R.may s a → R.may (g • s) (g • a)
  move : ∀ (g : G) s a t, R.next s a t → R.next (g • s) (g • a) (g • t)
  finish : ∀ (g : G) s, R.goal s → R.goal (g • s)

def Natural (f : Policy S A) : Prop :=
  ∀ n (g : G) s, f n (g • s) = g • f n s

/-- Backwards test on the scroll alone. Only directives fixed by every
symmetry of the visible state can be used. No policy is quantified here. -/
def Viable : ℕ → S → Prop
  | 0, s => R.goal s
  | n+1, s => ∃ a, R.Ready (Viable n) s a ∧ ∀ g : G, g • s = s → g • a = a

theorem wins_viable {f : Policy S A} (cov : Natural G f) (n : ℕ) (s : S)
    (win : R.Wins f n s) : R.Viable G n s := by
  induction n generalizing s with
  | zero => exact win
  | succ n ih =>
    obtain ⟨a, pick, may, live, more⟩ := win
    refine ⟨a, ⟨may, live, fun t ht => ih t (more t ht)⟩, fun g hg => ?_⟩
    have eq := cov n g s
    rw [hg, pick, Option.smul_some] at eq
    exact Option.some.inj eq.symm

variable {R G}

theorem Invariant.pull (h : R.Invariant G) {g : G} {s : S} {a : A} {t : S}
    (step : R.next (g • s) (g • a) t) : R.next s a (g⁻¹ • t) := by
  simpa only [inv_smul_smul] using h.move g⁻¹ _ _ _ step

theorem Invariant.decisive (h : R.Invariant G) : R.decisive.Invariant G := by
  refine ⟨fun g s a ha => ⟨h.license g _ _ ha.1, ?_⟩, h.move, h.finish⟩
  intro t u ht hu
  have eq := ha.2 _ _ (h.pull ht) (h.pull hu)
  simpa only [smul_inv_smul] using congrArg (fun v => g • v) eq

theorem Invariant.ready (h : R.Invariant G) {U : S → Prop}
    (hu : ∀ (g : G) s, U s → U (g • s))
    (g : G) {s : S} {a : A} (ok : R.Ready U s a) : R.Ready U (g • s) (g • a) := by
  obtain ⟨may, ⟨t, ht⟩, more⟩ := ok
  refine ⟨h.license _ _ _ may, ⟨_, h.move g _ _ _ ht⟩, fun u step => ?_⟩
  simpa only [smul_inv_smul] using hu g _ (more _ (h.pull step))

theorem Invariant.viable (h : R.Invariant G) (n : ℕ) (g : G) (s : S)
    (ok : R.Viable G n s) : R.Viable G n (g • s) := by
  induction n generalizing g s with
  | zero => exact h.finish g s ok
  | succ n ih =>
    obtain ⟨a, ready, fixed⟩ := ok
    refine ⟨g • a, h.ready ih g ready, fun k hk => ?_⟩
    have holds : (g⁻¹ * (k * g)) • s = s := by
      rw [mul_smul, mul_smul, hk, inv_smul_smul]
    have eq := fixed _ holds
    rw [mul_smul, mul_smul, inv_smul_eq_iff] at eq
    exact eq

/-- Apply DDF's one-stage theorem to the actions that preserve the entire
remaining horizon. The option type avoids assuming a default directive. -/
theorem Invariant.stage (h : R.Invariant G) (n : ℕ) :
    ∃ pick : S → Option A,
      (∀ s, R.Viable G (n+1) s → ∃ a, pick s = some a ∧ R.Ready (R.Viable G n) s a) ∧
      ∀ (g : G) s, pick (g • s) = g • pick s := by
  let permitted : S → Option A → Prop := fun s b =>
    R.Viable G (n+1) s → ∃ a, b = some a ∧ R.Ready (R.Viable G n) s a
  have transport (g : G) (s : S) (b : Option A) (ok : permitted s b) :
      permitted (g • s) (g • b) := by
    intro v
    have back := h.viable _ g⁻¹ _ v
    rw [inv_smul_smul] at back
    obtain ⟨a, rfl, ready⟩ := ok back
    exact ⟨_, rfl, h.ready (h.viable n) g ready⟩
  apply (selector_iff G permitted transport).mpr
  intro s
  by_cases v : R.Viable G (n+1) s
  · obtain ⟨a, ready, fixed⟩ := v
    exact ⟨some a, fun _ => ⟨a, rfl, ready⟩, fun g hg => congrArg some (fixed g hg)⟩
  · exact ⟨none, fun bad => (v bad).elim, fun _ _ => rfl⟩

/-- One policy works simultaneously for every viable state and every
finite horizon. The construction uses classical choice, not a claim of
algorithmic computability for arbitrary infinite sets of actions. -/
theorem Invariant.policy (h : R.Invariant G) :
    ∃ f : Policy S A, Natural G f ∧ ∀ n s, R.Viable G n s → R.Wins f n s := by
  choose f valid natural using h.stage
  refine ⟨f, natural, fun n => ?_⟩
  induction n with
  | zero => exact fun _ v => v
  | succ n ih =>
    intro s v
    obtain ⟨a, pick, may, live, more⟩ := valid n s v
    exact ⟨a, pick, may, live, fun t ht => ih t (more t ht)⟩

theorem Invariant.govern_iff (h : R.Invariant G) (n : ℕ) (s : S) :
    (∃ f, Natural G f ∧ R.Wins f n s) ↔ R.Viable G n s := by
  refine ⟨fun ⟨_, cov, win⟩ => R.wins_viable G cov n s win, fun v => ?_⟩
  obtain ⟨f, cov, ok⟩ := h.policy
  exact ⟨f, cov, ok n s v⟩

/-- Main criterion. At each remaining depth the directive must be both
fixed by the current stabilizer and decisive about the next state, with a
viable continuation. Existence of an act fixing only the end is weaker. -/
theorem Invariant.history_iff (h : R.Invariant G) (n : ℕ) (s : S) :
    (∃ f, Natural G f ∧ R.Wins f n s ∧ ∃! xs, R.Run f n s xs) ↔
      R.decisive.Viable G n s := by
  simp_rw [← R.decisive_iff]
  exact h.decisive.govern_iff n s

end Symmetry

end Scroll

/-! ## A finite test with no privileged name

Two petitioners have outstanding claims. One claim can be discharged per
stage. A directive can assign a particular petitioner or permit service of
either with an outstanding claim. This is a toy model of response to need.
It assigns no price to persons and posits no quota of deaths. -/

namespace Petition

open Scroll

abbrev Renaming := Equiv.Perm Bool

@[ext] structure Ledger where
  due : Bool → ℕ

instance : MulAction Renaming Ledger where
  smul g s := ⟨fun i => s.due (g⁻¹ i)⟩
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

theorem due_rename (g : Renaming) (s : Ledger) (i : Bool) :
    (g • s).due (g i) = s.due i := by
  change s.due (g⁻¹ (g i)) = s.due i
  exact congrArg s.due (g.symm_apply_apply i)

def Ledger.retire (s : Ledger) (i : Bool) : Ledger :=
  ⟨fun j => if j = i then s.due j - 1 else s.due j⟩

def Ledger.total (s : Ledger) : ℕ := s.due false + s.due true

theorem retire_rename (g : Renaming) (s : Ledger) (i : Bool) :
    (g • s).retire (g i) = g • s.retire i := by
  apply Ledger.ext
  funext j
  obtain ⟨k, rfl⟩ := g.surjective j
  rw [due_rename]
  simp only [Ledger.retire, due_rename, g.injective.eq_iff]

/-- The inner none delegates the order. The outer none in a policy
means no directive was issued. An assignment must address a real claim. -/
def relief : Scroll Ledger (Option Bool) where
  may s a := ∀ i, a = some i → 0 < s.due i
  next s a t := ∃ i, (a = none ∨ a = some i) ∧ 0 < s.due i ∧ t = s.retire i
  goal s := ∀ i, s.due i = 0

theorem symmetric : relief.Invariant Renaming := by
  constructor
  · intro g s a ok j e
    obtain ⟨i, rfl⟩ := g.surjective j
    rw [due_rename]
    exact ok i (MulAction.injective g (show g • a = g • (some i : Option Bool) from e))
  · rintro g s a t ⟨i, allowed, pos, rfl⟩
    refine ⟨g i, ?_, (due_rename g s i).symm ▸ pos, (retire_rename g s i).symm⟩
    rcases allowed with rfl | rfl
    · exact .inl rfl
    · exact .inr rfl
  · intro g s ok j
    obtain ⟨i, rfl⟩ := g.surjective j
    exact (due_rename _ _ _).trans (ok i)

theorem retire_count (s : Ledger) (i : Bool) (pos : 0 < s.due i) :
    (s.retire i).total + 1 = s.total := by
  cases i <;> simp [Ledger.total, Ledger.retire] <;> omega

theorem clear_iff (s : Ledger) : relief.goal s ↔ s.total = 0 := by
  change (∀ i, s.due i = 0) ↔ s.due false + s.due true = 0
  simp [Bool.forall_bool]

def delegate : Policy Ledger (Option Bool) := fun _ _ => some none

theorem delegate_natural : Natural Renaming delegate := fun _ _ _ => rfl

theorem delegate_wins (n : ℕ) (s : Ledger) (count : s.total = n) :
    relief.Wins delegate n s := by
  induction n generalizing s with
  | zero => exact (clear_iff s).mpr count
  | succ n ih =>
    obtain ⟨i, pos⟩ : ∃ i, 0 < s.due i := by
      by_cases h : 0 < s.due false
      · exact ⟨false, h⟩
      · unfold Ledger.total at count
        exact ⟨true, by omega⟩
    refine ⟨none, rfl, (fun _ e => by cases e), ⟨_, i, .inl rfl, pos, rfl⟩, ?_⟩
    rintro t ⟨j, _, hj, rfl⟩
    exact ih _ (Nat.succ.inj ((retire_count s j hj).trans count))

theorem govern_iff (n : ℕ) (s : Ledger) :
    (∃ f, Natural Renaming f ∧ relief.Wins f n s) ↔ s.total = n := by
  refine ⟨?_, fun e => ⟨delegate, delegate_natural, delegate_wins n s e⟩⟩
  rw [symmetric.govern_iff]
  induction n generalizing s with
  | zero => exact (clear_iff s).mp
  | succ n ih =>
      rintro ⟨a, ⟨_, ⟨t, ht⟩, more⟩, _⟩
      have count := ih t (more t ht)
      obtain ⟨i, _, pos, rfl⟩ := ht
      rw [← retire_count s i pos, count]

abbrev swapClients := DDF.UnifiedReality.QuantumAndRelativity.QuantumHistorySelection.flip

/-- A tied nonterminal state leaves the blanket grant available, but the
only fixed directive has two distinct replies. The flip is the same
permutation used in DDF's fully calibrated balanced instrument. -/
theorem tie_blocks (n : ℕ) (s : Ledger) (tie : s.due false = s.due true) :
    ¬ relief.decisive.Viable Renaming (n+1) s := by
  rintro ⟨a, ⟨⟨_, det⟩, ⟨t, i, _, pos, _⟩, _⟩, fixed⟩
  have same : swapClients • s = s := by
    apply Ledger.ext
    funext j
    cases j
    · exact tie.symm
    · exact tie
  cases a with
  | some b =>
    have bad : (!b) = b := Option.some.inj (fixed swapClients same)
    cases b <;> contradiction
  | none =>
    have paid : 0 < s.due false ∧ 0 < s.due true := by cases i <;> omega
    have e := det (s.retire false) (s.retire true)
      ⟨false, .inl rfl, paid.1, rfl⟩ ⟨true, .inl rfl, paid.2, rfl⟩
    have clash := congrArg (fun z : Ledger => z.due false) e
    simp [Ledger.retire] at clash
    omega

theorem named_only {s t : Ledger} {b : Bool} (h : relief.next s (some b) t) :
    t = s.retire b := by
  obtain ⟨i, grant, _, rfl⟩ := h
  rcases grant with bad | eq
  · contradiction
  · rw [Option.some.inj eq]

theorem name_fixed {s : Ledger} (ne : s.due false ≠ s.due true) (i : Bool)
    (g : Renaming) (same : g • s = s) : g • (some i : Option Bool) = some i := by
  have inj : Function.Injective s.due := by
    intro b c e
    cases b <;> cases c
    · rfl
    · exact (ne e).elim
    · exact (ne e.symm).elim
    · rfl
  have e := due_rename g s i
  rw [same] at e
  exact congrArg some (inj e)

/-- Service of the smaller positive balance first avoids a future tie.
If one balance is zero, discharge the other. The cases use only counts. -/
theorem preserve_difference (s : Ledger) (ne : s.due false ≠ s.due true) :
    ∃ i, 0 < s.due i ∧ ((s.retire i).total = 0 ∨
      (s.retire i).due false ≠ (s.retire i).due true) := by
  by_cases hf : s.due false = 0
  · refine ⟨true, by omega, ?_⟩
    simp [Ledger.retire, Ledger.total]
    omega
  by_cases ht : s.due true = 0
  · refine ⟨false, by omega, ?_⟩
    simp [Ledger.retire, Ledger.total]
    omega
  by_cases lt : s.due false < s.due true
  · refine ⟨false, by omega, .inr ?_⟩
    simp [Ledger.retire]
    omega
  · refine ⟨true, by omega, .inr ?_⟩
    simp [Ledger.retire]
    omega

theorem can_settle (n : ℕ) (s : Ledger) (count : s.total = n)
    (diff : n = 0 ∨ s.due false ≠ s.due true) :
    relief.decisive.Viable Renaming n s := by
  induction n generalizing s with
  | zero => exact (clear_iff s).mpr count
  | succ n ih =>
    have ne := diff.resolve_left (Nat.succ_ne_zero _)
    obtain ⟨i, pos, safe⟩ := preserve_difference s ne
    have fewer := Nat.succ.inj ((retire_count s i pos).trans count)
    rw [fewer] at safe
    refine ⟨some i, ⟨⟨?_, ?_⟩, ⟨_, i, .inr rfl, pos, rfl⟩, ?_⟩, name_fixed ne i⟩
    · intro j hj
      rw [← Option.some.inj hj]
      exact pos
    · exact fun _ _ x y => (named_only x).trans (named_only y).symm
    · intro t ht
      rw [named_only ht]
      exact ih _ fewer safe

/-- A closed form for the entire unbounded family of finite ledgers. The
model tests exact completion at n stages. Idle steps are unavailable. -/
theorem history_iff (n : ℕ) (s : Ledger) :
    (∃ f, Natural Renaming f ∧ relief.Wins f n s ∧ ∃! xs, relief.Run f n s xs) ↔
      s.total = n ∧ (n = 0 ∨ s.due false ≠ s.due true) := by
  constructor
  · rintro ⟨f, cov, win, unique⟩
    refine ⟨(govern_iff n s).mp ⟨f, cov, win⟩, ?_⟩
    cases n with
    | zero => exact .inl rfl
    | succ n =>
      exact .inr fun eq => tie_blocks n s eq
        ((symmetric.history_iff _ _).mp ⟨f, cov, win, unique⟩)
  · exact fun ⟨count, diff⟩ => (symmetric.history_iff n s).mpr (can_settle n s count diff)

def unequal : Ledger := ⟨fun i => if i then 1 else 2⟩

/-- Both clients can be served first. Paying the larger balance first
would erase the very distinction needed at the next opening. Hence every
successful single-history policy must start with the smaller balance. -/
theorem forced_first (f : Policy Ledger (Option Bool)) (cov : Natural Renaming f)
    (win : relief.Wins f 3 unequal) (unique : ∃! xs, relief.Run f 3 unequal xs) :
    f 2 unequal = some (some true) := by
  obtain ⟨a, pick, _, _, more⟩ := (relief.decisive_iff f 3 unequal).mpr ⟨win, unique⟩
  have impossible (grant : a = none ∨ a = some false) : False := by
    have step : relief.decisive.next unequal a (unequal.retire false) :=
      ⟨false, grant, by decide, rfl⟩
    exact tie_blocks 1 _ rfl (relief.decisive.wins_viable Renaming cov 2 _ (more _ step))
  cases a with
  | none => exact (impossible (.inl rfl)).elim
  | some b =>
    cases b with
    | false => exact (impossible (.inr rfl)).elim
    | true => exact pick

theorem forced_first_attained :
    ∃ f, Natural Renaming f ∧ relief.Wins f 3 unequal ∧
      (∃! xs, relief.Run f 3 unequal xs) ∧ f 2 unequal = some (some true) := by
  obtain ⟨f, cov, win, unique⟩ := (history_iff 3 unequal).mpr ⟨rfl, .inr (by decide)⟩
  exact ⟨f, cov, win, unique, forced_first f cov win unique⟩

/-! ## Change one premise. Retain the original ledger as well. -/

def remembered : Scroll (Ledger × Ledger) (Option Bool) where
  may s a := relief.may s.1 a
  next s a t := relief.next s.1 a t.1 ∧ t.2 = s.2
  goal s := relief.goal s.1

/-- The comparison is computed from the recorded counts. Ties receive no
priority. No name can win merely by its position in the type Bool. -/
def higher (s : Ledger) : Option Bool :=
  if s.due false < s.due true then some true
  else if s.due true < s.due false then some false else none

theorem higher_spec (s : Ledger) (i : Bool) :
    higher s = some i ↔ s.due (!i) < s.due i := by
  cases i <;> unfold higher <;> split_ifs <;> simp <;> omega

theorem rename_other (g : Renaming) (i : Bool) : (!(g i)) = g (!i) := by
  have diff : g i ≠ g (!i) := g.injective.ne (by cases i <;> decide)
  generalize g i = x at *
  generalize g (!i) = y at *
  cases x <;> cases y <;> first | rfl | contradiction

theorem higher_natural (g : Renaming) (s : Ledger) : higher (g • s) = g • higher s := by
  have test (b : Bool) : higher (g • s) = some b ↔ g • higher s = some b := by
    obtain ⟨i, rfl⟩ := g.surjective b
    have moved : g • higher s = some (g i) ↔ higher s = some i := by
      change g • higher s = g • (some i : Option Bool) ↔ _
      exact (MulAction.injective g).eq_iff
    rw [moved, higher_spec, higher_spec, rename_other, due_rename, due_rename]
  cases e : higher (g • s) with
  | some b => exact ((test b).mp e).symm
  | none =>
    cases h : g • higher s with
    | none => rfl
    | some b => exact e.symm.trans ((test b).mpr h)

/-- For the three-stage example, serve the original larger balance twice
and the other last. Success is proved only for the stated starting data. -/
def originalPriority : Policy (Ledger × Ledger) (Option Bool) :=
  fun n x => some (if n = 0 then (higher x.2).map Bool.not else higher x.2)

theorem priority_natural : Natural Renaming originalPriority := by
  intro n g x
  unfold originalPriority
  change some (if n = 0 then (higher (g • x.2)).map Bool.not else higher (g • x.2)) = _
  rw [higher_natural, Option.smul_some]
  split
  · cases higher x.2 with
    | none => rfl
    | some i => exact congrArg some (congrArg some (rename_other g i))
  · rfl

theorem remembered_step {n : ℕ} {s past : Ledger} {f : Policy (Ledger × Ledger) (Option Bool)}
    (i : Bool) (pick : f n (s, past) = some (some i)) (pos : 0 < s.due i)
    (more : remembered.decisive.Wins f n (s.retire i, past)) :
    remembered.decisive.Wins f (n+1) (s, past) := by
  have only (t) (ht : remembered.next (s,past) (some i) t) : t = (s.retire i,past) :=
    Prod.ext (named_only ht.1) ht.2
  refine ⟨some i, pick, ⟨?_, fun t u ht hu => (only t ht).trans (only u hu).symm⟩,
    ⟨(s.retire i, past), ⟨i, .inr rfl, pos, rfl⟩, rfl⟩, ?_⟩
  · intro j hj
    rw [← Option.some.inj hj]
    exact pos
  · intro t ht
    rw [only t ht]
    exact more

/-- The larger balance can now go first. The initial ledger was written
before either act. It records no decision and no result of any act. -/
theorem memory_permits_larger_first :
    Natural Renaming originalPriority ∧
    remembered.Wins originalPriority 3 (unequal, unequal) ∧
    (∃! xs, remembered.Run originalPriority 3 (unequal, unequal) xs) ∧
    originalPriority 2 (unequal, unequal) = some (some false) := by
  have win : remembered.decisive.Wins originalPriority 3 (unequal, unequal) := by
    apply remembered_step false rfl (by decide)
    apply remembered_step false rfl (by decide)
    apply remembered_step true rfl (by decide)
    intro i
    cases i <;> rfl
  obtain ⟨ok, unique⟩ := (remembered.decisive_iff _ _ _).mp win
  exact ⟨priority_natural, ok, unique, rfl⟩

/-! ## A run, the ledger marks, access to those marks and a report -/

def tied : Ledger := ⟨fun _ => 1⟩

abbrev History := List (Option Bool × Ledger)

def service (i : Bool) : History :=
  [(none, tied.retire i), (none, (tied.retire i).retire (!i))]

theorem service_run (i : Bool) : relief.Run delegate 2 tied (service i) := by
  have due : 0 < (tied.retire i).due (!i) := by cases i <;> decide
  refine ⟨none, tied.retire i, [(none, (tied.retire i).retire (!i))], rfl,
    (fun _ e => by cases e), ⟨i, .inl rfl, Nat.zero_lt_one, rfl⟩, ?_, rfl⟩
  exact ⟨none, _, [], rfl, (fun _ e => by cases e), ⟨!i, .inl rfl, due, rfl⟩, rfl, rfl⟩

/-- Each line inscribes both balances. A reader sees only the last line
and reports the total still outstanding. -/
def record (xs : History) : List (ℕ × ℕ) := xs.map fun e => (e.2.due false, e.2.due true)

def access (log : List (ℕ × ℕ)) : Option (ℕ × ℕ) := log.getLast?

def report (readout : Option (ℕ × ℕ)) : Option ℕ := readout.map fun p => p.1 + p.2

theorem fulfilled_but_order_open :
    Natural Renaming delegate ∧ relief.Wins delegate 2 tied ∧
    (¬ ∃ f, Natural Renaming f ∧ relief.Wins f 2 tied ∧ ∃! xs, relief.Run f 2 tied xs) ∧
    ∃ xs ys, relief.Run delegate 2 tied xs ∧ relief.Run delegate 2 tied ys ∧
      xs ≠ ys ∧ record xs ≠ record ys ∧ access (record xs) = access (record ys) ∧
      report (access (record xs)) = some 0 ∧ report (access (record ys)) = some 0 := by
  have diff : record (service false) ≠ record (service true) := by decide
  refine ⟨delegate_natural, delegate_wins 2 tied rfl, ?_, service false, service true,
    service_run false, service_run true, fun e => diff (congrArg record e), diff, rfl, rfl, rfl⟩
  rw [history_iff]
  exact fun h => (h.2.resolve_left (by decide)) rfl

end Petition

end DDF.Explorations.Q10

open Lean in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for (name, _) in (← getEnv).constants.map₂.toList do
    for dep in ← collectAxioms name do
      unless allowed.contains dep do
        throwError "{name} depends on {dep}"
