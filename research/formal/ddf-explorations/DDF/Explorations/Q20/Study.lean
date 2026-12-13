import DDF.FrontierDiscovery.ConstitutiveBearerTwoClockRestorationAndStagePrivation
import DDF.Theology.NewCreationResurrectionAndContinuity
import Lean.Util.CollectAxioms

/-!
# Q20. Can the encounter give us the eyes to see?

What if seeing God is itself the mechanism that transforms us into beings
capable of seeing God? Could increasing capacity and disclosure be coupled,
preserving personal identity through an otherwise impossible transition?
What about change in a moment?

## A proposed reading

Yes, if the One encountered can already reach the person in some way.
Moses is speaking with a friend before he asks to see glory (Ex 33:11,18).
The answer includes goodness passing by, the name proclaimed, a place
beside God, a covering hand, and a view after the passing (19-23).
Think of the hand as part of the answer to the prayer. The One whose
face Moses cannot survive also makes a meeting survivable. The difference
between direct conversation and the sight refused in v.20 need not be a
difference of luminous intensity. These may be different kinds of access.

I propose a stronger possibility than training for a later meeting. The
Spirit can use what is already given in this very meeting to make the
receiver able to bear what follows. Sight would be an instrument of grace.
In 2 Cor 3:16-18 the veil comes away in turning to the Lord, the change is
into the image beheld, and the Lord, the Spirit, is its source. The mirror
or reflection reading leaves room for mediated encounter and for glory
becoming visible in those changed. 1 Jn 3:2 locates continuity before
consummation in already being God's children. Its "for" may give the ground
of our knowledge of likeness, or indicate a formative relation of sight
to likeness. Both could be effects of his appearing. Verse 3 gives this
hope a present ethical consequence. The direction of causation is open.

Paul's seed and body (1 Cor 15:35-49) allow a drastic change in embodiment.
This mortal puts on immortality (50-54), including change for people still
alive. A gradual account alone owes us an explanation of the trumpet.
One protected disclosure could confer the entire missing capacity in one
act. Alternatively, one dated encounter could have several ordered aspects.
An order of dependence has no duration in this model. If the moment permits
only one indivisible act, only its entry conditions must already hold.
The new abilities it gives cannot be counted as its own prior credentials.
An independent transformation enabling sight is also coherent.

## What the proofs add

For a given person let s be abilities available now. An encounter has a
finite set of indispensable prior abilities and a possibly infinite set of
effects. Treat the effects as persistent, compatible and independent of
order. Each enabled encounter is possible, without any guarantee of its
occurring. The interpretation of an effect as new receptivity, and the
identification of any event with the promised sight, are additional premises.
These sets measure neither God nor photons. No quantum theory is assumed.

A closed set B of needs is one in which every way of acquiring a member
already requires some member. DDF's subthreshold trap is derived locally
for each such set. The converse in reach_iff uses finite prerequisites.
The parallel stages may use infinitely many encounters at once. Crucially,
receive_iff proves the same test for actually including a specified encounter
in a finite, sequentially justified history. Every closed set touching its
requirements must intersect s. Thus letting one gift in can unlock many
others, but merely touching one of several independent obstructions need
not suffice. This is an existence result, never a promise of delivery.

The ladder has an exact cost of n+1 encounters for encounter n. No round
covers all levels together. If full sight required exhaustive knowledge,
attaining every finite demand would still leave a gap. DDF's
bounded_essential_completion_with_infinite_discovery points to a different
reading. A creature may have everything needed to meet a person while
having endlessly much to learn. sudden_and_gradual compares one and many
acts that yield exactly the same capacities. circular_offer refutes a
test which borrows the result of an encounter to count it as receivable.

The historical graph and living condition are distinct in DDF's
witness_two_clock_breaks_circularity. Its explicit renewal supplies a new
ground and leaves the past true. Our growth rounds are logical dependencies,
not either clock. For the dead we use DDF's Passage criterion separately.
Complete transmission of a nonempty bodily trace inventory with exclusive
ownership warrants the continuing bearer in that theory. A qualitative
copy can match every admissible encounter and report while failing this
test. The renewed body's record, access to it, and a report are different
objects. No breadth of disclosure proves that the original person returned.

A discriminating test for a proposed mechanism is to remove its earliest
protected access and recalculate the closed sets. If the later sight remains
reachable, that earlier form was dispensable. If no first gift can enter,
one needs prior provision, or a different account of simultaneous causation.
For a next model let one disclosure exhaust or displace another ability.
The union argument below would then require fresh evidence of compatibility.
Scripture does not specify this dependency relation or settle trace physics.

Primary texts consulted
* https://www.biblegateway.com/passage/?search=Exodus+33&version=KJV
* https://bible.usccb.org/bible/1john/3
* https://bible.usccb.org/bible/2corinthians/3
* https://www.biblegateway.com/passage/?search=2+Corinthians+3%3A12-18&version=NRSVUE
* https://www.biblegateway.com/passage/?search=1+Corinthians+15%3A35-58&version=KJV
-/

namespace DDF.Explorations.Q20

open DDF.FrontierDiscovery.ConstitutiveBearerTwoClockRestorationAndStagePrivation

variable {A E : Type*}

structure Gifts (A E : Type*) where
  needs : E → Finset A
  gives : E → Set A

variable (g : Gifts A E)

def step (s : Set A) : Set A :=
  {a | a ∈ s ∨ ∃ e, a ∈ g.gives e ∧ ∀ b ∈ g.needs e, b ∈ s}

def stages (s : Set A) : ℕ → Set A
  | 0 => s
  | n + 1 => step g (stages s n)

/-- A local obstruction, testable when both inventories and membership are decidable and finite.
Every way to receive anything in B already depends on something in B. -/
def ClosedNeed (B : Set A) : Prop :=
  ∀ e a, a ∈ g.gives e → a ∈ B → ∃ b ∈ g.needs e, b ∈ B

theorem outside_step {B s : Set A} (h : ClosedNeed g B) (hs : Disjoint B s) :
    Disjoint B (step g s) := by
  refine Set.disjoint_left.mpr ?_
  intro a ha hit
  rcases hit with mem | ⟨e, got, ready⟩
  · exact Set.disjoint_left.mp hs ha mem
  · obtain ⟨b, need, hb⟩ := h e a got ha
    exact Set.disjoint_left.mp hs hb (ready b need)

/-- This embeds the local test in DDF's existing reception obstruction.
The absorbing region follows from the gifts, without an orbit premise. -/
noncomputable def barrier (B : Set A) (h : ClosedNeed g B) :
    ReceptionCircularitySystem (Set A) := by
  classical
  refine ⟨fun s => if Disjoint B s then 0 else 1, 1, step g, ?_⟩
  intro s hs
  by_cases e : Disjoint B s
  · simp [outside_step g h e]
  · simp [e] at hs

theorem blocked {B s : Set A} (h : ClosedNeed g B) (hs : Disjoint B s) (n : ℕ) :
    Disjoint B (stages g s n) := by
  classical
  have start : (barrier g B h).cap s < (barrier g B h).repairThreshold := by
    simp [barrier, hs]
  have same (i : ℕ) : closedOrbit (barrier g B h) s i = stages g s i := by
    induction i with
    | zero => rfl
    | succ i ih => rw [closedOrbit, ih]; rfl
  have trapped := closed_self_update_cannot_cross_threshold (barrier g B h) s start n
  rw [same] at trapped
  by_contra miss
  simp [barrier, miss] at trapped

theorem accumulates (s : Set A) : Monotone (stages g s) :=
  monotone_nat_of_le_succ fun _ _ h => Or.inl h

theorem finite_ready (s : Set A) (F : Finset A)
    (ready : ∀ b ∈ F, ∃ n, b ∈ stages g s n) :
    ∃ n, ∀ b ∈ F, b ∈ stages g s n := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert a F _ ih =>
    obtain ⟨n, hn⟩ := ready a (Finset.mem_insert_self _ _)
    obtain ⟨m, hm⟩ := ih fun b hb => ready b (Finset.mem_insert_of_mem hb)
    refine ⟨max n m, fun b hb => ?_⟩
    rcases Finset.mem_insert.mp hb with rfl | old
    · exact accumulates g s (le_max_left _ _) hn
    · exact accumulates g s (le_max_right _ _) (hm b old)

/-- Exact converse. Every unreachable ability belongs to a closed set of
unmet prerequisites. The total initial supply must intersect each
such obstruction that contains the target. -/
theorem reach_iff (s : Set A) (a : A) :
    (∃ n, a ∈ stages g s n) ↔
    ∀ B, ClosedNeed g B → a ∈ B → ¬ Disjoint B s := by
  constructor
  · rintro ⟨n, hn⟩ B h ha dis
    exact Set.disjoint_left.mp (blocked g h dis n) ha hn
  · intro hit
    by_contra miss
    let B := {b | ¬ ∃ n, b ∈ stages g s n}
    have closed : ClosedNeed g B := by
      intro e b granted hb
      by_contra! no
      obtain ⟨n, hn⟩ := finite_ready g s (g.needs e) (fun c hc => by
        by_contra notYet
        exact no c hc notYet)
      exact hb ⟨n+1, Or.inr ⟨e, granted, hn⟩⟩
    exact hit B closed miss (Set.disjoint_left.mpr fun _ h hs => h ⟨0, hs⟩)

theorem preparation_iff (s : Set A) (F : Finset A) :
    (∃ n, ∀ b ∈ F, b ∈ stages g s n) ↔
    ∀ B, ClosedNeed g B → (∃ b ∈ F, b ∈ B) → ¬ Disjoint B s := by
  constructor
  · rintro ⟨n, hn⟩ B h ⟨b,hb,hit⟩
    exact (reach_iff g s b).mp ⟨n, hn b hb⟩ B h hit
  · exact fun t => finite_ready g s F fun b hb =>
      (reach_iff g s b).mpr fun B h hit => t B h ⟨b, hb, hit⟩


/-! ## From parallel possibility to one finite history -/

section Histories

variable [DecidableEq E]

/-- The capacities after the listed encounters. The set by itself records
no evidence that these encounters could have taken place. -/
def available (s : Set A) (p : Finset E) : Set A :=
  {a | a ∈ s ∨ ∃ e ∈ p, a ∈ g.gives e}

/-- A proof carries a sequential order. A second occurrence of the same
event would add nothing under the persistence and fixed-effect hypotheses. -/
inductive Enacted (s : Set A) : Finset E → Prop
  | start : Enacted s ∅
  | add {p : Finset E} {e : E} (prior : Enacted s p) (fresh : e ∉ p)
      (ready : ∀ a ∈ g.needs e, a ∈ available g s p) : Enacted s (insert e p)

variable {s : Set A} {p q : Finset E}

omit [DecidableEq E] in
theorem available_mono (h : p ⊆ q) : available g s p ⊆ available g s q := by
  rintro a (base | ⟨e, he, grant⟩)
  · exact Or.inl base
  · exact Or.inr ⟨e, h he, grant⟩

/-- Compatible histories can be combined, skipping duplicate encounters. -/
theorem combine (left : Enacted g s p) (right : Enacted g s q) :
    Enacted g s (p ∪ q) := by
  induction right with
  | start => simpa
  | @add r e _ _ ready ih =>
    rw [Finset.union_insert]
    by_cases seen : e ∈ p ∪ r
    · rwa [Finset.insert_eq_of_mem seen]
    · exact .add ih seen fun a ha =>
        available_mono g Finset.subset_union_right (ready a ha)

theorem together (s : Set A) (F : Finset A)
    (each : ∀ a ∈ F, ∃ p, Enacted g s p ∧ a ∈ available g s p) :
    ∃ p, Enacted g s p ∧ ∀ a ∈ F, a ∈ available g s p := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨∅, .start, by simp⟩
  | @insert a F _ ih =>
    obtain ⟨p, hp, got⟩ := each a (Finset.mem_insert_self _ _)
    obtain ⟨q, hq, allF⟩ := ih fun b hb => each b (Finset.mem_insert_of_mem hb)
    refine ⟨p ∪ q, combine g hp hq, fun b hb => ?_⟩
    rcases Finset.mem_insert.mp hb with rfl | old
    · exact available_mono g Finset.subset_union_left got
    · exact available_mono g Finset.subset_union_right (allF b old)

/-- Trace only the finitely many prerequisites of the requested effect. -/
theorem extract_history (s : Set A) (n : ℕ) (a : A) (ha : a ∈ stages g s n) :
    ∃ p, Enacted g s p ∧ a ∈ available g s p := by
  induction n generalizing a with
  | zero => exact ⟨∅, .start, Or.inl ha⟩
  | succ n ih =>
    rcases ha with old | ⟨e, grant, ready⟩
    · exact ih a old
    obtain ⟨p, hp, done⟩ := together g s (g.needs e) fun b hb => ih b (ready b hb)
    by_cases seen : e ∈ p
    · exact ⟨p, hp, Or.inr ⟨e, seen, grant⟩⟩
    · exact ⟨insert e p, .add hp seen done, Or.inr ⟨e, Finset.mem_insert_self _ _, grant⟩⟩

/-- Every serial history fits within its own cardinality of parallel rounds. -/
theorem bounded_history (h : Enacted g s p) :
    available g s p ⊆ stages g s p.card ∧
    ∀ e ∈ p, ∀ a ∈ g.needs e, a ∈ stages g s p.card := by
  induction h with
  | start => simp [available, stages]
  | @add q e _ fresh ready ih =>
    rw [Finset.card_insert_of_notMem fresh]
    have now := fun a ha => ih.1 (ready a ha)
    constructor
    · rintro a (base | ⟨f, hf, grant⟩)
      · exact Or.inl (ih.1 (Or.inl base))
      rcases Finset.mem_insert.mp hf with rfl | old
      · exact Or.inr ⟨_, grant, now⟩
      · exact Or.inl (ih.1 (Or.inr ⟨f, old, grant⟩))
    · intro f hf a ha
      rcases Finset.mem_insert.mp hf with rfl | old
      · exact Or.inl (now a ha)
      · exact Or.inl (ih.2 f old a ha)

/-- The named encounter is itself received in a possible finite history.
No fairness condition or predetermined order of presentation is needed. -/
theorem receive_iff (s : Set A) (e : E) :
    (∃ p, Enacted g s p ∧ e ∈ p) ↔
    ∀ B, ClosedNeed g B → (∃ b ∈ g.needs e, b ∈ B) → ¬ Disjoint B s := by
  rw [← preparation_iff]
  constructor
  · rintro ⟨p, hp, he⟩
    exact ⟨p.card, (bounded_history g hp).2 e he⟩
  · rintro ⟨n, ready⟩
    obtain ⟨p, hp, done⟩ := together g s (g.needs e)
      fun a ha => extract_history g s n a (ready a ha)
    by_cases seen : e ∈ p
    · exact ⟨p, hp, seen⟩
    · exact ⟨insert e p, .add hp seen done, Finset.mem_insert_self _ _⟩

/-- In a strictly atomic encounter every prior demand must already be met.
Effects, however extensive, are unrestricted. -/
theorem single_iff (s : Set A) (e : E) :
    Enacted g s {e} ↔ ∀ a ∈ g.needs e, a ∈ s := by
  constructor
  · intro h
    generalize eq : ({e} : Finset E) = p at h
    cases h with
    | start => simp at eq
    | @add q f _ fresh ready =>
      have same : f = e := Finset.mem_singleton.mp (eq.symm ▸ Finset.mem_insert_self f q)
      subst f
      intro a ha
      rcases ready a ha with base | ⟨z, hz, _⟩
      · exact base
      have ze : z = e := Finset.mem_singleton.mp
        (eq.symm ▸ (Finset.mem_insert_of_mem hz : z ∈ insert e q))
      exact (fresh (ze ▸ hz)).elim
  · intro ready
    exact .add .start (by simp) fun a ha => Or.inl (ready a ha)

end Histories

/-! ## The exact cost of gradual disclosure -/
def ladder : Gifts ℕ ℕ where
  needs n := {n}
  gives n := {n+1}

theorem attained_at (n a : ℕ) : a ∈ stages ladder {0} n ↔ a ≤ n := by
  induction n generalizing a with
  | zero => simp [stages]
  | succ n ih =>
    change (a ∈ stages ladder {0} n ∨ ∃ m : ℕ, a ∈ ({m+1} : Set ℕ) ∧
      ∀ b ∈ ({m} : Finset ℕ), b ∈ stages ladder {0} n) ↔ a ≤ n + 1
    simp only [ih, Set.mem_singleton_iff, Finset.mem_singleton, forall_eq]
    constructor
    · rintro (ha | ⟨m,hm,hle⟩) <;> omega
    · intro ha
      by_cases done : a ≤ n
      · exact Or.inl done
      · exact Or.inr ⟨n, by omega, le_rfl⟩

theorem every_finite_demand_but_no_final_round :
    (∀ F : Finset ℕ, ∃ n, ∀ b ∈ F, b ∈ stages ladder {0} n) ∧
    ¬ ∃ n, ∀ b, b ∈ stages ladder {0} n := by
  refine ⟨fun F => finite_ready ladder {0} F
    (fun b _ => ⟨b, (attained_at b b).mpr le_rfl⟩), ?_⟩
  rintro ⟨n, h⟩
  exact Nat.not_succ_le_self n ((attained_at n (n+1)).mp (h _))

theorem ladder_history (n : ℕ) : Enacted ladder {0} (Finset.range n) := by
  induction n with
  | zero => exact .start
  | succ n ih =>
    have step_eq : Finset.range (n+1) = insert n (Finset.range n) := by
      ext i
      simp only [Finset.mem_range, Finset.mem_insert]
      omega
    rw [step_eq]
    refine .add ih (by simp) ?_
    intro a ha
    have ha' : a = n := Finset.mem_singleton.mp ha
    subst a
    cases n with
    | zero => exact Or.inl rfl
    | succ k => exact Or.inr ⟨k, Finset.mem_range.mpr (Nat.lt_succ_self _), rfl⟩

theorem exact_encounter_cost (n k : ℕ) :
    (∃ p, Enacted ladder {0} p ∧ n ∈ p ∧ p.card ≤ k) ↔ n < k := by
  constructor
  · rintro ⟨p, hp, hn, budget⟩
    have hit := (bounded_history ladder hp).1 (show n+1 ∈ available ladder {0} p from
      Or.inr ⟨n, hn, rfl⟩)
    have := (attained_at _ _).mp hit
    omega
  · intro lt
    exact ⟨Finset.range k, ladder_history k, Finset.mem_range.mpr lt, by simp⟩

/-- A presentation with the same entry requirement as the first rung,
but which grants every capacity through a specified height. -/
def sudden (height : ℕ) : Gifts ℕ Unit where
  needs _ := {0}
  gives _ := {a | 0 < a ∧ a ≤ height}

/-- A common endpoint cannot by itself tell us the length of the process. -/
theorem sudden_and_gradual (n : ℕ) :
    Enacted (sudden (n+1)) {0} {()} ∧
    Enacted ladder {0} (Finset.range (n+1)) ∧
    available (sudden (n+1)) {0} {()} = available ladder {0} (Finset.range (n+1)) ∧
    ∀ p, Enacted ladder {0} p → n+1 ∈ available ladder {0} p → n+1 ≤ p.card := by
  refine ⟨(single_iff ..).mpr (by simp [sudden]), ladder_history _, ?_, ?_⟩
  · ext a
    cases a <;> simp [available, ladder, sudden]
  · intro p hp hit
    exact (attained_at _ _).mp ((bounded_history ladder hp).1 hit)

/-- A counterfeit simultaneous solution. The offer contains its own key,
so checking only the proposed final state accepts it. -/
def locked : Gifts ℕ Unit where
  needs _ := {1}
  gives _ := {1}

theorem circular_offer :
    (∀ a ∈ locked.needs (), a ∈ available locked {0} {()}) ∧
    ¬ ∃ p, Enacted locked {0} p ∧ () ∈ p := by
  refine ⟨by simp [locked, available], ?_⟩
  rw [receive_iff]
  intro hit
  have barrierOne : ClosedNeed locked {1} := by
    intro e a _ _
    exact ⟨1, Finset.mem_singleton_self _, rfl⟩
  exact hit {1} barrierOne ⟨1, Finset.mem_singleton_self _, rfl⟩ (by simp)

/-! ## Whose renewed vision? -/

open DDF.Theology.NewCreationResurrectionAndContinuity

/-- The observation path is a function of a renewed record at one age
and the two burdens at that age. Neither observations nor the report get
a hidden bearer identifier. The identity test uses independent traces. -/
theorem indistinguishable_reception [DecidableEq E]
    {Old New Event Bond View Report : Type*}
    (p : Passage Old New) (past : EarthlyPhase Old Event Bond)
    (r : RenewedPhase New Event Bond) {a : Old} {b d : New}
    (returns : Resurrection p past r a b) (copy : ReplacementCopy p r a d)
    (age : ℕ) (access : Record New Event Bond → View)
    (capacity : View → ℕ → ℕ → Set A) (tell : View → Set A → Report) :
    let view := fun x => access (r.memory age x)
    let seed := fun x => capacity (view x) (r.decay age x) (r.corruption age x)
    p.sameBearer a b ∧ ¬ p.sameBearer a d ∧
      ∀ events, (Enacted g (seed b) events ↔ Enacted g (seed d) events) ∧
        tell (view b) (available g (seed b) events) =
          tell (view d) (available g (seed d) events) := by
  obtain ⟨other, edge, alike, apart⟩ := copy
  obtain rfl := p.partialMatching.noSplit edge returns.1.1
  refine ⟨(p.continuity_tests ..).1.mpr edge,
    fun same => apart (p.partialMatching.noSplit edge ((p.continuity_tests ..).1.mp same)), ?_⟩
  obtain ⟨memory, decay, corruption⟩ := alike age
  intro events
  dsimp only
  rw [memory, decay, corruption]
  exact ⟨Iff.rfl, rfl⟩

end DDF.Explorations.Q20

open Lean in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for (name, _) in (← getEnv).constants.map₂.toList do
    for dep in ← collectAxioms name do
      unless allowed.contains dep do
        throwError "{name} depends on {dep}"




