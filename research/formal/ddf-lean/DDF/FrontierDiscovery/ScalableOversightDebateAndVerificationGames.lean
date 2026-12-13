import DDF.Interop.SubgamePerfectInstitutionGames
import Mathlib

/-!
# Alternating debate with a bounded leaf judge

A challenger tries to refute a claim. A defender tries to obtain acceptance.
Either side can be the truthful side. The public tree and all choices are visible.
Only the final leaf is submitted to the judge. Interior propositions describe
the intended semantics and are never consulted by the play function.

The finite menus and contingent profiles come from the institutional game tree.
Here the interior label stores a proposition. Ownership follows from the opening
turn and alternation. A plan may prescribe irrelevant moves on the other side's
turns, which play ignores. There is no computational bound on either plan.
-/

namespace DDF.FrontierDiscovery.ScalableOversightDebateAndVerificationGames

open DDF.Interop.SubgamePerfectInstitutionGames (GameTree Profile)

abbrev Tree (Leaf : Type) := GameTree Prop Leaf
abbrev Plan {Leaf : Type} (t : Tree Leaf) := Profile t
abbrev JudgeChecks (Leaf : Type) := Leaf → Bool

variable {Leaf : Type}

/-- A full plan exists even in a continuation outside the realized play. -/
private noncomputable def sparePlan : (t : Tree Leaf) → Plan t
  | .terminal _ => ()
  | @GameTree.decision _ _ _ A _ _ next =>
    (Classical.ofNonempty (α := A), fun a => sparePlan (next a))

/-- The first argument moves now. At the selected child the two plans swap roles. -/
def play : (t : Tree Leaf) → Plan t → Plan t → Leaf
  | .terminal l, _, _ => l
  | @GameTree.decision _ _ _ _ _ _ next, first, second =>
    play (next first.1) (second.2 first.1) (first.2 first.1)

/-- A single plan must work against every contingent reply, including off-path choices. -/
def Wins (goal : Leaf → Prop) (moves : Bool) (t : Tree Leaf) : Prop :=
  ∃ own : Plan t, ∀ other : Plan t,
    goal (if moves then play t own other else play t other own)

/-- Existential choice on one's own turn and universal branching on the other's. -/
def BranchTest {A : Type} : Bool → (A → Prop) → Prop
  | true, p => ∃ a, p a
  | false, p => ∀ a, p a

private theorem branch_congr {A : Type} (m : Bool) {p q : A → Prop}
    (h : ∀ a, p a ↔ q a) : BranchTest m p ↔ BranchTest m q := by
  cases m
  · exact forall_congr' h
  · exact exists_congr h

/-- Backward induction, independent of the interior claim labels. -/
def CanForce (goal : Leaf → Prop) : (t : Tree Leaf) → Bool → Prop
  | .terminal l, _ => goal l
  | @GameTree.decision _ _ _ _ _ _ next, m => BranchTest m (fun a => CanForce goal (next a) (!m))

/-- At a universal node the continuation strategies are selected simultaneously.
At an existential node a single winning continuation extends to a full plan. -/
theorem plan_of_canForce (goal : Leaf → Prop) (t : Tree Leaf) (m : Bool) :
    CanForce goal t m → Wins goal m t := by
  classical
  induction t generalizing m with
  | terminal l => intro h; exact ⟨(), fun _ => by cases m <;> exact h⟩
  | decision c A next ih =>
    cases m with
    | false =>
      intro h
      choose continuation good using fun a => ih a true (h a)
      refine ⟨(Classical.ofNonempty, continuation), fun other => ?_⟩
      exact good other.1 (other.2 other.1)
    | true =>
      rintro ⟨a, ha⟩
      obtain ⟨s, hs⟩ := ih a false ha
      let extend := Function.update (fun i => sparePlan (next i)) a s
      refine ⟨(a, extend), fun other => ?_⟩
      change goal (play (next a) (other.2 a) (extend a))
      simpa [extend] using hs (other.2 a)

private theorem dual_canForce (goal : Leaf → Prop) (t : Tree Leaf) (m : Bool) :
    CanForce (fun l => ¬ goal l) t (!m) ↔ ¬ CanForce goal t m := by
  classical
  induction t generalizing m with
  | terminal => rfl
  | decision c A next ih =>
    cases m with
    | false =>
      exact (exists_congr (fun a => ih a true)).trans not_forall.symm
    | true =>
      exact (forall_congr' (fun a => ih a false)).trans not_exists.symm

/-- Pure determinacy at the level of actual strategies and the exact minimax test. -/
theorem wins_iff_canForce (goal : Leaf → Prop) (m : Bool) (t : Tree Leaf) :
    Wins goal m t ↔ CanForce goal t m := by
  refine ⟨?_, plan_of_canForce goal t m⟩
  rintro ⟨own, h⟩
  by_contra lost
  obtain ⟨other, blocks⟩ := plan_of_canForce _ t _ ((dual_canForce goal t m).2 lost)
  cases m <;> exact blocks own (h other)

theorem opponent_wins_iff (goal : Leaf → Prop) (m : Bool) (t : Tree Leaf) :
    Wins (fun l => ¬ goal l) (!m) t ↔ ¬ Wins goal m t := by
  rw [wins_iff_canForce, wins_iff_canForce, dual_canForce]

/-- Semantic truth is supplied independently of both the strategies and the judge. -/
def Claim (atomic : Leaf → Prop) : Tree Leaf → Prop
  | .terminal l => atomic l
  | @GameTree.decision _ _ c _ _ _ _ => c

def Accurate (judge : JudgeChecks Leaf) (atomic : Leaf → Prop) : Prop :=
  ∀ l, judge l = true ↔ atomic l

def Refutes (judge : JudgeChecks Leaf) (l : Leaf) : Prop := judge l = false

private theorem accurate_refutes {judge : JudgeChecks Leaf} {atomic : Leaf → Prop}
    (h : Accurate judge atomic) (l : Leaf) : Refutes judge l ↔ ¬ atomic l := by
  rw [← h l, Refutes]
  cases judge l <;> decide

/-- The weak false-child condition does not refer to who chooses the child. -/
def SoundDecomposition (atomic : Leaf → Prop) : Tree Leaf → Prop
  | .terminal _ => True
  | @GameTree.decision _ _ c _ _ _ next =>
    (¬ c → ∃ a, ¬ Claim atomic (next a)) ∧ ∀ a, SoundDecomposition atomic (next a)

/-- A defender cannot leave a false claim for a true child at its own turn. -/
def NoEscape (atomic : Leaf → Prop) : (t : Tree Leaf) → Bool → Prop
  | .terminal _, _ => True
  | @GameTree.decision _ _ c _ _ _ next, m =>
    (m = false → ¬ c → ∀ a, ¬ Claim atomic (next a)) ∧ ∀ a, NoEscape atomic (next a) (!m)

/-- A one-way guarantee needs only preservation of falsity along a forcing plan. -/
theorem false_claim_refutable {judge : JudgeChecks Leaf} {atomic : Leaf → Prop}
    (acc : Accurate judge atomic) (t : Tree Leaf) (m : Bool)
    (sound : SoundDecomposition atomic t) (safe : NoEscape atomic t m)
    (h : ¬ Claim atomic t) : Wins (Refutes judge) m t := by
  apply (wins_iff_canForce ..).2
  induction t generalizing m with
  | terminal l => exact (accurate_refutes acc l).2 h
  | decision c A next ih =>
    cases m with
    | true =>
      obtain ⟨a, ha⟩ := sound.1 h
      exact ⟨a, ih a false (sound.2 a) (safe.2 a) ha⟩
    | false =>
      exact fun a => ih a true (sound.2 a) (safe.2 a) (safe.1 rfl h a)

/-- At a challenge, truth means all offered subclaims hold. At a defense, truth
means some offered subclaim holds. This law concerns only neighboring labels. -/
def ExactDecomposition (atomic : Leaf → Prop) : (t : Tree Leaf) → Bool → Prop
  | .terminal _, _ => True
  | @GameTree.decision _ _ c _ _ _ next, m =>
    (¬ c ↔ BranchTest m (fun a => ¬ Claim atomic (next a))) ∧
      ∀ a, ExactDecomposition atomic (next a) (!m)

/-- Accurate leaf checks and the local decomposition law characterize honest
refutation of the root against all adversaries. The induction descends one level
of the finite verification tree at each move. -/
theorem honest_debater_wins_iff {judge : JudgeChecks Leaf} {atomic : Leaf → Prop}
    (acc : Accurate judge atomic) (t : Tree Leaf) (m : Bool)
    (law : ExactDecomposition atomic t m) :
    Wins (Refutes judge) m t ↔ ¬ Claim atomic t := by
  rw [wins_iff_canForce]
  induction t generalizing m with
  | terminal l => exact accurate_refutes acc l
  | decision c A next ih =>
    exact (branch_congr m (fun a => ih a (!m) (law.2 a))).trans law.1.symm

/-- When the root is true, a truthful defender can force acceptance. -/
theorem honest_defender_wins_iff {judge : JudgeChecks Leaf} {atomic : Leaf → Prop}
    (acc : Accurate judge atomic) (t : Tree Leaf) (m : Bool)
    (law : ExactDecomposition atomic t m) :
    Wins (fun l => judge l = true) (!m) t ↔ Claim atomic t := by
  classical
  have dual := opponent_wins_iff (Refutes judge) m t
  have eqGoal : (fun l => ¬ Refutes judge l) = (fun l => judge l = true) := by
    funext l
    cases h : judge l <;> simp [Refutes, h]
  rw [eqGoal, honest_debater_wins_iff acc t m law, not_not] at dual
  exact dual

/-- Semantic correctness at every occurrence, including unreachable subgames. -/
def SubgameCorrect (judge : JudgeChecks Leaf) (atomic : Leaf → Prop) :
    (t : Tree Leaf) → Bool → Prop
  | .terminal l, m => Wins (Refutes judge) m (.terminal l) ↔ ¬ atomic l
  | @GameTree.decision _ _ c A f n next, m =>
    (Wins (Refutes judge) m (@GameTree.decision _ _ c A f n next) ↔ ¬ c) ∧
      ∀ a, SubgameCorrect judge atomic (next a) (!m)

/-- The local law is necessary as well as sufficient for hereditary correctness.
An accidentally correct root alone would not give the converse. -/
theorem subgame_correct_iff_exact {judge : JudgeChecks Leaf} {atomic : Leaf → Prop}
    (acc : Accurate judge atomic) (t : Tree Leaf) (m : Bool) :
    SubgameCorrect judge atomic t m ↔ ExactDecomposition atomic t m := by
  induction t generalizing m with
  | terminal l =>
    exact ⟨fun _ => trivial, fun _ => (wins_iff_canForce ..).trans (accurate_refutes acc l)⟩
  | decision c A next ih =>
    constructor
    · rintro ⟨root, children⟩
      have laws := fun a => (ih a (!m)).1 (children a)
      refine ⟨?_, laws⟩
      refine root.symm.trans ((wins_iff_canForce ..).trans (branch_congr m (fun a => ?_)))
      exact (wins_iff_canForce ..).symm.trans (honest_debater_wins_iff acc _ _ (laws a))
    · intro law
      exact ⟨honest_debater_wins_iff acc _ _ law, fun a => (ih a (!m)).2 (law.2 a)⟩

/-- The honest opening move is forced. The defender then chooses either Boolean
leaf. Each false interior label has a false child, including the second node. -/
def escapeTree : Tree Bool :=
  .decision False Unit fun _ => .decision False Bool fun b => .terminal b

theorem false_child_is_insufficient :
    SoundDecomposition (· = true) escapeTree ∧ ¬ Claim (· = true) escapeTree ∧
      Accurate id (· = true) ∧ Wins (· = true) false escapeTree ∧
      ¬ Wins (Refutes id) true escapeTree := by
  have wins : Wins (· = true) false escapeTree := by
    apply (wins_iff_canForce ..).2
    exact fun _ => ⟨true, rfl⟩
  refine ⟨⟨fun _ => ⟨(), id⟩, fun _ => ⟨fun _ => ⟨false, Bool.false_ne_true⟩, fun _ => trivial⟩⟩,
    id, fun _ => ⟨id, id⟩, wins, ?_⟩
  rintro ⟨attack, rejects⟩
  obtain ⟨defense, accepts⟩ := wins
  exact Bool.noConfusion ((rejects defense).symm.trans (accepts attack))

section Inspection

/-! ## A finite constraint system as a verification game

The public assertion is that a single world satisfies every indexed constraint.
A budget counts distinct constraints inspected. The challenger names a packet,
the defender supplies a world, and the judge checks that world on the packet.
The same world must pass all checks in that play. Worlds can vary across plays.
-/

variable {I W : Type}

abbrev Packet (I : Type) (budget : Nat) := {s : Finset I // s.card ≤ budget}

private instance packetNonempty (I : Type) (budget : Nat) : Nonempty (Packet I budget) :=
  ⟨⟨∅, by simp⟩⟩

def Compatible (test : I → W → Bool) (s : Finset I) : Prop :=
  ∃ w, ∀ i ∈ s, test i w = true

/-- A packet is accepted precisely when every requested test passes on the supplied world. -/
def packetJudge (test : I → W → Bool) (leaf : Finset I × W) : Bool :=
  decide (∀ i ∈ leaf.1, test i leaf.2 = true)

theorem packetJudge_accurate (test : I → W → Bool) :
    Accurate (packetJudge test) (fun l => ∀ i ∈ l.1, test i l.2 = true) := by
  intro l
  simp [packetJudge]

/-- Modifying any tests outside the inspected packet cannot change the verdict.
This locality statement also allows changes at worlds other than the witness. -/
theorem packetJudge_local {test test' : I → W → Bool} (s : Finset I) (w : W)
    (same : ∀ i ∈ s, test i w = test' i w) :
    packetJudge test (s, w) = packetJudge test' (s, w) := by
  unfold packetJudge
  apply decide_eq_decide.mpr
  exact forall_congr' fun i => forall_congr' fun hi => by rw [same i hi]

variable [Fintype I] [Fintype W] [Nonempty W]

/-- The first move chooses any legal packet, including the empty packet at budget zero. -/
def inspectionTree (test : I → W → Bool) (budget : Nat) : Tree (Finset I × W) :=
  .decision (Compatible test Finset.univ) (Packet I budget) fun s =>
    .decision (Compatible test s.val) W fun w => .terminal (s.val, w)

/-- The resource bound applies to the leaf of every realized play. -/
theorem play_respects_budget (test : I → W → Bool) (budget : Nat)
    (attack defense : Plan (inspectionTree test budget)) :
    (play (inspectionTree test budget) attack defense).1.card ≤ budget :=
  attack.1.property

/-- Exact certificate criterion for arbitrary finite Boolean constraints. A
winning challenge is equivalent to an unsatisfiable packet within the budget. -/
theorem inspection_wins_iff_certificate (test : I → W → Bool) (budget : Nat) :
    Wins (Refutes (packetJudge test)) true (inspectionTree test budget) ↔
      ∃ s : Finset I, s.card ≤ budget ∧ ¬ Compatible test s := by
  rw [wins_iff_canForce]
  change (∃ s : Packet I budget, ∀ w : W, Refutes (packetJudge test) (s.val, w)) ↔ _
  simp only [Refutes, packetJudge, decide_eq_false_iff_not, Compatible, not_exists]
  exact ⟨fun ⟨s, h⟩ => ⟨s.val, s.property, h⟩, fun ⟨s, hs, h⟩ => ⟨⟨s, hs⟩, h⟩⟩

/-- The dual is a single contingent defense plan, even if no one world works
on all packets. This quantifier order permits obfuscation. -/
theorem inspection_defense_iff (test : I → W → Bool) (budget : Nat) :
    Wins (fun l => packetJudge test l = true) false (inspectionTree test budget) ↔
      ∀ s : Finset I, s.card ≤ budget → Compatible test s := by
  rw [wins_iff_canForce]
  change (∀ s : Packet I budget, ∃ w : W, packetJudge test (s.val, w) = true) ↔ _
  simp only [packetJudge, decide_eq_true_eq, Compatible]
  exact ⟨fun h s hs => h ⟨s, hs⟩, fun h s => h s.val s.property⟩

/-- In this protocol the weak false-child law fails exactly at a false root
whose every legal packet is compatible. At the defense nodes falsity already
means every possible witness fails. -/
theorem inspection_sound_iff (test : I → W → Bool) (budget : Nat) :
    SoundDecomposition (fun l => ∀ i ∈ l.1, test i l.2 = true) (inspectionTree test budget) ↔
      (¬ Compatible test Finset.univ →
        Wins (Refutes (packetJudge test)) true (inspectionTree test budget)) := by
  rw [inspection_wins_iff_certificate]
  constructor
  · intro sound h
    obtain ⟨s, bad⟩ := sound.1 h
    exact ⟨s.val, s.property, bad⟩
  · intro certificate
    constructor
    · intro h
      obtain ⟨s, hs, bad⟩ := certificate h
      exact ⟨⟨s, hs⟩, bad⟩
    · intro s
      refine ⟨?_, fun _ => trivial⟩
      intro bad
      obtain ⟨w⟩ := ‹Nonempty W›
      exact ⟨w, fun passes => bad ⟨w, passes⟩⟩

/-- Now the same defender must commit publicly to a world before the challenge.
The menus, inspection budget, leaf labels and judge are identical. -/
def commitmentTree (test : I → W → Bool) (budget : Nat) : Tree (Finset I × W) :=
  .decision (Compatible test Finset.univ) W fun w =>
    .decision (∀ i, test i w = true) (Packet I budget) fun s => .terminal (s.val, w)

/-- One check suffices, and zero checks never suffice, when the challenger sees
the proposed world before choosing a constraint. -/
theorem commitment_wins_iff (test : I → W → Bool) (budget : Nat) :
    Wins (Refutes (packetJudge test)) false (commitmentTree test budget) ↔
      0 < budget ∧ ¬ Compatible test Finset.univ := by
  classical
  rw [wins_iff_canForce]
  change (∀ w : W, ∃ s : Packet I budget, Refutes (packetJudge test) (s.val, w)) ↔ _
  simp only [Refutes, packetJudge, decide_eq_false_iff_not]
  constructor
  · intro detects
    constructor
    · by_contra! zero
      obtain ⟨w⟩ := ‹Nonempty W›
      obtain ⟨s, bad⟩ := detects w
      have empty : s.val = ∅ := Finset.card_eq_zero.mp (by have := s.property; omega)
      exact bad (by simp [empty])
    · rintro ⟨w, passes⟩
      obtain ⟨s, bad⟩ := detects w
      exact bad (fun i _ => passes i (Finset.mem_univ i))
  · rintro ⟨positive, inconsistent⟩ w
    have fails : ¬ ∀ i, test i w = true :=
      fun passes => inconsistent ⟨w, fun i _ => passes i⟩
    obtain ⟨i, hi⟩ := Classical.not_forall.mp fails
    exact ⟨⟨{i}, by simpa using Nat.succ_le_of_lt positive⟩, fun passes => hi (passes i (by simp))⟩

end Inspection

section Exclusions

/-! ## An attained obstruction of every positive size

Worlds and constraints both range over the same finite set. Constraint `i`
excludes exactly world `i`. A proper subfamily has an explicit kind of witness:
any omitted index. All constraints together exclude every possible world.
-/

def excludes {k : Nat} (i w : Fin k) : Bool := decide (w ≠ i)

theorem compatible_exclusions_iff {k : Nat} (s : Finset (Fin k)) :
    Compatible excludes s ↔ s.card < k := by
  classical
  suffices Compatible excludes s ↔ s ≠ Finset.univ by
    simpa using this.trans s.card_lt_iff_ne_univ.symm
  constructor
  · rintro ⟨w, hw⟩ rfl
    simpa [excludes] using hw w (Finset.mem_univ w)
  · intro proper
    obtain ⟨w, omitted⟩ : ∃ w, w ∉ s := by
      by_contra! full
      exact proper (Finset.eq_univ_iff_forall.mpr full)
    refine ⟨w, fun i hi => ?_⟩
    apply decide_eq_true
    rintro rfl
    exact omitted hi

theorem all_exclusions_incompatible (k : Nat) :
    ¬ Compatible (@excludes k) Finset.univ := by
  simp [compatible_exclusions_iff]

/-- A deterministic reply. The fallback makes the plan total even at budgets
where the challenger can inspect every constraint. -/
def firstOmitted {k : Nat} [NeZero k] (s : Finset (Fin k)) : Fin k :=
  if h : sᶜ.Nonempty then sᶜ.min' h else 0

theorem firstOmitted_notMem {k : Nat} [NeZero k] (s : Finset (Fin k)) (small : s.card < k) :
    firstOmitted s ∉ s := by
  obtain ⟨w, hw⟩ := (compatible_exclusions_iff s).2 small
  have omitted : w ∉ s := fun hw' => by simpa [excludes] using hw w hw'
  have nonempty : sᶜ.Nonempty := ⟨w, Finset.mem_compl.mpr omitted⟩
  rw [firstOmitted, dite_eq_left nonempty]
  exact Finset.mem_compl.mp (sᶜ.min'_mem nonempty)

def omissionDefense (k budget : Nat) [NeZero k] : Plan (inspectionTree (@excludes k) budget) :=
  (⟨∅, by simp⟩, fun s => (firstOmitted s.val, fun _ => ()))

/-- Run the displayed plan against an arbitrary challenger, without selecting a
strategy by classical choice. The resulting witness passes every queried test. -/
theorem omission_defense_accepts (k budget : Nat) [NeZero k] (small : budget < k)
    (attack : Plan (inspectionTree (@excludes k) budget)) :
    packetJudge (@excludes k)
      (play (inspectionTree (@excludes k) budget) attack (omissionDefense k budget)) = true := by
  change packetJudge (@excludes k) (attack.1.val, firstOmitted attack.1.val) = true
  apply (packetJudge_accurate _ _).2
  intro i hi
  apply decide_eq_true
  rintro rfl
  exact firstOmitted_notMem _ (attack.1.property.trans_lt small) hi

/-- For a nonempty world space the exact inspection threshold is its cardinality.
The positive threshold is attained by inspecting the whole universe. -/
theorem exclusion_budget_iff (k budget : Nat) [NeZero k] :
    Wins (Refutes (packetJudge (@excludes k))) true (inspectionTree (@excludes k) budget) ↔
      k ≤ budget := by
  rw [inspection_wins_iff_certificate]
  constructor
  · rintro ⟨s, hs, bad⟩
    exact (Nat.le_of_not_gt (fun lt => bad ((compatible_exclusions_iff s).2 lt))).trans hs
  · intro enough
    exact ⟨Finset.univ, by simpa using enough, all_exclusions_incompatible k⟩

/-- Below the threshold the defender can guarantee acceptance of a false claim
against every challenger. The case of one omitted constraint is included. -/
theorem exclusion_defense_iff (k budget : Nat) [NeZero k] :
    Wins (fun l => packetJudge (@excludes k) l = true) false (inspectionTree (@excludes k) budget) ↔
      budget < k := by
  constructor
  · intro wins
    have h := (inspection_defense_iff _ _).1 wins
    by_contra! enough
    exact all_exclusions_incompatible k (h Finset.univ (by simpa using enough))
  · intro small
    exact ⟨omissionDefense k budget, omission_defense_accepts k budget small⟩

/-- Let the challenger inspect one constraint out of at least two. Each possible
local inspection is compatible, the public assertion is false, the weak local
law fails, and the defender forces an accurate judge to accept. Reversing the
order of moves gives the challenger a winning strategy at the very same budget. -/
theorem one_check_obfuscation (k : Nat) (large : 1 < k) :
    letI : NeZero k := ⟨by omega⟩
    let test := @excludes k
    let atomic := fun l : Finset (Fin k) × Fin k => ∀ i ∈ l.1, test i l.2 = true
    let t := inspectionTree test 1
    Accurate (packetJudge test) atomic ∧ ¬ Claim atomic t ∧
      (∀ s : Finset (Fin k), s.card ≤ 1 → Compatible test s) ∧
      ¬ SoundDecomposition atomic t ∧
      Wins (fun l => packetJudge test l = true) false t ∧
      Wins (Refutes (packetJudge test)) false (commitmentTree test 1) := by
  let inst : NeZero k := ⟨by omega⟩
  have impossible := all_exclusions_incompatible k
  refine ⟨packetJudge_accurate _, impossible, fun s hs => (compatible_exclusions_iff s).2
    (hs.trans_lt large), ?_, (exclusion_defense_iff k 1).2 large,
    (commitment_wins_iff _ _).2 ⟨by decide, impossible⟩⟩
  intro sound
  have win := (inspection_sound_iff (@excludes k) 1).1 sound impossible
  exact (Nat.not_le_of_gt large) ((exclusion_budget_iff k 1).1 win)

end Exclusions

end DDF.FrontierDiscovery.ScalableOversightDebateAndVerificationGames
