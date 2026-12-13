import DDF.Foundations.ModalAndOntology
import Mathlib.Data.Finset.Card
import Mathlib.Logic.Relation
import Mathlib.Order.WellFounded
import Mathlib.Tactic.NormNum

/-!
# Reductive and functionalist physicalism

Primitive substance kinds, physical transition laws, and interpretations of a
functional role enter the comparison at different places. Every comparison is
relative to an explicit inventory, class of possible worlds, or observation map.
-/

namespace DDF.Rivals.ReductivePhysicalism

section Ontology

variable {K : Type*}

/-- Many particles, organisms and implementations can instantiate one primitive kind. -/
def SinglePhysicalSubstance (inventory : Finset K) (physical : K) : Prop :=
  inventory = {physical}

/-- The comparator counts both corporeal substance and a personal divine source as primitive. -/
def PersonalTheistInventory (inventory : Finset K) (physical divine : K) : Prop :=
  physical ∈ inventory ∧ divine ∈ inventory ∧ divine ≠ physical

theorem fewer_primitive_kinds {p t : Finset K} {physical divine : K}
    (hp : SinglePhysicalSubstance p physical) (ht : PersonalTheistInventory t physical divine) :
    p.card < t.card := by
  subst p
  apply Finset.card_lt_card
  exact (Finset.ssubset_iff_of_subset (Finset.singleton_subset_iff.mpr ht.1)).2
    ⟨divine, ht.2.1, by simpa using ht.2.2⟩

theorem economy_prior_advantage {Weight : Type*} [Preorder Weight] {p t : Finset K}
    {physical divine : K} (hp : SinglePhysicalSubstance p physical)
    (ht : PersonalTheistInventory t physical divine) {weight : ℕ → Weight}
    (simplicity : StrictAnti weight) : weight t.card < weight p.card :=
  simplicity (fewer_primitive_kinds hp ht)

/-- An inventory counting only a divine primitive and treating matter as derivative ties. -/
theorem kind_count_comparators :
    let p : Finset Bool := {false}
    let t : Finset Bool := {false, true}
    SinglePhysicalSubstance p false ∧ PersonalTheistInventory t false true ∧
      p.card < t.card ∧ p.card = ({true} : Finset Bool).card ∧
      (1 : Rat) / (1 + t.card) < (1 : Rat) / (1 + p.card) := by
  unfold SinglePhysicalSubstance PersonalTheistInventory
  dsimp only
  refine ⟨by decide, by decide, by decide, by decide, ?_⟩
  rw [show ({false, true} : Finset Bool).card = 2 by decide,
    show ({false} : Finset Bool).card = 1 by decide]
  norm_num

end Ontology

/-- A total physical law fixes the complete response to every physical
intervention. LawValue may be a next microstate, a nonempty set of successors,
or a probability distribution over successors. For a stochastic theory the
response includes the chances. The input can include a subsystem's environment. -/
def CausalClosure {W M I LawValue : Type*} (micro : W → M) (response : W → I → LawValue) : Prop :=
  ∃ law : M → I → LawValue, ∀ w i, response w i = law (micro w) i

theorem closure_preserves_interventions {W M I L : Type*} {micro : W → M} {response : W → I → L}
    (closed : CausalClosure micro response) {w v : W} (same : micro w = micro v) (i : I) :
    response w i = response v i := by
  obtain ⟨law, correct⟩ := closed
  rw [correct w i, correct v i, same]

/-- The number of successful tickets among four equiprobable tickets encodes
the entire binary distribution. Both rates below give both outcomes positive chance. -/
def successfulTickets (bit : Bool) : Fin 5 := if bit then 3 else 1

theorem closure_distinguishes_chances_from_support :
    (∀ bit outcome : Bool, ∃ ticket : Fin 4,
      decide (ticket.val < (successfulTickets bit).val) = outcome) ∧
    CausalClosure (Prod.fst : Bool × Bool → Bool) (fun w (_ : Unit) => successfulTickets w.1) ∧
    ¬ CausalClosure (Prod.fst : Bool × Bool → Bool) (fun w (_ : Unit) => successfulTickets w.2) := by
  refine ⟨by decide, ⟨fun m _ => successfulTickets m, fun _ _ => rfl⟩, ?_⟩
  intro closed
  have impossible := closure_preserves_interventions closed (w := (false, false))
    (v := (false, true)) rfl ()
  exact (by decide : successfulTickets false ≠ successfulTickets true) impossible

def SupervenienceOnMicrophysics {W M Q : Type*} (micro : W → M) (quality : W → Q) : Prop :=
  ∀ u v, micro u = micro v → quality u = quality v

/-- On realized states a supervenient property has exactly one extensional reduction.
The interpretation of the property is already fixed in this theorem. -/
theorem supervenience_iff_unique_decoder {W M Q : Type*} (micro : W → M) (q : W → Q) :
    SupervenienceOnMicrophysics micro q ↔
      ∃! decode : Set.range micro → Q, ∀ w, decode ⟨micro w, w, rfl⟩ = q w := by
  constructor
  · intro h
    obtain ⟨decode, agrees⟩ := (DDF.Foundations.ModalAndOntology.readout_exists_iff micro q).mpr h
    exact ⟨decode, agrees, fun other ho => funext fun ⟨_, w, rfl⟩ => (ho w).trans (agrees w).symm⟩
  · rintro ⟨decode, agrees, _⟩
    exact (DDF.Foundations.ModalAndOntology.readout_exists_iff micro q).mp ⟨decode, agrees⟩

section NaturalHarm

/-- Equiprobable exogenous shocks share a denominator. The input set records
which shocks injure an exposed organism under unassisted physical dynamics.
A protector can leave a shock's harm in place, e.g. for a sufficient reason. -/
def residualHarm {S : Type*} (hazards : Finset S) (permission : Option (S → Bool)) : Finset S :=
  match permission with
  | none => hazards
  | some permit => hazards.filter (fun s => permit s = true)

theorem personal_penalty_iff {S : Type*} (hazards : Finset S) (permit : S → Bool) :
    (residualHarm hazards (some permit)).card < (residualHarm hazards none).card ↔
      ∃ s ∈ hazards, permit s = false := by
  change (hazards.filter _).card < hazards.card ↔ _
  rw [lt_iff_le_and_ne, and_iff_right (Finset.card_filter_le ..), Ne, Finset.card_filter_eq_iff]
  simp

/-- Two damaging shocks and a harmless third exposure. One damaging shock has
a sufficient permission, the other is prevented under the protective policy. -/
theorem natural_harm_witness :
    let hazards : Finset (Fin 3) := {0, 1}
    (residualHarm hazards none).card = 2 ∧
      (residualHarm hazards (some (fun s => decide (s = 1)))).card = 1 ∧
      residualHarm hazards (some (fun _ => true)) = residualHarm hazards none := by decide

/-- The state records whether an organism is uninjured. A severe exposure
injures it. The third exposure leaves its condition intact. -/
def unassisted (intact : Bool) (shock : Fin 3) : Bool := intact && decide (shock = 2)

theorem closed_natural_hazard :
    CausalClosure (id : Bool → Bool) unassisted ∧
      (∀ shock : Fin 3, unassisted true shock = false ↔ shock ∈ ({0, 1} : Finset (Fin 3))) ∧
      unassisted true 2 ≠ unassisted true 1 := by
  exact ⟨⟨unassisted, fun _ _ => rfl⟩, by decide⟩

end NaturalHarm

namespace Agency

/-- A finite memory of reports about a binary environment. Each report
incompatible with the proposed belief incurs one unit of predictive loss. -/
def mismatches (reports : List Bool) (belief : Bool) : ℕ := reports.count (!belief)

def beliefFrom (reports : List Bool) : Bool :=
  decide (reports.count false < reports.count true)

theorem belief_minimizes_disagreement (reports : List Bool) (alternative : Bool) :
    mismatches reports (beliefFrom reports) ≤ mismatches reports alternative := by
  by_cases h : reports.count false < reports.count true
  · cases alternative <;> simp [beliefFrom, mismatches, h, Nat.le_of_lt h]
  · cases alternative <;> simp [beliefFrom, mismatches, h, Nat.le_of_not_gt h]

/-- Independent of the order or source of the errors. If accurate reports
strictly outnumber corrupted ones, truth is the unique loss minimizer. -/
theorem strict_majority_recovers_truth (reports : List Bool) (truth : Bool)
    (reliable : reports.count (!truth) < reports.count truth) :
    beliefFrom reports = truth ∧
      ∀ guess, guess ≠ truth → mismatches reports truth < mismatches reports guess := by
  cases truth <;> simp only [Bool.not_false, Bool.not_true] at reliable
  · exact ⟨by simp [beliefFrom, Nat.not_lt_of_ge reliable.le],
      by intro guess other; cases guess <;> simp_all [mismatches]⟩
  · exact ⟨by simp [beliefFrom, reliable],
      by intro guess other; cases guess <;> simp_all [mismatches]⟩

/-- The same final cue yields opposite beliefs after different evidence histories.
Fresh observations can reverse an initially mistaken belief. -/
theorem memory_and_revision :
    beliefFrom ([false, false] ++ [true]) = false ∧
    beliefFrom ([true, true] ++ [true]) = true ∧
    beliefFrom ([false, false] ++ [true, true, true]) = true := by decide

inductive Command | raise | lower | hold
  deriving DecidableEq

def effect : Command → ℕ → ℕ
  | .raise, n => n + 1
  | .lower, n => n - 1
  | .hold, n => n

/-- A goal is a physical control input. At the same reading different goals
can call for opposite interventions. -/
def policy (goal reading : ℕ) : Command :=
  if reading < goal then .raise else if goal < reading then .lower else .hold

structure Sensors where
  first : ℕ
  second : ℕ
  third : ℕ

def Sensors.reading (s : Sensors) : ℕ := if s.first = s.second then s.first else s.third

def Sensors.AccuratePair (s : Sensors) (actual : ℕ) : Prop :=
  (s.first = actual ∧ s.second = actual) ∨ (s.first = actual ∧ s.third = actual) ∨
    (s.second = actual ∧ s.third = actual)

theorem majority_correct {s : Sensors} {n : ℕ} (h : s.AccuratePair n) : s.reading = n := by
  unfold Sensors.reading
  rcases h with h | h | h <;> split <;> simp_all

/-- A hardware implementation must respect each intervention, even commands
the policy would not choose on its observed trajectory. -/
structure Realizer (H : Type*) where
  level : H → ℕ
  applyCommand : Command → H → H
  implements : ∀ c h, level (applyCommand c h) = effect c (level h)

def counter : Realizer ℕ := ⟨id, effect, fun _ _ => rfl⟩

def stack : Realizer (List Unit) where
  level := List.length
  applyCommand
    | .raise, xs => () :: xs
    | .lower, xs => xs.tail
    | .hold, xs => xs
  implements := by intro c xs; cases c <;> cases xs <;> rfl

def Realizer.execute {H : Type*} (r : Realizer H) (commands : List Command) (h : H) : H :=
  commands.foldl (fun state c => r.applyCommand c state) h

/-- Equality of functional states persists under every finite intervention sequence. -/
theorem multiple_realization {H J : Type*} (r : Realizer H) (s : Realizer J)
    (commands : List Command) {h : H} {j : J} (same : r.level h = s.level j) :
    r.level (r.execute commands h) = s.level (s.execute commands j) := by
  induction commands generalizing h j with
  | nil => exact same
  | cons c cs ih => exact ih ((r.implements c h).trans
        ((congrArg (effect c) same).trans (s.implements c j).symm))

def error (goal level : ℕ) : ℕ := (level - goal) + (goal - level)

theorem error_after_feedback (goal level : ℕ) :
    error goal (effect (policy goal level) level) = error goal level - 1 := by
  unfold policy
  split
  · simp only [effect, error]; omega
  · split <;> simp only [effect, error] <;> omega

def trajectory {H : Type*} (r : Realizer H) (goal : ℕ) (sense : ℕ → H → Sensors)
    (initial : H) : ℕ → H
  | 0 => initial
  | n + 1 =>
    let h := trajectory r goal sense initial n
    r.applyCommand (policy goal (sense n h).reading) h

/-- One sensor may report an arbitrary value on every round, and the faulty
channel may change. The residual error is exact, including after convergence. -/
theorem closed_loop_error {H : Type*} (r : Realizer H) (goal : ℕ) (sense : ℕ → H → Sensors)
    (reliable : ∀ t h, (sense t h).AccuratePair (r.level h)) (initial : H) (n : ℕ) :
    error goal (r.level (trajectory r goal sense initial n)) = error goal (r.level initial) - n := by
  induction n with
  | zero => simp [trajectory]
  | succ n ih =>
    simp only [trajectory, r.implements, majority_correct (reliable _ _), error_after_feedback, ih]
    omega

theorem tracks_goal {H : Type*} (r : Realizer H) (goal : ℕ) (sense : ℕ → H → Sensors)
    (reliable : ∀ t h, (sense t h).AccuratePair (r.level h)) (initial : H) {n : ℕ}
    (elapsed : error goal (r.level initial) ≤ n) :
    r.level (trajectory r goal sense initial n) = goal := by
  have eqZero := (closed_loop_error r goal sense reliable initial n).trans (Nat.sub_eq_zero_of_le elapsed)
  unfold error at eqZero
  omega

/-- Even an agent with perfect information can remove at most one unit of
error per available actuator command. -/
theorem actuator_lower_bound {H : Type*} (r : Realizer H) (goal : ℕ)
    (commands : List Command) (initial : H) :
    error goal (r.level initial) ≤ commands.length + error goal (r.level (r.execute commands initial)) := by
  have bound (c : Command) (n : ℕ) : error goal n ≤ 1 + error goal (effect c n) := by
    cases c <;> simp only [effect, error] <;> omega
  induction commands generalizing initial with
  | nil => simp [Realizer.execute]
  | cons c cs ih =>
    have stepBound := bound c (r.level initial)
    rw [← r.implements] at stepBound
    have tailBound := ih (r.applyCommand c initial)
    change _ ≤ cs.length + 1 + error goal (r.level (r.execute cs (r.applyCommand c initial)))
    omega

theorem feedback_is_time_optimal {H : Type*} (r : Realizer H) (goal : ℕ) (sense : ℕ → H → Sensors)
    (reliable : ∀ t h, (sense t h).AccuratePair (r.level h)) (initial : H) :
    r.level (trajectory r goal sense initial (error goal (r.level initial))) = goal ∧
    ∀ cs, r.level (r.execute cs initial) = goal → error goal (r.level initial) ≤ cs.length := by
  refine ⟨tracks_goal r goal sense reliable initial (Nat.le_refl _), ?_⟩
  intro cs reached
  simpa [reached, error] using actuator_lower_bound r goal cs initial

theorem noisy_controller_witness :
    let sense := fun (_ : ℕ) (xs : List Unit) => Sensors.mk 19 xs.length xs.length
    (∀ t xs, (sense t xs).AccuratePair xs.length) ∧
      (trajectory stack 3 sense [] 2).length = 2 ∧ (trajectory stack 3 sense [] 7).length = 3 ∧
      policy 0 2 = .lower ∧ policy 4 2 = .raise ∧ policy 2 2 = .hold := by
  exact ⟨fun _ _ => Or.inr (Or.inr ⟨rfl, rfl⟩), by decide⟩

/-- The world description repeats a stack under two descriptive labels. Its
transition, level and commands require one substance kind and a closed physical law. -/
theorem physical_controller_model :
    let micro := Prod.fst (β := Bool) (α := List Unit)
    SinglePhysicalSubstance ({()} : Finset Unit) () ∧
      CausalClosure micro (fun w c => stack.applyCommand c w.1) ∧
      SupervenienceOnMicrophysics micro (fun w => stack.level w.1) ∧
      (∀ cs, counter.level (counter.execute cs 1) = stack.level (stack.execute cs [()])) ∧
      stack.level (stack.applyCommand .raise []) ≠ stack.level [] := by
  refine ⟨rfl, ⟨fun m c => stack.applyCommand c m, fun _ _ => rfl⟩,
    fun _ _ h => congrArg stack.level h, ?_, by decide⟩
  exact fun cs => multiple_realization counter stack cs rfl

end Agency

namespace Experience

/-- Phenomenal poles with fixed meanings across candidate interpretations.
The physical alarm and all public responses to it are available to both candidates. -/
inductive Valence | painful | pleasant
  deriving DecidableEq

def alarmIsPain : Bool → Valence
  | true => .painful
  | false => .pleasant

def alarmIsPleasure : Bool → Valence
  | true => .pleasant
  | false => .painful

theorem two_injective_bridges :
    Function.Injective alarmIsPain ∧ Function.Injective alarmIsPleasure ∧
      ∀ b, alarmIsPain b ≠ alarmIsPleasure b := by decide

theorem fixed_bridge_supervenes {W M : Type*} (micro : W → M) (alarm : M → Bool)
    (bridge : Bool → Valence) :
    SupervenienceOnMicrophysics micro (fun w => bridge (alarm (micro w))) :=
  fun _ _ h => congrArg (fun m => bridge (alarm m)) h

/-- Even supplying the entire microstate and arbitrary functional observations
(including reports or counterfactual behavior) cannot select a common reading across
all injective assignments of the two phenomenal poles. -/
theorem no_unanchored_valence_decoder {M F : Type*} (alarm : M → Bool) (observations : M → F)
    (m : M) : ¬ ∃ readout : M × F → Valence, ∀ bridge : Bool → Valence,
      Function.Injective bridge → readout (m, observations m) = bridge (alarm m) := by
  rintro ⟨_, agrees⟩
  obtain ⟨hp, hq, hne⟩ := two_injective_bridges
  exact hne _ ((agrees _ hp).symm.trans (agrees _ hq))

/-- With the same goal-directed behavior, both alarm values and both phenomenal
poles occur under either interpretation. Each interpretation supervenes on the
complete physical state, including the current reading and set point. -/
theorem inversion_with_realized_poles :
    let alarm := fun m : ℕ × ℕ => decide (Agency.policy m.1 m.2 = .lower)
    let micro := Prod.fst (α := ℕ × ℕ) (β := Bool)
    SupervenienceOnMicrophysics micro (fun w => alarmIsPain (alarm (micro w))) ∧
      SupervenienceOnMicrophysics micro (fun w => alarmIsPleasure (alarm (micro w))) ∧
      (∀ v, ∃ m, alarmIsPain (alarm m) = v ∧ alarmIsPleasure (alarm m) ≠ v) := by
  dsimp only
  let alarm := fun m : ℕ × ℕ => decide (Agency.policy m.1 m.2 = .lower)
  refine ⟨fixed_bridge_supervenes Prod.fst alarm alarmIsPain,
    fixed_bridge_supervenes Prod.fst alarm alarmIsPleasure, ?_⟩
  intro v
  cases v with
  | painful => exact ⟨(0, 1), by decide⟩
  | pleasant => exact ⟨(1, 0), by decide⟩

/-- Calibrating one alarm value suffices, provided both phenomenal poles are distinguished. -/
theorem calibration_iff {bridge : Bool → Valence} (faithful : Function.Injective bridge) :
    bridge true = .painful ↔ bridge = alarmIsPain := by
  constructor
  · intro h
    funext b
    cases b with
    | true => exact h
    | false =>
      cases hf : bridge false with
      | pleasant => rfl
      | painful => exact (Bool.false_ne_true (faithful (hf.trans h.symm))).elim
  · rintro rfl
    rfl

end Experience

namespace Grounding

/-- Nodes are actual physical facts. A grounding edge transmits the dependent's
truth to a necessary condition across worlds. The edge also specifies explanatory
direction, which truth-functional implication by itself does not determine. -/
structure Frame (W F : Type*) where
  actual : W
  holds : W → F → Prop
  actualFacts : ∀ f, holds actual f
  ground : F → F → Prop
  supports : ∀ {g f}, ground g f → ∀ w, holds w f → holds w g

variable {W F : Type*} (G : Frame W F)

def Necessary (f : F) : Prop := ∀ w, G.holds w f

def TerminalBelow (root f : F) : Prop :=
  Relation.ReflTransGen G.ground root f ∧ ¬ ∃ prior, G.ground prior root

def RegressFrom (f : F) : Prop :=
  ∃ chain : ℕ → F, chain 0 = f ∧ ∀ n, G.ground (chain (n + 1)) (chain n)

theorem accessible_has_terminal {f : F} (access : Acc G.ground f) :
    ∃ root, TerminalBelow G root f := by
  obtain ⟨root, hroot, path⟩ := DDF.Foundations.ModalAndOntology.exists_root_of_acc access
  exact ⟨root, path, fun ⟨p, hp⟩ => hroot p hp⟩

/-- These alternatives can coexist on different explanatory branches. Cycles
count as infinite walks. The relay example below has strictly increasing depth. -/
theorem foundation_brute_or_regress (f : F) :
    (∃ root, TerminalBelow G root f ∧ Necessary G root) ∨
    (∃ root, TerminalBelow G root f ∧ ¬ Necessary G root) ∨ RegressFrom G f := by
  by_cases access : Acc G.ground f
  · obtain ⟨root, terminal⟩ := accessible_has_terminal G access
    by_cases h : Necessary G root
    · exact Or.inl ⟨root, terminal, h⟩
    · exact Or.inr (Or.inl ⟨root, terminal, h⟩)
  · exact Or.inr (Or.inr (not_acc_iff_exists_descending_chain.mp access))

/-- A local explanatory demand has exactly the strength needed to rule out
reachable brute termini. Termination of the regress is a separate premise. -/
theorem contingent_explanation_iff (f : F) :
    (∀ x, Relation.ReflTransGen G.ground x f → ¬ Necessary G x → ∃ g, G.ground g x) ↔
      ∀ root, TerminalBelow G root f → Necessary G root := by
  constructor
  · intro explains root h
    by_contra contingent
    exact h.2 (explains root h.1 contingent)
  · intro terminals x path contingent
    by_contra stop
    exact contingent (terminals x ⟨path, stop⟩)

theorem necessary_foundation_of_explanation {f : F} (finiteDescent : ¬ RegressFrom G f)
    (explains : ∀ x, Relation.ReflTransGen G.ground x f → ¬ Necessary G x → ∃ g, G.ground g x) :
    ∃ root, TerminalBelow G root f ∧ Necessary G root := by
  rcases foundation_brute_or_regress G f with h | ⟨root, terminal, contingent⟩ | chain
  · exact h
  · exact (contingent ((contingent_explanation_iff G f).1 explains root terminal)).elim
  · exact (finiteDescent chain).elim

inductive Datum | law | initial
  deriving DecidableEq

/-- A closed binary dynamics. One physical parameter selects hold or flip,
the other selects the initial state. -/
def step (flip state : Bool) : Bool := if flip then !state else state

def history (spec : Bool × Bool) : ℕ → Bool
  | 0 => spec.2
  | n + 1 => step spec.1 (history spec n)

def bruteSpecification : Frame (Bool × Bool) Datum where
  actual := (true, false)
  holds w d := match d with
    | .law => w.1 = true
    | .initial => w.2 = false
  actualFacts d := by cases d <;> rfl
  ground _ _ := False
  supports := fun impossible => impossible.elim

theorem closed_laws_and_seeds_vary_independently :
    (∀ flip : Bool, CausalClosure (id : Bool → Bool)
      (fun w (_ : Unit) => step flip w)) ∧
    history (false, false) 0 = history (true, false) 0 ∧
    history (false, false) 1 ≠ history (true, false) 1 ∧
    history (true, false) 0 ≠ history (true, true) 0 ∧
    ∀ d, TerminalBelow bruteSpecification d d ∧ ¬ Necessary bruteSpecification d := by
  refine ⟨fun flip => ⟨fun m _ => step flip m, fun _ _ => rfl⟩,
    rfl, by decide, by decide, ?_⟩
  intro d
  refine ⟨⟨.refl, fun ⟨_, edge⟩ => edge⟩, ?_⟩
  cases d <;> intro allWorlds <;> exact Bool.noConfusion (allWorlds (false, true))

/-- In this hierarchy the law and seed each have a countable series of prior
enabling conditions. At a world w the conditions from depth w(d) onward hold. -/
def relay : Frame (Datum → ℕ) (Datum × ℕ) where
  actual := fun _ => 0
  holds w f := w f.1 ≤ f.2
  actualFacts _ := Nat.zero_le _
  ground g f := g.1 = f.1 ∧ g.2 = f.2 + 1
  supports := by
    rintro g f ⟨hd, hn⟩ w hw
    rw [hd, hn]
    exact Nat.le_succ_of_le hw

theorem contingent_acyclic_regress (d : Datum) (k : ℕ) :
    RegressFrom relay (d, k) ∧ (∀ f, ¬ Necessary relay f) ∧
      (∀ g f, relay.ground g f → f.2 < g.2) ∧
      ¬ ∃ root, TerminalBelow relay root (d, k) := by
  refine ⟨⟨fun n => (d, k + n), by simp, fun _ => ⟨rfl, rfl⟩⟩, ?_, ?_, ?_⟩
  · intro f h
    exact Nat.not_succ_le_self f.2 (h (fun _ => f.2 + 1))
  · intro g f edge
    exact edge.2 ▸ Nat.lt_succ_self _
  · rintro ⟨root, _, terminal⟩
    exact terminal ⟨(root.1, root.2 + 1), rfl, rfl⟩

/-- An impersonal necessitarian alternative. Freezing the very first output at
true and requiring change at every state jointly determine the whole binary
law and its seed in every admissible specification. -/
theorem structural_constraints_fix_specification (law : Bool → Bool) (seed : Bool)
    (change : ∀ b, law b ≠ b) (boundary : law seed = true) :
    law = Bool.not ∧ seed = false := by
  have uniqueLaw : law = Bool.not := by
    funext b
    cases h : law b <;> cases b <;> first | rfl | exact (change _ h).elim
  subst law
  exact ⟨rfl, by cases seed <;> simp_all⟩

theorem structural_constraints_realized :
    ∃ (law : Bool → Bool) (seed : Bool), (∀ b, law b ≠ b) ∧ law seed = true ∧ law (law seed) ≠ law seed :=
  ⟨Bool.not, false, by decide, rfl, by decide⟩

end Grounding

namespace Survival

/-- A carrier realizes this token of consciousness for this particular subject.
Realization here means constitution, a stronger relation than causal influence. -/
structure Episodes (Subject Token Carrier : Type*) where
  biologicalDeath : Subject → ℕ
  conscious : Subject → ℕ → Token → Prop
  realizes : Carrier → Subject → ℕ → Token → Prop

variable {S E B : Type*} (model : Episodes S E B)

def PhysicallyRealized : Prop :=
  ∀ s t e, model.conscious s t e → ∃ b, model.realizes b s t e

def DisembodiedAfterDeath : Prop :=
  ∃ s t e, model.biologicalDeath s < t ∧ model.conscious s t e ∧ ¬ ∃ b, model.realizes b s t e

theorem excludes_disembodied_iff :
    ¬ DisembodiedAfterDeath model ↔
      ∀ s t e, model.biologicalDeath s < t → model.conscious s t e → ∃ b, model.realizes b s t e := by
  constructor
  · intro incompatible s t e later conscious
    by_contra absent
    exact incompatible ⟨s, t, e, later, conscious, absent⟩
  · rintro realized ⟨s, t, e, later, conscious, absent⟩
    exact absent (realized s t e later conscious)

theorem physicalism_excludes_disembodied (constituted : PhysicallyRealized model) :
    ¬ DisembodiedAfterDeath model :=
  (excludes_disembodied_iff model).2 (fun s t e _ => constituted s t e)

inductive Carrier | organism | device
  deriving DecidableEq

/-- One designated subject, a gap at biological death, and a later physical
implementation. Continuity of the subject is an explicit identity stipulation. -/
def reimplemented : Episodes Unit Unit Carrier where
  biologicalDeath _ := 1
  conscious _ t _ := t = 0 ∨ 2 ≤ t
  realizes c _ t _ := match c with
    | .organism => t = 0
    | .device => 2 ≤ t

theorem grounded_postmortem_case :
    PhysicallyRealized reimplemented ∧ ¬ reimplemented.conscious () 1 () ∧
      (∀ t, 1 < t → reimplemented.conscious () t () ∧
        reimplemented.realizes .device () t () ∧ ¬ reimplemented.realizes .organism () t ()) ∧
      ¬ DisembodiedAfterDeath reimplemented := by
  have realized : PhysicallyRealized reimplemented := by
    rintro _ t _ (h | h)
    · exact ⟨.organism, h⟩
    · exact ⟨.device, h⟩
  exact ⟨realized, by change ¬ (1 = 0 ∨ 2 ≤ 1); decide,
    fun t later => ⟨Or.inr later, later, by change t ≠ 0; omega⟩,
    physicalism_excludes_disembodied _ realized⟩

/-- A counterinterpretation copies a physical clock signal yet assigns no
constituting carrier. Covariance alone cannot yield the exclusion theorem. -/
def clockCorrelate : Episodes Unit Unit Unit where
  biologicalDeath _ := 1
  conscious _ t _ := 2 ≤ t
  realizes _ _ _ _ := False

theorem covariance_without_constitution :
    SupervenienceOnMicrophysics (fun w : ℕ × Bool => w.1)
      (fun w => clockCorrelate.conscious () w.1 ()) ∧
    DisembodiedAfterDeath clockCorrelate := by
  exact ⟨fun _ _ h => congrArg (fun t => clockCorrelate.conscious () t ()) h,
    ⟨(), 2, (), by decide, Nat.le_refl 2, fun ⟨_, impossible⟩ => impossible⟩⟩

end Survival

namespace Normativity

/-- Hold the injury, claimant and actual deliveries fixed while varying
endorsement. Attitudes can themselves be fully physical. -/
def StanceIndependent {L A : Type*} (v : L → A → Prop) : Prop :=
  ∀ l a b, v l a ↔ v l b

def AttitudesOnly {L A : Type*} (v : L → A → Prop) : Prop :=
  ∃ approved : A → Prop, ∀ l a, v l a ↔ approved a

/-- With independent variation of facts and attitudes, a purely endorsement-based
verdict is stance-independent exactly when it is constant over all cases. -/
theorem attitudes_only_boundary {L A : Type*} {v : L → A → Prop} (only : AttitudesOnly v) :
    StanceIndependent v ↔ ∀ l k a b, v l a ↔ v k b := by
  obtain ⟨approve, factors⟩ := only
  constructor
  · intro independent l k a b
    exact (independent l a b).trans ((factors l b).trans (factors k b).symm)
  · exact fun same l => same l l

/-- A physical record with two possible recipients. Which individual sustained
the loss remains part of the record even when an evaluator pools payments. -/
structure Ledger where
  claimant : Bool
  loss : ℕ
  paid : Bool → ℕ

def total (l : Ledger) : ℕ := l.paid false + l.paid true
def VictimPaid (l : Ledger) : Prop := l.loss ≤ l.paid l.claimant
def PooledPayment (l : Ledger) : Prop := l.loss ≤ total l

/-- Ordinary monotonicity, sufficiency of full payment to the injured party,
and rejection of zero payment for a positive loss. -/
structure PaymentCriteria (rule : Ledger → Prop) : Prop where
  monotone : ∀ l paid, (∀ p, l.paid p ≤ paid p) → rule l → rule {l with paid := paid}
  direct_suffices : ∀ l, VictimPaid l → rule l
  empty_fails : ∀ l, 0 < l.loss → total l = 0 → ¬ rule l

theorem paid_le_total (l : Ledger) (p : Bool) : l.paid p ≤ total l := by
  cases p <;> unfold total <;> omega

theorem victim_and_pooled_meet_criteria :
    PaymentCriteria VictimPaid ∧ PaymentCriteria PooledPayment := by
  constructor
  · constructor
    · intro l paid more h
      exact Nat.le_trans h (more _)
    · exact fun _ => id
    · intro l pos zero h
      have bound := paid_le_total l l.claimant
      unfold VictimPaid at h
      omega
  · constructor
    · intro l paid more h
      exact Nat.le_trans h (Nat.add_le_add (more false) (more true))
    · exact fun l h => Nat.le_trans h (paid_le_total l l.claimant)
    · intro l pos zero h
      unfold PooledPayment at h
      omega

/-- All units go to one recipient. The injured party here is the first person. -/
def award (recipient : Bool) (units : ℕ) : Ledger :=
  ⟨false, units, fun p => if p = recipient then units else 0⟩

def aggregateRecord (l : Ledger) : Bool × ℕ × ℕ := (l.claimant, l.loss, total l)

theorem substitution_witness {n : ℕ} (positive : 0 < n) :
    aggregateRecord (award false n) = aggregateRecord (award true n) ∧
    VictimPaid (award false n) ∧ ¬ VictimPaid (award true n) ∧ PooledPayment (award true n) := by
  simp [aggregateRecord, award, total, VictimPaid, PooledPayment, Nat.not_le_of_lt positive]

theorem aggregate_cannot_certify_redress :
    ¬ ∃ certifies : Bool × ℕ × ℕ → Prop, ∀ l, certifies (aggregateRecord l) ↔ VictimPaid l :=
  let ⟨same, direct, unpaid, _⟩ := substitution_witness (Nat.zero_lt_succ 0)
  DDF.Foundations.ModalAndOntology.no_readout_of_fiber_split same direct unpaid

/-- Even when all physical facts are supplied, these shared substantive criteria
do not settle which allocation discharges the obligation. Both proposed norms
are naturalistic, and neither depends on anyone's endorsement. -/
theorem naturalistic_norms_disagree :
    ∃ v w : Ledger → Bool → Prop,
      StanceIndependent v ∧ StanceIndependent w ∧
      (∀ a, PaymentCriteria (fun l => v l a) ∧ PaymentCriteria (fun l => w l a)) ∧
      ∀ a, w (award true 1) a ∧ ¬ v (award true 1) a := by
  obtain ⟨_, _, unpaid, pooled⟩ := substitution_witness (n := 1) (by decide)
  exact ⟨fun l _ => VictimPaid l, fun l _ => PooledPayment l, fun _ _ _ => Iff.rfl,
    fun _ _ _ => Iff.rfl, fun _ => victim_and_pooled_meet_criteria, fun _ => ⟨pooled, unpaid⟩⟩

/-- Given sufficiency of direct compensation, forbidding discharge while the
claimant is short is precisely the additional principle selecting individual redress. -/
theorem claimant_priority_iff {rule : Ledger → Prop} (baseline : PaymentCriteria rule) :
    (∀ l, l.paid l.claimant < l.loss → ¬ rule l) ↔ ∀ l, rule l ↔ VictimPaid l := by
  constructor
  · intro priority l
    exact ⟨fun valid => Nat.le_of_not_gt (fun short => priority l short valid),
      baseline.direct_suffices l⟩
  · intro individual l short valid
    exact Nat.not_le_of_lt short ((individual l).1 valid)

theorem claimant_redress_requires_more_than_endorsement :
    ¬ AttitudesOnly (fun (l : Ledger) (_ : Bool) => VictimPaid l) := by
  intro only
  have uniform := (attitudes_only_boundary only).1 (fun _ _ _ => Iff.rfl)
  obtain ⟨_, direct, unpaid, _⟩ := substitution_witness (n := 1) (by decide)
  exact unpaid ((uniform _ _ true true).1 direct)

end Normativity

end DDF.Rivals.ReductivePhysicalism
