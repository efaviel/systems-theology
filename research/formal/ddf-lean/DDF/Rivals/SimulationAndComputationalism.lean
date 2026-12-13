import DDF.Foundations.ModalAndOntology
import Mathlib.Computability.PartrecCode
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Sigma
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Order.Setoid.Basic
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Computational functionalism and the simulation hypothesis

A programmable host has two standards of adequacy. Eventual answers determine
its computability class. A realization of a particular causal organization must
also implement its responses to interventions. Observer sampling, personal
persistence, and phenomenal interpretation each require additional structure.
-/

namespace DDF.Rivals.SimulationAndComputationalism

open Relation

/-! ## Causal organization and universal computation -/

structure Machine (State Input Output : Type*) where
  step : State → Input → State
  read : State → Output

variable {S H K I O : Type*}

/-- A word is an arbitrary finite sequence of interventions, including resets. -/
def Machine.run (m : Machine S I O) (s : S) : List I → S
  | [] => s
  | i :: word => m.run (m.step s i) word

/-- Every guest state can be prepared. Hidden host state is allowed. A host
step here is the macrostep at which the guest interface is sampled. -/
structure Implementation (guest : Machine S I O) (host : Machine H I O) where
  decode : H → S
  onto : Function.Surjective decode
  step : ∀ h i, decode (host.step h i) = guest.step (decode h) i
  read : ∀ h, host.read h = guest.read (decode h)

namespace Implementation

variable {g : Machine S I O} {h : Machine H I O} {k : Machine K I O}

def refl (m : Machine S I O) : Implementation m m :=
  ⟨id, Function.surjective_id, fun _ _ => rfl, fun _ => rfl⟩

def comp (a : Implementation g h) (b : Implementation h k) : Implementation g k where
  decode := a.decode ∘ b.decode
  onto := a.onto.comp b.onto
  step s i := by simp only [Function.comp_apply, b.step, a.step]
  read s := (b.read s).trans (a.read _)

theorem decode_run (a : Implementation g h) (s : H) (word : List I) :
    a.decode (h.run s word) = g.run (a.decode s) word := by
  induction word generalizing s with
  | nil => rfl
  | cons i word ih => rw [Machine.run, Machine.run, ih, a.step]

theorem responses_agree (a : Implementation g h) (s : H) (word : List I) :
    h.read (h.run s word) = g.read (g.run (a.decode s) word) :=
  (a.read _).trans (congrArg g.read (a.decode_run s word))

end Implementation

abbrev Program := Nat.Partrec.Code

inductive Command where
  | load (program : Program) (argument : ℕ)
  | tick

structure Configuration where
  program : Program
  argument : ℕ
  fuel : ℕ

/-- Fuel bounds an effective partial-recursive interpreter. An absent answer
at a finite time leaves open the possibility of later termination. -/
def processor (speed : ℕ) : Machine Configuration Command (Option ℕ) where
  step s
    | .load c x => ⟨c, x, 0⟩
    | .tick => { s with fuel := s.fuel + speed }
  read s := Nat.Partrec.Code.evaln s.fuel s.program s.argument

theorem after_ticks (speed ticks : ℕ) (s : Configuration) :
    (processor speed).run s (List.replicate ticks .tick) =
      { s with fuel := s.fuel + ticks * speed } := by
  induction ticks generalizing s with
  | zero => simp [Machine.run]
  | succ n ih =>
    rw [List.replicate_succ, Machine.run, ih, Nat.succ_mul]
    simp [processor, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

def clockOutput (speed : ℕ) (c : Program) (x ticks : ℕ) : Option ℕ :=
  (processor speed).read ((processor speed).run ⟨c, x, 0⟩ (List.replicate ticks .tick))

theorem clockOutput_eq (speed : ℕ) (c : Program) (x ticks : ℕ) :
    clockOutput speed c x ticks = Nat.Partrec.Code.evaln (ticks * speed) c x := by
  rw [clockOutput, after_ticks]
  simp [processor]

theorem eventually_reports_iff {speed : ℕ} (positive : 0 < speed) (c : Program) (x y : ℕ) :
    (∃ ticks, y ∈ clockOutput speed c x ticks) ↔ y ∈ c.eval x := by
  simp only [clockOutput_eq]
  constructor
  · rintro ⟨t, ht⟩
    exact Nat.Partrec.Code.evaln_sound ht
  · intro hy
    obtain ⟨k, hk⟩ := Nat.Partrec.Code.evaln_complete.mp hy
    exact ⟨k, Nat.Partrec.Code.evaln_mono (Nat.le_mul_of_pos_right k positive) hk⟩

/-- Equality of graphs of partial functions includes divergence on every
input outside the domain. The same program is portable at every positive speed. -/
def ComputedAt (speed : ℕ) (f : ℕ →. ℕ) : Prop :=
  ∃ c : Program, ∀ x y, (∃ ticks, y ∈ clockOutput speed c x ticks) ↔ y ∈ f x

theorem turing_power_iff {speed : ℕ} (positive : 0 < speed) (f : ℕ →. ℕ) :
    ComputedAt speed f ↔ Nat.Partrec f := by
  rw [Nat.Partrec.Code.exists_code]
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨c, funext fun x => Part.ext fun y => ?_⟩
    exact (eventually_reports_iff positive c x y).symm.trans (hc x y)
  · rintro ⟨c, rfl⟩
    exact ⟨c, eventually_reports_iff positive c⟩

theorem turing_equivalence_with_distinct_timing :
    (∀ f, ComputedAt 1 f ↔ ComputedAt 2 f) ∧
      clockOutput 1 .succ 1 1 = none ∧ clockOutput 2 .succ 1 1 = some 2 := by
  refine ⟨fun f => (turing_power_iff (by decide : 0 < 1) f).trans
    (turing_power_iff (by decide : 0 < 2) f).symm, ?_⟩
  simp [clockOutput_eq, Nat.Partrec.Code.evaln]

/-- One prepared host state realizes the whole partial computation, including
the absence of any answer on a divergent input. -/
theorem hosted_program_semantics {speed : ℕ} (positive : 0 < speed)
    {host : Machine H Command (Option ℕ)} (a : Implementation (processor speed) host)
    (c : Program) (x : ℕ) :
    ∃ h, ∀ y, (∃ t, y ∈ host.read (host.run h (List.replicate t .tick))) ↔ y ∈ c.eval x := by
  obtain ⟨h, prepared⟩ := a.onto ⟨c, x, 0⟩
  refine ⟨h, fun y => ?_⟩
  simp only [a.responses_agree, prepared]
  exact eventually_reports_iff positive c x y

/-! ## Nested realizations and the regress of hosts -/

def withRegister (m : Machine S I O) (update : Bool → I → Bool) : Machine (Bool × S) I O where
  step s i := (update s.1 i, m.step s.2 i)
  read s := m.read s.2

def registerImplementation (m : Machine S I O) (update : Bool → I → Bool) :
    Implementation m (withRegister m update) where
  decode := Prod.snd
  onto s := ⟨(false, s), rfl⟩
  step _ _ := rfl
  read _ := rfl

/-- Ascending one level adds a physical register invisible at the guest interface. -/
def Level : ℕ → Type
  | 0 => Configuration
  | n + 1 => Bool × Level n

def levelMachine (speed : ℕ) : (n : ℕ) → Machine (Level n) Command (Option ℕ)
  | 0 => processor speed
  | n + 1 => withRegister (levelMachine speed n) (fun bit _ => !bit)

def nextLevel (speed n : ℕ) :
    Implementation (levelMachine speed n) (levelMachine speed (n + 1)) :=
  registerImplementation _ _

def nestedImplementation (speed n : ℕ) : (depth : ℕ) →
    Implementation (levelMachine speed n) (levelMachine speed (n + depth))
  | 0 => .refl _
  | d + 1 => (nestedImplementation speed n d).comp (nextLevel speed (n + d))

theorem nested_realization (speed n depth : ℕ) (s : Level n) :
    ∃ h : Level (n + depth), ∀ word,
      (levelMachine speed (n + depth)).read ((levelMachine speed (n + depth)).run h word) =
      (levelMachine speed n).read ((levelMachine speed n).run s word) := by
  let a := nestedImplementation speed n depth
  obtain ⟨h, hh⟩ := a.onto s
  exact ⟨h, fun word => (a.responses_agree h word).trans (by rw [hh])⟩

/-- The hosting relation lists all immediate hardware hosts in the model,
with the host first. Distinct guests may share hardware. -/
def Simulated {W : Type*} (hosts : W → W → Prop) (guest : W) : Prop := ∃ h, hosts h guest

theorem accessible_reaches_base {W : Type*} {hosts : W → W → Prop} {w : W}
    (accessible : Acc hosts w) :
    ∃ base, ¬ Simulated hosts base ∧ ReflTransGen hosts base w := by
  obtain ⟨base, hbase, path⟩ := DDF.Foundations.ModalAndOntology.exists_root_of_acc accessible
  exact ⟨base, fun ⟨h, edge⟩ => hbase h edge, path⟩

/-- Any finite stack with strict hosting reaches an unsimulated world from
each guest. Acyclicity concerns complete host paths, including indirect ones. -/
theorem finite_simulation_regress {W : Type*} [Finite W] (hosts : W → W → Prop)
    (strict : ∀ w, ¬ TransGen hosts w w) (w : W) :
    ∃ base, ¬ Simulated hosts base ∧ ReflTransGen hosts base w := by
  let : Std.Irrefl (TransGen hosts) := ⟨strict⟩
  have wf := Finite.wellFounded_of_trans_of_irrefl (TransGen hosts)
  exact accessible_reaches_base ((wf.mono fun _ _ => TransGen.single).apply w)

def StackHosts {height : ℕ} (h g : Fin (height + 1)) : Prop := h.val = g.val + 1

theorem finite_stack_base (height : ℕ) (guest : Fin (height + 1)) :
    ¬ Simulated StackHosts (Fin.last height) ∧
      ReflTransGen StackHosts (Fin.last height) guest := by
  have higher {a b : Fin (height + 1)} (p : TransGen StackHosts a b) : b.val < a.val := by
    induction p with
    | single edge => exact Nat.lt_of_lt_of_eq (Nat.lt_succ_self _) edge.symm
    | tail _ edge ih => exact lt_trans (Nat.lt_of_lt_of_eq (Nat.lt_succ_self _) edge.symm) ih
  obtain ⟨b, base, path⟩ := finite_simulation_regress StackHosts (fun _ p => (higher p).false) guest
  have last : b = Fin.last height := by
    apply Fin.ext
    change b.val = height
    by_contra different
    exact base ⟨⟨b.val + 1, by have := b.isLt; omega⟩, rfl⟩
  exact last ▸ And.intro base path

/-- The unbounded register tower has an implementing host at every level and
no terminal level. Finiteness of an inspected prefix cannot rule it out. -/
theorem infinite_simulation_regress (speed : ℕ) :
    (∀ n, Nonempty (Implementation (levelMachine speed n) (levelMachine speed (n + 1)))) ∧
      ¬ ∃ base : ℕ, ¬ Simulated (fun h g : ℕ => h = g + 1) base := by
  exact ⟨fun n => ⟨nextLevel speed n⟩, fun ⟨b, hb⟩ => hb ⟨b + 1, rfl⟩⟩

/-- A terminal host can exist contingently. Both possible worlds are inhabited,
and existence of a guest entails existence of its hardware in either world. -/
theorem terminal_host_can_be_contingent :
    ∃ (hosts : Option Bool → Option Bool → Prop) (existsAt : Bool → Option Bool → Prop),
      (∀ w, ∃ x, existsAt w x) ∧
      (∀ w h g, hosts h g → existsAt w g → existsAt w h) ∧
      hosts (some true) (some false) ∧ ¬ Simulated hosts (some true) ∧
      existsAt true (some false) ∧ ¬ existsAt false (some true) := by
  refine ⟨fun h g => h = some true ∧ g = some false, fun w x => x = none ∨ w = true,
    fun _ => ⟨none, Or.inl rfl⟩, ?_, ⟨rfl, rfl⟩, ?_, Or.inr rfl, by simp⟩
  · rintro w _ _ ⟨rfl, rfl⟩ present
    simpa using present
  · rintro ⟨_, _, eq⟩
    cases eq

/-! ## Sampling observers with the same background evidence -/

/-- Each member of either finite class is one eligible observer token. A
weight represents its relative sampling mass after conditioning on evidence. -/
abbrev Observer (base sim : ℕ) := Fin base ⊕ Fin sim

def simulatedShare {base sim : ℕ} (weight : Observer base sim → ℚ) : ℚ :=
  let s := ∑ i : Fin sim, weight (.inr i)
  let b := ∑ i : Fin base, weight (.inl i)
  s / (b + s)

def classWeights (base sim : ℕ) (b s : ℚ) : Observer base sim → ℚ := Sum.elim (fun _ => b) (fun _ => s)

theorem share_class_weights (base sim : ℕ) (b s : ℚ) :
    simulatedShare (classWeights base sim b s) =
      (sim * s) / (base * b + sim * s) := by
  simp [simulatedShare, classWeights]

def uniformShare (base sim : ℕ) : ℚ := simulatedShare (classWeights base sim 1 1)

theorem uniformShare_eq (base sim : ℕ) :
    uniformShare base sim = (sim : ℚ) / (base + sim) := by
  simp [uniformShare, share_class_weights]

/-- Headcount gives the weighted prediction exactly when the two class masses
are proportional to their counts. This allows variation within each class. -/
theorem headcount_calibration_iff {base sim : ℕ} (weight : Observer base sim → ℚ)
    (counted : 0 < base + sim)
    (mass : 0 < (∑ i : Fin base, weight (.inl i)) + ∑ i : Fin sim, weight (.inr i)) :
    simulatedShare weight = uniformShare base sim ↔
      (base : ℚ) * (∑ i : Fin sim, weight (.inr i)) =
        (sim : ℚ) * (∑ i : Fin base, weight (.inl i)) := by
  have count : (0 : ℚ) < base + sim := by exact_mod_cast counted
  rw [uniformShare_eq, simulatedShare, div_eq_div_iff mass.ne' count.ne']
  constructor <;> intro eq <;> linarith

/-- A simulated fraction of at least k/(k+1) has an exact headcount threshold. -/
theorem uniform_threshold_iff {base sim : ℕ} (populated : 0 < base + sim) (k : ℕ) :
    (k : ℚ) / (k + 1) ≤ uniformShare base sim ↔ k * base ≤ sim := by
  rw [uniformShare_eq]
  have total : (0 : ℚ) < base + sim := by exact_mod_cast populated
  have hk : (0 : ℚ) < k + 1 := by positivity
  rw [div_le_div_iff₀ hk total]
  constructor
  · intro h
    exact_mod_cast (show (k : ℚ) * base ≤ sim by linarith)
  · intro h
    have bound : (k : ℚ) * base ≤ sim := by exact_mod_cast h
    linarith

/-- For each desired odds multiplier, a populated census attains its threshold. -/
theorem high_simulated_fraction (base k : ℕ) (hb : 0 < base) :
    (k : ℚ) / (k + 1) ≤ uniformShare base (k * base) :=
  (uniform_threshold_iff (by omega) k).2 le_rfl

/-- Each base history contributes the same number of eligible observers as
each simulation. Only the running civilizations produce simulations. -/
theorem ancestor_simulation_threshold_iff (running idle runsPerCivilization eligible k : ℕ)
    (inhabited : 0 < running + idle) (hm : 0 < eligible) :
    (k : ℚ) / (k + 1) ≤ uniformShare ((running + idle) * eligible)
      ((running * runsPerCivilization) * eligible) ↔
        k * (running + idle) ≤ running * runsPerCivilization := by
  have hb := Nat.mul_pos inhabited hm
  rw [uniform_threshold_iff (by omega), ← Nat.mul_assoc]
  exact Nat.mul_le_mul_right_iff hm

/-- Keeping every token and giving each positive weight, a change of the
sampling law alone realizes any interior rational credence. -/
theorem fixed_census_any_share {base sim : ℕ} (hb : 0 < base) (hs : 0 < sim)
    {p : ℚ} (hp : 0 < p) (hp' : p < 1) :
    ∃ weight : Observer base sim → ℚ, (∀ i, 0 < weight i) ∧ simulatedShare weight = p := by
  have bpos : (0 : ℚ) < base := by exact_mod_cast hb
  have spos : (0 : ℚ) < sim := by exact_mod_cast hs
  refine ⟨classWeights base sim ((1 - p) / base) (p / sim), ?_, ?_⟩
  · intro i
    cases i with
    | inl i => exact div_pos (sub_pos.mpr hp') bpos
    | inr i => exact div_pos hp spos
  · rw [share_class_weights, mul_div_cancel₀ _ spos.ne', mul_div_cancel₀ _ bpos.ne']
    simp

theorem ninety_nine_copies :
    uniformShare 1 99 = 99 / 100 ∧ simulatedShare (classWeights 1 99 99 1) = 1 / 2 := by
  norm_num [uniformShare_eq, share_class_weights]

/-! ## Copying a running mind and counting continuers -/

/-- Forking duplicates the entire guest state. The address of each new run
persists through every intervention, including a reload of the program. -/
def copies (m : Machine S I O) : Machine (Bool × S) I O :=
  withRegister m (fun address _ => address)

theorem run_copy (m : Machine S I O) (address : Bool) (s : S) (word : List I) :
    (copies m).run (address, s) word = (address, m.run s word) := by
  induction word generalizing s with
  | nil => rfl
  | cons i word ih => exact ih (m.step s i)

/-- Two distinct running tokens implement the same configuration after every
common input word. File equality survives even the strongest guest-side test. -/
theorem faithful_fork (m : Machine S I O) (s : S) (word : List I) :
    let l := (copies m).run (false, s) word
    let r := (copies m).run (true, s) word
    l ≠ r ∧ l.2 = r.2 ∧ (copies m).read l = (copies m).read r := by
  simp only [run_copy]
  simp [copies, withRegister]

/-- The original stage is `none`. Each `some i` is a contemporary copy.
Numerical identity is an equivalence, and separate contemporary bearers are
counted separately. Psychological continuation can hold on every branch. -/
def RealizableSurvivors {Slot : Type*} (survives : Slot → Prop) : Prop :=
  ∃ identity : Setoid (Option Slot),
    (∀ i j, identity.r (some i) (some j) → i = j) ∧
    ∀ i, identity.r none (some i) ↔ survives i

/-- At most one branch can inherit numerical identity. Conversely every
choice of one branch, or of none, extends to a full identity equivalence. -/
theorem realizable_survivors_iff {Slot : Type*} (survives : Slot → Prop) :
    RealizableSurvivors survives ↔ ∀ i j, survives i → survives j → i = j := by
  constructor
  · rintro ⟨identity, separate, verdict⟩ i j hi hj
    exact separate i j (identity.trans (identity.symm ((verdict i).2 hi)) ((verdict j).2 hj))
  · intro unique
    obtain ⟨origin, designated⟩ : ∃ origin : Option Slot, ∀ i, origin = some i ↔ survives i := by
      by_cases hex : ∃ i, survives i
      · obtain ⟨i, hi⟩ := hex
        refine ⟨some i, fun j => Option.some_inj.trans ⟨fun e => e ▸ hi, unique i j hi⟩⟩
      · exact ⟨none, fun i => ⟨by simp, fun hi => (hex ⟨i, hi⟩).elim⟩⟩
    let bearer : Option Slot → Option Slot
      | none => origin
      | some i => some i
    exact ⟨Setoid.ker bearer, fun _ _ eq => Option.some.inj eq, designated⟩

/-- A file-only verdict treats the two faithful copies alike. With distinct
contemporary subjects, symmetry then excludes either as the unique original. -/
theorem copy_branching_identity_paradox {survives : Bool → Prop}
    (identity : RealizableSurvivors survives) (symmetric : survives false ↔ survives true) :
    ¬ survives false ∧ ¬ survives true := by
  have exclusive := (realizable_survivors_iff survives).1 identity false true
  exact ⟨fun h => Bool.false_ne_true (exclusive h (symmetric.mp h)),
    fun h => Bool.false_ne_true (exclusive (symmetric.mpr h) h)⟩

/-- Apply a proposed identity test to the complete running file of each child.
Such a test fits a numerical identity relation exactly when it rejects both. -/
theorem file_based_survival_iff (m : Machine S I O) (s : S) (word : List I) (test : S → Prop) :
    RealizableSurvivors (fun b => test (((copies m).run (b, s) word).2)) ↔
      ¬ test (m.run s word) := by
  simp only [run_copy, realizable_survivors_iff]
  exact ⟨fun unique yes => Bool.false_ne_true (unique false true yes yes),
    fun no _ _ yes _ => (no yes).elim⟩

/-! ## Which interpretations of execution descend to functional organization? -/

structure OrganizationIso (m : Machine S I O) (n : Machine H I O) where
  states : S ≃ H
  step : ∀ s i, states (m.step s i) = n.step (states s) i
  read : ∀ s, n.read (states s) = m.read s

/-- Swapping two copies preserves the whole transition graph and every readout. -/
def swapCopies (m : Machine S I O) : OrganizationIso (copies m) (copies m) where
  states :=
    { toFun := fun s => (!s.1, s.2)
      invFun := fun s => (!s.1, s.2)
      left_inv := fun s => by simp
      right_inv := fun s => by simp }
  step _ _ := rfl
  read _ := rfl

def OrganizationInvariant (m : Machine S I O) (p : S → Prop) : Prop :=
  ∀ (e : OrganizationIso m m) s, p (e.states s) ↔ p s

inductive Experience where
  | unconscious
  | neutral
  | suffering
  deriving DecidableEq

/-- Standing means that this bearer can be owed consideration in its own right. -/
structure Verdict where
  experience : Experience
  standing : Bool
  deriving DecidableEq

/-- An explicit bridge assigns experience and standing to guest states. For
prescribed host verdicts there is a unique such law exactly when verdicts agree
on every pair of host states that implement the same guest state. -/
theorem bridge_law_iff {g : Machine S I O} {h : Machine H I O} (a : Implementation g h)
    {Value : Type*} (value : H → Value) :
    (∃! law : S → Value, ∀ x, law (a.decode x) = value x) ↔
      ∀ x y, a.decode x = a.decode y → value x = value y := by
  constructor
  · rintro ⟨law, agrees, _⟩ x y eq
    rw [← agrees x, ← agrees y, eq]
  · intro consistent
    choose prepare decoded using a.onto
    refine ⟨fun s => value (prepare s), fun x => consistent _ _ (decoded _), ?_⟩
    intro other agrees
    funext s
    simpa only [decoded] using agrees (prepare s)

/-- An alarm changes on a pulse and holds otherwise. Every input and the full
alarm state are available to the functional comparison. -/
def alarm : Machine Bool Bool Bool where
  step s pulse := if pulse then !s else s
  read := id

def consciousAlarm (active : Bool) : Verdict :=
  ⟨if active then .suffering else .neutral, true⟩

def inert : Verdict := ⟨.unconscious, false⟩

/-- Positive functionalist model. The two reachable experiential conditions
and standing transport across every faithful realization of the alarm. -/
theorem realized_suffering_with_bridge {host : Machine H Bool Bool}
    (a : Implementation alarm host) (interpret : H → Verdict)
    (bridge : ∀ x, interpret x = consciousAlarm (a.decode x)) :
    ∃ x, (interpret x).experience = .neutral ∧
      (interpret (host.step x true)).experience = .suffering ∧
      (interpret (host.step x true)).standing = true := by
  obtain ⟨x, prepared⟩ := a.onto false
  exact ⟨x, by simp [bridge, prepared, consciousAlarm],
    by simp [bridge, a.step, prepared, consciousAlarm, alarm],
    by simp [bridge, consciousAlarm]⟩

/-- Even among laws defined on the guest organization itself, calibration at
the neutral state leaves the response to a pulse open. Both laws grant standing. -/
theorem neutral_calibration_leaves_pain_open {host : Machine H Bool Bool}
    (a : Implementation alarm host) :
    ∃ (p q : Bool → Verdict) (x : H),
      p (a.decode x) = q (a.decode x) ∧ (p (a.decode x)).experience = .neutral ∧
      (p (a.decode (host.step x true))).experience = .suffering ∧
      (q (a.decode (host.step x true))).experience = .neutral ∧
      ∀ s, (p s).standing = true ∧ (q s).standing = true := by
  obtain ⟨x, hx⟩ := a.onto false
  refine ⟨consciousAlarm, fun _ => ⟨.neutral, true⟩, x, ?_⟩
  simp [hx, a.step, alarm, consciousAlarm]

def splitInterpretation (s : Bool × Bool) : Verdict :=
  if s.1 then consciousAlarm s.2 else inert

/-- Even if every sufferer has standing, the bare syntax admits an expansion
in which an automorphism preserves execution and changes both verdicts. -/
theorem syntactic_execution_valence_gap :
    (∀ s, (splitInterpretation s).experience = .suffering →
      (splitInterpretation s).standing = true) ∧
    ¬ OrganizationInvariant (copies alarm) (fun s => (splitInterpretation s).experience = .suffering) ∧
    ¬ OrganizationInvariant (copies alarm) (fun s => (splitInterpretation s).standing = true) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨b, s⟩
    cases b <;> simp [splitInterpretation, consciousAlarm, inert]
  · intro invariant
    exact Experience.noConfusion ((invariant (swapCopies alarm) (false, true)).mp rfl)
  · intro invariant
    exact Bool.false_ne_true ((invariant (swapCopies alarm) (false, true)).mp rfl)

/-- Both expansions grant the same suffering at the active state. Deriving
standing from that suffering further requires a normative premise. -/
theorem standing_independent_of_experience :
    ∃ p q : Bool → Verdict, (∀ s, (p s).experience = (q s).experience) ∧
      (p true).experience = .suffering ∧ (p true).standing ≠ (q true).standing := by
  exact ⟨consciousAlarm, fun s => { consciousAlarm s with standing := false },
    fun _ => rfl, rfl, by decide⟩

/-! ## Heterogeneous census repair, model-weight gaps, reversible fibers, and resource floors -/

/-- Heterogeneous ancestor-simulation threshold (Bostrom and Kulczycki 2011):
allowing each base civilization and each simulation run to carry its own
population count, the uniform simulated share reaches `k / (k + 1)` exactly
when total simulated observers are at least `k` times total base observers. -/
theorem heterogeneous_ancestor_threshold {C : Type*} [Fintype C]
    (base runs : C → ℕ) (inside : (c : C) → Fin (runs c) → ℕ)
    (k : ℕ) (hb : 0 < ∑ c, base c) :
    (k : ℚ) / (k + 1) ≤ uniformShare (∑ c, base c) (∑ c, ∑ j, inside c j) ↔
      k * (∑ c, base c) ≤ ∑ c, ∑ j, inside c j :=
  uniform_threshold_iff (Nat.add_pos_left hb _) k

/-- Exact gap between a posterior model weight `q` on a simulation-producing
universe and the resulting simulated-location probability `q * n / (n + 1)`
(Kipping 2020). -/
theorem two_model_share_gap (q : ℚ) (n : ℕ) :
    q - q * uniformShare 1 n = q / ((n : ℚ) + 1) := by
  rw [uniformShare_eq]
  have hden : ((1 : ℕ) : ℚ) + (n : ℚ) ≠ 0 := by positivity
  have hden2 : (n : ℚ) + 1 ≠ 0 := by positivity
  field_simp [hden, hden2]
  ring

private theorem sum_shift_add_last (m : ℕ → ℚ) (d : ℕ) :
    (∑ i ∈ Finset.range d, m i) + m d = m 0 + ∑ i ∈ Finset.range d, m (i + 1) := by
  induction d with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    linarith

/-- Recursive simulation hierarchy bound (Bibeau-Delisle and Brassard 2021):
if each deeper level `i + 1` holds at most `r` times the population of level
`i` (`r > 0`) and every occupied level `0 .. d` is nonempty, then the total
simulated share across all deeper levels stays strictly below `r`. -/
theorem recursive_sim_share_lt (m : ℕ → ℚ) (r : ℚ) (d : ℕ)
    (pos : ∀ i ≤ d, 0 < m i) (hr : 0 < r)
    (step : ∀ i < d, m (i + 1) ≤ r * m i) :
    (∑ i ∈ Finset.range d, m (i + 1)) /
      (m 0 + ∑ i ∈ Finset.range d, m (i + 1)) < r := by
  set A : ℚ := ∑ i ∈ Finset.range d, m (i + 1)
  have hA_nonneg : 0 ≤ A :=
    Finset.sum_nonneg fun i hi => le_of_lt (pos (i + 1) (Finset.mem_range.mp hi))
  have hm0 : 0 < m 0 := pos 0 (Nat.zero_le d)
  have hmd : 0 < m d := pos d le_rfl
  have hden : 0 < m 0 + A := by linarith
  rw [div_lt_iff₀ hden]
  have hsum : A ≤ r * ∑ i ∈ Finset.range d, m i := by
    calc
      A ≤ ∑ i ∈ Finset.range d, r * m i :=
        Finset.sum_le_sum fun i hi => step i (Finset.mem_range.mp hi)
      _ = r * ∑ i ∈ Finset.range d, m i := by rw [Finset.mul_sum]
  have hshift := sum_shift_add_last m d
  have hrmd : 0 < r * m d := mul_pos hr hmd
  nlinarith

universe u v w

private lemma ulift_fin_cast_heq {α : Type u} {m : α → ℕ} {a b c : α} (hab : a = b)
    (j : Fin (m a)) (h1 : m a = m c) (h2 : m c = m b) :
    HEq (ULift.up.{u} (Fin.cast h2 (Fin.cast h1 j))) (ULift.up.{u} j) := by
  subst hab
  have : Fin.cast h2 (Fin.cast h1 j) = j := Fin.ext rfl
  rw [this]

/-- Exact characterization of host fiber multiplicities under reversible
implementation: a finite reversible host realizes fiber profile `m : S → ℕ`
over a finite reversible guest `g` if and only if every fiber is nonempty and
`m` is invariant along every guest transition. -/
theorem reversible_fiber_profile_iff
    {S : Type u} {I : Type v} {O : Type w} [Finite S]
    (g : Machine S I O)
    (rev : ∀ i, Function.Bijective (fun s => g.step s i)) (m : S → ℕ) :
    (∃ (H : Type u) (h : Machine H I O) (a : Implementation g h),
      Finite H ∧ (∀ i, Function.Bijective (fun x => h.step x i)) ∧
        ∀ s, Nat.card {x : H // a.decode x = s} = m s) ↔
    (∀ s, 0 < m s) ∧ ∀ s i, m (g.step s i) = m s := by
  constructor
  · rintro ⟨H, h, a, hFin, hRev, hCard⟩
    refine ⟨?_, ?_⟩
    · intro s
      obtain ⟨x, hx⟩ := a.onto s
      have : Finite {x : H // a.decode x = s} := Subtype.finite
      have : Nonempty {x : H // a.decode x = s} := ⟨⟨x, hx⟩⟩
      rw [← hCard s]
      exact Nat.card_pos
    · intro s i
      let hE : H ≃ H := Equiv.ofBijective (fun x => h.step x i) (hRev i)
      let e : {x : H // a.decode x = s} ≃ {y : H // a.decode y = g.step s i} :=
        { toFun := fun ⟨x, hx⟩ => ⟨hE x, by simpa [hE, hx] using a.step x i⟩
          invFun := fun ⟨y, hy⟩ =>
            ⟨hE.symm y, (rev i).1 (by
              have hs := a.step (hE.symm y) i
              have hy' : h.step (hE.symm y) i = y := hE.apply_symm_apply y
              rw [hy', hy] at hs
              exact hs.symm)⟩
          left_inv := fun ⟨x, _⟩ => Subtype.ext (hE.symm_apply_apply x)
          right_inv := fun ⟨y, _⟩ => Subtype.ext (hE.apply_symm_apply y) }
      rw [← hCard (g.step s i), ← hCard s]
      exact (Nat.card_congr e).symm
  · rintro ⟨hPos, hInv⟩
    let H : Type u := Σ s : S, ULift.{u} (Fin (m s))
    let h : Machine H I O :=
      { step := fun ⟨s, ⟨j⟩⟩ i => ⟨g.step s i, ⟨Fin.cast (hInv s i).symm j⟩⟩
        read := fun ⟨s, _⟩ => g.read s }
    let a : Implementation g h :=
      { decode := fun x => x.1
        onto := fun s => ⟨⟨s, ⟨⟨0, hPos s⟩⟩⟩, rfl⟩
        step := fun _ _ => rfl
        read := fun _ => rfl }
    refine ⟨H, h, a, ?_, ?_, ?_⟩
    · have : ∀ s : S, Finite (ULift.{u} (Fin (m s))) := fun s => Finite.of_equiv _ Equiv.ulift.symm
      exact Finite.instSigma
    · intro i
      let gE : S ≃ S := Equiv.ofBijective (fun s => g.step s i) (rev i)
      refine Function.bijective_iff_has_inverse.mpr ⟨fun ⟨s', ⟨j⟩⟩ =>
        ⟨gE.symm s', ⟨Fin.cast (by
          have h1 := hInv (gE.symm s') i
          have h2 : g.step (gE.symm s') i = s' := gE.apply_symm_apply s'
          rw [h2] at h1
          exact h1) j⟩⟩, ?_, ?_⟩
      · rintro ⟨s, ⟨j⟩⟩
        have hs : gE.symm (g.step s i) = s := gE.symm_apply_apply s
        apply Sigma.ext hs
        exact ulift_fin_cast_heq hs.symm j _ _
      · rintro ⟨s', ⟨j⟩⟩
        have hs : g.step (gE.symm s') i = s' := gE.apply_symm_apply s'
        apply Sigma.ext hs
        exact ulift_fin_cast_heq hs.symm j _ _
    · intro s
      let e : {x : H // a.decode x = s} ≃ Fin (m s) :=
        { toFun := fun ⟨⟨s', ⟨j⟩⟩, hs⟩ => Fin.cast (congrArg m hs) j
          invFun := fun j => ⟨⟨s, ⟨j⟩⟩, rfl⟩
          left_inv := fun ⟨⟨s', ⟨j⟩⟩, hs⟩ => by
            change s' = s at hs
            cases hs
            rfl
          right_inv := fun _ => rfl }
      rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- Full complex Hilbert state space of an `n`-qubit register. -/
abbrev QReg (n : ℕ) := EuclideanSpace ℂ (Fin (2 ^ n))

/-- Exact quantum register capacity floor: an arbitrary `n`-qubit register
embeds isometrically into an `m`-qubit register if and only if `n ≤ m`. -/
theorem exact_qubit_register_iff (n m : ℕ) :
    Nonempty (QReg n →ₗᵢ[ℂ] QReg m) ↔ n ≤ m := by
  constructor
  · rintro ⟨f⟩
    have hfin := LinearMap.finrank_le_finrank_of_injective f.injective
    simp only [QReg, finrank_euclideanSpace_fin] at hfin
    exact (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp hfin
  · intro hnm
    have hpow : 2 ^ n ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hnm
    let emb : QReg n →ₗ[ℂ] QReg m :=
      { toFun := fun x => WithLp.toLp 2 fun j : Fin (2 ^ m) =>
          if hj : j.val < 2 ^ n then x.ofLp ⟨j.val, hj⟩ else 0
        map_add' := fun x y => by
          ext j
          by_cases hj : j.val < 2 ^ n <;> simp [hj]
        map_smul' := fun c x => by
          ext j
          by_cases hj : j.val < 2 ^ n <;> simp [hj] }
    refine ⟨{ emb with norm_map' := fun x => ?_ }⟩
    have hsq : ‖emb x‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      have hsub : ∀ j : Fin (2 ^ m),
          ‖(emb x).ofLp j‖ ^ 2 =
            if hj : j.val < 2 ^ n then ‖x.ofLp ⟨j.val, hj⟩‖ ^ 2 else 0 := by
        intro j
        by_cases hj : j.val < 2 ^ n <;> simp [emb, hj]
      simp_rw [hsub]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun j : Fin (2 ^ m) => j.val < 2 ^ n)]
      have hzero : ∑ j ∈ Finset.univ.filter (fun j : Fin (2 ^ m) => ¬ j.val < 2 ^ n),
          (if hj : j.val < 2 ^ n then ‖x.ofLp ⟨j.val, hj⟩‖ ^ 2 else 0) = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        have hnot : ¬ j.val < 2 ^ n := (Finset.mem_filter.mp hj).2
        simp [hnot]
      rw [hzero, add_zero]
      refine Finset.sum_nbij'
        (fun j => if hj : j.val < 2 ^ n then ⟨j.val, hj⟩ else ⟨0, by positivity⟩)
        (fun i => Fin.castLE hpow i) ?_ ?_ ?_ ?_ ?_
      · intro j _
        exact Finset.mem_univ _
      · intro i _
        simp [Finset.mem_filter]
      · intro j hj
        have hlt : j.val < 2 ^ n := (Finset.mem_filter.mp hj).2
        ext
        simp [hlt]
      · intro i _
        ext
        simp [i.isLt]
      · intro j hj
        have hlt : j.val < 2 ^ n := (Finset.mem_filter.mp hj).2
        simp [hlt]
    nlinarith [norm_nonneg (emb x), norm_nonneg x]

/-- Exact finite reversible workspace floor: an irreversible state map `f : S → S`
admits a reversible embedding `U : Perm (S × A)` with blank ancilla `blank : A`
if and only if `|A|` is at least the maximum fiber cardinality of `f`. -/
theorem reversible_workspace_iff {S A : Type*}
    [Fintype S] [Fintype A] [DecidableEq S] (f : S → S) (blank : A) :
    (∃ U : Equiv.Perm (S × A), ∀ x, (U (x, blank)).1 = f x) ↔
      ∀ y, Fintype.card {x : S // f x = y} ≤ Fintype.card A := by
  classical
  constructor
  · rintro ⟨U, hU⟩ y
    let g : {x : S // f x = y} → A := fun x => (U (x.1, blank)).2
    have hg : Function.Injective g := by
      rintro ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩ hEq
      have hpair : U (x₁, blank) = U (x₂, blank) := by
        apply Prod.ext
        · rw [hU x₁, hU x₂, hx₁, hx₂]
        · exact hEq
      have harg := U.injective hpair
      exact Subtype.ext (congrArg Prod.fst harg)
    exact Fintype.card_le_of_injective g hg
  · intro hcard
    let emb : ∀ y : S, {x : S // f x = y} ↪ A :=
      fun y => Classical.choice (Function.Embedding.nonempty_of_card_le (hcard y))
    let s1 : Set (S × A) := {p | p.2 = blank}
    let toPair : S ↪ S × A :=
      ⟨fun x => (f x, emb (f x) ⟨x, rfl⟩), fun x₁ x₂ h => by
        have hf : f x₁ = f x₂ := congrArg Prod.fst h
        have hcast : ∀ {y₁ y₂ : S} (hy : y₁ = y₂) (hx : f x₁ = y₁),
            emb y₁ ⟨x₁, hx⟩ = emb y₂ ⟨x₁, hx.trans hy⟩ := by
          rintro y₁ y₂ rfl hx
          rfl
        have ha : emb (f x₂) ⟨x₁, hf⟩ = emb (f x₂) ⟨x₂, rfl⟩ := by
          rw [← hcast hf rfl]
          exact congrArg Prod.snd h
        exact congrArg Subtype.val ((emb (f x₂)).injective ha)⟩
    let eSub : s1 ≃ Set.range toPair :=
      { toFun := fun ⟨p, _⟩ => ⟨toPair p.1, ⟨p.1, rfl⟩⟩
        invFun := fun q => ⟨(Classical.choose q.2, blank), rfl⟩
        left_inv := fun ⟨⟨x, a⟩, ha⟩ => by
          have hch : Classical.choose (⟨x, rfl⟩ : ∃ x', toPair x' = toPair x) = x :=
            toPair.injective (Classical.choose_spec (⟨x, rfl⟩ : ∃ x', toPair x' = toPair x))
          exact Subtype.ext (Prod.ext hch ha.symm)
        right_inv := fun ⟨q, hq⟩ => by
          exact Subtype.ext (Classical.choose_spec hq) }
    have hcardComp : Fintype.card (↑(s1ᶜ) : Type _) = Fintype.card (↑((Set.range toPair)ᶜ) : Type _) := by
      have h1 : Fintype.card s1 = Fintype.card (Set.range toPair) := Fintype.card_congr eSub
      have hs1 := Fintype.card_subtype_compl (p := fun p : S × A => p ∈ s1)
      have hs2 := Fintype.card_subtype_compl (p := fun p : S × A => p ∈ Set.range toPair)
      change Fintype.card {p : S × A // p ∉ s1} = Fintype.card {p : S × A // p ∉ Set.range toPair}
      rw [hs1, hs2, h1]
    let eComp : (↑(s1ᶜ) : Type _) ≃ (↑((Set.range toPair)ᶜ) : Type _) :=
      Fintype.equivOfCardEq hcardComp
    let U : Equiv.Perm (S × A) :=
      { toFun := fun p =>
          if hp : p ∈ s1 then (eSub ⟨p, hp⟩).1 else (eComp ⟨p, hp⟩).1
        invFun := fun q =>
          if hq : q ∈ Set.range toPair then (eSub.symm ⟨q, hq⟩).1 else (eComp.symm ⟨q, hq⟩).1
        left_inv := fun p => by
          by_cases hp : p ∈ s1
          · have hq : (eSub ⟨p, hp⟩).1 ∈ Set.range toPair := (eSub ⟨p, hp⟩).2
            simp only [hp, hq, ↓reduceDIte]
            exact congrArg Subtype.val (eSub.symm_apply_apply ⟨p, hp⟩)
          · have hq : (eComp ⟨p, hp⟩).1 ∉ Set.range toPair := (eComp ⟨p, hp⟩).2
            simp only [hp, hq, ↓reduceDIte]
            exact congrArg Subtype.val (eComp.symm_apply_apply ⟨p, hp⟩)
        right_inv := fun q => by
          by_cases hq : q ∈ Set.range toPair
          · have hp : (eSub.symm ⟨q, hq⟩).1 ∈ s1 := (eSub.symm ⟨q, hq⟩).2
            simp only [hq, hp, ↓reduceDIte]
            exact congrArg Subtype.val (eSub.apply_symm_apply ⟨q, hq⟩)
          · have hp : (eComp.symm ⟨q, hq⟩).1 ∉ s1 := (eComp.symm ⟨q, hq⟩).2
            simp only [hq, hp, ↓reduceDIte]
            exact congrArg Subtype.val (eComp.apply_symm_apply ⟨q, hq⟩) }
    refine ⟨U, fun x => ?_⟩
    have hmem : (x, blank) ∈ s1 := rfl
    change (if hp : (x, blank) ∈ s1 then (eSub ⟨(x, blank), hp⟩).1 else (eComp ⟨(x, blank), hp⟩).1).1 = f x
    simp only [hmem, ↓reduceDIte]
    rfl

end DDF.Rivals.SimulationAndComputationalism
