import DDF.Reality.GroundAndContingency
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Tactic.NormNum

/-!
# Deism and non-intervention

An originating ground establishes a cosmos in which creatures act through physical
regularities. A closed physical specification fixes the boundary, the transition
law and the creatures' conduct. An ensemble can express uncertainty about conduct.
The same specification can be used without any interpretation of its origin.

Permanent mortal cessation and eventual lawful restoration are different physical
hypotheses. The ledger below follows the recipient of repair through time.
-/

namespace DDF.Rivals.DeismAndNonIntervention

open DDF.Reality.GroundAndContingency

variable {W E X A : Type*}

/-- A creature can respond to its present circumstances at each date. -/
abbrev Conduct (X A : Type*) := ℕ → X → A

def trajectory (law : X → A → X) (initial : X) (act : Conduct X A) : ℕ → X
  | 0 => initial
  | t + 1 =>
    let x := trajectory law initial act t
    law x (act t x)

def NonIntervening (laws : X → A → X) (evolution : Conduct X A → ℕ → X) : Prop :=
  ∀ act t, evolution act (t + 1) = laws (evolution act t) (act t (evolution act t))

structure DeistOrder (W E X A : Type*) where
  frame : GroundingFrame W E
  originator : E
  cosmos : E
  source : SelfExistentGround frame originator
  originates : Relation.TransGen frame.sustains originator cosmos
  contingent : Contingent frame cosmos
  initial : X
  laws : X → A → X
  evolution : Conduct X A → ℕ → X
  starts : ∀ act, evolution act 0 = initial
  autonomous : NonIntervening laws evolution

theorem lawful_trajectory (d : DeistOrder W E X A) (act : Conduct X A) :
    d.evolution act = trajectory d.laws d.initial act := by
  funext t
  induction t with
  | zero => exact d.starts act
  | succ t ih => rw [d.autonomous, trajectory, ih]

/-- Any chosen physical law and boundary can be realized on the same grounding frame. -/
def originate (law : X → A → X) (initial : X) : DeistOrder Bool (Fin 3) X A where
  frame := finiteHierarchy
  originator := 0
  cosmos := 2
  source := finiteHierarchy_grounding.2.2.2.1
  originates := finiteHierarchy_grounding.2.2.2.2.1
  contingent := finiteHierarchy_grounding.2.2.1
  initial := initial
  laws := law
  evolution := trajectory law initial
  starts := fun _ => rfl
  autonomous := fun _ _ => rfl

/-- In this example a creature can add any chosen quantity to a common store. -/
def storeOrder := originate Nat.add 0

def changeAct (act : Conduct ℕ ℕ) (date amount : ℕ) : Conduct ℕ ℕ :=
  fun t x => if t = date then amount else act t x

/-- At every date, after every realized past, each act has its own physical
effect. The origin, law, initial endowment and earlier decisions stay fixed. -/
def SecondaryCausality (d : DeistOrder W E ℕ ℕ) : Prop :=
  ∀ act t, (∀ amount s, s ≤ t → d.evolution (changeAct act t amount) s = d.evolution act s) ∧
    Function.Injective (fun amount => d.evolution (changeAct act t amount) (t + 1))

theorem store_secondary_causality : SecondaryCausality storeOrder := by
  intro act t
  have past (amount s : ℕ) (hs : s ≤ t) :
      storeOrder.evolution (changeAct act t amount) s = storeOrder.evolution act s := by
    induction s with
    | zero => rfl
    | succ s ih =>
      rw [storeOrder.autonomous, storeOrder.autonomous, ih (by omega)]
      simp [changeAct, show s ≠ t by omega]
  refine ⟨past, fun a b h => ?_⟩
  change storeOrder.evolution (changeAct act t a) (t + 1) =
    storeOrder.evolution (changeAct act t b) (t + 1) at h
  rw [storeOrder.autonomous, storeOrder.autonomous, past a t le_rfl, past b t le_rfl] at h
  simp only [changeAct] at h
  exact Nat.add_left_cancel h

/-- Frame-level propositional modal collapse: every actual proposition on `W` holds at
every world `w : W`. As proved in `modalCollapse_iff_subsingleton`, this predicate is
equivalent to `Subsingleton W` (testing `p w := f.actual = w`), so any two-world frame
defeats it even when created rosters are identical across worlds. Compare
`CreatedFactModalCollapse` below, which tests cross-world invariance of created-being
presence (matching the created-fact modal collapse notion in `ClassicalThomisticSimplicity`). -/
def ModalCollapse (f : GroundingFrame W E) : Prop :=
  ∀ p : W → Prop, p f.actual → ∀ w, p w

/-- Created-fact modal collapse: every entity present at `f.actual` exists at every world
`w : W` (equivalently, no actual resident is contingent). Unlike frame-level `ModalCollapse`
(`Subsingleton W`), this predicate holds on multi-world frames with constant created rosters. -/
def CreatedFactModalCollapse (f : GroundingFrame W E) : Prop :=
  ∀ e : E, f.existsAt f.actual e → ∀ w, f.existsAt w e

/-- Frame-level propositional `ModalCollapse f` is equivalent to `Subsingleton W`. -/
theorem modalCollapse_iff_subsingleton (f : GroundingFrame W E) :
    ModalCollapse f ↔ Subsingleton W := by
  constructor
  · intro h
    refine ⟨fun u v => ?_⟩
    exact (h (fun w => f.actual = w) rfl u).symm.trans (h (fun w => f.actual = w) rfl v)
  · intro h p hp w
    exact (h.elim f.actual w) ▸ hp

/-- Created-fact modal collapse is equivalent to the absence of any contingent actual resident. -/
theorem createdFactModalCollapse_iff_no_contingent (f : GroundingFrame W E) :
    CreatedFactModalCollapse f ↔ ∀ e : E, ¬ Contingent f e := by
  constructor
  · rintro h e ⟨here, w, absent⟩
    exact absent (h e here w)
  · intro h e here w
    by_contra absent
    exact h e ⟨here, w, absent⟩

/-- Frame-level modal collapse implies created-fact modal collapse. -/
theorem modalCollapse_implies_createdFactModalCollapse {f : GroundingFrame W E}
    (h : ModalCollapse f) : CreatedFactModalCollapse f :=
  fun e here w => h (fun u => f.existsAt u e) here w

/-- Two-world frame (`Bool`) carrying identical created rosters at both worlds, matching
`finiteHierarchy`'s actual roster at every world. -/
def constantRosterFrame : GroundingFrame Bool (Fin 3) where
  actual := finiteHierarchy.actual
  existsAt _ e := finiteHierarchy.existsAt finiteHierarchy.actual e
  sustains := finiteHierarchy.sustains

/-- Explicit separation of frame-level `ModalCollapse` and `CreatedFactModalCollapse`:
1. On `constantRosterFrame` (two worlds with identical created rosters), frame-level
   `ModalCollapse` fails (`false ≠ true`), whereas `CreatedFactModalCollapse` holds.
2. On `storeOrder.frame` (`finiteHierarchy`), BOTH `ModalCollapse` and
   `CreatedFactModalCollapse` fail (witnessed by `storeOrder.contingent`). -/
theorem constant_roster_separates_modal_collapse_predicates :
    ¬ ModalCollapse constantRosterFrame ∧
    CreatedFactModalCollapse constantRosterFrame ∧
    ¬ ModalCollapse storeOrder.frame ∧
    ¬ CreatedFactModalCollapse storeOrder.frame := by
  refine ⟨?_, fun _ here _ => here, ?_, ?_⟩
  · intro h
    have hSub := (modalCollapse_iff_subsingleton constantRosterFrame).mp h
    exact Bool.false_ne_true (hSub.elim false true)
  · obtain ⟨present, w, absent⟩ := storeOrder.contingent
    exact fun h => absent (h (fun u => storeOrder.frame.existsAt u storeOrder.cosmos) present w)
  · intro h
    exact (createdFactModalCollapse_iff_no_contingent storeOrder.frame).mp h
      storeOrder.cosmos storeOrder.contingent

def GroundedAgency (d : DeistOrder W E ℕ ℕ) : Prop :=
  GroundingAdequacy d.frame ∧ WellFounded d.frame.sustains ∧
  SelfExistentGround d.frame d.originator ∧ Relation.TransGen d.frame.sustains d.originator d.cosmos ∧
  Contingent d.frame d.cosmos ∧ ¬ ModalCollapse d.frame ∧ SecondaryCausality d

theorem deism_consistent_and_non_collapsing : GroundedAgency storeOrder := by
  refine ⟨finiteHierarchy_grounding.1, finiteHierarchy_grounding.2.1, storeOrder.source,
    storeOrder.originates, storeOrder.contingent, ?_, store_secondary_causality⟩
  obtain ⟨present, w, absent⟩ := storeOrder.contingent
  exact fun collapse => absent (collapse (fun u => storeOrder.frame.existsAt u storeOrder.cosmos)
    present w)

/-! ## Scientific forecasts and special interventions -/

def observed {Seed : Type*} (paths : Seed → ℕ → X) (event : Seed → (ℕ → X) → Prop) : Set Seed :=
  {s | event s (paths s)}

/-- The naturalistic forecast propagates the same physical inputs directly.
The evidence ratio is defined as a Bayes factor only on positive-probability data. -/
theorem deism_same_scientific_predictions {Seed : Type*} [MeasurableSpace Seed]
    (μ : MeasureTheory.Measure Seed) [MeasureTheory.IsProbabilityMeasure μ]
    (orders : Seed → DeistOrder W E X A) (act : Seed → Conduct X A)
    (event : Seed → (ℕ → X) → Prop) :
    let deist := observed (fun s => (orders s).evolution (act s)) event
    let physical := observed (fun s => trajectory (orders s).laws (orders s).initial (act s)) event
    deist = physical ∧ μ.real deist = μ.real physical ∧
      (0 < μ.real physical → μ.real deist / μ.real physical = 1) := by
  have same (s) := lawful_trajectory (orders s) (act s)
  simp only [same]
  exact ⟨trivial, trivial, fun h => div_self (ne_of_gt h)⟩

/-- A physical state and creaturely act are held fixed when asking which special
departures the order licenses, across all admissible histories. -/
def departureReserve (d : DeistOrder W E X A) (x : X) (a : A) : Set X :=
  {y | y ≠ d.laws x a ∧ ∃ act t, d.evolution act t = x ∧ act t x = a ∧ d.evolution act (t+1) = y}

/-- A policy can expect a special departure only from its available reserve.
Lawful events a petitioner hopes for need no special departure. -/
theorem no_selective_intervention_anomaly (d : DeistOrder W E X A) (act : Conduct X A)
    (expected : ℕ → Set X)
    (licensed : ∀ t, expected t ⊆ departureReserve d (d.evolution act t) (act t (d.evolution act t))) :
    (∀ x a, departureReserve d x a = ∅) ∧
    {t | ∃ y ∈ expected t, d.evolution act (t+1) ≠ y} = ∅ ∧
    ∀ t, d.evolution act (t+1) = d.laws (d.evolution act t) (act t (d.evolution act t)) := by
  have empty (x a) : departureReserve d x a = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro y ⟨different, c, t, hx, ha, hy⟩
    exact different (by rw [← hy, d.autonomous, hx, ha])
  refine ⟨empty, Set.eq_empty_iff_forall_notMem.mpr ?_, d.autonomous act⟩
  rintro t ⟨y, hy, _⟩
  have mem := licensed t hy
  rw [empty] at mem
  exact mem

def codeWeight (bits : ℕ) : ℚ := (1 / 2 : ℚ) ^ bits

/-- At each date an episodic program may specify a replacement for the ordinary
successor. The decoder and physical codebook are common to the comparison. -/
def episodicTrajectory (law : X → A → X) (initial : X) (act : Conduct X A)
    (special : ℕ → X → A → Option X) : ℕ → X
  | 0 => initial
  | t + 1 =>
    let x := episodicTrajectory law initial act special t
    let a := act t x
    (special t x a).getD (law x a)

/-- Exact lawful observations have zero residual cost in the shared physical
code. An episodic description appends a nonempty parameter field. Its residual
can be zero even when it encodes departures outside the observed record. -/
theorem deism_parsimony_over_special_intervention (d : DeistOrder W E X A)
    (act : Conduct X A) (dates : Finset ℕ) (data : ℕ → X)
    (lawful : ∀ t ∈ dates, data t = trajectory d.laws d.initial act t)
    (common : ℕ) (first : Bool) (rest : List Bool)
    (decode : List Bool → ℕ → X → A → Option X) (residual : (ℕ → X) → ℕ)
    (exactFit : ∀ path, (∀ t ∈ dates, data t = path t) → residual path = 0) :
    let bits := (first :: rest).length
    let episodic := episodicTrajectory d.laws d.initial act (decode (first :: rest))
    common + residual (d.evolution act) < common + bits + residual episodic ∧
    codeWeight (common + bits) < codeWeight common := by
  dsimp only [List.length_cons]
  have fit := exactFit (d.evolution act) (by rwa [lawful_trajectory])
  refine ⟨by omega, ?_⟩
  exact (pow_right_strictAnti₀ (by norm_num : (0 : ℚ) < 1 / 2) (by norm_num)).lt_iff_gt.2
    (show common < common + (rest.length + 1) by omega)

/-! ## Petition and boundary conditions -/

/-- The counterfactual varies a petition addressed to the originator while
holding ordinary creaturely conduct fixed, including any ordinary effects of speech. -/
theorem petition_invariant_trajectory (d e : DeistOrder W E X A)
    (law : d.laws = e.laws) (boundary : d.initial = e.initial) (act : Conduct X A) :
    d.evolution act = e.evolution act := by
  rw [lawful_trajectory, lawful_trajectory, law, boundary]

theorem deism_prayer_non_responsiveness_iff {P : Type*} (order : P → DeistOrder W E X A)
    (law : ∀ p q, (order p).laws = (order q).laws) (act : Conduct X A) :
    (∀ p q, (order p).evolution act = (order q).evolution act) ↔
      ∀ p q, (order p).initial = (order q).initial := by
  constructor
  · intro h p q
    simpa only [(order p).starts, (order q).starts] using congrFun (h p q) 0
  · exact fun h p q => petition_invariant_trajectory _ _ (law p q) (h p q) act

def tunedOrder (p : Bool) : DeistOrder Bool (Fin 3) ℕ Unit :=
  originate (fun x _ => x + 1) (if p then 1 else 0)

/-- The later reading tracks the anticipated petition at every positive date.
Both histories run under one law, from different original conditions. -/
theorem pre_established_tuning_witness :
    (tunedOrder false).laws = (tunedOrder true).laws ∧
    (tunedOrder false).initial ≠ (tunedOrder true).initial ∧
    ∀ act t, (tunedOrder true).evolution act t = (tunedOrder false).evolution act t + 1 := by
  refine ⟨rfl, by decide, fun act t => ?_⟩
  induction t with
  | zero => rfl
  | succ t ih => exact congrArg Nat.succ ih

/-! ## Bearer-indexed repair and mortal closure -/

variable {B : Type*}

structure Ledger (X B : Type*) where
  loss : B → ℕ
  mortalCapacity : B → ℕ
  death : B → ℕ
  received : X → B → ℕ
  embodied : X → B → Prop

/-- Receipts are cumulative for the particular bearer and injury. Ordinary
repair is bounded in life. After death receipts freeze and embodiment ceases. -/
structure ClosedMortalHistory (l : Ledger X B) (path : ℕ → X) : Prop where
  inLife : ∀ b t, t ≤ l.death b → l.received (path t) b ≤ l.mortalCapacity b
  frozen : ∀ b t, l.death b < t → l.received (path t) b = l.received (path (l.death b)) b
  ceased : ∀ b t, l.death b < t → ¬ l.embodied (path t) b

theorem ClosedMortalHistory.bound {l : Ledger X B} {path : ℕ → X}
    (h : ClosedMortalHistory l path) (b : B) (t : ℕ) :
    l.received (path t) b ≤ l.mortalCapacity b := by
  by_cases early : t ≤ l.death b
  · exact h.inLife b t early
  · rw [h.frozen b t (by omega)]
    exact h.inLife b _ le_rfl

theorem closed_history_redress_gap {l : Ledger X B} {path : ℕ → X}
    (h : ClosedMortalHistory l path) {b : B} (gap : l.mortalCapacity b < l.loss b) :
    ∀ t, l.received (path t) b < l.loss b :=
  fun t => lt_of_le_of_lt (h.bound b t) gap

theorem deism_leaves_victim_redress_to_closed_history (d : DeistOrder W E X A)
    (act : Conduct X A) (l : Ledger X B)
    (closure : ClosedMortalHistory l (trajectory d.laws d.initial act)) (b : B)
    (gap : l.mortalCapacity b < l.loss b) :
    (∀ t, l.received (d.evolution act t) b < l.loss b) ∧
    ∀ t > l.death b, ¬ l.embodied (d.evolution act t) b := by
  rw [lawful_trajectory]
  exact ⟨closed_history_redress_gap closure gap, closure.ceased b⟩

/-- A continuation credits only repair actually delivered to this bearer.
An executor may be a coalition. Positive deliveries have a date and a source. -/
structure Continuation (B Executor : Type*) (death : B → ℕ) where
  delivered : B → ℕ → ℕ
  capacity : Executor → B → ℕ
  backed : ∀ b t, 0 < delivered b t → death b < t ∧ ∃ e, delivered b t ≤ capacity e b

theorem complete_redress_beyond_mortal_closure_requires_executor {Executor : Type*}
    (d : DeistOrder W E X A) (act : Conduct X A) (l : Ledger X B)
    (closure : ClosedMortalHistory l (trajectory d.laws d.initial act))
    (k : Continuation B Executor l.death)
    (complete : ∀ b, ∃ t, l.loss b ≤ l.received (d.evolution act t) b + k.delivered b t)
    (b : B) (gap : l.mortalCapacity b < l.loss b) :
    ∃ t > l.death b, ∃ e, l.loss b - l.mortalCapacity b ≤ k.delivered b t ∧
      k.delivered b t ≤ k.capacity e b := by
  obtain ⟨t, covered⟩ := complete b
  have bounded := closure.bound b t
  rw [← lawful_trajectory] at bounded
  obtain ⟨late, e, able⟩ := k.backed b t (by omega)
  exact ⟨t, late, e, by omega, able⟩

inductive Phase where | living | dead | restored
  deriving DecidableEq

def renewalLaw : Phase → Unit → Phase
  | .living, _ => .dead
  | .dead, _ => .restored
  | .restored, _ => .restored

def renewalOrder := originate renewalLaw .living

def renewalLedger (loss : B → ℕ) : Ledger Phase B where
  loss := loss
  mortalCapacity := fun _ => 0
  death := fun _ => 1
  received := fun x b => if x = .restored then loss b else 0
  embodied := fun x _ => x ≠ .dead

/-- The two laws agree through death. If death is absorbing, the same ledger
credits no later receipt. This gives an inhabited instance of mortal closure. -/
def mortalOrder : DeistOrder Bool (Fin 3) Phase Unit := originate (fun _ _ => .dead) .living

theorem mortal_closure_witness (loss : B → ℕ) (act : Conduct Phase Unit) :
    ClosedMortalHistory (renewalLedger loss) (mortalOrder.evolution act) ∧
    ∀ t ≤ 1, mortalOrder.evolution act t = renewalOrder.evolution act t := by
  constructor
  · constructor
    · intro b t _
      cases t <;> exact Nat.le_refl 0
    · intro b t ht
      cases t with
      | zero => exact (Nat.not_lt_zero _ ht).elim
      | succ t => rfl
    · intro b t ht
      cases t with
      | zero => exact (Nat.not_lt_zero _ ht).elim
      | succ t => exact fun h => h rfl
  · intro t ht
    rcases (show t = 0 ∨ t = 1 by omega) with rfl | rfl <;> rfl

/-- For any population and loss schedule, each original bearer undergoes death
and lasting bodily restoration. The same autonomous law realizes every phase. -/
theorem built_in_restoration_escape_witness (loss : B → ℕ) (victim : B)
    (act : Conduct Phase Unit) :
    let l := renewalLedger loss
    let path := renewalOrder.evolution act
    NonIntervening renewalOrder.laws renewalOrder.evolution ∧
    (∀ b, ¬ l.embodied (path 1) b ∧ l.received (path 1) b = 0) ∧
    (∀ b t, 2 ≤ t → l.embodied (path t) b ∧ l.received (path t) b = l.loss b) ∧
    ¬ ClosedMortalHistory l path := by
  have restored (n : ℕ) : renewalOrder.evolution act (n + 2) = .restored := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [show n + 1 + 2 = (n + 2) + 1 by omega, renewalOrder.autonomous, ih]
      rfl
  refine ⟨renewalOrder.autonomous, fun _ => ⟨fun h => h rfl, rfl⟩, ?_, ?_⟩
  · intro b t ht
    obtain ⟨n, rfl⟩ : ∃ n, t = n + 2 := ⟨t - 2, by omega⟩
    simp [restored, renewalLedger]
  · exact fun h => h.ceased victim 2 (show 1 < 2 by decide)
      (show Phase.restored ≠ Phase.dead by decide)

/-- One bundle keeps the physical comparison, the cost of extra parameters and
the redress conditional independent. Both mortal futures and original tuning
have concrete witnesses. Each general result retains its own hypotheses. -/
theorem deism_and_non_intervention_master {Seed P Executor : Type*} [MeasurableSpace Seed]
    (μ : MeasureTheory.Measure Seed) [MeasureTheory.IsProbabilityMeasure μ]
    (orders : Seed → DeistOrder W E X A) (conduct : Seed → Conduct X A)
    (event : Seed → (ℕ → X) → Prop) (d : DeistOrder W E X A) (act : Conduct X A)
    (l : Ledger X B) (k : Continuation B Executor l.death) (b : B)
    (petitions : P → DeistOrder W E X A) (law : ∀ p q, (petitions p).laws = (petitions q).laws)
    (life : Conduct Phase Unit) :
    GroundedAgency storeOrder ∧
    (type_of% (deism_same_scientific_predictions μ orders conduct event)) ∧
    (type_of% (no_selective_intervention_anomaly d act)) ∧
    (type_of% (deism_parsimony_over_special_intervention d act)) ∧
    (type_of% (deism_leaves_victim_redress_to_closed_history d act l)) ∧
    (∀ h : ClosedMortalHistory l (trajectory d.laws d.initial act),
      type_of% (complete_redress_beyond_mortal_closure_requires_executor d act l h k)) ∧
    (type_of% (deism_prayer_non_responsiveness_iff petitions law act)) ∧
    (type_of% pre_established_tuning_witness) ∧
    (type_of% (mortal_closure_witness l.loss life)) ∧
    (type_of% (built_in_restoration_escape_witness l.loss b life)) :=
  ⟨deism_consistent_and_non_collapsing, deism_same_scientific_predictions μ orders conduct event,
   no_selective_intervention_anomaly d act, deism_parsimony_over_special_intervention d act,
   deism_leaves_victim_redress_to_closed_history d act l,
   fun h => complete_redress_beyond_mortal_closure_requires_executor d act l h k,
   deism_prayer_non_responsiveness_iff petitions law act, pre_established_tuning_witness,
   mortal_closure_witness l.loss life, built_in_restoration_escape_witness l.loss b life⟩

end DDF.Rivals.DeismAndNonIntervention

run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut checkedMaster := false
  for (name, info) in (← Lean.getEnv).constants.map₂.toList do
    if info matches .thmInfo _ then
      if name == ``DDF.Rivals.DeismAndNonIntervention.deism_and_non_intervention_master then
        checkedMaster := true
      for dep in ← Lean.collectAxioms name do
        unless allowed.contains dep do
          throwError "{name} depends on {dep}"
  unless checkedMaster do
    throwError "The master theorem was missing from the dependency check"
