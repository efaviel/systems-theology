import DDF.Foundations.ModalAndOntology
import DDF.Meta.SafeguardingFormalVerificationSuite
import Mathlib.Topology.MetricSpace.PiNat

/-!
# Linear temporal logic on infinite executions

A formula is a predicate on suffixes of a run. Delays are inclusive of the
present tick. Finite observations are cylinders in the product of discrete
state spaces. The application models intake and independent review of a
single fixed case, with a separate clock for review opportunities.
-/

namespace DDF.DeepReality.FormalVerificationTemporalLogicLTL

universe u

abbrev Trace (S : Type u) := ℕ → S
abbrev Property (S : Type u) := Trace S → Prop

variable {S : Type u} {P Q R : Property S} {x : Trace S}

/-- Discard exactly the first `n` states. -/
def suffix (x : Trace S) (n : ℕ) : Trace S := fun i => x (n + i)

@[simp] theorem suffix_zero (x : Trace S) : suffix x 0 = x := by
  funext i
  simp [suffix]

@[simp] theorem suffix_suffix (x : Trace S) (m n : ℕ) :
    suffix (suffix x m) n = suffix x (m + n) := by
  funext i
  exact congrArg x (Nat.add_assoc m n i).symm

/-- Lift a state predicate to an observation at the current tick. -/
def atom (p : S → Prop) : Property S := fun x => p (x 0)

@[simp] theorem atom_suffix (p : S → Prop) (x : Trace S) (n : ℕ) :
    atom p (suffix x n) ↔ p (x n) := Iff.rfl

def Always (P : Property S) : Property S := fun x => ∀ n, P (suffix x n)
def Eventually (P : Property S) : Property S := fun x => ∃ n, P (suffix x n)
def Next (P : Property S) : Property S := fun x => P (suffix x 1)

/-- The right operand holds at a finite witness. The left is required strictly before it. -/
def Until (P Q : Property S) : Property S :=
  fun x => ∃ n, Q (suffix x n) ∧ ∀ i < n, P (suffix x i)

/-- Every finite interval without a release must satisfy the guard at its endpoint. -/
def WeakUntil (P Q : Property S) : Property S :=
  fun x => ∀ n, (∀ i ≤ n, ¬ Q (suffix x i)) → P (suffix x n)

scoped prefix:75 "□" => Always
scoped prefix:75 "◇" => Eventually
scoped prefix:75 "○" => Next
scoped infixr:60 " U " => Until
scoped infixr:60 " W " => WeakUntil

/-! ## Suffix algebra -/

/-- The future accessibility relation reaches precisely the suffixes of a run. -/
def futureFrame (S : Type u) : DDF.Foundations.ModalAndOntology.KripkeFrame (Trace S) :=
  ⟨fun x y => ∃ n, y = suffix x n⟩

theorem always_iff_box : (□P) x ↔ x ∈ (futureFrame S).box (Set.ofPred P) := by
  constructor
  · rintro h _ ⟨n, rfl⟩
    exact h n
  · exact fun h n => h _ ⟨n, rfl⟩

theorem eventually_iff_dia : (◇P) x ↔ x ∈ (futureFrame S).dia (Set.ofPred P) := by
  constructor
  · rintro ⟨n, hn⟩
    exact ⟨_, ⟨n, rfl⟩, hn⟩
  · rintro ⟨_, ⟨n, rfl⟩, hn⟩
    exact ⟨n, hn⟩

theorem not_always_iff : ¬ (□P) x ↔ (◇(fun y => ¬ P y)) x := by
  classical
  exact not_forall

theorem not_eventually_iff : ¬ (◇P) x ↔ (□(fun y => ¬ P y)) x :=
  not_exists

theorem always_and : (□(fun y => P y ∧ Q y)) x ↔ (□P) x ∧ (□Q) x :=
  ⟨fun h => ⟨fun n => (h n).1, fun n => (h n).2⟩, fun ⟨p, q⟩ n => ⟨p n, q n⟩⟩

theorem eventually_or : (◇(fun y => P y ∨ Q y)) x ↔ (◇P) x ∨ (◇Q) x := by
  constructor
  · rintro ⟨n, hp | hq⟩
    · exact Or.inl ⟨n, hp⟩
    · exact Or.inr ⟨n, hq⟩
  · rintro (⟨n, hp⟩ | ⟨n, hq⟩)
    · exact ⟨n, Or.inl hp⟩
    · exact ⟨n, Or.inr hq⟩

theorem always_unroll : (□P) x ↔ P x ∧ (○(□P)) x := by
  constructor
  · intro h
    exact ⟨by simpa using h 0, fun n => by simpa using h (1 + n)⟩
  · rintro ⟨now, later⟩ (_ | n)
    · simpa using now
    · simpa [Nat.add_comm] using later n

theorem eventually_unroll : (◇P) x ↔ P x ∨ (○(◇P)) x := by
  constructor
  · rintro ⟨_ | n, hp⟩
    · exact Or.inl (by simpa using hp)
    · exact Or.inr ⟨n, by simpa [Nat.add_comm] using hp⟩
  · rintro (now | ⟨n, later⟩)
    · exact ⟨0, by simpa using now⟩
    · exact ⟨1 + n, by simpa using later⟩

theorem until_unroll : (P U Q) x ↔ Q x ∨ (P x ∧ (○(P U Q)) x) := by
  constructor
  · rintro ⟨_ | n, hit, guard⟩
    · exact Or.inl (by simpa using hit)
    · refine Or.inr ⟨by simpa using guard 0 (Nat.zero_lt_succ n), n, ?_, ?_⟩
      · simpa [Nat.add_comm] using hit
      · intro i hi
        simpa [Nat.add_comm] using guard (i + 1) (Nat.succ_lt_succ hi)
  · rintro (hit | ⟨now, n, hit, guard⟩)
    · exact ⟨0, by simpa using hit, fun i hi => (Nat.not_lt_zero i hi).elim⟩
    · refine ⟨n + 1, by simpa [Nat.add_comm] using hit, ?_⟩
      rintro (_ | i) hi
      · simpa using now
      · simpa [Nat.add_comm] using guard i (Nat.lt_of_succ_lt_succ hi)

/-- Induction on the finite delay makes strong until the least fixed point. -/
theorem until_induction (finish : Q ≤ R)
    (step : ∀ y, P y → (○R) y → R y) : (P U Q) ≤ R := by
  rintro y ⟨n, hit, guard⟩
  induction n generalizing y with
  | zero => exact finish y (by simpa using hit)
  | succ n ih =>
    apply step y (by simpa using guard 0 (Nat.zero_lt_succ n))
    apply ih (y := suffix y 1)
    · simpa [Nat.add_comm] using hit
    · intro i hi
      simpa [Nat.add_comm] using guard (i + 1) (Nat.succ_lt_succ hi)

/-- Choose the first release if one exists. Otherwise every tick needs the guard. -/
theorem weakUntil_iff : (P W Q) x ↔ (P U Q) x ∨ (□P) x := by
  classical
  constructor
  · intro h
    by_cases hit : ∃ n, Q (suffix x n)
    · refine Or.inl ⟨Nat.find hit, Nat.find_spec hit, ?_⟩
      exact fun i hi => h i fun j hj => Nat.find_min hit (hj.trans_lt hi)
    · exact Or.inr fun n => h n fun j _ hq => hit ⟨j, hq⟩
  · rintro (⟨m, hit, guard⟩ | always) n none
    · exact guard n (lt_of_not_ge fun h => none m h hit)
    · exact always n

theorem weakUntil_unroll : (P W Q) x ↔ Q x ∨ (P x ∧ (○(P W Q)) x) := by
  change WeakUntil P Q x ↔ Q x ∨ (P x ∧ WeakUntil P Q (suffix x 1))
  rw [weakUntil_iff, until_unroll, always_unroll (P := P) (x := x), weakUntil_iff]
  unfold Next
  tauto

/-- Eventual release is exactly the extra obligation imposed by strong until. -/
theorem until_iff_weakUntil_and_eventually : (P U Q) x ↔ (P W Q) x ∧ (◇Q) x := by
  constructor
  · intro h
    refine ⟨weakUntil_iff.mpr (Or.inl h), ?_⟩
    obtain ⟨n, hit, _⟩ := h
    exact ⟨n, hit⟩
  · rintro ⟨weak, n, hit⟩
    rcases weakUntil_iff.mp weak with released | guard
    · exact released
    · exact ⟨n, hit, fun i _ => guard i⟩

/-- Any postfixed predicate entails weak until, including on runs with no release. -/
theorem weakUntil_coinduction (step : ∀ y, R y → Q y ∨ (P y ∧ (○R) y)) :
    R ≤ (P W Q) := by
  intro y hr n
  induction n generalizing y with
  | zero =>
    intro none
    rcases step y hr with hit | ⟨guard, _⟩
    · exact (none 0 le_rfl (by simpa using hit)).elim
    · simpa using guard
  | succ n ih =>
    intro none
    rcases step y hr with hit | ⟨_, later⟩
    · exact (none 0 (Nat.zero_le _) (by simpa using hit)).elim
    have tail := ih (y := suffix y 1) later (fun i hi hq =>
      none (1 + i) (by omega) (by simpa using hq))
    simpa [Nat.add_comm] using tail

/-! ## Recurrence and response -/

/-- Unbounded absolute occurrence times characterize recurrence. -/
theorem always_eventually_iff : (□(◇P)) x ↔ ∀ n, ∃ m ≥ n, P (suffix x m) := by
  constructor
  · intro h n
    obtain ⟨k, hit⟩ := h n
    exact ⟨n + k, by omega, by simpa using hit⟩
  · intro h n
    obtain ⟨m, hm, hit⟩ := h n
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
    exact ⟨k, by simpa using hit⟩

theorem always_eventually_response (fair : (□(◇P)) x) (deliver : P ≤ Q) :
    (□(fun y => R y → (◇Q) y)) x := by
  intro n _
  obtain ⟨k, hit⟩ := fair n
  exact ⟨k, deliver _ hit⟩

/-- Recurring events may have arbitrarily late occurrences without ever stabilizing. -/
theorem alternating_recurrence :
    (□(◇(atom (· = 1)))) (fun n : ℕ => n % 2) ∧
    ¬ (◇(□(atom (· = 1)))) (fun n : ℕ => n % 2) := by
  constructor
  · apply always_eventually_iff.mpr
    intro n
    exact ⟨2 * n + 1, by omega, by change (2 * n + 1) % 2 = 1; omega⟩
  · rintro ⟨n, stable⟩
    have hit := stable n
    change (n + (n + 0)) % 2 = 1 at hit
    omega

theorem weakUntil_without_release :
    let x : Trace Bool := fun _ => false
    (atom (· = false) W atom (· = true)) x ∧ ¬ (atom (· = false) U atom (· = true)) x := by
  dsimp only
  exact ⟨fun _ _ => rfl, fun ⟨_, impossible, _⟩ => Bool.noConfusion impossible⟩

/-! ## Finite observations and the prefix topology -/

/-- A violation of safety has a finite prefix whose every continuation violates it. -/
def IsSafety (P : Property S) : Prop :=
  ∀ x, ¬ P x → ∃ n, ∀ y ∈ PiNat.cylinder x n, ¬ P y

/-- Every finite prefix has some continuation in a live property. -/
def IsLiveness (P : Property S) : Prop :=
  ∀ (x : Trace S) n, ∃ y ∈ PiNat.cylinder x n, P y

/-- Each observed prefix can still be completed to a run in `P`. -/
def safetyClosure (P : Property S) : Property S :=
  fun x => ∀ n, ∃ y ∈ PiNat.cylinder x n, P y

theorem subset_safetyClosure : P ≤ safetyClosure P :=
  fun x hx n => ⟨x, PiNat.self_mem_cylinder x n, hx⟩

theorem safetyClosure_mono (h : P ≤ Q) : safetyClosure P ≤ safetyClosure Q := by
  intro x hx n
  obtain ⟨y, same, hy⟩ := hx n
  exact ⟨y, same, h y hy⟩

theorem isSafety_iff_closure_eq : IsSafety P ↔ safetyClosure P = P := by
  classical
  constructor
  · intro safe
    apply le_antisymm _ subset_safetyClosure
    intro x hx
    by_contra outside
    obtain ⟨n, bad⟩ := safe x outside
    obtain ⟨y, same, hy⟩ := hx n
    exact bad y same hy
  · intro eq x outside
    have h : ¬ safetyClosure P x := fun hx => outside (eq ▸ hx)
    obtain ⟨n, impossible⟩ := not_forall.mp h
    exact ⟨n, fun y same hy => impossible ⟨y, same, hy⟩⟩

theorem safetyClosure_isSafety : IsSafety (safetyClosure P) := by
  apply isSafety_iff_closure_eq.mpr
  apply le_antisymm _ subset_safetyClosure
  intro x hx n
  obtain ⟨y, same, hy⟩ := hx n
  obtain ⟨z, extend, hz⟩ := hy n
  exact ⟨z, fun i hi => (extend i hi).trans (same i hi), hz⟩

theorem safetyClosure_least (safe : IsSafety Q) (includes : P ≤ Q) :
    safetyClosure P ≤ Q :=
  (isSafety_iff_closure_eq.mp safe) ▸ safetyClosure_mono includes

section ProductTopology

variable [TopologicalSpace S] [DiscreteTopology S]

/-- Cylinder completion agrees with Mathlib closure in the product topology. -/
theorem safetyClosure_eq_closure (P : Property S) :
    Set.ofPred (safetyClosure P) = closure (Set.ofPred P) := by
  ext x
  constructor
  · intro hx
    apply mem_closure_iff.mpr
    intro o ho member
    obtain ⟨_, ⟨z, n, rfl⟩, xz, sub⟩ :=
      (PiNat.isTopologicalBasis_cylinders (fun _ : ℕ => S)).exists_subset_of_mem_open member ho
    obtain ⟨y, yx, hy⟩ := hx n
    exact ⟨y, sub (fun i hi => (yx i hi).trans (xz i hi)), hy⟩
  · intro hx n
    exact mem_closure_iff.mp hx _ (PiNat.isOpen_cylinder (fun _ : ℕ => S) x n)
      (PiNat.self_mem_cylinder x n)

theorem isSafety_iff_isClosed : IsSafety P ↔ IsClosed (Set.ofPred P) := by
  rw [isSafety_iff_closure_eq, ← closure_eq_iff_isClosed, ← safetyClosure_eq_closure]
  exact ⟨congrArg Set.ofPred, Set.ofPred.inj⟩

theorem isLiveness_iff_dense : IsLiveness P ↔ Dense (Set.ofPred P) := by
  change (∀ x, x ∈ Set.ofPred (safetyClosure P)) ↔ ∀ x, x ∈ closure (Set.ofPred P)
  rw [safetyClosure_eq_closure]

end ProductTopology

/-- Outside the safety closure a failed prefix can no longer obstruct liveness. -/
def livenessFactor (P : Property S) : Property S := fun x => P x ∨ ¬ safetyClosure P x

theorem livenessFactor_isLiveness : IsLiveness (livenessFactor P) := by
  intro x n
  by_cases possible : ∃ y ∈ PiNat.cylinder x n, P y
  · obtain ⟨y, same, hy⟩ := possible
    exact ⟨y, same, Or.inl hy⟩
  · exact ⟨x, PiNat.self_mem_cylinder x n, Or.inr (fun hx => possible (hx n))⟩

theorem safety_inter_liveness_decomposition (P : Property S) :
    IsSafety (safetyClosure P) ∧ IsLiveness (livenessFactor P) ∧
      Set.ofPred P = Set.ofPred (safetyClosure P) ∩ Set.ofPred (livenessFactor P) := by
  refine ⟨safetyClosure_isSafety, livenessFactor_isLiveness, Set.ext fun x => ?_⟩
  exact ⟨fun hp => ⟨subset_safetyClosure x hp, Or.inl hp⟩,
    fun ⟨hc, rest⟩ => rest.elim id (fun outside => (outside hc).elim)⟩

/-- One observed violating state certifies a bad prefix. -/
theorem always_atom_isSafety (p : S → Prop) : IsSafety (□(atom p)) := by
  intro x bad
  obtain ⟨n, fails⟩ := not_always_iff.mp bad
  refine ⟨n + 1, fun y same holds => fails ?_⟩
  simpa only [atom_suffix, same n (Nat.lt_succ_self n)] using holds n

/-- After any given prefix, repeat one chosen enabling state forever. -/
theorem recurring_atom_isLiveness {p : S → Prop} (a : S) (ha : p a) :
    IsLiveness (□(◇(atom p))) := by
  intro x n
  let y : Trace S := fun i => if i < n then x i else a
  refine ⟨y, fun i hi => by simp [y, hi], always_eventually_iff.mpr ?_⟩
  intro i
  exact ⟨max i n, le_max_left _ _, by simpa [y, not_lt_of_ge (le_max_right i n)] using ha⟩

/-- No finite observation of a silent Boolean trace can rule out later recurring signals. -/
theorem recurrence_is_not_safety : ¬ IsSafety (□(◇(atom (fun b : Bool => b = true)))) := by
  intro safe
  let silent : Trace Bool := fun _ => false
  have extend := recurring_atom_isLiveness (p := fun b : Bool => b = true) true rfl
  have hc : safetyClosure (□(◇(atom (· = true)))) silent := extend silent
  rw [isSafety_iff_closure_eq.mp safe] at hc
  obtain ⟨_, hit⟩ := hc 0
  exact Bool.noConfusion hit

/-! ## Safeguarding a fixed case -/

namespace Safeguarding

open DDF.Meta.SafeguardingFormalVerificationSuite
open scoped NNReal

/-- All dispatches on this execution concern this docket, budget and evidence. -/
structure Docket where
  implicated : Finset Reviewer
  cost : ℝ≥0
  originals : Finset ℕ

structure Intake where
  reports : Finset ℕ
  witnesses : Finset ℕ
  reviewSlot : Bool

structure Observation where
  reports : Finset ℕ
  initialProtection : Bool
  review : Option (Reviewer × ReviewDelivery)

/-- Intake protection runs at every tick. A review slot dispatches a reviewer
and records the delivered resources with all interference levers exercised. -/
def execute (p : SafeguardingProtocol) (d : Docket) (s : Intake) : Observation :=
  let reviewer := p.refer d.implicated
  { reports := s.reports
    initialProtection := p.protectNow s.reports s.witnesses
    review := if s.reviewSlot then
      some (reviewer, p.resourceDesk reviewer d.cost d.originals Finset.univ)
      else none }

def Disclosure : Property Observation := atom (fun s => s.reports.Nonempty)

def SafetyFloor : Property Observation :=
  atom (fun s => s.reports.Nonempty → s.initialProtection = true)

/-- An actual dispatch records an unimplicated external reviewer with the
authorized budget and access to every original document on this docket. -/
def independentReview (d : Docket) (s : Observation) : Prop :=
  ∃ id delivery, s.review = some (.external id, delivery) ∧
    Reviewer.external id ∉ d.implicated ∧ d.cost ≤ delivery.availableFunds ∧
    ∀ doc ∈ d.originals, ReviewMaterial.primary doc ∈ delivery.accessible

def Protection (d : Docket) : Property Observation := atom (independentReview d)

def Redress (d : Docket) : Property Observation :=
  □(fun y => Disclosure y → (◇(Protection d)) y)

theorem safetyFloor_isSafety : IsSafety (□SafetyFloor) := always_atom_isSafety _

theorem always_safetyFloor {p : SafeguardingProtocol} (intake : Contract.SingleReport p.protectNow)
    (d : Docket) (run : Trace Intake) : (□SafetyFloor) (execute p d ∘ run) :=
  fun n => intake (run n).reports (run n).witnesses

/-- A scheduled review yields independent protection for the same case even
if the intake at the time of review contains no further disclosure. -/
theorem protection_at_slot {p : SafeguardingProtocol} (d : Docket) (s : Intake)
    (route : Contract.ExternalRoute p.refer) (resources : Contract.IndependentResources p.resourceDesk)
    (conflict : Reviewer.leadership ∈ d.implicated ∨ Reviewer.board ∈ d.implicated)
    (slot : s.reviewSlot = true) : independentReview d (execute p d s) := by
  obtain ⟨id, dispatched, apart, funded, accessible⟩ :=
    implicated_case_has_resourced_external_review (p := p) route resources d.implicated
      conflict d.cost d.originals
  exact ⟨id, _, by simp [execute, slot, dispatched], apart, funded, accessible⟩

/-- The exact scheduling obligation is one slot at or after each disclosure. -/
theorem redress_iff_scheduled {p : SafeguardingProtocol} (safe : AllTwelve p)
    (d : Docket) (conflict : Reviewer.leadership ∈ d.implicated ∨ Reviewer.board ∈ d.implicated)
    (run : Trace Intake) :
    Redress d (execute p d ∘ run) ↔
      ∀ t, (run t).reports.Nonempty → ∃ k, (run (t + k)).reviewSlot = true := by
  constructor
  · intro h t reported
    obtain ⟨k, id, delivery, recorded, _⟩ := h t reported
    refine ⟨k, ?_⟩
    change (execute p d (run (t + k))).review = some (.external id, delivery) at recorded
    cases slot : (run (t + k)).reviewSlot with
    | false => simp [execute, slot] at recorded
    | true => rfl
  · intro schedule t reported
    obtain ⟨k, slot⟩ := schedule t reported
    exact ⟨k, protection_at_slot d _ (safe 1) (safe 2) conflict slot⟩

/-- Recurrent review opportunities suffice for both guarantees on the reference execution. -/
theorem reference_safeguarding (d : Docket)
    (conflict : Reviewer.leadership ∈ d.implicated ∨ Reviewer.board ∈ d.implicated)
    (run : Trace Intake) (fair : (□(◇(atom (fun s => s.reviewSlot = true)))) run) :
    (□SafetyFloor) (execute referenceProtocol d ∘ run) ∧
      Redress d (execute referenceProtocol d ∘ run) := by
  refine ⟨always_safetyFloor (reference_satisfies_all 0) d run,
    (redress_iff_scheduled reference_satisfies_all d conflict run).2 ?_⟩
  exact fun t _ => fair t

/-- One report, no eyewitnesses and no review slots. Intake protection still
holds throughout, but the report at tick zero is never independently reviewed. -/
def starvedRun : Trace Intake :=
  fun n => ⟨if n = 0 then {0} else ∅, ∅, false⟩

theorem protection_without_redress (d : Docket)
    (conflict : Reviewer.leadership ∈ d.implicated ∨ Reviewer.board ∈ d.implicated) :
    (□SafetyFloor) (execute referenceProtocol d ∘ starvedRun) ∧
      ¬ Redress d (execute referenceProtocol d ∘ starvedRun) := by
  refine ⟨always_safetyFloor (reference_satisfies_all 0) d starvedRun, ?_⟩
  intro h
  have schedule := (redress_iff_scheduled reference_satisfies_all d conflict starvedRun).1 h
  obtain ⟨_, impossible⟩ := schedule 0 (by simp [starvedRun])
  exact Bool.noConfusion impossible

/-- A single later appointment discharges the outstanding obligation without
requiring a repeat report or an infinite stream of appointments. -/
theorem delayed_redress (d : Docket)
    (conflict : Reviewer.leadership ∈ d.implicated ∨ Reviewer.board ∈ d.implicated) (delay : ℕ) :
    let run : Trace Intake := fun t => { starvedRun t with reviewSlot := decide (t = delay + 1) }
    Redress d (execute referenceProtocol d ∘ run) ∧
      ¬ Protection d (execute referenceProtocol d ∘ run) := by
  dsimp only
  constructor
  · apply (redress_iff_scheduled reference_satisfies_all d conflict _).2
    intro t reported
    have early : t = 0 := by
      by_contra late
      simp [starvedRun, late] at reported
    subst t
    exact ⟨delay + 1, by simp⟩
  · rintro ⟨id, delivery, recorded, _⟩
    simp [execute] at recorded

end Safeguarding

end DDF.DeepReality.FormalVerificationTemporalLogicLTL
