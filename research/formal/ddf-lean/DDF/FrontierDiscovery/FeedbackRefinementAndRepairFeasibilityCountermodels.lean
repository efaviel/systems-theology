import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sets
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic
import DDF.Foundations.FrechetCouplingAndCommonShock

/-!
# Feedback Refinement Relations, False Abstract Certificates, and Repair-Feasibility Countermodels

This standalone mathematical module formalizes two linked bodies of results in symbolic
control theory and statistical repair verification:

## Part I: Reissig Feedback Refinement Relations and False-Abstract-Certificate Impossibility

1. **Feedback Refinement Relations and Soundness**
   (`IsFeedbackRefinement`, `frr_refl`, `frr_comp`, `frr_preserves_safety_invariance`,
   `frr_controller_transfer`, `frr_quantizer_controller_transfer`):
   For concrete and abstract nondeterministic transition systems `S₁ = (X₁, U, F₁)` and
   `S₂ = (X₂, U, F₂)` linked by a relation `Q : X₁ → X₂ → Prop`, Reissig's Feedback
   Refinement Relation (FRR) requires that whenever `Q x₁ x₂` and `u ∈ S₂.admissible x₂`:
   (i) `u ∈ S₁.admissible x₁` (input admissibility inheritance), and
   (ii) every concrete successor `x₁' ∈ S₁.step x₁ u` has a `Q`-related abstract
   successor `x₂' ∈ S₂.step x₂ u`.
   We prove that FRRs are reflexive and closed under relational composition, and that
   any abstract safety-invariant controller `C₂` on `Safe₂` lifts through `Q` to a
   concrete safety-invariant controller keeping every closed-loop trajectory of `S₁`
   inside `Q⁻¹(Safe₂)` for all time `t : ℕ` (with exact trace simulation when `Q` is a
   deterministic quantizer).

2. **Necessity of Both FRR Conditions**
   (`non_frr_abstraction_admits_false_safety_certificate`,
   `non_frr_admissibility_failure_blocks_controller`):
   Explicit finite transition systems demonstrate that dropping FRR condition (ii)
   allows an abstract controller whose abstract trajectories stay 100% safe forever
   while a concrete trajectory violates safety in 1 step through an unmodeled latent-fault
   transition; dropping FRR condition (i) allows an abstractly admissible safe controller
   to issue concretely inadmissible inputs.

3. **Exact Finite-State Combinatorial Partitions**
   (`card_twoState_remedy_partition`, `two_state_four_action_remedy_counts`,
   `two_state_budget_separation_witness`, `false_certificate_violates_frr_successor_containment`,
   `card_successor_certificate_partition`, `two_outcome_successor_certificate_counts`):
   For any finite action space of cardinality `n`, we prove exact closed-form counts of
   two-state remedy tables: `4 ^ n` total, `(2 ^ n - 1) ^ 2` statewise feasible,
   `4 ^ n - 3 ^ n` admitting a common action, and `(2 ^ n - 1) ^ 2 - (4 ^ n - 3 ^ n)`
   statewise-only, instantiating at `n = 4` to `(256, 225, 175, 50)` alongside an
   explicit budget-1 vs. budget-2 witness. For any finite outcome space of cardinality `m`,
   we prove exact counts over nonempty concrete successor sets: `(2 ^ m - 1) * 4 ^ m`
   total triples, `4 ^ m - 3 ^ m` sound FRR certificates (`C ⊆ A ⊆ Ok`), and `6 ^ m - 5 ^ m`
   false abstract certificates (`A ⊆ Ok ∧ ¬ C ⊆ Ok`), instantiating at `m = 2` to
   `(48, 7, 11)`.

## Part II: Empirical Repair-Feasibility Negative Witness, Frozen-Probe Blindness, and Joint Bounds

4. **Multi-Condition Empirical Repair Benchmark**
   (`head_only_repair_strictly_worsens_all_five_conditions`,
   `head_only_repair_every_seed_worse_than_balanced_resampling`,
   `head_only_repair_accuracy_vs_wge_divergence`,
   `extra_repair_compute_not_monotone_in_wge`,
   `empirical_matched_hits_exact_frechet_lower_bound`):
   Encoding exact rational (`ℚ`) per-seed metrics across five held-out distributional-shift
   conditions (`preserving`, `balanced`, `reversed`, `novel`, `matched`) and three
   initializations from a synthetic shape/texture repair feasibility benchmark, we prove
   that frozen-representation linear-head repair (`dfr_balanced_head`) spends strictly
   more data (`3000 > 2400`) and forward compute (`9,460,224,000 > 9,455,616,000`) than
   both empirical risk minimization (`erm`) and full-network `balanced_resampling`, yet
   strictly increases mean worst-group error across all five held-out conditions relative
   to both methods.

5. **Frozen-Probe Representation-Collapse Countermodel**
   (`frozen_probe_cannot_separate_collapsed_representation`,
   `spurious_projection_collapse_witness`):
   In `ℝ ^ d`, if a frozen feature map `φ : X → (Fin d → ℝ)` collapses opposite-label
   points `φ x_pos = φ x_neg`, then no linear head `(w, b)` (nor any nonlinear head
   factoring through `φ`) can achieve better than `50%` error on `{x_pos, x_neg}`,
   weighted error below `min α_pos α_neg` under nonnegative reweighting `(α_pos, α_neg)`,
   or average L2-regularized hinge / squared loss below `1` (holding universally over all
   heads, independent of reweighting, L2 penalty `λ ≥ 0`, or optimization budget).
   Unfreezing `φ` immediately achieves `0%` error and `0` hinge loss whenever
   `x_pos ≠ x_neg` and `d ≥ 1`.

6. **Both-Correct Rate vs. Marginal Accuracy Fréchet Bounds**
   (`frechet_joint_bounds`, `both_correct_eq_frechet_lower_iff_no_double_error`,
   `both_correct_rate_bounds_and_frechet_gap`):
   For coupled events `(A, B)` on any finite probability space with marginals `pA, pB`,
   we prove the exact Fréchet bounds `max 0 (pA + pB - 1) ≤ P(A ∧ B) ≤ min pA pB`,
   characterize equality at the lower endpoint by vanishing double-error probability
   `P(¬ A ∧ ¬ B) = 0` (explaining why every empirical `erm` and `dfr_balanced_head`
   matched-pair seed hits `both_correct_rate = 2 * acc - 1`), and construct explicit
   distributions realizing identical high marginals while `both_correct_rate` collapses
   to `pA + pB - 1`.
-/

namespace DDF.FrontierDiscovery.FeedbackRefinementAndRepairFeasibilityCountermodels

open DDF.Foundations
open scoped BigOperators

/-! ## Part I, Section 1: Transition Systems and Reissig Feedback Refinement Relations -/

section FeedbackRefinementTheory

/-- A nondeterministic discrete-time transition system with state space `X`,
ambient input alphabet `U`, state-dependent admissible input set `admissible x`,
and nondeterministic transition map `step x u`. -/
structure TransitionSystem (X U : Type*) where
  admissible : X → Set U
  step : X → U → Set X

/-- Reissig's Feedback Refinement Relation (FRR) from concrete system `S₁` to
abstract system `S₂` via relation `Q ⊆ X₁ × X₂`: for every related pair `(x₁, x₂)`
and every abstractly admissible input `u ∈ S₂.admissible x₂`, (1) `u` is concretely
admissible at `x₁`, and (2) every concrete successor `x₁' ∈ S₁.step x₁ u` admits a
`Q`-related abstract successor `x₂' ∈ S₂.step x₂ u`. -/
def IsFeedbackRefinement {X₁ X₂ U : Type*}
    (Q : X₁ → X₂ → Prop)
    (S₁ : TransitionSystem X₁ U) (S₂ : TransitionSystem X₂ U) : Prop :=
  ∀ x₁ x₂ u, Q x₁ x₂ → u ∈ S₂.admissible x₂ →
    u ∈ S₁.admissible x₁ ∧
    ∀ x₁' ∈ S₁.step x₁ u, ∃ x₂' ∈ S₂.step x₂ u, Q x₁' x₂'

/-- Identity equality is always a Feedback Refinement Relation on any transition system. -/
theorem frr_refl {X U : Type*} (S : TransitionSystem X U) :
    IsFeedbackRefinement (Eq : X → X → Prop) S S := by
  intro x₁ x₂ u hEq hu
  subst hEq
  exact ⟨hu, fun x' hx' => ⟨x', hx', rfl⟩⟩

/-- Compositionality of Feedback Refinement Relations: if `Q₁₂` refines `S₁` by `S₂`
and `Q₂₃` refines `S₂` by `S₃`, then their relational composition refines `S₁` by `S₃`. -/
theorem frr_comp {X₁ X₂ X₃ U : Type*}
    {Q₁₂ : X₁ → X₂ → Prop} {Q₂₃ : X₂ → X₃ → Prop}
    {S₁ : TransitionSystem X₁ U} {S₂ : TransitionSystem X₂ U} {S₃ : TransitionSystem X₃ U}
    (h₁₂ : IsFeedbackRefinement Q₁₂ S₁ S₂)
    (h₂₃ : IsFeedbackRefinement Q₂₃ S₂ S₃) :
    IsFeedbackRefinement (fun x₁ x₃ => ∃ x₂, Q₁₂ x₁ x₂ ∧ Q₂₃ x₂ x₃) S₁ S₃ := by
  intro x₁ x₃ u ⟨x₂, hq₁₂, hq₂₃⟩ hu₃
  have ⟨hu₂, hstep₂₃⟩ := h₂₃ x₂ x₃ u hq₂₃ hu₃
  have ⟨hu₁, hstep₁₂⟩ := h₁₂ x₁ x₂ u hq₁₂ hu₂
  refine ⟨hu₁, fun x₁' hx₁' => ?_⟩
  obtain ⟨x₂', hx₂', hq₁₂'⟩ := hstep₁₂ x₁' hx₁'
  obtain ⟨x₃', hx₃', hq₂₃'⟩ := hstep₂₃ x₂' hx₂'
  exact ⟨x₃', hx₃', ⟨x₂', hq₁₂', hq₂₃'⟩⟩

/-- A static nondeterministic feedback controller `C : X → Set U` is admissible
(non-blocking and input-valid) on `Safe` if every `x ∈ Safe` admits at least one
control action and every allowed action is admissible in `S`. -/
def IsAdmissibleController {X U : Type*}
    (S : TransitionSystem X U) (C : X → Set U) (Safe : Set X) : Prop :=
  ∀ x ∈ Safe, (C x).Nonempty ∧ C x ⊆ S.admissible x

/-- A feedback controller `C` enforces safety invariance of `Safe` on `S` if it is
admissible on `Safe` and every successor under every permitted action stays in `Safe`. -/
def IsSafeInvariantController {X U : Type*}
    (S : TransitionSystem X U) (C : X → Set U) (Safe : Set X) : Prop :=
  IsAdmissibleController S C Safe ∧
  ∀ x ∈ Safe, ∀ u ∈ C x, ∀ x' ∈ S.step x u, x' ∈ Safe

/-- A closed-loop execution pair `(traj, ctrl)` of `S` under controller `C`. -/
def IsClosedLoopRun {X U : Type*}
    (S : TransitionSystem X U) (C : X → Set U)
    (traj : ℕ → X) (ctrl : ℕ → U) : Prop :=
  ∀ t : ℕ, ctrl t ∈ C (traj t) ∧ ctrl t ∈ S.admissible (traj t) ∧
    traj (t + 1) ∈ S.step (traj t) (ctrl t)

/-- A closed-loop state trajectory of `S` under controller `C`. -/
def IsClosedLoopTrace {X U : Type*}
    (S : TransitionSystem X U) (C : X → Set U) (traj : ℕ → X) : Prop :=
  ∀ t : ℕ, ∃ u ∈ C (traj t), u ∈ S.admissible (traj t) ∧ traj (t + 1) ∈ S.step (traj t) u

/-- Any closed-loop run induces a closed-loop trace. -/
theorem isClosedLoopTrace_of_run {X U : Type*}
    {S : TransitionSystem X U} {C : X → Set U} {traj : ℕ → X} {ctrl : ℕ → U}
    (hrun : IsClosedLoopRun S C traj ctrl) :
    IsClosedLoopTrace S C traj :=
  fun t => ⟨ctrl t, (hrun t).1, (hrun t).2.1, (hrun t).2.2⟩

/-- Inductive safety invariance: if `C` is safety-invariant on `Safe`, then every
closed-loop trace starting in `Safe` remains in `Safe` at every time step `t : ℕ`. -/
theorem safeInvariant_preserves_traces {X U : Type*}
    {S : TransitionSystem X U} {C : X → Set U} {Safe : Set X}
    (hInv : IsSafeInvariantController S C Safe)
    {traj : ℕ → X} (htrace : IsClosedLoopTrace S C traj) (h0 : traj 0 ∈ Safe) :
    ∀ t : ℕ, traj t ∈ Safe := by
  intro t
  induction t with
  | zero => exact h0
  | succ k ih =>
    obtain ⟨u, huC, _, hstep⟩ := htrace k
    exact hInv.2 (traj k) ih u huC (traj (k + 1)) hstep

/-- Concrete safety preimage `Q⁻¹(Safe₂)` of an abstract safe set `Safe₂` under `Q`. -/
def preimageSafe {X₁ X₂ : Type*} (Q : X₁ → X₂ → Prop) (Safe₂ : Set X₂) : Set X₁ :=
  { x₁ | ∃ x₂ ∈ Safe₂, Q x₁ x₂ }

/-- Lifted concrete controller induced by an abstract controller `C₂` on `Safe₂`
through the refinement relation `Q`. -/
def liftedController {X₁ X₂ U : Type*}
    (Q : X₁ → X₂ → Prop) (Safe₂ : Set X₂) (C₂ : X₂ → Set U) : X₁ → Set U :=
  fun x₁ => { u | ∃ x₂ ∈ Safe₂, Q x₁ x₂ ∧ u ∈ C₂ x₂ }

/-- FRR soundness for safety invariance: if `Q` is a Feedback Refinement Relation from
`S₁` to `S₂` and `C₂` is a safe-invariant controller for `S₂` on `Safe₂`, then the
lifted controller `liftedController Q Safe₂ C₂` is a safe-invariant controller for
`S₁` on `preimageSafe Q Safe₂`. -/
theorem frr_preserves_safety_invariance {X₁ X₂ U : Type*}
    {Q : X₁ → X₂ → Prop}
    {S₁ : TransitionSystem X₁ U} {S₂ : TransitionSystem X₂ U}
    {C₂ : X₂ → Set U} {Safe₂ : Set X₂}
    (hFRR : IsFeedbackRefinement Q S₁ S₂)
    (hSafe₂ : IsSafeInvariantController S₂ C₂ Safe₂) :
    IsSafeInvariantController S₁ (liftedController Q Safe₂ C₂) (preimageSafe Q Safe₂) := by
  refine ⟨?_, ?_⟩
  · intro x₁ ⟨x₂, hx₂, hq⟩
    constructor
    · obtain ⟨u, hu⟩ := (hSafe₂.1 x₂ hx₂).1
      exact ⟨u, x₂, hx₂, hq, hu⟩
    · intro u ⟨x₂', hx₂', hq', huC₂⟩
      have hu₂ : u ∈ S₂.admissible x₂' := (hSafe₂.1 x₂' hx₂').2 huC₂
      exact (hFRR x₁ x₂' u hq' hu₂).1
  · intro x₁ _ u ⟨x₂, hx₂, hq, huC₂⟩ x₁' hx₁'
    have hu₂ : u ∈ S₂.admissible x₂ := (hSafe₂.1 x₂ hx₂).2 huC₂
    obtain ⟨x₂', hx₂'step, hq'⟩ := (hFRR x₁ x₂ u hq hu₂).2 x₁' hx₁'
    have hx₂'safe : x₂' ∈ Safe₂ := hSafe₂.2 x₂ hx₂ u huC₂ x₂' hx₂'step
    exact ⟨x₂', hx₂'safe, hq'⟩

/-- FRR controller transfer over infinite horizon: if `Q` is an FRR from `S₁` to `S₂`
and `C₂` keeps `S₂` safely inside `Safe₂`, then lifting `C₂` via `Q` keeps every
closed-loop trajectory of `S₁` starting in `Q⁻¹(Safe₂)` inside `Q⁻¹(Safe₂)` for all
`t : ℕ`, and hence inside any concrete safe set `Safe₁` containing `Q⁻¹(Safe₂)`. -/
theorem frr_controller_transfer {X₁ X₂ U : Type*}
    {Q : X₁ → X₂ → Prop}
    {S₁ : TransitionSystem X₁ U} {S₂ : TransitionSystem X₂ U}
    {C₂ : X₂ → Set U} {Safe₂ : Set X₂} {Safe₁ : Set X₁}
    (hFRR : IsFeedbackRefinement Q S₁ S₂)
    (hSafe₂ : IsSafeInvariantController S₂ C₂ Safe₂)
    (hSpec : preimageSafe Q Safe₂ ⊆ Safe₁)
    {traj : ℕ → X₁}
    (htrace : IsClosedLoopTrace S₁ (liftedController Q Safe₂ C₂) traj)
    (h0 : traj 0 ∈ preimageSafe Q Safe₂) :
    (∀ t : ℕ, traj t ∈ preimageSafe Q Safe₂) ∧ (∀ t : ℕ, traj t ∈ Safe₁) := by
  have hInv : IsSafeInvariantController S₁ (liftedController Q Safe₂ C₂) (preimageSafe Q Safe₂) :=
    frr_preserves_safety_invariance hFRR hSafe₂
  have hPre : ∀ t : ℕ, traj t ∈ preimageSafe Q Safe₂ :=
    safeInvariant_preserves_traces hInv htrace h0
  exact ⟨hPre, fun t => hSpec (hPre t)⟩

/-- Deterministic-quantizer specialization of FRR controller transfer: when `Q` is the
graph of a state quantizer `q : X₁ → X₂`, the composed static controller `C₂ ∘ q`
directly enforces safety invariance on `q ⁻¹' Safe₂`, and every concrete closed-loop
trace `traj` maps via `q ∘ traj` to a valid abstract closed-loop trace of `(S₂, C₂)`
staying in `Safe₂` forever. -/
theorem frr_quantizer_controller_transfer {X₁ X₂ U : Type*}
    (q : X₁ → X₂)
    {S₁ : TransitionSystem X₁ U} {S₂ : TransitionSystem X₂ U}
    {C₂ : X₂ → Set U} {Safe₂ : Set X₂}
    (hFRR : IsFeedbackRefinement (fun x₁ x₂ => q x₁ = x₂) S₁ S₂)
    (hSafe₂ : IsSafeInvariantController S₂ C₂ Safe₂) :
    IsSafeInvariantController S₁ (fun x₁ => C₂ (q x₁)) (q ⁻¹' Safe₂) ∧
    ∀ traj : ℕ → X₁,
      IsClosedLoopTrace S₁ (fun x₁ => C₂ (q x₁)) traj →
      q (traj 0) ∈ Safe₂ →
      (∀ t : ℕ, traj t ∈ q ⁻¹' Safe₂) ∧
      IsClosedLoopTrace S₂ C₂ (fun t => q (traj t)) := by
  have hInv : IsSafeInvariantController S₁ (fun x₁ => C₂ (q x₁)) (q ⁻¹' Safe₂) := by
    refine ⟨?_, ?_⟩
    · intro x₁ hx₁
      refine ⟨(hSafe₂.1 (q x₁) hx₁).1, fun u hu => ?_⟩
      exact (hFRR x₁ (q x₁) u rfl ((hSafe₂.1 (q x₁) hx₁).2 hu)).1
    · intro x₁ hx₁ u hu x₁' hx₁'
      have hu₂ : u ∈ S₂.admissible (q x₁) := (hSafe₂.1 (q x₁) hx₁).2 hu
      obtain ⟨x₂', hx₂'step, hq'⟩ := (hFRR x₁ (q x₁) u rfl hu₂).2 x₁' hx₁'
      change q x₁' ∈ Safe₂
      rw [hq']
      exact hSafe₂.2 (q x₁) hx₁ u hu x₂' hx₂'step
  refine ⟨hInv, fun traj htrace h0 => ?_⟩
  have hStay : ∀ t : ℕ, traj t ∈ q ⁻¹' Safe₂ :=
    safeInvariant_preserves_traces hInv htrace h0
  refine ⟨hStay, fun t => ?_⟩
  obtain ⟨u, huC, _, hstep₁⟩ := htrace t
  have hu₂ : u ∈ S₂.admissible (q (traj t)) := (hSafe₂.1 (q (traj t)) (hStay t)).2 huC
  obtain ⟨x₂', hx₂'step, hq'⟩ := (hFRR (traj t) (q (traj t)) u rfl hu₂).2 (traj (t + 1)) hstep₁
  refine ⟨u, huC, hu₂, ?_⟩
  dsimp only
  rw [hq']
  exact hx₂'step

end FeedbackRefinementTheory

/-! ## Part I, Section 2: Necessity of FRR and False-Abstract-Certificate Countermodels -/

section NonFRRCountermodels

/-- Concrete 3-state transition system exhibiting a latent fault hidden behind a
"restored" observation: state `0` is stable (`0 → 0`), state `1` is a latent fault
that fails in one step (`1 → 2`), and state `2` is an absorbing failure (`2 → 2`). -/
def latentFaultConcrete : TransitionSystem (Fin 3) Unit where
  admissible _ := Set.univ
  step x _ := if x = 0 then {0} else {2}

/-- Abstract 2-state transition system that merges `0` (stable) and `1` (latent fault)
into abstract state `0` ("restored") while omitting the escape transition `0 → 1`. -/
def latentFaultAbstract : TransitionSystem (Fin 2) Unit where
  admissible _ := Set.univ
  step x _ := {x}

/-- Quantizer merging concrete states `0` (stable) and `1` (latent fault) onto
abstract state `0` ("restored"), and mapping failure state `2` to abstract state `1`. -/
def latentFaultQuantizer (x : Fin 3) : Fin 2 :=
  if x = 2 then 1 else 0

/-- Abstraction relation generated by `latentFaultQuantizer`. -/
def latentFaultRel (x₁ : Fin 3) (x₂ : Fin 2) : Prop :=
  latentFaultQuantizer x₁ = x₂

/-- Abstract safe set containing only the abstract "restored" state `0`. -/
def latentSafeAbs : Set (Fin 2) := {0}

/-- Constant abstract controller selecting the unique continuation action `()`. -/
def latentAbsCtrl : Fin 2 → Set Unit := fun _ => {()}

/-- Necessity of FRR condition (2) / False Abstract Certificate Countermodel:
on the explicit finite systems `(latentFaultConcrete, latentFaultAbstract)`:
1. FRR condition (1) (input admissibility) holds globally;
2. FRR condition (2) (successor containment) fails at `(x₁ = 1, x₂ = 0, u = ())`,
   so `¬ IsFeedbackRefinement latentFaultRel latentFaultConcrete latentFaultAbstract`;
3. `latentAbsCtrl` is a 100% safe-invariant controller on `latentFaultAbstract` for
   `latentSafeAbs`, keeping every abstract closed-loop trajectory inside `latentSafeAbs`
   at every time `t : ℕ`;
4. `liftedController latentFaultRel latentSafeAbs latentAbsCtrl` fails safety invariance
   in 1 step (`1 ∈ preimageSafe`, `2 ∈ step 1 ()`, `2 ∉ preimageSafe`);
5. Lifting `latentAbsCtrl` through the quantizer `latentFaultQuantizer` admits an
   infinite concrete closed-loop trajectory starting safe at `t = 0` that violates
   safety at `t = 1` and for every `t ≥ 1`. -/
theorem non_frr_abstraction_admits_false_safety_certificate :
    (∀ x₁ x₂ u, latentFaultRel x₁ x₂ →
      u ∈ latentFaultAbstract.admissible x₂ → u ∈ latentFaultConcrete.admissible x₁) ∧
    ¬ IsFeedbackRefinement latentFaultRel latentFaultConcrete latentFaultAbstract ∧
    IsSafeInvariantController latentFaultAbstract latentAbsCtrl latentSafeAbs ∧
    (∀ traj₂ : ℕ → Fin 2,
      IsClosedLoopTrace latentFaultAbstract latentAbsCtrl traj₂ →
      traj₂ 0 ∈ latentSafeAbs → ∀ t : ℕ, traj₂ t ∈ latentSafeAbs) ∧
    ¬ IsSafeInvariantController latentFaultConcrete
        (liftedController latentFaultRel latentSafeAbs latentAbsCtrl)
        (preimageSafe latentFaultRel latentSafeAbs) ∧
    ∃ traj₁ : ℕ → Fin 3,
      IsClosedLoopTrace latentFaultConcrete
        (fun x₁ => latentAbsCtrl (latentFaultQuantizer x₁)) traj₁ ∧
      traj₁ 0 ∈ preimageSafe latentFaultRel latentSafeAbs ∧
      ∀ t : ℕ, 1 ≤ t → traj₁ t ∉ preimageSafe latentFaultRel latentSafeAbs := by
  have hCond1 : ∀ x₁ x₂ u, latentFaultRel x₁ x₂ →
      u ∈ latentFaultAbstract.admissible x₂ → u ∈ latentFaultConcrete.admissible x₁ := by
    intro _ _ _ _ _
    trivial
  have hRel10 : latentFaultRel 1 0 := by
    unfold latentFaultRel latentFaultQuantizer
    decide
  have hNotRel20 : ¬ latentFaultRel 2 0 := by
    unfold latentFaultRel latentFaultQuantizer
    decide
  have hStep12 : (2 : Fin 3) ∈ latentFaultConcrete.step 1 () := by
    change (2 : Fin 3) ∈ (if (1 : Fin 3) = 0 then ({0} : Set (Fin 3)) else {2})
    rw [ite_eq_right (by decide : (1 : Fin 3) ≠ 0)]
    exact Set.mem_singleton_iff.mpr rfl
  have hStep22 : (2 : Fin 3) ∈ latentFaultConcrete.step 2 () := by
    change (2 : Fin 3) ∈ (if (2 : Fin 3) = 0 then ({0} : Set (Fin 3)) else {2})
    rw [ite_eq_right (by decide : (2 : Fin 3) ≠ 0)]
    exact Set.mem_singleton_iff.mpr rfl
  have hNotFRR : ¬ IsFeedbackRefinement latentFaultRel latentFaultConcrete latentFaultAbstract := by
    intro hFRR
    have hu : () ∈ latentFaultAbstract.admissible 0 := trivial
    obtain ⟨x₂', hx₂', hq'⟩ := (hFRR 1 0 () hRel10 hu).2 2 hStep12
    have hx₂'0 : x₂' = 0 := Set.mem_singleton_iff.mp hx₂'
    subst hx₂'0
    exact hNotRel20 hq'
  have hAbsInv : IsSafeInvariantController latentFaultAbstract latentAbsCtrl latentSafeAbs := by
    refine ⟨?_, ?_⟩
    · intro x _
      exact ⟨⟨(), Set.mem_singleton_iff.mpr rfl⟩, fun _ _ => trivial⟩
    · intro x hx _ _ x' hx'
      have hx0 : x = 0 := Set.mem_singleton_iff.mp hx
      have hxx' : x' = x := Set.mem_singleton_iff.mp hx'
      rw [hxx', hx0]
      exact Set.mem_singleton_iff.mpr rfl
  have hAbsAllSafe : ∀ traj₂ : ℕ → Fin 2,
      IsClosedLoopTrace latentFaultAbstract latentAbsCtrl traj₂ →
      traj₂ 0 ∈ latentSafeAbs → ∀ t : ℕ, traj₂ t ∈ latentSafeAbs :=
    fun _ htr h0 => safeInvariant_preserves_traces hAbsInv htr h0
  have h2Unsafe : (2 : Fin 3) ∉ preimageSafe latentFaultRel latentSafeAbs := by
    rintro ⟨x₂, hx₂, hq⟩
    have hx₂0 : x₂ = 0 := Set.mem_singleton_iff.mp hx₂
    subst hx₂0
    exact hNotRel20 hq
  have hLiftedNotSafe : ¬ IsSafeInvariantController latentFaultConcrete
      (liftedController latentFaultRel latentSafeAbs latentAbsCtrl)
      (preimageSafe latentFaultRel latentSafeAbs) := by
    intro hInv
    have h1Safe : (1 : Fin 3) ∈ preimageSafe latentFaultRel latentSafeAbs :=
      ⟨0, Set.mem_singleton_iff.mpr rfl, hRel10⟩
    have huLifted : () ∈ liftedController latentFaultRel latentSafeAbs latentAbsCtrl 1 :=
      ⟨0, Set.mem_singleton_iff.mpr rfl, hRel10, Set.mem_singleton_iff.mpr rfl⟩
    exact h2Unsafe (hInv.2 1 h1Safe () huLifted 2 hStep12)
  let traj₁ : ℕ → Fin 3 := fun t => if t = 0 then 1 else 2
  have hTrace₁ : IsClosedLoopTrace latentFaultConcrete
      (fun x₁ => latentAbsCtrl (latentFaultQuantizer x₁)) traj₁ := by
    intro t
    refine ⟨(), Set.mem_singleton_iff.mpr rfl, trivial, ?_⟩
    cases t with
    | zero =>
      have h0 : traj₁ 0 = 1 := rfl
      have h1 : traj₁ (0 + 1) = 2 := rfl
      rw [h0, h1]
      exact hStep12
    | succ k =>
      have hk1 : traj₁ (k + 1) = 2 := ite_eq_right (Nat.succ_ne_zero k)
      have hk2 : traj₁ (k + 1 + 1) = 2 := ite_eq_right (Nat.succ_ne_zero (k + 1))
      rw [hk1, hk2]
      exact hStep22
  have h0Safe : traj₁ 0 ∈ preimageSafe latentFaultRel latentSafeAbs :=
    ⟨0, Set.mem_singleton_iff.mpr rfl, hRel10⟩
  have hTailUnsafe : ∀ t : ℕ, 1 ≤ t → traj₁ t ∉ preimageSafe latentFaultRel latentSafeAbs := by
    intro t ht
    have hne : t ≠ 0 := by omega
    have ht2 : traj₁ t = 2 := ite_eq_right hne
    rw [ht2]
    exact h2Unsafe
  exact ⟨hCond1, hNotFRR, hAbsInv, hAbsAllSafe, hLiftedNotSafe,
    ⟨traj₁, hTrace₁, h0Safe, hTailUnsafe⟩⟩

/-- Concrete 1-state system where only input `false` is admissible. -/
def admissFailConcrete : TransitionSystem Unit Bool where
  admissible _ := {false}
  step _ _ := {()}

/-- Abstract 1-state system that mistakenly treats both `false` and `true` as admissible. -/
def admissFailAbstract : TransitionSystem Unit Bool where
  admissible _ := Set.univ
  step _ _ := {()}

/-- Necessity of FRR condition (1): even when successor containment holds everywhere,
omitting concrete input-admissibility checks allows an abstractly safe-invariant
controller to emit a concretely inadmissible input upon lifting. -/
theorem non_frr_admissibility_failure_blocks_controller :
    (∀ x₁ x₂ u, x₁ = x₂ → u ∈ admissFailAbstract.admissible x₂ →
      ∀ x₁' ∈ admissFailConcrete.step x₁ u,
        ∃ x₂' ∈ admissFailAbstract.step x₂ u, x₁' = x₂') ∧
    ¬ IsFeedbackRefinement (Eq : Unit → Unit → Prop) admissFailConcrete admissFailAbstract ∧
    IsSafeInvariantController admissFailAbstract (fun _ => {true}) Set.univ ∧
    ¬ IsAdmissibleController admissFailConcrete
        (liftedController (Eq : Unit → Unit → Prop) Set.univ (fun _ => {true}))
        (preimageSafe (Eq : Unit → Unit → Prop) Set.univ) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro _ _ _ _ _ x₁' hx₁'
    exact ⟨x₁', hx₁', rfl⟩
  · intro hFRR
    have htrue : true ∈ admissFailConcrete.admissible () :=
      (hFRR () () true rfl trivial).1
    exact (by decide : true ≠ false) (Set.mem_singleton_iff.mp htrue)
  · refine ⟨fun _ _ => ⟨⟨true, Set.mem_singleton_iff.mpr rfl⟩, fun _ _ => trivial⟩,
      fun _ _ _ _ _ _ => trivial⟩
  · intro hAdm
    have h0 : () ∈ preimageSafe (Eq : Unit → Unit → Prop) Set.univ := ⟨(), trivial, rfl⟩
    have htrueLifted :
        true ∈ liftedController (Eq : Unit → Unit → Prop) Set.univ (fun _ => {true}) () :=
      ⟨(), trivial, rfl, Set.mem_singleton_iff.mpr rfl⟩
    have htrueConc : true ∈ admissFailConcrete.admissible () := (hAdm () h0).2 htrueLifted
    exact (by decide : true ≠ false) (Set.mem_singleton_iff.mp htrueConc)

end NonFRRCountermodels

/-! ## Part I, Section 3: Exact Finite-State Combinatorial Partition Benchmarks -/

section CombinatorialPartitions

/-- Exact count of nonempty subsets of any finite type `α`: `2 ^ |α| - 1`. -/
theorem card_nonempty_finset (α : Type*) [Fintype α] :
    (Finset.univ.filter fun s : Finset α => s.Nonempty).card = 2 ^ Fintype.card α - 1 := by
  have hpart := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Finset α))) (fun s : Finset α => s.Nonempty)
  have hempty : (Finset.univ.filter fun s : Finset α => ¬ s.Nonempty) = {∅} := by
    ext s
    simp [Finset.not_nonempty_iff_eq_empty]
  rw [hempty, Finset.card_singleton, Finset.card_univ, Fintype.card_finset] at hpart
  omega

/-- Bijection between disjoint subset pairs `(L, R)` of `α` and functions `α → Fin 3`. -/
private def disjointPairEquivFunFin3 {α : Type*} [Fintype α] [DecidableEq α] :
    { p : Finset α × Finset α // p.1 ∩ p.2 = ∅ } ≃ (α → Fin 3) where
  toFun p a := if a ∈ p.1.1 then 1 else if a ∈ p.1.2 then 2 else 0
  invFun f :=
    ⟨(Finset.univ.filter fun a => f a = 1, Finset.univ.filter fun a => f a = 2), by
      ext a
      simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.notMem_empty, iff_false, not_and]
      intro h1 h2
      rw [h1] at h2
      exact (by decide : (1 : Fin 3) ≠ 2) h2⟩
  left_inv := by
    rintro ⟨⟨L, R⟩, hdisj⟩
    apply Subtype.ext
    apply Prod.ext
    · ext a
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hL : a ∈ L
      · simp [hL]
      · by_cases hR : a ∈ R <;> simp [hL, hR]
    · ext a
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hL : a ∈ L
      · have hR : a ∉ R := by
          intro hR
          have hmem : a ∈ L ∩ R := Finset.mem_inter.mpr ⟨hL, hR⟩
          rw [hdisj] at hmem
          exact Finset.notMem_empty a hmem
        simp [hL, hR]
      · by_cases hR : a ∈ R <;> simp [hL, hR]
  right_inv f := by
    funext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    generalize f a = v
    fin_cases v <;> decide

/-- Bijection between nested subset pairs `(A, Ok)` (`A ⊆ Ok`) of `α` and `α → Fin 3`. -/
private def subsetPairEquivFunFin3 {α : Type*} [Fintype α] [DecidableEq α] :
    { p : Finset α × Finset α // p.1 ⊆ p.2 } ≃ (α → Fin 3) where
  toFun p a := if a ∈ p.1.1 then 2 else if a ∈ p.1.2 then 1 else 0
  invFun f :=
    ⟨(Finset.univ.filter fun a => f a = 2,
      Finset.univ.filter fun a => f a = 2 ∨ f a = 1), by
      intro a ha
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
      exact Or.inl ha⟩
  left_inv := by
    rintro ⟨⟨A, Ok⟩, hAO⟩
    apply Subtype.ext
    apply Prod.ext
    · ext a
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hA : a ∈ A
      · simp [hA]
      · by_cases hO : a ∈ Ok <;> simp [hA, hO]
    · ext a
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hA : a ∈ A
      · have hO : a ∈ Ok := hAO hA
        simp [hA, hO]
      · by_cases hO : a ∈ Ok <;> simp [hA, hO]
  right_inv f := by
    funext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    generalize f a = v
    fin_cases v <;> decide

/-- Bijection between 3-chains `C ⊆ A ⊆ Ok` of subsets of `α` and `α → Fin 4`. -/
private def chainTripleEquivFunFin4 {α : Type*} [Fintype α] [DecidableEq α] :
    { t : Finset α × Finset α × Finset α // t.1 ⊆ t.2.1 ∧ t.2.1 ⊆ t.2.2 } ≃ (α → Fin 4) where
  toFun t a :=
    if a ∈ t.1.1 then 3 else if a ∈ t.1.2.1 then 2 else if a ∈ t.1.2.2 then 1 else 0
  invFun f :=
    ⟨(Finset.univ.filter fun a => f a = 3,
      Finset.univ.filter fun a => f a = 3 ∨ f a = 2,
      Finset.univ.filter fun a => f a = 3 ∨ f a = 2 ∨ f a = 1), by
      constructor
      · intro a ha
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
        exact Or.inl ha
      · intro a ha
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
        rcases ha with h3 | h2
        · exact Or.inl h3
        · exact Or.inr (Or.inl h2)⟩
  left_inv := by
    rintro ⟨⟨C, A, Ok⟩, hCA, hAO⟩
    apply Subtype.ext
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · ext a
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hC : a ∈ C
      · simp [hC]
      · by_cases hA : a ∈ A
        · simp [hC, hA]
        · by_cases hO : a ∈ Ok <;> simp [hC, hA, hO]
    · ext a
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hC : a ∈ C
      · have hA : a ∈ A := hCA hC
        simp [hC, hA]
      · by_cases hA : a ∈ A
        · simp [hC, hA]
        · by_cases hO : a ∈ Ok <;> simp [hC, hA, hO]
    · ext a
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hC : a ∈ C
      · have hO : a ∈ Ok := hAO (hCA hC)
        simp [hC, hO]
      · by_cases hA : a ∈ A
        · have hO : a ∈ Ok := hAO hA
          simp [hC, hA, hO]
        · by_cases hO : a ∈ Ok <;> simp [hC, hA, hO]
  right_inv f := by
    funext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    generalize f a = v
    fin_cases v <;> decide

/-- Bijection between triples `(C, A, Ok)` with `A ⊆ Ok` and `C ⊆ Ok` and `α → Fin 5`. -/
private def bothSubsetTripleEquivFunFin5 {α : Type*} [Fintype α] [DecidableEq α] :
    { t : Finset α × Finset α × Finset α // t.2.1 ⊆ t.2.2 ∧ t.1 ⊆ t.2.2 } ≃ (α → Fin 5) where
  toFun t a :=
    if a ∈ t.1.2.2 then
      if a ∈ t.1.1 then
        if a ∈ t.1.2.1 then 4 else 3
      else
        if a ∈ t.1.2.1 then 2 else 1
    else 0
  invFun f :=
    ⟨(Finset.univ.filter fun a => f a = 4 ∨ f a = 3,
      Finset.univ.filter fun a => f a = 4 ∨ f a = 2,
      Finset.univ.filter fun a => f a ≠ 0), by
      constructor
      · intro a ha
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
        rcases ha with h4 | h2
        · rw [h4]; decide
        · rw [h2]; decide
      · intro a ha
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
        rcases ha with h4 | h3
        · rw [h4]; decide
        · rw [h3]; decide⟩
  left_inv := by
    rintro ⟨⟨C, A, Ok⟩, hAO, hCO⟩
    apply Subtype.ext
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · ext a
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hO : a ∈ Ok
      · by_cases hC : a ∈ C <;> by_cases hA : a ∈ A <;> simp [hO, hC, hA]
      · have hC : a ∉ C := fun hc => hO (hCO hc)
        simp [hO, hC]
    · ext a
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hO : a ∈ Ok
      · by_cases hC : a ∈ C <;> by_cases hA : a ∈ A <;> simp [hO, hC, hA]
      · have hA : a ∉ A := fun ha => hO (hAO ha)
        simp [hO, hA]
    · ext a
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hO : a ∈ Ok
      · by_cases hC : a ∈ C <;> by_cases hA : a ∈ A <;> simp [hO, hC, hA]
      · simp [hO]
  right_inv f := by
    funext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    generalize f a = v
    fin_cases v <;> decide

/-- General two-state remedy-table partition for any finite action space `α` of
cardinality `n = Fintype.card α`:
- Total Boolean tables `(L, R)`: `4 ^ n`
- Statewise feasible (`L.Nonempty ∧ R.Nonempty`): `(2 ^ n - 1) ^ 2`
- Common action (`(L ∩ R).Nonempty`): `4 ^ n - 3 ^ n`
- Statewise-only (`L.Nonempty ∧ R.Nonempty ∧ L ∩ R = ∅`): `(2 ^ n - 1) ^ 2 - (4 ^ n - 3 ^ n)`,
  with exact additive decomposition `common + statewise_only = statewise`. -/
theorem card_twoState_remedy_partition (α : Type*) [Fintype α] [DecidableEq α] :
    Fintype.card (Finset α × Finset α) = 4 ^ Fintype.card α ∧
    (Finset.univ.filter fun p : Finset α × Finset α => p.1.Nonempty ∧ p.2.Nonempty).card =
      (2 ^ Fintype.card α - 1) ^ 2 ∧
    (Finset.univ.filter fun p : Finset α × Finset α => (p.1 ∩ p.2).Nonempty).card =
      4 ^ Fintype.card α - 3 ^ Fintype.card α ∧
    (Finset.univ.filter fun p : Finset α × Finset α =>
      p.1.Nonempty ∧ p.2.Nonempty ∧ p.1 ∩ p.2 = ∅).card =
      (2 ^ Fintype.card α - 1) ^ 2 - (4 ^ Fintype.card α - 3 ^ Fintype.card α) ∧
    (Finset.univ.filter fun p : Finset α × Finset α => (p.1 ∩ p.2).Nonempty).card +
      (Finset.univ.filter fun p : Finset α × Finset α =>
        p.1.Nonempty ∧ p.2.Nonempty ∧ p.1 ∩ p.2 = ∅).card =
      (Finset.univ.filter fun p : Finset α × Finset α => p.1.Nonempty ∧ p.2.Nonempty).card := by
  have hTotal : Fintype.card (Finset α × Finset α) = 4 ^ Fintype.card α := by
    rw [Fintype.card_prod, Fintype.card_finset, ← mul_pow, show (2 : ℕ) * 2 = 4 from rfl]
  have hStatewise :
      (Finset.univ.filter fun p : Finset α × Finset α => p.1.Nonempty ∧ p.2.Nonempty).card =
        (2 ^ Fintype.card α - 1) ^ 2 := by
    have hprod :
        (Finset.univ.filter fun p : Finset α × Finset α => p.1.Nonempty ∧ p.2.Nonempty) =
          (Finset.univ.filter fun s : Finset α => s.Nonempty) ×ˢ
          (Finset.univ.filter fun s : Finset α => s.Nonempty) := by
      ext ⟨L, R⟩
      simp
    rw [hprod, Finset.card_product, card_nonempty_finset, sq]
  have hDisj :
      (Finset.univ.filter fun p : Finset α × Finset α => p.1 ∩ p.2 = ∅).card =
        3 ^ Fintype.card α := by
    rw [← Fintype.card_of_subtype
      (p := fun p : Finset α × Finset α => p.1 ∩ p.2 = ∅)
      (Finset.univ.filter fun p : Finset α × Finset α => p.1 ∩ p.2 = ∅) (by simp)]
    rw [Fintype.card_congr disjointPairEquivFunFin3, Fintype.card_fun, Fintype.card_fin]
  have hCommon :
      (Finset.univ.filter fun p : Finset α × Finset α => (p.1 ∩ p.2).Nonempty).card =
        4 ^ Fintype.card α - 3 ^ Fintype.card α := by
    have hpart := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Finset α × Finset α)))
      (fun p : Finset α × Finset α => (p.1 ∩ p.2).Nonempty)
    have hneg :
        (Finset.univ.filter fun p : Finset α × Finset α => ¬ (p.1 ∩ p.2).Nonempty) =
          Finset.univ.filter fun p : Finset α × Finset α => p.1 ∩ p.2 = ∅ := by
      ext p
      simp [Finset.not_nonempty_iff_eq_empty]
    rw [hneg, hDisj, Finset.card_univ, hTotal] at hpart
    omega
  have hAdd :
      (Finset.univ.filter fun p : Finset α × Finset α => (p.1 ∩ p.2).Nonempty).card +
        (Finset.univ.filter fun p : Finset α × Finset α =>
          p.1.Nonempty ∧ p.2.Nonempty ∧ p.1 ∩ p.2 = ∅).card =
        (Finset.univ.filter fun p : Finset α × Finset α => p.1.Nonempty ∧ p.2.Nonempty).card := by
    let S_sw := Finset.univ.filter fun p : Finset α × Finset α => p.1.Nonempty ∧ p.2.Nonempty
    have hpart := Finset.card_filter_add_card_filter_not (s := S_sw)
      (fun p : Finset α × Finset α => (p.1 ∩ p.2).Nonempty)
    have hLeft : S_sw.filter (fun p => (p.1 ∩ p.2).Nonempty) =
        Finset.univ.filter fun p : Finset α × Finset α => (p.1 ∩ p.2).Nonempty := by
      ext ⟨L, R⟩
      simp only [S_sw, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · exact fun h => h.2
      · rintro ⟨x, hx⟩
        exact ⟨⟨⟨x, (Finset.mem_inter.mp hx).1⟩, ⟨x, (Finset.mem_inter.mp hx).2⟩⟩, ⟨x, hx⟩⟩
    have hRight : S_sw.filter (fun p => ¬ (p.1 ∩ p.2).Nonempty) =
        Finset.univ.filter fun p : Finset α × Finset α =>
          p.1.Nonempty ∧ p.2.Nonempty ∧ p.1 ∩ p.2 = ∅ := by
      ext ⟨L, R⟩
      simp [S_sw, Finset.not_nonempty_iff_eq_empty, and_assoc]
    rw [hLeft, hRight] at hpart
    exact hpart
  have hOnly :
      (Finset.univ.filter fun p : Finset α × Finset α =>
        p.1.Nonempty ∧ p.2.Nonempty ∧ p.1 ∩ p.2 = ∅).card =
        (2 ^ Fintype.card α - 1) ^ 2 - (4 ^ Fintype.card α - 3 ^ Fintype.card α) := by
    rw [← hStatewise, ← hCommon]
    omega
  exact ⟨hTotal, hStatewise, hCommon, hOnly, hAdd⟩

/-- Exact two-state, four-action remedy partition counts:
`256` total Boolean tables, `225` statewise-feasible tables, `175` admitting a common
action, and `50` satisfying only the statewise condition with disjoint action sets. -/
theorem two_state_four_action_remedy_counts :
    Fintype.card (Finset (Fin 4) × Finset (Fin 4)) = 256 ∧
    (Finset.univ.filter fun p : Finset (Fin 4) × Finset (Fin 4) =>
      p.1.Nonempty ∧ p.2.Nonempty).card = 225 ∧
    (Finset.univ.filter fun p : Finset (Fin 4) × Finset (Fin 4) =>
      (p.1 ∩ p.2).Nonempty).card = 175 ∧
    (Finset.univ.filter fun p : Finset (Fin 4) × Finset (Fin 4) =>
      p.1.Nonempty ∧ p.2.Nonempty ∧ p.1 ∩ p.2 = ∅).card = 50 := by
  obtain ⟨h1, h2, h3, h4, _⟩ := card_twoState_remedy_partition (Fin 4)
  rw [Fintype.card_fin] at h1 h2 h3 h4
  exact ⟨h1.trans (by decide), h2.trans (by decide), h3.trans (by decide), h4.trans (by decide)⟩

/-- Four discrete repair actions for a two-channel restriction problem:
`0` = stop (cost 0), `1` = repair left (cost 1), `2` = repair right (cost 1),
`3` = replace both (cost 2). -/
def actionCost : Fin 4 → ℕ
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 1
  | ⟨2, _⟩ => 1
  | ⟨3, _⟩ => 2

/-- Resulting two-channel delivery under state `s : Bool` (`false` = left restriction
`(2, 4)`, `true` = right restriction `(4, 2)`) and action `a : Fin 4`. -/
def deliveryAfter (s : Bool) (a : Fin 4) : ℕ × ℕ :=
  match s, a with
  | false, ⟨0, _⟩ => (2, 4)
  | false, ⟨1, _⟩ => (4, 4)
  | false, ⟨2, _⟩ => (2, 4)
  | false, ⟨3, _⟩ => (4, 4)
  | true, ⟨0, _⟩ => (4, 2)
  | true, ⟨1, _⟩ => (4, 2)
  | true, ⟨2, _⟩ => (4, 4)
  | true, ⟨3, _⟩ => (4, 4)

/-- Acceptable action set for state `s` within budget `B` against target `(4, 4)`. -/
def budgetRemedySet (B : ℕ) (s : Bool) : Finset (Fin 4) :=
  Finset.univ.filter fun a => actionCost a ≤ B ∧ deliveryAfter s a = (4, 4)

/-- Explicit witness inside the `50` statewise-only tables:
at budget `1`, each state admits a valid remedy (`{1}` vs `{2}`), yet the two remedy
sets are disjoint (`∩ = ∅`); raising the budget to `2` admits the common action `3`
(replacing both); and capping total supply at `6` makes target `(4, 4)` impossible. -/
theorem two_state_budget_separation_witness :
    (budgetRemedySet 1 false).Nonempty ∧
    (budgetRemedySet 1 true).Nonempty ∧
    budgetRemedySet 1 false ∩ budgetRemedySet 1 true = ∅ ∧
    (3 : Fin 4) ∈ budgetRemedySet 2 false ∩ budgetRemedySet 2 true ∧
    ∀ x y : ℕ, x + y ≤ 6 → ¬ (4 ≤ x ∧ 4 ≤ y) := by
  refine ⟨⟨1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide⟩⟩,
    ⟨2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide⟩⟩,
    ?_,
    Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide⟩⟩,
    ?_⟩
  · ext a
    simp only [Finset.mem_inter, budgetRemedySet, Finset.mem_filter, Finset.mem_univ,
      true_and, Finset.notMem_empty, iff_false]
    fin_cases a <;> decide
  · intro x y hcap ⟨hx, hy⟩
    omega

/-- A triple `(C, A, Ok)` is a sound abstract safety certificate when concrete
successors `C` are nonempty, FRR successor containment `C ⊆ A` holds, and abstract
successors satisfy the safety target `A ⊆ Ok`. -/
def SoundAbstractCertificate {α : Type*} (t : Finset α × Finset α × Finset α) : Prop :=
  t.1.Nonempty ∧ t.1 ⊆ t.2.1 ∧ t.2.1 ⊆ t.2.2

/-- A triple `(C, A, Ok)` is a false abstract safety certificate when `C` is nonempty
and the abstract check `A ⊆ Ok` passes, yet concrete safety `C ⊆ Ok` fails. -/
def FalseAbstractCertificate {α : Type*} (t : Finset α × Finset α × Finset α) : Prop :=
  t.1.Nonempty ∧ t.2.1 ⊆ t.2.2 ∧ ¬ t.1 ⊆ t.2.2

instance instDecidableSoundAbstractCertificate {α : Type*} [DecidableEq α]
    (t : Finset α × Finset α × Finset α) : Decidable (SoundAbstractCertificate t) :=
  inferInstanceAs (Decidable (t.1.Nonempty ∧ t.1 ⊆ t.2.1 ∧ t.2.1 ⊆ t.2.2))

instance instDecidableFalseAbstractCertificate {α : Type*} [DecidableEq α]
    (t : Finset α × Finset α × Finset α) : Decidable (FalseAbstractCertificate t) :=
  inferInstanceAs (Decidable (t.1.Nonempty ∧ t.2.1 ⊆ t.2.2 ∧ ¬ t.1 ⊆ t.2.2))

/-- Every false abstract certificate necessarily violates FRR successor containment
`C ⊆ A` via an explicit escaped concrete successor outside both `A` and `Ok`. -/
theorem false_certificate_violates_frr_successor_containment {α : Type*}
    {t : Finset α × Finset α × Finset α} (hFalse : FalseAbstractCertificate t) :
    ¬ t.1 ⊆ t.2.1 ∧ ∃ x ∈ t.1, x ∉ t.2.1 ∧ x ∉ t.2.2 := by
  obtain ⟨_, hAO, hNotCO⟩ := hFalse
  have hEsc : ∃ x ∈ t.1, x ∉ t.2.2 := by
    by_contra hall
    push Not at hall
    exact hNotCO fun x hx => hall x hx
  obtain ⟨x, hxC, hxNotO⟩ := hEsc
  have hxNotA : x ∉ t.2.1 := fun hxA => hxNotO (hAO hxA)
  exact ⟨fun hCA => hxNotA (hCA hxC), ⟨x, hxC, hxNotA, hxNotO⟩⟩

/-- General successor-certificate partition for any finite outcome space `α` of
cardinality `m = Fintype.card α`:
- Total triples `(C, A, Ok)` with nonempty `C`: `(2 ^ m - 1) * 4 ^ m`
- Sound FRR certificates (`C.Nonempty ∧ C ⊆ A ∧ A ⊆ Ok`): `4 ^ m - 3 ^ m`
- False abstract certificates (`C.Nonempty ∧ A ⊆ Ok ∧ ¬ C ⊆ Ok`): `6 ^ m - 5 ^ m`. -/
theorem card_successor_certificate_partition (α : Type*) [Fintype α] [DecidableEq α] :
    (Finset.univ.filter fun t : Finset α × Finset α × Finset α => t.1.Nonempty).card =
      (2 ^ Fintype.card α - 1) * 4 ^ Fintype.card α ∧
    (Finset.univ.filter (SoundAbstractCertificate (α := α))).card =
      4 ^ Fintype.card α - 3 ^ Fintype.card α ∧
    (Finset.univ.filter (FalseAbstractCertificate (α := α))).card =
      6 ^ Fintype.card α - 5 ^ Fintype.card α := by
  have hTotal :
      (Finset.univ.filter fun t : Finset α × Finset α × Finset α => t.1.Nonempty).card =
        (2 ^ Fintype.card α - 1) * 4 ^ Fintype.card α := by
    have hprod :
        (Finset.univ.filter fun t : Finset α × Finset α × Finset α => t.1.Nonempty) =
          (Finset.univ.filter fun s : Finset α => s.Nonempty) ×ˢ
          (Finset.univ : Finset (Finset α × Finset α)) := by
      ext ⟨C, A, Ok⟩
      simp
    rw [hprod, Finset.card_product, card_nonempty_finset, Finset.card_univ,
      Fintype.card_prod, Fintype.card_finset, ← mul_pow, show (2 : ℕ) * 2 = 4 from rfl]
  have hSubPair :
      Fintype.card { p : Finset α × Finset α // p.1 ⊆ p.2 } = 3 ^ Fintype.card α := by
    rw [Fintype.card_congr subsetPairEquivFunFin3, Fintype.card_fun, Fintype.card_fin]
  have hChain :
      (Finset.univ.filter fun t : Finset α × Finset α × Finset α =>
        t.1 ⊆ t.2.1 ∧ t.2.1 ⊆ t.2.2).card = 4 ^ Fintype.card α := by
    rw [← Fintype.card_of_subtype
      (p := fun t : Finset α × Finset α × Finset α => t.1 ⊆ t.2.1 ∧ t.2.1 ⊆ t.2.2)
      (Finset.univ.filter fun t : Finset α × Finset α × Finset α =>
        t.1 ⊆ t.2.1 ∧ t.2.1 ⊆ t.2.2) (by simp)]
    rw [Fintype.card_congr chainTripleEquivFunFin4, Fintype.card_fun, Fintype.card_fin]
  have hEmptyChain :
      (Finset.univ.filter fun t : Finset α × Finset α × Finset α =>
        t.1 = ∅ ∧ t.2.1 ⊆ t.2.2).card = 3 ^ Fintype.card α := by
    rw [← Fintype.card_of_subtype
      (p := fun t : Finset α × Finset α × Finset α => t.1 = ∅ ∧ t.2.1 ⊆ t.2.2)
      (Finset.univ.filter fun t : Finset α × Finset α × Finset α =>
        t.1 = ∅ ∧ t.2.1 ⊆ t.2.2) (by simp)]
    let e : { t : Finset α × Finset α × Finset α // t.1 = ∅ ∧ t.2.1 ⊆ t.2.2 } ≃
        { p : Finset α × Finset α // p.1 ⊆ p.2 } :=
      { toFun := fun t => ⟨t.1.2, t.2.2⟩
        invFun := fun p => ⟨(∅, p.1), rfl, p.2⟩
        left_inv := by
          rintro ⟨⟨C, A, Ok⟩, hC, _⟩
          apply Subtype.ext
          dsimp only at hC ⊢
          rw [hC]
        right_inv := by
          rintro ⟨⟨_, _⟩, _⟩
          rfl }
    rw [Fintype.card_congr e, hSubPair]
  have hSound :
      (Finset.univ.filter (SoundAbstractCertificate (α := α))).card =
        4 ^ Fintype.card α - 3 ^ Fintype.card α := by
    let S_chain := Finset.univ.filter fun t : Finset α × Finset α × Finset α =>
      t.1 ⊆ t.2.1 ∧ t.2.1 ⊆ t.2.2
    have hpart := Finset.card_filter_add_card_filter_not (s := S_chain)
      (fun t : Finset α × Finset α × Finset α => t.1.Nonempty)
    have hLeft : S_chain.filter (fun t => t.1.Nonempty) =
        Finset.univ.filter (SoundAbstractCertificate (α := α)) := by
      ext ⟨C, A, Ok⟩
      simp only [S_chain, SoundAbstractCertificate, Finset.mem_filter, Finset.mem_univ, true_and]
      tauto
    have hRight : S_chain.filter (fun t => ¬ t.1.Nonempty) =
        Finset.univ.filter fun t : Finset α × Finset α × Finset α =>
          t.1 = ∅ ∧ t.2.1 ⊆ t.2.2 := by
      ext ⟨C, A, Ok⟩
      simp only [S_chain, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.not_nonempty_iff_eq_empty]
      constructor
      · rintro ⟨⟨_, hAO⟩, rfl⟩
        exact ⟨rfl, hAO⟩
      · rintro ⟨rfl, hAO⟩
        exact ⟨⟨Finset.empty_subset A, hAO⟩, rfl⟩
    rw [hLeft, hRight, hEmptyChain] at hpart
    have hS : S_chain.card = 4 ^ Fintype.card α := hChain
    rw [hS] at hpart
    omega
  have hAbsOk :
      (Finset.univ.filter fun t : Finset α × Finset α × Finset α => t.2.1 ⊆ t.2.2).card =
        6 ^ Fintype.card α := by
    rw [← Fintype.card_of_subtype
      (p := fun t : Finset α × Finset α × Finset α => t.2.1 ⊆ t.2.2)
      (Finset.univ.filter fun t : Finset α × Finset α × Finset α => t.2.1 ⊆ t.2.2) (by simp)]
    let e : { t : Finset α × Finset α × Finset α // t.2.1 ⊆ t.2.2 } ≃
        Finset α × { p : Finset α × Finset α // p.1 ⊆ p.2 } :=
      { toFun := fun t => (t.1.1, ⟨t.1.2, t.2⟩)
        invFun := fun q => ⟨(q.1, q.2.1), q.2.2⟩
        left_inv := by
          rintro ⟨⟨_, _, _⟩, _⟩
          rfl
        right_inv := by
          rintro ⟨_, ⟨_, _⟩, _⟩
          rfl }
    rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_finset, hSubPair, ← mul_pow,
      show (2 : ℕ) * 3 = 6 from rfl]
  have hBothOk :
      (Finset.univ.filter fun t : Finset α × Finset α × Finset α =>
        t.2.1 ⊆ t.2.2 ∧ t.1 ⊆ t.2.2).card = 5 ^ Fintype.card α := by
    rw [← Fintype.card_of_subtype
      (p := fun t : Finset α × Finset α × Finset α => t.2.1 ⊆ t.2.2 ∧ t.1 ⊆ t.2.2)
      (Finset.univ.filter fun t : Finset α × Finset α × Finset α =>
        t.2.1 ⊆ t.2.2 ∧ t.1 ⊆ t.2.2) (by simp)]
    rw [Fintype.card_congr bothSubsetTripleEquivFunFin5, Fintype.card_fun, Fintype.card_fin]
  have hFalse :
      (Finset.univ.filter (FalseAbstractCertificate (α := α))).card =
        6 ^ Fintype.card α - 5 ^ Fintype.card α := by
    let S_abs := Finset.univ.filter fun t : Finset α × Finset α × Finset α => t.2.1 ⊆ t.2.2
    have hpart := Finset.card_filter_add_card_filter_not (s := S_abs)
      (fun t : Finset α × Finset α × Finset α => t.1 ⊆ t.2.2)
    have hLeft : S_abs.filter (fun t => t.1 ⊆ t.2.2) =
        Finset.univ.filter fun t : Finset α × Finset α × Finset α =>
          t.2.1 ⊆ t.2.2 ∧ t.1 ⊆ t.2.2 := by
      ext ⟨C, A, Ok⟩
      simp [S_abs]
    have hRight : S_abs.filter (fun t => ¬ t.1 ⊆ t.2.2) =
        Finset.univ.filter (FalseAbstractCertificate (α := α)) := by
      ext ⟨C, A, Ok⟩
      simp only [S_abs, FalseAbstractCertificate, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hAO, hNot⟩
        refine ⟨?_, hAO, hNot⟩
        by_contra hEmpty
        rw [Finset.not_nonempty_iff_eq_empty] at hEmpty
        exact hNot (hEmpty ▸ Finset.empty_subset Ok)
      · rintro ⟨_, hAO, hNot⟩
        exact ⟨hAO, hNot⟩
    rw [hLeft, hRight, hBothOk] at hpart
    have hS : S_abs.card = 6 ^ Fintype.card α := hAbsOk
    rw [hS] at hpart
    omega
  exact ⟨hTotal, hSound, hFalse⟩

/-- Exact two-outcome successor-certificate counts (`m = 2`):
`48` total nonempty-concrete triples, `7` sound FRR certificates, and `11` false
abstract certificates where the abstract check passes while concrete safety fails. -/
theorem two_outcome_successor_certificate_counts :
    (Finset.univ.filter fun t : Finset (Fin 2) × Finset (Fin 2) × Finset (Fin 2) =>
      t.1.Nonempty).card = 48 ∧
    (Finset.univ.filter (SoundAbstractCertificate (α := Fin 2))).card = 7 ∧
    (Finset.univ.filter (FalseAbstractCertificate (α := Fin 2))).card = 11 := by
  obtain ⟨h1, h2, h3⟩ := card_successor_certificate_partition (Fin 2)
  rw [Fintype.card_fin] at h1 h2 h3
  exact ⟨h1.trans (by decide), h2.trans (by decide), h3.trans (by decide)⟩

end CombinatorialPartitions

/-! ## Part II, Section 4: Empirical Repair-Feasibility Multi-Condition Negative Witness -/

section EmpiricalRepairBenchmark

/-- The five held-out distributional-shift evaluation conditions of the synthetic
shape/texture repair feasibility benchmark. -/
inductive ShiftCondition where
  | preserving
  | balanced
  | reversed
  | novel
  | matched
  deriving DecidableEq, Repr

/-- Explicit equivalence `ShiftCondition ≃ Fin 5`. -/
def shiftConditionEquivFin5 : ShiftCondition ≃ Fin 5 where
  toFun
    | .preserving => 0
    | .balanced => 1
    | .reversed => 2
    | .novel => 3
    | .matched => 4
  invFun
    | ⟨0, _⟩ => .preserving
    | ⟨1, _⟩ => .balanced
    | ⟨2, _⟩ => .reversed
    | ⟨3, _⟩ => .novel
    | ⟨4, _⟩ => .matched
  left_inv c := by cases c <;> rfl
  right_inv i := by fin_cases i <;> rfl

instance : Fintype ShiftCondition :=
  Fintype.ofEquiv (Fin 5) shiftConditionEquivFin5.symm

theorem card_shiftCondition : Fintype.card ShiftCondition = 5 := by
  rw [Fintype.card_congr shiftConditionEquivFin5, Fintype.card_fin]

/-- Exact rational measurements across the three benchmark random initializations
(`seeds = 20261010, 20261011, 20261012`). -/
structure SeedTriplet where
  s0 : ℚ
  s1 : ℚ
  s2 : ℚ

/-- Exact arithmetic mean across the three seeds. -/
def SeedTriplet.mean (t : SeedTriplet) : ℚ :=
  (t.s0 + t.s1 + t.s2) / 3

/-- Indexed lookup of seed `i : Fin 3`. -/
def SeedTriplet.at (t : SeedTriplet) (i : Fin 3) : ℚ :=
  if i.val = 0 then t.s0 else if i.val = 1 then t.s1 else t.s2

/-- Complete exact rational benchmark record for a training or repair method, including
data budget, approximate forward multiply-operation count, per-condition accuracy and
worst-group error triplets, and matched-pair `both_correct_rate` triplet. -/
structure RepairMethodRecord where
  trainImages : ℕ
  repairImages : ℕ
  approxForwardMulOps : ℕ
  acc : ShiftCondition → SeedTriplet
  wge : ShiftCondition → SeedTriplet
  matchedBothCorrect : SeedTriplet

/-- Total training plus repair image count consumed by a method. -/
def RepairMethodRecord.totalImages (m : RepairMethodRecord) : ℕ :=
  m.trainImages + m.repairImages

/-- Exact 3-seed mean accuracy on condition `c`. -/
def RepairMethodRecord.meanAcc (m : RepairMethodRecord) (c : ShiftCondition) : ℚ :=
  (m.acc c).mean

/-- Exact 3-seed mean worst-group error on condition `c`. -/
def RepairMethodRecord.meanWGE (m : RepairMethodRecord) (c : ShiftCondition) : ℚ :=
  (m.wge c).mean

/-- Exact empirical baseline (`erm`): 2,400 training images, 0 repair images,
9,455,616,000 approximate forward weight multiplications per seed. -/
def ermBaseline : RepairMethodRecord where
  trainImages := 2400
  repairImages := 0
  approxForwardMulOps := 9455616000
  acc
    | .preserving => ⟨1996 / 2000, 1999 / 2000, 1996 / 2000⟩
    | .balanced => ⟨1989 / 2000, 1998 / 2000, 1990 / 2000⟩
    | .reversed => ⟨1977 / 2000, 1993 / 2000, 1977 / 2000⟩
    | .novel => ⟨1, 1, 1⟩
    | .matched => ⟨1989 / 2000, 1992 / 2000, 1986 / 2000⟩
  wge
    | .preserving => ⟨2 / 50, 1 / 50, 2 / 50⟩
    | .balanced => ⟨7 / 500, 1 / 500, 5 / 500⟩
    | .reversed => ⟨20 / 950, 6 / 950, 18 / 950⟩
    | .novel => ⟨0, 0, 0⟩
    | .matched => ⟨8 / 500, 7 / 500, 10 / 500⟩
  matchedBothCorrect := ⟨989 / 1000, 992 / 1000, 986 / 1000⟩

/-- Exact empirical frozen-feature linear-head repair (`dfr_balanced_head`): freezes the
ERM hidden representation and retrains only the linear output head on 600 fresh
balanced repair images (3,000 total images, 9,460,224,000 forward multiply ops). -/
def dfrBalancedHead : RepairMethodRecord where
  trainImages := 2400
  repairImages := 600
  approxForwardMulOps := 9460224000
  acc
    | .preserving => ⟨1996 / 2000, 1997 / 2000, 1998 / 2000⟩
    | .balanced => ⟨1992 / 2000, 1993 / 2000, 1995 / 2000⟩
    | .reversed => ⟨1972 / 2000, 1978 / 2000, 1985 / 2000⟩
    | .novel => ⟨1997 / 2000, 1999 / 2000, 1997 / 2000⟩
    | .matched => ⟨1988 / 2000, 1990 / 2000, 1989 / 2000⟩
  wge
    | .preserving => ⟨3 / 50, 2 / 50, 1 / 50⟩
    | .balanced => ⟨6 / 500, 6 / 500, 3 / 500⟩
    | .reversed => ⟨26 / 950, 21 / 950, 11 / 950⟩
    | .novel => ⟨3 / 500, 1 / 500, 2 / 500⟩
    | .matched => ⟨11 / 500, 10 / 500, 9 / 500⟩
  matchedBothCorrect := ⟨988 / 1000, 990 / 1000, 989 / 1000⟩

/-- Exact empirical full-network balanced resampling (`balanced_resampling`): retrains
both representation and head with balanced group sampling on the original 2,400 images
(9,455,616,000 forward multiply ops), achieving `100%` accuracy and `0%` worst-group
error across all 5 conditions and all 3 seeds. -/
def balancedResampling : RepairMethodRecord where
  trainImages := 2400
  repairImages := 0
  approxForwardMulOps := 9455616000
  acc _ := ⟨1, 1, 1⟩
  wge _ := ⟨0, 0, 0⟩
  matchedBothCorrect := ⟨1, 1, 1⟩

/-- Verification of exact 3-seed rational means for `ermBaseline`, `dfrBalancedHead`,
and `balancedResampling` across all five held-out conditions. -/
theorem empirical_exact_means_verified :
    ermBaseline.meanWGE .preserving = 1 / 30 ∧
    ermBaseline.meanWGE .balanced = 13 / 1500 ∧
    ermBaseline.meanWGE .reversed = 22 / 1425 ∧
    ermBaseline.meanWGE .novel = 0 ∧
    ermBaseline.meanWGE .matched = 1 / 60 ∧
    dfrBalancedHead.meanWGE .preserving = 1 / 25 ∧
    dfrBalancedHead.meanWGE .balanced = 1 / 100 ∧
    dfrBalancedHead.meanWGE .reversed = 29 / 1425 ∧
    dfrBalancedHead.meanWGE .novel = 1 / 250 ∧
    dfrBalancedHead.meanWGE .matched = 1 / 50 ∧
    (∀ c : ShiftCondition, balancedResampling.meanWGE c = 0) ∧
    ermBaseline.matchedBothCorrect.mean = 989 / 1000 ∧
    dfrBalancedHead.matchedBothCorrect.mean = 989 / 1000 ∧
    balancedResampling.matchedBothCorrect.mean = 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · norm_num [RepairMethodRecord.meanWGE, SeedTriplet.mean, ermBaseline]
  · norm_num [RepairMethodRecord.meanWGE, SeedTriplet.mean, ermBaseline]
  · norm_num [RepairMethodRecord.meanWGE, SeedTriplet.mean, ermBaseline]
  · norm_num [RepairMethodRecord.meanWGE, SeedTriplet.mean, ermBaseline]
  · norm_num [RepairMethodRecord.meanWGE, SeedTriplet.mean, ermBaseline]
  · norm_num [RepairMethodRecord.meanWGE, SeedTriplet.mean, dfrBalancedHead]
  · norm_num [RepairMethodRecord.meanWGE, SeedTriplet.mean, dfrBalancedHead]
  · norm_num [RepairMethodRecord.meanWGE, SeedTriplet.mean, dfrBalancedHead]
  · norm_num [RepairMethodRecord.meanWGE, SeedTriplet.mean, dfrBalancedHead]
  · norm_num [RepairMethodRecord.meanWGE, SeedTriplet.mean, dfrBalancedHead]
  · intro c; norm_num [RepairMethodRecord.meanWGE, SeedTriplet.mean, balancedResampling]
  · norm_num [SeedTriplet.mean, ermBaseline]
  · norm_num [SeedTriplet.mean, dfrBalancedHead]
  · norm_num [SeedTriplet.mean, balancedResampling]

/-- Negative Repair Witness: on the exact empirical rational benchmark data,
frozen-feature head-only repair (`dfr_balanced_head`) consumes strictly more images
(`3000 > 2400`) and strictly more forward multiply operations
(`9460224000 > 9455616000`) than both `balanced_resampling` and the `erm` baseline,
yet strictly WORSENS mean worst-group error on ALL FIVE held-out conditions relative
to BOTH `balanced_resampling` and `erm`. -/
theorem head_only_repair_strictly_worsens_all_five_conditions :
    balancedResampling.totalImages < dfrBalancedHead.totalImages ∧
    ermBaseline.totalImages < dfrBalancedHead.totalImages ∧
    balancedResampling.approxForwardMulOps < dfrBalancedHead.approxForwardMulOps ∧
    ermBaseline.approxForwardMulOps < dfrBalancedHead.approxForwardMulOps ∧
    (∀ c : ShiftCondition, balancedResampling.meanWGE c < dfrBalancedHead.meanWGE c) ∧
    (∀ c : ShiftCondition, ermBaseline.meanWGE c < dfrBalancedHead.meanWGE c) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · norm_num [RepairMethodRecord.totalImages, balancedResampling, dfrBalancedHead]
  · norm_num [RepairMethodRecord.totalImages, ermBaseline, dfrBalancedHead]
  · norm_num [balancedResampling, dfrBalancedHead]
  · norm_num [ermBaseline, dfrBalancedHead]
  · intro c
    cases c <;> norm_num [RepairMethodRecord.meanWGE, SeedTriplet.mean,
      balancedResampling, dfrBalancedHead]
  · intro c
    cases c <;> norm_num [RepairMethodRecord.meanWGE, SeedTriplet.mean,
      ermBaseline, dfrBalancedHead]

/-- Per-seed uniform separation: across every one of the `5 × 3 = 15` condition-seed
evaluations, `dfr_balanced_head` incurs strictly positive worst-group error and
strictly sub-unit accuracy, whereas `balanced_resampling` attains `0` worst-group
error and `1` accuracy everywhere. -/
theorem head_only_repair_every_seed_worse_than_balanced_resampling :
    ∀ (c : ShiftCondition) (i : Fin 3),
      (balancedResampling.wge c).at i = 0 ∧
      0 < (dfrBalancedHead.wge c).at i ∧
      (dfrBalancedHead.acc c).at i < (balancedResampling.acc c).at i := by
  intro c i
  cases c <;> fin_cases i <;>
    norm_num [SeedTriplet.at, balancedResampling, dfrBalancedHead]

/-- Marginal-accuracy vs. worst-group-error divergence in the empirical dataset:
1. On `balanced`, `dfr_balanced_head` attains strictly HIGHER mean accuracy than `erm`
   (`299/300 > 5977/6000`) while simultaneously suffering strictly WORSE mean
   worst-group error (`1/100 > 13/1500`);
2. On `matched`, `dfr_balanced_head` has identical mean accuracy (`1989/2000`) and
   identical mean `both_correct_rate` (`989/1000`) to `erm`, yet strictly worse mean
   worst-group error (`1/50 > 1/60`). -/
theorem head_only_repair_accuracy_vs_wge_divergence :
    ermBaseline.meanAcc .balanced < dfrBalancedHead.meanAcc .balanced ∧
    ermBaseline.meanWGE .balanced < dfrBalancedHead.meanWGE .balanced ∧
    ermBaseline.meanAcc .matched = dfrBalancedHead.meanAcc .matched ∧
    ermBaseline.matchedBothCorrect.mean = dfrBalancedHead.matchedBothCorrect.mean ∧
    ermBaseline.meanWGE .matched < dfrBalancedHead.meanWGE .matched := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [RepairMethodRecord.meanAcc, RepairMethodRecord.meanWGE, SeedTriplet.mean,
      ermBaseline, dfrBalancedHead]

/-- Non-monotonicity of worst-group error in repair compute and sample budget:
for every held-out shift condition `c`, no antitone function `f : ℕ → ℚ` of forward
compute (or total sample count) can reconcile the observed mean worst-group errors
of `ermBaseline` and `dfrBalancedHead`. -/
theorem extra_repair_compute_not_monotone_in_wge (c : ShiftCondition) :
    (¬ ∃ f : ℕ → ℚ, Antitone f ∧
      f ermBaseline.approxForwardMulOps = ermBaseline.meanWGE c ∧
      f dfrBalancedHead.approxForwardMulOps = dfrBalancedHead.meanWGE c) ∧
    (¬ ∃ g : ℕ → ℚ, Antitone g ∧
      g ermBaseline.totalImages = ermBaseline.meanWGE c ∧
      g dfrBalancedHead.totalImages = dfrBalancedHead.meanWGE c) := by
  obtain ⟨_, hImg, _, hOps, _, hWGE⟩ := head_only_repair_strictly_worsens_all_five_conditions
  constructor
  · rintro ⟨f, hanti, h1, h2⟩
    have hle : f dfrBalancedHead.approxForwardMulOps ≤ f ermBaseline.approxForwardMulOps :=
      hanti hOps.le
    rw [h1, h2] at hle
    exact not_lt_of_ge hle (hWGE c)
  · rintro ⟨g, hanti, h1, h2⟩
    have hle : g dfrBalancedHead.totalImages ≤ g ermBaseline.totalImages :=
      hanti hImg.le
    rw [h1, h2] at hle
    exact not_lt_of_ge hle (hWGE c)

/-- Every seed of `ermBaseline`, `dfrBalancedHead`, and `balancedResampling` on the
matched-pair condition satisfies the exact Fréchet lower-bound identity
`both_correct_rate = 2 * accuracy - 1` (corresponding to zero double-error pairs). -/
theorem empirical_matched_hits_exact_frechet_lower_bound :
    ∀ i : Fin 3,
      ermBaseline.matchedBothCorrect.at i = 2 * (ermBaseline.acc .matched).at i - 1 ∧
      dfrBalancedHead.matchedBothCorrect.at i = 2 * (dfrBalancedHead.acc .matched).at i - 1 ∧
      balancedResampling.matchedBothCorrect.at i =
        2 * (balancedResampling.acc .matched).at i - 1 := by
  intro i
  fin_cases i <;>
    norm_num [SeedTriplet.at, ermBaseline, dfrBalancedHead, balancedResampling]

end EmpiricalRepairBenchmark

/-! ## Part II, Section 5: Frozen-Probe Representation-Collapse Countermodel -/

section FrozenProbeCollapse

noncomputable section

/-- Affine linear head score `⟨w, z⟩ + b` on `ℝ ^ d`. -/
def linearScore {d : ℕ} (w : Fin d → ℝ) (b : ℝ) (z : Fin d → ℝ) : ℝ :=
  (∑ i : Fin d, w i * z i) + b

/-- Binary sign classifier `±1` induced by linear head `(w, b)` on `ℝ ^ d`. -/
def linearPred {d : ℕ} (w : Fin d → ℝ) (b : ℝ) (z : Fin d → ℝ) : ℤ :=
  if 0 ≤ linearScore w b z then 1 else -1

/-- Unweighted 0-1 error rate of a classifier `pred : X → ℤ` on an opposite-label
minority pair `(x_pos, +1)` and `(x_neg, -1)`. -/
def pairErrorRate {X : Type*} (pred : X → ℤ) (x_pos x_neg : X) : ℝ :=
  ((if pred x_pos = 1 then (0 : ℝ) else 1) + (if pred x_neg = -1 then (0 : ℝ) else 1)) / 2

/-- Weighted 0-1 error rate with nonnegative weights `α_pos, α_neg`. -/
def weightedPairErrorRate {X : Type*} (α_pos α_neg : ℝ) (pred : X → ℤ)
    (x_pos x_neg : X) : ℝ :=
  α_pos * (if pred x_pos = 1 then (0 : ℝ) else 1) +
    α_neg * (if pred x_neg = -1 then (0 : ℝ) else 1)

/-- Convex hinge loss `max 0 (1 - y * s)`. -/
def hingeLoss (y s : ℝ) : ℝ :=
  max 0 (1 - y * s)

/-- Convex squared margin loss `(s - y) ^ 2`. -/
def sqLoss (y s : ℝ) : ℝ :=
  (s - y) ^ 2

/-- L2 squared norm `∑ i, (w i) ^ 2` of a linear head weight vector. -/
def l2NormSq {d : ℕ} (w : Fin d → ℝ) : ℝ :=
  ∑ i : Fin d, (w i) ^ 2

theorem l2NormSq_nonneg {d : ℕ} (w : Fin d → ℝ) : 0 ≤ l2NormSq w :=
  Finset.sum_nonneg fun i _ => sq_nonneg (w i)

/-- Frozen-Probe Representation-Collapse Countermodel (General Linear-Algebraic Theorem):
if a frozen feature encoder `φ : X → (Fin d → ℝ)` collapses opposite-label points
`φ x_pos = φ x_neg`, then:
1. Every linear head `(w, b)` incurs exact `50%` error (`1 / 2`) on `{x_pos, x_neg}`;
2. Every arbitrary (possibly nonlinear) head `h : (Fin d → ℝ) → ℤ` incurs at least
   `50%` error (`1 / 2 ≤ pairErrorRate`) on `{x_pos, x_neg}`;
3. Under any nonnegative reweighting `(α_pos, α_neg)`, every linear head incurs
   weighted error at least `min α_pos α_neg`;
4. Under any nonnegative L2 regularization penalty `λ ≥ 0`, every linear head incurs
   average regularized hinge loss at least `1` and average regularized squared loss at
   least `1`;
5. By contrast, whenever `x_pos ≠ x_neg` and `0 < d`, unfreezing the representation
   admits a feature map `φ' : X → (Fin d → ℝ)` and linear head `(w, b)` achieving `0%`
   error (`pairErrorRate = 0`) and `0` hinge loss on both points. -/
theorem frozen_probe_cannot_separate_collapsed_representation
    {X : Type*} {d : ℕ} (φ : X → (Fin d → ℝ)) (x_pos x_neg : X)
    (hcollapse : φ x_pos = φ x_neg) :
    (∀ (w : Fin d → ℝ) (b : ℝ),
      pairErrorRate (fun x => linearPred w b (φ x)) x_pos x_neg = 1 / 2) ∧
    (∀ (h : (Fin d → ℝ) → ℤ),
      (1 / 2 : ℝ) ≤ pairErrorRate (fun x => h (φ x)) x_pos x_neg) ∧
    (∀ (α_pos α_neg : ℝ), 0 ≤ α_pos → 0 ≤ α_neg →
      ∀ (w : Fin d → ℝ) (b : ℝ),
        min α_pos α_neg ≤
          weightedPairErrorRate α_pos α_neg (fun x => linearPred w b (φ x)) x_pos x_neg) ∧
    (∀ (w : Fin d → ℝ) (b lam : ℝ), 0 ≤ lam →
      1 ≤ (hingeLoss 1 (linearScore w b (φ x_pos)) +
            hingeLoss (-1) (linearScore w b (φ x_neg))) / 2 + lam * l2NormSq w ∧
      1 ≤ (sqLoss 1 (linearScore w b (φ x_pos)) +
            sqLoss (-1) (linearScore w b (φ x_neg))) / 2 + lam * l2NormSq w) ∧
    (x_pos ≠ x_neg → 0 < d →
      ∃ (φ' : X → (Fin d → ℝ)) (w : Fin d → ℝ) (b : ℝ),
        pairErrorRate (fun x => linearPred w b (φ' x)) x_pos x_neg = 0 ∧
        hingeLoss 1 (linearScore w b (φ' x_pos)) = 0 ∧
        hingeLoss (-1) (linearScore w b (φ' x_neg)) = 0) := by
  have h1m1 : (1 : ℤ) ≠ -1 := by decide
  have hm11 : (-1 : ℤ) ≠ 1 := by decide
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro w b
    unfold pairErrorRate linearPred
    dsimp only
    simp only [hcollapse]
    by_cases hs : 0 ≤ linearScore w b (φ x_neg)
    · simp only [hs, ite_true, h1m1, ite_false]
      norm_num
    · simp only [hs, ite_false, hm11, ite_true]
      norm_num
  · intro h
    unfold pairErrorRate
    dsimp only
    simp only [hcollapse]
    by_cases h1 : h (φ x_neg) = 1
    · have hne : h (φ x_neg) ≠ -1 := by omega
      rw [ite_eq_left h1, ite_eq_right hne]
      norm_num
    · by_cases hm1 : h (φ x_neg) = -1
      · rw [ite_eq_right h1, ite_eq_left hm1]
        norm_num
      · rw [ite_eq_right h1, ite_eq_right hm1]
        norm_num
  · intro α_pos α_neg _ _ w b
    unfold weightedPairErrorRate linearPred
    dsimp only
    simp only [hcollapse]
    by_cases hs : 0 ≤ linearScore w b (φ x_neg)
    · simp only [hs, ite_true, h1m1, ite_false, mul_zero, zero_add, mul_one]
      exact min_le_right α_pos α_neg
    · simp only [hs, ite_false, hm11, ite_true, mul_one, mul_zero, add_zero]
      exact min_le_left α_pos α_neg
  · intro w b lam hlam
    rw [hcollapse]
    set s := linearScore w b (φ x_neg)
    have hreg : 0 ≤ lam * l2NormSq w := mul_nonneg hlam (l2NormSq_nonneg w)
    constructor
    · have h1 : 1 - s ≤ hingeLoss 1 s := by
        unfold hingeLoss
        have : 1 - 1 * s = 1 - s := by ring
        rw [this]
        exact le_max_right 0 (1 - s)
      have h2 : 1 + s ≤ hingeLoss (-1) s := by
        unfold hingeLoss
        have : 1 - (-1) * s = 1 + s := by ring
        rw [this]
        exact le_max_right 0 (1 + s)
      linarith
    · unfold sqLoss
      have hsq : 0 ≤ s ^ 2 := sq_nonneg s
      have hid : ((s - 1) ^ 2 + (s - -1) ^ 2) / 2 = s ^ 2 + 1 := by ring
      linarith
  · intro hne hd
    classical
    let i₀ : Fin d := ⟨0, hd⟩
    let φ' : X → (Fin d → ℝ) := fun x i =>
      if i = i₀ then (if x = x_pos then 1 else -1) else 0
    let w : Fin d → ℝ := fun i => if i = i₀ then 1 else 0
    have hPos : linearScore w 0 (φ' x_pos) = 1 := by
      unfold linearScore
      rw [add_zero, Finset.sum_eq_single i₀]
      · simp [w, φ']
      · intro i _ hi
        simp [w, hi]
      · intro hmem
        exact (hmem (Finset.mem_univ i₀)).elim
    have hNeg : linearScore w 0 (φ' x_neg) = -1 := by
      unfold linearScore
      rw [add_zero, Finset.sum_eq_single i₀]
      · simp [w, φ', Ne.symm hne]
      · intro i _ hi
        simp [w, hi]
      · intro hmem
        exact (hmem (Finset.mem_univ i₀)).elim
    refine ⟨φ', w, 0, ?_, ?_, ?_⟩
    · unfold pairErrorRate linearPred
      dsimp only
      simp only [hPos, hNeg]
      have h0le1 : (0 : ℝ) ≤ 1 := by norm_num
      have hnot0lem1 : ¬ (0 : ℝ) ≤ -1 := by norm_num
      rw [ite_eq_left h0le1, ite_eq_right hnot0lem1,
        ite_eq_left (rfl : (1 : ℤ) = 1), ite_eq_left (rfl : (-1 : ℤ) = -1)]
      norm_num
    · unfold hingeLoss
      rw [hPos]
      norm_num
    · unfold hingeLoss
      rw [hNeg]
      norm_num

/-- Explicit 4-group `(shape, background) : Bool × Bool` countermodel illustrating
spurious-feature collapse: a frozen encoder reading only `background` forces exact
`50%` error on every same-background opposite-shape pair for every linear head `(w, b)`
in `ℝ ^ d`, whereas a shape-invariant encoder achieves `0%` error across all four
groups simultaneously. -/
theorem spurious_projection_collapse_witness (d : ℕ) (hd : 0 < d) :
    let φ_spurious : Bool × Bool → (Fin d → ℝ) := fun x _ => if x.2 then 1 else -1
    let φ_invariant : Bool × Bool → (Fin d → ℝ) := fun x i =>
      if i = ⟨0, hd⟩ then (if x.1 then 1 else -1) else 0
    let targetLabel : Bool × Bool → ℤ := fun x => if x.1 then 1 else -1
    (∀ (bg : Bool) (w : Fin d → ℝ) (b : ℝ),
      pairErrorRate (fun x => linearPred w b (φ_spurious x)) (true, bg) (false, bg) = 1 / 2) ∧
    ∃ (w : Fin d → ℝ) (b : ℝ),
      ∀ x : Bool × Bool, linearPred w b (φ_invariant x) = targetLabel x := by
  intro φ_spurious φ_invariant targetLabel
  constructor
  · intro bg w b
    have hcol : φ_spurious (true, bg) = φ_spurious (false, bg) := rfl
    exact (frozen_probe_cannot_separate_collapsed_representation
      φ_spurious (true, bg) (false, bg) hcol).1 w b
  · let i₀ : Fin d := ⟨0, hd⟩
    let w : Fin d → ℝ := fun i => if i = i₀ then 1 else 0
    refine ⟨w, 0, fun x => ?_⟩
    have hscore : linearScore w 0 (φ_invariant x) = if x.1 then 1 else -1 := by
      unfold linearScore
      rw [add_zero, Finset.sum_eq_single i₀]
      · simp [w, φ_invariant, i₀]
      · intro i _ hi
        simp [w, hi]
      · intro hmem
        exact (hmem (Finset.mem_univ i₀)).elim
    unfold linearPred
    rw [hscore]
    cases hx : x.1
    · simp only [targetLabel, hx, Bool.false_eq_true, ite_false]
      exact ite_eq_right (by norm_num : ¬ (0 : ℝ) ≤ -1)
    · simp only [targetLabel, hx, eq_self, ite_true]
      exact ite_eq_left (by norm_num : (0 : ℝ) ≤ 1)

end

end FrozenProbeCollapse

/-! ## Part II, Section 6: Both-Correct Rate vs. Marginal Accuracy Fréchet Bounds -/

section FrechetBothCorrectBounds

noncomputable section

/-- A finite-support probability distribution on a finite sample space `Ω`. -/
structure FiniteDistribution (Ω : Type*) [Fintype Ω] where
  prob : Ω → ℝ
  prob_nonneg : ∀ ω, 0 ≤ prob ω
  prob_sum : ∑ ω, prob ω = 1

private def FiniteDistribution.toFiniteLaw {Ω : Type*} [Fintype Ω]
    (μ : FiniteDistribution Ω) : FrechetCouplingAndCommonShock.FiniteLaw Ω ℝ where
  prob := μ.prob
  prob_nonneg := μ.prob_nonneg
  prob_sum := μ.prob_sum

private def FiniteDistribution.ofFiniteLaw {Ω : Type*} [Fintype Ω]
    (μ : FrechetCouplingAndCommonShock.FiniteLaw Ω ℝ) : FiniteDistribution Ω where
  prob := μ.prob
  prob_nonneg := μ.prob_nonneg
  prob_sum := μ.prob_sum

/-- Probability mass of a decidable event `E : Ω → Prop` under `μ`. -/
def eventProb {Ω : Type*} [Fintype Ω] (μ : FiniteDistribution Ω)
    (E : Ω → Prop) [DecidablePred E] : ℝ :=
  FrechetCouplingAndCommonShock.eventProb μ.toFiniteLaw E

theorem eventProb_nonneg {Ω : Type*} [Fintype Ω] (μ : FiniteDistribution Ω)
    (E : Ω → Prop) [DecidablePred E] :
    0 ≤ eventProb μ E :=
  FrechetCouplingAndCommonShock.eventProb_nonneg μ.toFiniteLaw E

theorem eventProb_le_one {Ω : Type*} [Fintype Ω] (μ : FiniteDistribution Ω)
    (E : Ω → Prop) [DecidablePred E] :
    eventProb μ E ≤ 1 :=
  FrechetCouplingAndCommonShock.eventProb_le_one μ.toFiniteLaw E

theorem eventProb_and_le_left {Ω : Type*} [Fintype Ω] (μ : FiniteDistribution Ω)
    (A B : Ω → Prop) [DecidablePred A] [DecidablePred B] :
    eventProb μ (fun ω => A ω ∧ B ω) ≤ eventProb μ A :=
  FrechetCouplingAndCommonShock.eventProb_mono μ.toFiniteLaw fun _ h => h.1

theorem eventProb_and_le_right {Ω : Type*} [Fintype Ω] (μ : FiniteDistribution Ω)
    (A B : Ω → Prop) [DecidablePred A] [DecidablePred B] :
    eventProb μ (fun ω => A ω ∧ B ω) ≤ eventProb μ B :=
  FrechetCouplingAndCommonShock.eventProb_mono μ.toFiniteLaw fun _ h => h.2

/-- Inclusion-exclusion identity `P(A ∧ B) + P(A ∨ B) = P(A) + P(B)`. -/
theorem eventProb_and_add_or {Ω : Type*} [Fintype Ω] (μ : FiniteDistribution Ω)
    (A B : Ω → Prop) [DecidablePred A] [DecidablePred B] :
    eventProb μ (fun ω => A ω ∧ B ω) + eventProb μ (fun ω => A ω ∨ B ω) =
      eventProb μ A + eventProb μ B :=
  FrechetCouplingAndCommonShock.eventProb_and_add_or μ.toFiniteLaw A B

/-- Complementary partition `P(A ∨ B) + P(¬ A ∧ ¬ B) = 1`. -/
theorem eventProb_or_add_neither {Ω : Type*} [Fintype Ω] (μ : FiniteDistribution Ω)
    (A B : Ω → Prop) [DecidablePred A] [DecidablePred B] :
    eventProb μ (fun ω => A ω ∨ B ω) + eventProb μ (fun ω => ¬ A ω ∧ ¬ B ω) = 1 :=
  FrechetCouplingAndCommonShock.eventProb_or_add_neither μ.toFiniteLaw A B

/-- Exact Fréchet-Hoeffding joint bounds for any two coupled events `(A, B)` on any
finite probability space `(Ω, μ)`:
`max 0 (P(A) + P(B) - 1) ≤ P(A ∧ B) ≤ min (P(A)) (P(B))`. -/
theorem frechet_joint_bounds {Ω : Type*} [Fintype Ω] (μ : FiniteDistribution Ω)
    (A B : Ω → Prop) [DecidablePred A] [DecidablePred B] :
    max 0 (eventProb μ A + eventProb μ B - 1) ≤ eventProb μ (fun ω => A ω ∧ B ω) ∧
    eventProb μ (fun ω => A ω ∧ B ω) ≤ min (eventProb μ A) (eventProb μ B) :=
  FrechetCouplingAndCommonShock.frechet_bounds_of_finite_events μ.toFiniteLaw A B

/-- Exact characterization of the Fréchet lower bound: `P(A ∧ B)` collapses to
`P(A) + P(B) - 1` if and only if the double-failure event `¬ A ∧ ¬ B` has zero
probability mass. -/
theorem both_correct_eq_frechet_lower_iff_no_double_error
    {Ω : Type*} [Fintype Ω] (μ : FiniteDistribution Ω)
    (A B : Ω → Prop) [DecidablePred A] [DecidablePred B] :
    eventProb μ (fun ω => A ω ∧ B ω) = eventProb μ A + eventProb μ B - 1 ↔
      eventProb μ (fun ω => ¬ A ω ∧ ¬ B ω) = 0 :=
  FrechetCouplingAndCommonShock.both_events_eq_frechet_lower_iff_no_double_failure μ.toFiniteLaw A B

/-- Explicit 2x2 contingency distribution on `Bool × Bool` realizing arbitrary
marginals `pA, pB ∈ [0, 1]` and any joint probability `r ∈ [max 0 (pA + pB - 1), min pA pB]`. -/
def contingencyDist (pA pB r : ℝ)
    (h0 : 0 ≤ r) (hlow : pA + pB - 1 ≤ r) (hA : r ≤ pA) (hB : r ≤ pB) :
    FiniteDistribution (Bool × Bool) :=
  FiniteDistribution.ofFiniteLaw
    (FrechetCouplingAndCommonShock.JointTable2x2.ofJoint pA pB r
      (max_le h0 hlow) (le_min hA hB)).toFiniteLaw

theorem contingencyDist_marginals_and_joint (pA pB r : ℝ)
    (h0 : 0 ≤ r) (hlow : pA + pB - 1 ≤ r) (hA : r ≤ pA) (hB : r ≤ pB) :
    let μ := contingencyDist pA pB r h0 hlow hA hB
    eventProb μ (fun x => x.1 = true) = pA ∧
    eventProb μ (fun x => x.2 = true) = pB ∧
    eventProb μ (fun x => x.1 = true ∧ x.2 = true) = r := by
  have hEv := (FrechetCouplingAndCommonShock.JointTable2x2.ofJoint pA pB r
    (max_le h0 hlow) (le_min hA hB)).toFiniteLaw_events
  refine ⟨?_, ?_, hEv.2.2⟩
  · rw [show eventProb (contingencyDist pA pB r h0 hlow hA hB) (fun x => x.1 = true) =
      (FrechetCouplingAndCommonShock.JointTable2x2.ofJoint pA pB r
        (max_le h0 hlow) (le_min hA hB)).marg1 from hEv.1]
    unfold FrechetCouplingAndCommonShock.JointTable2x2.marg1
      FrechetCouplingAndCommonShock.JointTable2x2.ofJoint
    ring
  · rw [show eventProb (contingencyDist pA pB r h0 hlow hA hB) (fun x => x.2 = true) =
      (FrechetCouplingAndCommonShock.JointTable2x2.ofJoint pA pB r
        (max_le h0 hlow) (le_min hA hB)).marg2 from hEv.2.1]
    unfold FrechetCouplingAndCommonShock.JointTable2x2.marg2
      FrechetCouplingAndCommonShock.JointTable2x2.ofJoint
    ring

/-- Both-Correct Rate Fréchet Bounds, Exact Sharpness, and High-Marginal Collapse Gap:
1. For every `pA, pB ∈ [0, 1]` and every target joint rate `r` in the Fréchet interval
   `[max 0 (pA + pB - 1), min pA pB]`, there exists a valid distribution on `Bool × Bool`
   with marginals `(pA, pB)` and `both_correct_rate = r`;
2. Both extremal endpoints `max 0 (pA + pB - 1)` and `min pA pB` are simultaneously
   attained by distributions sharing identical marginals `(pA, pB)`, with exact Fréchet
   gap `min pA pB - max 0 (pA + pB - 1) = min (min pA pB) (min (1 - pA) (1 - pB))`;
3. For any high common marginal `p ∈ (1/2, 1)` (in particular `p = 9/10` or the
   empirical matched marginal `p = 1989/2000`), two distributions `μ_hi` and `μ_lo`
   have identical high marginals `pA = pB = p` while `both_correct_rate(μ_hi) = p` and
   `both_correct_rate(μ_lo) = 2 * p - 1 < p` (exact gap `1 - p > 0`, doubling the joint
   failure rate `1 - both_correct_rate` from `1 - p` to `2 * (1 - p)`). -/
theorem both_correct_rate_bounds_and_frechet_gap :
    (∀ (pA pB r : ℝ), max 0 (pA + pB - 1) ≤ r → r ≤ min pA pB →
      ∃ μ : FiniteDistribution (Bool × Bool),
        eventProb μ (fun x => x.1 = true) = pA ∧
        eventProb μ (fun x => x.2 = true) = pB ∧
        eventProb μ (fun x => x.1 = true ∧ x.2 = true) = r) ∧
    (∀ (pA pB : ℝ), 0 ≤ pA → pA ≤ 1 → 0 ≤ pB → pB ≤ 1 →
      (∃ μ_hi μ_lo : FiniteDistribution (Bool × Bool),
        eventProb μ_hi (fun x => x.1 = true) = pA ∧
        eventProb μ_hi (fun x => x.2 = true) = pB ∧
        eventProb μ_lo (fun x => x.1 = true) = pA ∧
        eventProb μ_lo (fun x => x.2 = true) = pB ∧
        eventProb μ_hi (fun x => x.1 = true ∧ x.2 = true) = min pA pB ∧
        eventProb μ_lo (fun x => x.1 = true ∧ x.2 = true) = max 0 (pA + pB - 1)) ∧
      min pA pB - max 0 (pA + pB - 1) = min (min pA pB) (min (1 - pA) (1 - pB))) ∧
    (∀ (p : ℝ), (1 / 2 : ℝ) < p → p < 1 →
      ∃ μ_hi μ_lo : FiniteDistribution (Bool × Bool),
        eventProb μ_hi (fun x => x.1 = true) = p ∧
        eventProb μ_hi (fun x => x.2 = true) = p ∧
        eventProb μ_lo (fun x => x.1 = true) = p ∧
        eventProb μ_lo (fun x => x.2 = true) = p ∧
        eventProb μ_hi (fun x => x.1 = true ∧ x.2 = true) = p ∧
        eventProb μ_lo (fun x => x.1 = true ∧ x.2 = true) = 2 * p - 1 ∧
        eventProb μ_lo (fun x => x.1 = true ∧ x.2 = true) <
          eventProb μ_hi (fun x => x.1 = true ∧ x.2 = true) ∧
        eventProb μ_hi (fun x => x.1 = true ∧ x.2 = true) -
          eventProb μ_lo (fun x => x.1 = true ∧ x.2 = true) = 1 - p) := by
  have hAttain : ∀ (pA pB r : ℝ), max 0 (pA + pB - 1) ≤ r → r ≤ min pA pB →
      ∃ μ : FiniteDistribution (Bool × Bool),
        eventProb μ (fun x => x.1 = true) = pA ∧
        eventProb μ (fun x => x.2 = true) = pB ∧
        eventProb μ (fun x => x.1 = true ∧ x.2 = true) = r := by
    intro pA pB r hlo hhi
    have h0 : 0 ≤ r := le_trans (le_max_left _ _) hlo
    have hlow : pA + pB - 1 ≤ r := le_trans (le_max_right _ _) hlo
    have hA : r ≤ pA := le_trans hhi (min_le_left _ _)
    have hB : r ≤ pB := le_trans hhi (min_le_right _ _)
    exact ⟨contingencyDist pA pB r h0 hlow hA hB,
      contingencyDist_marginals_and_joint pA pB r h0 hlow hA hB⟩
  refine ⟨hAttain, ?_, ?_⟩
  · intro pA pB hA0 hA1 hB0 hB1
    have hLowLeHi : max 0 (pA + pB - 1) ≤ min pA pB :=
      FrechetCouplingAndCommonShock.frechetLower_le_frechetUpper hA0 hA1 hB0 hB1
    obtain ⟨μ_hi, hhiA, hhiB, hhiJ⟩ := hAttain pA pB (min pA pB) hLowLeHi le_rfl
    obtain ⟨μ_lo, hloA, hloB, hloJ⟩ := hAttain pA pB (max 0 (pA + pB - 1)) le_rfl hLowLeHi
    exact ⟨⟨μ_hi, μ_lo, hhiA, hhiB, hloA, hloB, hhiJ, hloJ⟩,
      FrechetCouplingAndCommonShock.frechetGap_eq pA pB⟩
  · intro p hpLo hpHi
    have hMax : max 0 (p + p - 1) = 2 * p - 1 :=
      FrechetCouplingAndCommonShock.frechetLower_diag (p := p) (by linarith)
    have hMin : min p p = p := FrechetCouplingAndCommonShock.frechetUpper_diag p
    obtain ⟨μ_hi, hhiA, hhiB, hhiJ⟩ :=
      hAttain p p p (by rw [hMax]; linarith) hMin.symm.le
    obtain ⟨μ_lo, hloA, hloB, hloJ⟩ :=
      hAttain p p (2 * p - 1) hMax.le (by rw [hMin]; linarith)
    refine ⟨μ_hi, μ_lo, hhiA, hhiB, hloA, hloB, hhiJ, hloJ, ?_, ?_⟩
    · rw [hhiJ, hloJ]; linarith
    · rw [hhiJ, hloJ]; ring

/-- Concrete high-marginal collapse witness at `pA = pB = 9 / 10`:
two distributions share identical `90%` marginal accuracies on both coupled outputs,
yet one achieves `90%` `both_correct_rate` while the other collapses to `80%`,
doubling the joint failure rate from `10%` to `20%`. -/
theorem high_marginal_ninety_percent_collapse_witness :
    ∃ μ_hi μ_lo : FiniteDistribution (Bool × Bool),
      eventProb μ_hi (fun x => x.1 = true) = 9 / 10 ∧
      eventProb μ_hi (fun x => x.2 = true) = 9 / 10 ∧
      eventProb μ_lo (fun x => x.1 = true) = 9 / 10 ∧
      eventProb μ_lo (fun x => x.2 = true) = 9 / 10 ∧
      eventProb μ_hi (fun x => x.1 = true ∧ x.2 = true) = 9 / 10 ∧
      eventProb μ_lo (fun x => x.1 = true ∧ x.2 = true) = 4 / 5 := by
  obtain ⟨μ_hi, μ_lo, h1, h2, h3, h4, h5, h6, _, _⟩ :=
    both_correct_rate_bounds_and_frechet_gap.2.2 (9 / 10) (by norm_num) (by norm_num)
  refine ⟨μ_hi, μ_lo, h1, h2, h3, h4, h5, ?_⟩
  rw [h6]
  norm_num

end

end FrechetBothCorrectBounds

end DDF.FrontierDiscovery.FeedbackRefinementAndRepairFeasibilityCountermodels
