import DDF.Reality.LayeredCategories
import DDF.Reality.GroundAndContingency
import DDF.DeepReality.RenormalizationAndMultiscaleEmergence
import DDF.FrontierDiscovery.QuantumNoCloningAndNoBroadcasting
import DDF.FrontierDiscovery.QuantumErrorCorrectionKnillLaflammeConditions
import DDF.Biology.GeneRegulatoryNetworksAndHomeostasis
import DDF.Biology.DevelopmentalMorphogenesisAndCanalization
import DDF.Physics.InformationThermodynamicsAndLife
import DDF.MindAndLanguage.PredictiveMindAndAttention
import Mathlib.Tactic

/-!
# Canonical stratified purpose tower

## What this file is for

The word "purpose" is used for at least eleven different things. A stone
tending to roll downhill, a heart contributing to circulation, a trait with a
selection history, a thermostat correcting a draft, a developmental endpoint,
an animal routing around a barrier, a creature feeling pain, a moral floor that
protects one person against an aggregate, and a whole-history goal are
different kinds of fact. This file keeps them apart on one shared carrier, with
forgetful projections downward, and proves two kinds of result about how the
levels relate.

- **Separations.** Agreement at a lower level does not force agreement at a
  higher one. Two histories can share a rest state and differ in feedback,
  share behavior and differ in felt welfare, or share every lower field and
  differ in root subject status.
- **Upward constraints.** Lower levels still limit what the higher levels can
  be. A proportional controller regulates toward its target exactly when its
  gain lies strictly between `0` and `2`. A developmental endpoint is held
  exactly while every shock stays under the barrier of its landscape. Any
  regulation that lowers internal entropy is paid for in exported entropy and
  dissipated energy. Attention is a finite budget, so commitment to one channel
  bounds the revision available on the others. These theorems are in section 6.

## The eleven nodes

- **Node 0 (`layer0Ground`, Layer 0 Grounding):** The metaphysical ground of
  why a lawful world exists at all. It is carried as a label separate from the
  physical dynamics, and `layer0_non_competition_invariance` checks that
  relabeling it moves no trajectory, observation, or physical probability
  inside this model class.
- **Node 1 (`informationalQuantumSubstrate`, Shared Substrate):** The shared
  quantum and informational floor (no-cloning, Knill-Laflamme error recovery,
  and multiscale coarse-graining) that underlies higher layers without uniquely
  fixing conscious experience or reciprocal personhood.
- **Rung 1 (`r1_disposition`):** Raw physical tendencies and lawful motion.
- **Rung 2 (`r2_causalRole`):** Interventional causal contribution inside a
  system (e.g., pumping blood vs. making a heart sound, separated by ablation).
- **Rung 3 (`r3_selectedEffect`):** Historical evolutionary selection (why a
  trait was selected in ancestors, which persists even if a current organ is
  damaged and differs from a correlated hitchhiker trait).
- **Rung 4 (`r4_regulatoryTarget`):** Active disturbance-correcting feedback
  (a thermostat returning to its viable band after perturbation, unlike passive
  equilibrium which stays displaced forever).
- **Rung 5 (`r5_developmentalEndpoint`):** Trajectory-indexed developmental
  endpoints (two histories sharing the exact same instantaneous snapshot can
  head toward opposite developmental fates).
- **Rung 6 (`r6_organismicGoal`):** Flexible organismic goal-pursuit capable of
  detouring around an obstacle when the primary path is blocked.
- **Rung 7 (`r7_consciousWelfare`):** Felt subjective welfare (pleasure, pain,
  aversive valence), which can occur without an explicit represented aim and can
  differ between behaviorally identical twins.
- **Rung 8 (`r8_moralObligation`):** Moral obligation strengthened by the
  strictly additive Normative Postulate `N` (a non-fungible floor protecting
  each individual bearer from being sacrificed for a higher aggregate total).
- **Rung 9 (`r9_ultimateTelos`):** Whole-history evaluation parameterized by
  foundational subject status (`openUnsettled`, `impersonalLaw`, or
  `personalSubject`), showing that aggregate-only and bearer-restorative
  rankings can point in opposite directions on the exact same histories.

## Scope

- The file compares models. It does not select a root subject status, and no
  theorem here depends on one.
- `layer0_non_competition_invariance` and
  `intelligible_rule_selection_underdetermines_root_status` are negative
  controls. Each varies one label inside a model class that has, by
  construction, no channel from that label to the dynamics, and confirms that
  the dynamics do not move. They show what these two model classes cannot
  detect. They are silent about channels modeled in other files, and they do
  not say that physics has nothing to teach the higher rungs. Section 6 proves
  that it does.
- The separation theorems use small finite witnesses. They establish that a
  lower description leaves a higher one open. They do not say the two are
  uncorrelated in the actual world.
- Bridges between causal models are certified with exact rational
  distributions (`FinDist`) and surjective interventional maps
  (`SurjectiveInterventionalBridge`), so a bridge cannot pass by collapsing the
  outcomes it was meant to preserve.
-/

namespace DDF.Reality.CanonicalPurposeTower

open DDF.Reality.LayeredCategories
open DDF.Reality.GroundAndContingency
open DDF.DeepReality.RenormalizationAndMultiscaleEmergence
open DDF.FrontierDiscovery.QuantumNoCloningAndNoBroadcasting
open DDF.FrontierDiscovery.QuantumErrorCorrectionKnillLaflammeConditions
open scoped BigOperators Matrix

/-! ## 1. Canonical 11-Node Stratified Spine & Layer 0 Representation Invariance -/

/-- The 11 distinct structural levels of the One-Reality purpose architecture:
Layer 0 metaphysical grounding, the shared informational/quantum substrate, and
the nine typed purpose rungs from raw physical dispositions up to whole-history
ultimate telos. Keeping these as separate constructors prevents silently
collapsing higher concepts into lower ones. -/
inductive CanonicalNode where
  /-- Layer 0: metaphysical grounding of contingent lawful reality (a label kept separate from the dynamics). -/
  | layer0Ground
  /-- Shared floor: quantum and informational constraints (no-cloning, error recovery, multiscale descent). -/
  | informationalQuantumSubstrate
  /-- Rung 1: raw physical dispositions and lawful state transitions (no goal or normativity). -/
  | r1_disposition
  /-- Rung 2: interventional causal role inside a larger system (separates function from side effect). -/
  | r2_causalRole
  /-- Rung 3: historical selected-effect function from ancestral fitness gain. -/
  | r3_selectedEffect
  /-- Rung 4: active regulatory target maintaining a viable band under perturbation. -/
  | r4_regulatoryTarget
  /-- Rung 5: trajectory-dependent developmental endpoint not fixed by a single static snapshot. -/
  | r5_developmentalEndpoint
  /-- Rung 6: flexible organismic goal-pursuit able to detour around obstacles. -/
  | r6_organismicGoal
  /-- Rung 7: conscious felt welfare (subjective valence decoupled from mere behavior or stated aim). -/
  | r7_consciousWelfare
  /-- Rung 8: moral obligation incorporating a non-fungible individual bearer floor (Postulate N). -/
  | r8_moralObligation
  /-- Rung 9: whole-history ultimate telos parameterized by foundational subject status. -/
  | r9_ultimateTelos
  deriving DecidableEq, Repr, Inhabited

/-- Exhaustive ordered list of all 11 canonical spine nodes from Layer 0 up to Rung 9. -/
def allCanonicalNodes : List CanonicalNode :=
  [ .layer0Ground
  , .informationalQuantumSubstrate
  , .r1_disposition
  , .r2_causalRole
  , .r3_selectedEffect
  , .r4_regulatoryTarget
  , .r5_developmentalEndpoint
  , .r6_organismicGoal
  , .r7_consciousWelfare
  , .r8_moralObligation
  , .r9_ultimateTelos
  ]

/-- Plain-English check: the canonical spine contains exactly 11 distinct nodes. -/
theorem allCanonicalNodes_length : allCanonicalNodes.length = 11 := by decide

/-- Completeness check: every `CanonicalNode` constructor appears in `allCanonicalNodes`. -/
theorem mem_allCanonicalNodes (n : CanonicalNode) : n ∈ allCanonicalNodes := by
  cases n <;> decide

/-- Explicit parameterization of foundational subjecthood at Layer 0 and Rung 9:
whether the ultimate rule-settling ground is left epistemically open, modeled as
an impersonal law, or modeled as a personal subject. Keeping this explicit
prevents sneaking subjecthood assumptions into lower physical or mathematical layers. -/
inductive RootSubjectStatus where
  /-- Foundational subjecthood is explicitly left unresolved by the layer under study. -/
  | openUnsettled
  /-- Foundational order is modeled as an impersonal law or principle. -/
  | impersonalLaw
  /-- Foundational order is modeled as a personal subject. -/
  | personalSubject
  deriving DecidableEq, Repr, Inhabited

/-- Combines a Layer 0 metaphysical grounding frame and subjecthood status with
an ordinary physical dynamical system (`step`, `obs`, and positive physical
probabilities `physProb`). The two halves are independent fields: nothing in
this structure lets the grounding frame or the status enter the dynamics. That
independence is a modeling choice of this class, and the invariance theorem
below reads it back. -/
structure Layer0GroundingModel (World Entity State Obs : Type*) where
  /-- Metaphysical grounding relation over worlds and entities. -/
  frame : GroundingFrame World Entity
  /-- Foundational subjecthood classification (`openUnsettled`, `impersonalLaw`, or `personalSubject`). -/
  rootStatus : RootSubjectStatus
  /-- Single-step physical state transition function. -/
  step : State → State
  /-- Observation readout mapping an internal physical state to an observable outcome. -/
  obs : State → Obs
  /-- Physical probability assigned to each observable outcome. -/
  physProb : Obs → Rat
  /-- Positivity witness ensuring likelihood ratios over `physProb` never divide by zero. -/
  physProb_pos : ∀ o, 0 < physProb o

/-- Relabels a model: replaces the Layer 0 grounding frame and foundational
subject status and copies the physical dynamics, observations, and
probabilities across unchanged. This is a change of representation, defined so
that the physical half is held fixed. -/
def Layer0GroundingModel.reground {W₁ E₁ W₂ E₂ State Obs : Type*}
    (M : Layer0GroundingModel W₁ E₁ State Obs)
    (frame₂ : GroundingFrame W₂ E₂) (status₂ : RootSubjectStatus) :
    Layer0GroundingModel W₂ E₂ State Obs where
  frame := frame₂
  rootStatus := status₂
  step := M.step
  obs := M.obs
  physProb := M.physProb
  physProb_pos := M.physProb_pos

/-- **Layer 0 representation invariance (a negative control).**
Plain English: Inside `Layer0GroundingModel`, relabeling the grounding frame or
the root subject status with `reground` leaves every `n`-step trajectory, every
observation, and every ratio of physical probabilities where it was.
How to read it: `reground` copies the physical fields, so the result holds by
construction. Its use is as a control. It certifies that this model class
carries the Layer 0 label on a separate coordinate, so no later theorem that
quantifies over the class can draw physical evidence for or against a root
status from that label alone. It is a statement about this representation. It
does not show that grounding is idle at the higher rungs, and it does not show
that physical facts leave those rungs unconstrained. -/
theorem layer0_non_competition_invariance {W₁ E₁ W₂ E₂ State Obs : Type*}
    (M : Layer0GroundingModel W₁ E₁ State Obs)
    (frame₂ : GroundingFrame W₂ E₂) (status₂ : RootSubjectStatus) :
    let M₂ := M.reground frame₂ status₂
    (∀ n s, M₂.step^[n] s = M.step^[n] s) ∧
    (∀ n s, M₂.obs (M₂.step^[n] s) = M.obs (M.step^[n] s)) ∧
    (∀ o, M₂.physProb o / M.physProb o = 1) := by
  refine ⟨fun _ _ => rfl, fun _ _ => rfl, fun o => div_self (M.physProb_pos o).ne'⟩

/-- Models an intelligible multiscale system where coarse-graining `coarseMap`
commutes cleanly with micro-dynamics `microStep` and macro-dynamics `macroStep`,
alongside a foundational `rootStatus` tag. -/
structure IntelligibleRuleSelection (Micro Macro : Type*) where
  /-- Coarse-graining map projecting microstates to macrostates. -/
  coarseMap : Micro → Macro
  /-- Fine-grained microscopic update rule. -/
  microStep : Micro → Micro
  /-- Emergent macroscopic update rule. -/
  macroStep : Macro → Macro
  /-- Foundational subject status associated with the rule-settling layer. -/
  rootStatus : RootSubjectStatus
  /-- Exact commutation (`coarseMap (microStep x) = macroStep (coarseMap x)`), meaning macro-rules are well-defined. -/
  ruleConsistent : Function.Semiconj coarseMap microStep macroStep

/-- **Root status is a free label over consistent coarse-graining (a negative control).**
Plain English: Inside `IntelligibleRuleSelection`, the same micro rule, macro
rule, and coarse-graining map can be paired with any `RootSubjectStatus`.
How to read it: the status is an independent field of the structure, so the
result holds by construction. It records that commuting micro and macro rules,
taken alone, are not the datum that would separate the three statuses. Any
argument that does separate them has to bring further structure, and other
files supply such structure (grounding adequacy, contextuality limits,
evidential pricing). The lemma does not say that lawful dynamics are
uninformative about everything above them. -/
theorem intelligible_rule_selection_underdetermines_root_status
    {Micro Macro : Type*} (R : IntelligibleRuleSelection Micro Macro)
    (status₂ : RootSubjectStatus) :
    ∃ R₂ : IntelligibleRuleSelection Micro Macro,
      R₂.coarseMap = R.coarseMap ∧
      R₂.microStep = R.microStep ∧
      R₂.macroStep = R.macroStep ∧
      R₂.rootStatus = status₂ :=
  ⟨{ R with rootStatus := status₂ }, rfl, rfl, rfl, rfl⟩

/-! ## 2. Shared Informational and Quantum Substrate -/

/-- **Shared Informational and Quantum Substrate Bundle.**
Plain English: Re-exports four verified substrate pillars from upstream modules:
1. **Quantum no-cloning:** No linear quantum machine can copy an arbitrary
   unknown qubit (`|0>`, `|1>`, and `|+>`).
2. **Exact multiscale descent:** Given a coarse-graining map `R` with right
   inverse `s`, a unique macro-dynamics `T` exists if and only if `R` preserves
   equivalence classes under one micro-step `S`.
3. **Experiential underdetermination:** Distinct experiential states (injury vs.
   shortage) can project to the exact same biological life-layer summary.
4. **Personal underdetermination:** Distinct interpersonal states (reciprocal
   vs. unilateral community) can project to the exact same lower experiential summary.
Boundary: Establishes hard structural limits and non-collapsibility at the
substrate layer; it does not claim quantum mechanics explains consciousness. -/
theorem informational_quantum_substrate_verified :
    (∀ blank : Qubit, ¬ ∃ L : Ket (Fin 2 × Fin 2) →ₗ[ℂ] Ket (Fin 2 × Fin 2),
      L (tensor ketZero blank) = tensor ketZero ketZero ∧
      L (tensor ketOne blank) = tensor ketOne ketOne ∧
      L (tensor ketPlus blank) = tensor ketPlus ketPlus) ∧
    (∀ {Micro Macro : Type} (R : Micro → Macro) (s : Macro → Micro),
      Function.RightInverse s R → ∀ S : Micro → Micro,
      (∃! T : Macro → Macro, Function.Semiconj R S T) ↔
        ∀ x y, R x = R y → R (S x) = R (S y)) ∧
    FiberSeparation experienceToLife.{0} RepairState.injurySubject RepairState.shortageSubject ∧
    FiberSeparation personToExperience.{0} RepairState.reciprocalCommunity RepairState.unilateralCommunity :=
  ⟨fun blank => no_universal_linear_cloner blank,
   fun R s hs S => existsUnique_macroStep_iff R s hs S,
   experiential_fiber_separation,
   personal_fiber_separation⟩

/-- **Knill-Laflamme Quantum Error-Correction Necessity.**
Plain English: Whenever a complete recovery channel `R` reliably restores a
quantum code subspace `P` after errors `E`, the errors MUST obey the algebraic
Knill-Laflamme condition (`P E_a† E_b P = c_{ab} P`). Re-exported here as part
of the shared informational substrate.
Boundary: Pure linear-algebraic necessity condition on finite-dimensional
quantum error correction; makes no speculative physical or metaphysical claims. -/
theorem substrate_qec_recovery_necessitates_knill_laflamme {n : ℕ} {ι κ : Type*} [Fintype κ]
    {P : Operator n} (hP : CodeProjection P) {E : ι → Operator n} {R : κ → Operator n}
    (complete : KrausComplete R) {L : Matrix κ ι ℂ}
    (branch : ∀ r a, R r * E a * P = L r a • P) :
    KnillLaflamme P E (Lᴴ * L) :=
  recovery_necessitates_knillLaflamme hP complete branch

/-! ## 3. Exact Rational Finite Distributions & Rubenstein Interventional Bridges -/

/-- An exact probability distribution over a finite type `α` using rational
numbers (`Rat`), avoiding floating-point rounding errors in every proof. -/
structure FinDist (α : Type) [Fintype α] [DecidableEq α] where
  /-- Probability mass assigned to each outcome `a : α`. -/
  prob : α → Rat
  /-- Every outcome has non-negative probability mass. -/
  nonneg : ∀ a, 0 ≤ prob a
  /-- Total probability mass across all outcomes sums to exactly `1`. -/
  sum_one : ∑ a : α, prob a = 1

/-- Point-mass (deterministic) distribution on `Bool` placing probability `1` on
`b` and `0` on `!b`. -/
def diracBool (b : Bool) : FinDist Bool where
  prob x := if x = b then 1 else 0
  nonneg x := by split_ifs <;> norm_num
  sum_one := by cases b <;> simp

/-- Coarse-grains (pushes forward) a fine-grained distribution `μ` on `α` along
a map `q : α → β` by summing the probabilities of all fine outcomes that map to
each coarse outcome `b`. -/
def pushforward {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (q : α → β) (μ : FinDist α) : FinDist β where
  prob b := ∑ a : α, if q a = b then μ.prob a else 0
  nonneg b := Finset.sum_nonneg fun a _ => by
    split_ifs
    · exact μ.nonneg a
    · exact le_rfl
  sum_one := by
    rw [Finset.sum_comm]
    have hEach : ∀ a : α, (∑ b : β, if q a = b then μ.prob a else 0) = μ.prob a := fun a => by
      simp
    simp_rw [hEach]
    exact μ.sum_one

/-- Exact L1 (total variation times two) distance between two finite
distributions `μ` and `ν`: equals `0` for identical distributions and reaches
its maximum `2` when `μ` and `ν` have completely disjoint supports. -/
def l1Dist {α : Type} [Fintype α] [DecidableEq α] (μ ν : FinDist α) : Rat :=
  ∑ a : α, |μ.prob a - ν.prob a|

/-- Non-negativity of L1 distance (`0 ≤ l1Dist μ ν`). -/
theorem l1Dist_nonneg {α : Type} [Fintype α] [DecidableEq α] (μ ν : FinDist α) :
    0 ≤ l1Dist μ ν :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

/-- Identity of indiscernibles (reflexive half): any distribution has distance
`0` from itself. -/
theorem l1Dist_self {α : Type} [Fintype α] [DecidableEq α] (μ : FinDist α) :
    l1Dist μ μ = 0 := by
  simp [l1Dist]

/-- Triangle inequality for L1 distance: going directly from `μ` to `ρ` is never
farther than going via an intermediate distribution `ν`. Needed to bound errors
when composing multi-step causal bridges. -/
theorem l1Dist_triangle {α : Type} [Fintype α] [DecidableEq α] (μ ν ρ : FinDist α) :
    l1Dist μ ρ ≤ l1Dist μ ν + l1Dist ν ρ := by
  unfold l1Dist
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun a _ => ?_
  calc |μ.prob a - ρ.prob a|
      = |(μ.prob a - ν.prob a) + (ν.prob a - ρ.prob a)| := by ring_nf
    _ ≤ |μ.prob a - ν.prob a| + |ν.prob a - ρ.prob a| := abs_add_le _ _

/-- **Data-Processing Contraction for L1 Distance.**
Plain English: Coarse-graining two distributions through any deterministic map
`q` can never increase the L1 distance between them (it can only keep it the
same or shrink it by merging distinct outcomes). -/
theorem l1Dist_pushforward_le {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (q : α → β) (μ ν : FinDist α) :
    l1Dist (pushforward q μ) (pushforward q ν) ≤ l1Dist μ ν := by
  unfold l1Dist pushforward
  calc
    ∑ b : β, |(∑ a : α, if q a = b then μ.prob a else 0) -
              (∑ a : α, if q a = b then ν.prob a else 0)|
      = ∑ b : β, |∑ a : α, if q a = b then (μ.prob a - ν.prob a) else 0| := by
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [← Finset.sum_sub_distrib]
        congr 1
        refine Finset.sum_congr rfl fun a _ => ?_
        split_ifs <;> ring
    _ ≤ ∑ b : β, ∑ a : α, |if q a = b then (μ.prob a - ν.prob a) else 0| :=
        Finset.sum_le_sum fun b _ => Finset.abs_sum_le_sum_abs _ _
    _ = ∑ a : α, ∑ b : β, |if q a = b then (μ.prob a - ν.prob a) else 0| := Finset.sum_comm
    _ = ∑ a : α, |μ.prob a - ν.prob a| := by
        refine Finset.sum_congr rfl fun a _ => ?_
        have hTerm : ∀ b : β,
            |if q a = b then (μ.prob a - ν.prob a) else 0| =
            if q a = b then |μ.prob a - ν.prob a| else 0 := fun b => by
          split_ifs <;> simp
        simp_rw [hTerm]
        simp

/-- Functoriality of pushforward: applying coarsening `q₁` and then `q₂` yields
the exact same distribution as applying the composed map `q₂ ∘ q₁` once. -/
theorem pushforward_comp {α β γ : Type} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ]
    (q₁ : α → β) (q₂ : β → γ) (μ : FinDist α) :
    pushforward q₂ (pushforward q₁ μ) = pushforward (q₂ ∘ q₁) μ := by
  cases μ with
  | mk p hnn hs =>
    simp only [pushforward, FinDist.mk.injEq]
    funext c
    calc
      ∑ b : β, (if q₂ b = c then ∑ a : α, (if q₁ a = b then p a else 0) else 0)
        = ∑ b : β, ∑ a : α, (if q₂ b = c ∧ q₁ a = b then p a else 0) := by
          refine Finset.sum_congr rfl fun b _ => ?_
          by_cases h₂ : q₂ b = c <;> simp [h₂]
      _ = ∑ a : α, ∑ b : β, (if q₂ b = c ∧ q₁ a = b then p a else 0) := Finset.sum_comm
      _ = ∑ a : α, (if q₂ (q₁ a) = c then p a else 0) := by
          refine Finset.sum_congr rfl fun a _ => ?_
          have hEq : ∀ b : β,
              (if q₂ b = c ∧ q₁ a = b then p a else 0) =
              if q₁ a = b then (if q₂ (q₁ a) = c then p a else 0) else 0 := fun b => by
            by_cases h1 : q₁ a = b
            · subst h1; simp
            · simp [h1]
          simp_rw [hEq]
          simp

/-- An interventional causal model: given an experimental intervention
`a : Intervention`, `kernel a` returns the resulting probability distribution
over outcomes `Outcome`. -/
structure CausalModel (Outcome Intervention : Type) [Fintype Outcome] [DecidableEq Outcome] where
  /-- Maps each intervention to its post-intervention outcome distribution. -/
  kernel : Intervention → FinDist Outcome

/-- A Rubenstein-style approximate causal abstraction from lower model `M₁` to
higher model `M₂` within L1 error tolerance `ε`. For every lower intervention
`a`, coarsening `M₁`'s outcome via `q` must stay within `ε` of `M₂`'s outcome
under the translated intervention `ω a`. -/
structure InterventionalBridge {O₁ I₁ O₂ I₂ : Type}
    [Fintype O₁] [DecidableEq O₁] [Fintype O₂] [DecidableEq O₂]
    (M₁ : CausalModel O₁ I₁) (M₂ : CausalModel O₂ I₂) (ε : Rat) where
  /-- Outcome abstraction map translating fine outcomes `O₁` to coarse outcomes `O₂`. -/
  q : O₁ → O₂
  /-- Intervention translation map translating fine interventions `I₁` to coarse interventions `I₂`. -/
  ω : I₁ → I₂
  /-- Interventional consistency: coarsened lower outcomes match higher outcomes within L1 tolerance `ε`. -/
  consistent : ∀ a : I₁, l1Dist (pushforward q (M₁.kernel a)) (M₂.kernel (ω a)) ≤ ε

/-- Composing two interventional bridges (`M₁ -> M₂` with tolerance `ε₁` and
`M₂ -> M₃` with tolerance `ε₂`) yields a valid bridge `M₁ -> M₃` whose error
tolerance is at most the sum `ε₁ + ε₂` (proved via data-processing contraction
and the triangle inequality). -/
def InterventionalBridge.comp {O₁ I₁ O₂ I₂ O₃ I₃ : Type}
    [Fintype O₁] [DecidableEq O₁] [Fintype O₂] [DecidableEq O₂] [Fintype O₃] [DecidableEq O₃]
    {M₁ : CausalModel O₁ I₁} {M₂ : CausalModel O₂ I₂} {M₃ : CausalModel O₃ I₃}
    {ε₁ ε₂ : Rat}
    (B₁ : InterventionalBridge M₁ M₂ ε₁)
    (B₂ : InterventionalBridge M₂ M₃ ε₂) :
    InterventionalBridge M₁ M₃ (ε₁ + ε₂) where
  q := B₂.q ∘ B₁.q
  ω := B₂.ω ∘ B₁.ω
  consistent a := by
    dsimp only [Function.comp_apply]
    have hComp : pushforward (B₂.q ∘ B₁.q) (M₁.kernel a) =
        pushforward B₂.q (pushforward B₁.q (M₁.kernel a)) :=
      (pushforward_comp B₁.q B₂.q (M₁.kernel a)).symm
    rw [hComp]
    have hTri := l1Dist_triangle
      (pushforward B₂.q (pushforward B₁.q (M₁.kernel a)))
      (pushforward B₂.q (M₂.kernel (B₁.ω a)))
      (M₃.kernel (B₂.ω (B₁.ω a)))
    have hDP := l1Dist_pushforward_le B₂.q (pushforward B₁.q (M₁.kernel a)) (M₂.kernel (B₁.ω a))
    exact le_trans hTri (add_le_add (le_trans hDP (B₁.consistent a)) (B₂.consistent (B₁.ω a)))

/-- Non-degenerate Rubenstein interventional bridge required for empirical
bridge certification.
Plain English: A plain `InterventionalBridge` could cheat by choosing an empty
intervention set or a constant map `q` that throws away every distinction in
`M₂`. Requiring `Nonempty I₁`, surjective `q`, and surjective `ω` guarantees
that every coarse outcome and every coarse intervention in `M₂` is genuinely
realized by the lower model `M₁`. -/
structure SurjectiveInterventionalBridge {O₁ I₁ O₂ I₂ : Type}
    [Fintype O₁] [DecidableEq O₁] [Fintype O₂] [DecidableEq O₂]
    (M₁ : CausalModel O₁ I₁) (M₂ : CausalModel O₂ I₂) (ε : Rat)
    extends InterventionalBridge M₁ M₂ ε where
  /-- Witness that the lower model has at least one intervention (blocks vacuous bridges). -/
  nonemptyInt : Nonempty I₁
  /-- Every coarse outcome in `O₂` is hit by some fine outcome in `O₁` (blocks constant-`q` collapse). -/
  qSurjective : Function.Surjective q
  /-- Every coarse intervention in `I₂` is realized by some fine intervention in `I₁`. -/
  ωSurjective : Function.Surjective ω

/-- Composing two surjective interventional bridges preserves surjectivity and
non-emptiness while adding their L1 tolerances (`ε₁ + ε₂`). -/
def SurjectiveInterventionalBridge.comp {O₁ I₁ O₂ I₂ O₃ I₃ : Type}
    [Fintype O₁] [DecidableEq O₁] [Fintype O₂] [DecidableEq O₂] [Fintype O₃] [DecidableEq O₃]
    {M₁ : CausalModel O₁ I₁} {M₂ : CausalModel O₂ I₂} {M₃ : CausalModel O₃ I₃}
    {ε₁ ε₂ : Rat}
    (B₁ : SurjectiveInterventionalBridge M₁ M₂ ε₁)
    (B₂ : SurjectiveInterventionalBridge M₂ M₃ ε₂) :
    SurjectiveInterventionalBridge M₁ M₃ (ε₁ + ε₂) where
  toInterventionalBridge := B₁.toInterventionalBridge.comp B₂.toInterventionalBridge
  nonemptyInt := B₁.nonemptyInt
  qSurjective := B₂.qSurjective.comp B₁.qSurjective
  ωSurjective := B₂.ωSurjective.comp B₁.ωSurjective

/-! ## 4. Nine Typed Purpose Rungs, Real Ablation, Additive `N` & Shared Carrier -/

/-- Rung 1 (Physical Disposition): witnesses a syntactic system equipped with
physical dynamics that actually exhibit non-trivial state transitions (`∃ x, step x ≠ x`).
Carries no goal, selection history, or normativity. -/
structure DispositionWitness (S : SyntacticSystem.{0}) where
  /-- Underlying physical state-transition dynamics. -/
  dynamics : PhysicalDynamics S ℤ
  /-- Witness that the system is not completely frozen (at least one state moves). -/
  hasMotion : ∃ x, dynamics.step x ≠ x

/-- Rung 2 (Causal Role) grounded in an explicit `CausalModel` ablation test:
interventions toggle `(pumpActive, acousticActive) : Bool × Bool`, and the
outcome is blood circulation (`Bool`). The heart's pumping directly drives
circulation (`act.1`), whereas its acoustic thump (`act.2`) is a side effect. -/
def cardiacCausalModel : CausalModel Bool (Bool × Bool) where
  kernel act := diracBool act.1

/-- **Rung 2 Separation: Causal Role vs. Side Effect.**
Plain English: Turning off the heart's pumping changes circulation completely
(`l1Dist = 2`), whereas silencing the heart's sound leaves circulation untouched
(`l1Dist = 0`). Interventional ablation thus separates causal function from a
correlated byproduct.
Boundary: Captures current mechanistic contribution only, not evolutionary
origin (Rung 3) or moral value (Rung 8). -/
theorem rung2_separates_causal_role_from_side_effect :
    l1Dist (cardiacCausalModel.kernel (true, true)) (cardiacCausalModel.kernel (false, true)) = 2 ∧
    l1Dist (cardiacCausalModel.kernel (true, true)) (cardiacCausalModel.kernel (true, false)) = 0 := by
  refine ⟨?_, ?_⟩
  · simp [l1Dist, cardiacCausalModel, diracBool] <;> norm_num
  · simp [l1Dist, cardiacCausalModel, diracBool]

/-- Rung 3 (Selected-Effect Function): tracks ancestral evolutionary fitness
gain, whether the trait was directly selected rather than a genetic hitchhiker,
and the current organ's token performance. -/
structure SelectedEffectWitness (Trait : Type) where
  /-- Identifier for the biological trait being evaluated. -/
  trait : Trait
  /-- Historical reproductive/survival fitness advantage in ancestral populations. -/
  ancestralFitnessGain : Rat
  /-- Proof that ancestral fitness gain was strictly positive. -/
  selectedInHistory : 0 < ancestralFitnessGain
  /-- True if selection acted directly on this trait rather than a linked bystander. -/
  directlySelectedNotHitchhiker : Bool
  /-- Present performance of a specific individual organ token (can be `0` if injured). -/
  currentTokenPerformance : Rat
  /-- Present token performance is non-negative. -/
  currentNonneg : 0 ≤ currentTokenPerformance

/-- **Rung 3 Separation: Historical Function Persists Under Damage.**
Plain English: A damaged organ whose current performance has dropped to `0`
still retains its positive ancestral selected-effect function (`ancestralFitnessGain > 0`).
This explains how biology defines "malfunction" without reducing Rung 3 to
current Rung 2 performance.
Boundary: Explains biological malfunction strictly via evolutionary history,
not conscious welfare (Rung 7) or moral rightness (Rung 8). -/
theorem rung3_damaged_organ_retains_selected_effect :
    ∃ w : SelectedEffectWitness Unit,
      0 < w.ancestralFitnessGain ∧ w.directlySelectedNotHitchhiker = true ∧
      w.currentTokenPerformance = 0 :=
  ⟨⟨(), 1 / 5, by norm_num, true, 0, le_rfl⟩, by norm_num, rfl, rfl⟩

/-- Rung 4 (Regulatory Target): models a homeostatic system with a viable band
`[viableLow, viableHigh]`, a resting fixed point inside that band, an external
disturbance `perturb` that pushes the variable outside the band, and active
feedback dynamics `step` that drive it back inside in finitely many steps. -/
structure RegulatoryTargetWitness (State : Type) where
  /-- Observable quantity being regulated (e.g., temperature or blood pH). -/
  controlledVar : State → Int
  /-- Lower boundary of the viable operating band. -/
  viableLow : Int
  /-- Upper boundary of the viable operating band. -/
  viableHigh : Int
  /-- One time-step of the system's internal dynamics. -/
  step : State → State
  /-- External disturbance applied to test regulatory resilience. -/
  perturb : State → State
  /-- Baseline undisturbed resting state. -/
  restState : State
  /-- At rest, the controlled variable lies inside the viable band. -/
  restViable : viableLow ≤ controlledVar restState ∧ controlledVar restState ≤ viableHigh
  /-- At rest, the dynamics hold the state steady. -/
  restFixed : step restState = restState
  /-- The perturbation genuinely knocks the system outside the viable band. -/
  perturbExits : controlledVar (perturb restState) < viableLow ∨
                 viableHigh < controlledVar (perturb restState)
  /-- Active recovery: after finitely many steps `k`, the system returns to the viable band. -/
  activeRecovery : ∃ k : Nat, viableLow ≤ controlledVar (step^[k] (perturb restState)) ∧
                              controlledVar (step^[k] (perturb restState)) ≤ viableHigh

/-- Passive equilibrium dynamics: whatever state the system is pushed into, it
simply stays there forever (`id`). -/
def passiveEquilibriumStep : Int → Int := id

/-- Active thermostat dynamics: nudges any positive displacement down by `1` and
any negative displacement up by `1` until it returns to `0`. -/
def activeThermostatStep (x : Int) : Int :=
  if x > 0 then x - 1 else if x < 0 then x + 1 else 0

/-- Concrete Rung 4 witness showing `activeThermostatStep` actively recovers
from a `+2` perturbation back into the viable band `[-1, 1]` in one step. -/
def activeThermostatWitness : RegulatoryTargetWitness Int where
  controlledVar := id
  viableLow := -1
  viableHigh := 1
  step := activeThermostatStep
  perturb := fun x => x + 2
  restState := 0
  restViable := by decide
  restFixed := by decide
  perturbExits := Or.inr (by decide)
  activeRecovery := ⟨1, by decide⟩

/-- **Rung 4 Separation: Passive Equilibrium vs. Active Regulation.**
Plain English: At rest (`x = 0`), a passive stone and an active thermostat look
identical (`0 = 0`). Once perturbed to `x = 2`, the thermostat actively returns
into the viable band `[-1, 1]` in `1` step, whereas passive equilibrium stays
stuck at `2` forever for every step count `k`.
Boundary: Separates cybernetic feedback from passive rest without claiming
that a thermostat is conscious (Rung 7) or has moral standing (Rung 8). -/
theorem rung4_passive_equilibrium_differs_from_active_regulation :
    passiveEquilibriumStep 0 = activeThermostatStep 0 ∧
    (∃ k, -1 ≤ activeThermostatStep^[k] 2 ∧ activeThermostatStep^[k] 2 ≤ 1) ∧
    (∀ k, passiveEquilibriumStep^[k] 2 = 2 ∧ ¬ (passiveEquilibriumStep^[k] 2 ≤ 1)) := by
  refine ⟨rfl, ⟨1, by decide⟩, fun k => ?_⟩
  have hId : passiveEquilibriumStep^[k] 2 = 2 := by
    induction k with
    | zero => rfl
    | succ n _ => simp [Function.iterate_succ_apply', passiveEquilibriumStep]
  exact ⟨hId, by omega⟩

/-- Rung 5 (Developmental Endpoint): pairs an organism's full developmental
history with both a point-in-time `snapshot` and its eventual `endpoint`. -/
structure DevelopmentalEndpointWitness (History Snapshot Endpoint : Type) where
  /-- Instantaneous observable slice of the developing system. -/
  snapshot : History → Snapshot
  /-- Eventual mature or terminal developmental outcome of that history. -/
  endpoint : History → Endpoint

/-- **Rung 5 Separation: Snapshots Underdetermine Developmental Fate.**
Plain English: Two developmental histories can present the exact same
point-in-time snapshot yet reach opposite endpoints, so developmental direction
cannot be reduced to a single static cross-section. -/
theorem rung5_same_snapshot_opposite_developmental_endpoints :
    ∃ (w : DevelopmentalEndpointWitness (Bool × Nat) Nat Bool) (h₁ h₂ : Bool × Nat),
      w.snapshot h₁ = w.snapshot h₂ ∧ w.endpoint h₁ ≠ w.endpoint h₂ :=
  ⟨⟨Prod.snd, Prod.fst⟩, (true, 0), (false, 0), rfl, by decide⟩

/-- Rung 6 (Organismic Goal): models flexible whole-organism goal pursuit
having a `primaryPath` and an alternative `detourPath`, where blocking the
primary path causes a rigid trajectory to fail while the flexible organism
switches to the detour and still reaches the goal. -/
structure OrganismicGoalWitness (Path : Type) where
  /-- Default path taken when no barrier is present. -/
  primaryPath : Path
  /-- Alternative path used when an obstacle blocks the primary route. -/
  detourPath : Path
  /-- The primary and detour paths are genuinely distinct. -/
  distinctPaths : primaryPath ≠ detourPath
  /-- Indicator of whether a path reaches the goal in an unblocked environment. -/
  reachesGoalUnblocked : Path → Bool
  /-- Indicator of whether a path reaches the goal after an obstacle is placed. -/
  reachesGoalWithObstacle : Path → Bool
  /-- Flexible recovery: primary works unblocked, fails when blocked, and detour succeeds when blocked. -/
  flexibleRecovery : reachesGoalUnblocked primaryPath = true ∧
                     reachesGoalWithObstacle primaryPath = false ∧
                     reachesGoalWithObstacle detourPath = true

/-- **Rung 6 Separation: Flexible Detour vs. Rigid Trajectory.**
Plain English: Exhibits a concrete organismic goal system where a rigid primary
trajectory fails under an obstacle while a flexible detour still achieves the
goal, separating whole-organism behavioral plasticity from fixed-route dynamics. -/
theorem rung6_rigid_trajectory_fails_obstacle_where_flexible_succeeds :
    ∃ w : OrganismicGoalWitness Bool,
      w.reachesGoalWithObstacle w.primaryPath = false ∧
      w.reachesGoalWithObstacle w.detourPath = true :=
  ⟨⟨false, true, by decide, fun _ => true, fun b => b, by decide⟩, rfl, rfl⟩

/-- Rung 7 (Conscious Welfare): separates externally visible behavior,
explicitly represented cognitive aims (`Option Aim`), and subjective felt
valence (`FeltValence`: pleasant, neutral, or aversive). -/
structure ConsciousWelfareWitness (Behavior Aim : Type) where
  /-- Outwardly observable behavioral profile. -/
  observableBehavior : Behavior
  /-- Optional cognitively represented goal or intention (`none` if none is represented). -/
  representedAim : Option Aim
  /-- First-person subjective welfare state (`FeltValence`). -/
  feltWelfare : FeltValence

/-- **Rung 7 Separation: Felt Welfare Without Represented Aim & Behavioral Twins.**
Plain English: Demonstrates two critical boundaries at Rung 7:
1. A creature can experience genuine aversive suffering (`feltWelfare = .aversive`)
   even with no cognitively represented aim (`representedAim = none`).
2. Two systems can display identical observable behavior (`1 = 1`) yet differ in
   felt welfare (`.aversive ≠ .neutral`).
Boundary: Shows why conscious welfare cannot be silently collapsed into either
explicit goal representations or outward behavior alone. -/
theorem rung7_aversive_welfare_without_represented_aim_and_behavioral_twins :
    ∃ (c₁ c₂ : ConsciousWelfareWitness Nat String),
      c₁.representedAim = none ∧
      c₁.feltWelfare = .aversive ∧
      c₁.observableBehavior = c₂.observableBehavior ∧
      c₁.feltWelfare ≠ c₂.feltWelfare :=
  ⟨⟨1, none, .aversive⟩, ⟨1, none, .neutral⟩, rfl, rfl, rfl, by decide⟩

/-- Rung 8 (Moral Obligation with Strictly Additive Normative Postulate `N`):
captures a moral allocation scenario comparing one individual claimant's welfare
against the population's aggregate welfare and a protective floor. -/
structure MoralObligationScenario where
  /-- Welfare received by the vulnerable individual claimant. -/
  claimantWelfare : Int
  /-- Summed welfare across the whole group. -/
  aggregateWelfare : Int
  /-- Minimum non-fungible floor guaranteed to the claimant under Postulate `N`. -/
  claimantFloor : Int

/-- Admissibility rule for Rung 8: always requires non-negative aggregate
welfare (`0 ≤ aggregateWelfare`), and when Normative Postulate `N` is active
(`normativePostulateN = true`), strictly ADDS the non-fungible bearer-floor
requirement `claimantFloor ≤ claimantWelfare`. Because `N` adds a conjunct
rather than replacing the baseline rule, enabling `N` can only narrow what is
permissible. -/
def MoralObligationScenario.admissible (normativePostulateN : Bool)
    (s : MoralObligationScenario) : Prop :=
  0 ≤ s.aggregateWelfare ∧ (normativePostulateN = true → s.claimantFloor ≤ s.claimantWelfare)

/-- **Monotonicity of Normative Postulate `N`.**
Plain English: Every scenario admissible with Postulate `N` turned on is
automatically admissible with `N` turned off; `N` is a strictly additive
protection floor, never a license to drop aggregate non-negativity. -/
theorem adding_N_monotonically_narrows_admissible (s : MoralObligationScenario) :
    s.admissible true → s.admissible false := by
  intro h
  exact ⟨h.1, fun hFalse => Bool.noConfusion hFalse⟩

/-- **Rung 8 Separation: Non-Fungible Bearer Floor vs. Aggregate Welfare.**
Plain English: Sacrificing one individual to `-1` (below floor `0`) in exchange
for `+100` aggregate welfare passes without Postulate `N`, yet is strictly
forbidden once Postulate `N` is active.
Boundary: Models the exact logical difference between aggregate-only ethics and
bearer-floor ethics; does not derive Postulate `N` from physics. -/
theorem rung8_normative_postulate_separates_bearer_floor_from_aggregate :
    let sacrifice : MoralObligationScenario := ⟨-1, 100, 0⟩
    ¬ sacrifice.admissible true ∧ sacrifice.admissible false := by
  dsimp only [MoralObligationScenario.admissible]
  decide

/-- Rung 9 (Ultimate Telos): summarizes an entire realized history by its total
aggregate score, how many individual bearers remain unrepaired, and its
foundational `RootSubjectStatus` (defaulting to `.openUnsettled`). -/
structure WholeHistorySummary where
  /-- Total aggregate welfare summed across the full history. -/
  totalAggregateScore : Int
  /-- Number of injured individual bearers left without restoration at history's end. -/
  unrepairedBearerCount : Nat
  /-- Foundational subject status parameterized explicitly at Rung 9. -/
  rootSubject : RootSubjectStatus := .openUnsettled
  deriving DecidableEq, Repr

/-- Aggregate-maximizing whole-history preference: prefers whichever history
achieves the higher total aggregate score, ignoring unrepaired bearers. -/
def aggregateTelosPrefers (h₁ h₂ : WholeHistorySummary) : Prop :=
  h₂.totalAggregateScore < h₁.totalAggregateScore

/-- Bearer-restorative whole-history preference: prefers whichever history leaves
strictly fewer injured bearers unrepaired. -/
def bearerRestorativeTelosPrefers (h₁ h₂ : WholeHistorySummary) : Prop :=
  h₁.unrepairedBearerCount < h₂.unrepairedBearerCount

/-- **Rung 9 Divergence: Identical Histories Ranked Oppositely by Different Teloi.**
Plain English: Given a high-aggregate history with 1 unrepaired bearer (`1000, 1`)
and a modest-aggregate history with 0 unrepaired bearers (`500, 0`), aggregate
telos prefers the first while bearer-restorative telos prefers the second, even
with `rootSubject = .openUnsettled`.
Boundary: Shows why Rung 9 evaluative criteria must be stated explicitly rather
than assumed to follow automatically from lower-rung facts. -/
theorem rung9_ultimate_telos_rankings_diverge_on_identical_histories :
    let highAggUnrepaired : WholeHistorySummary := ⟨1000, 1, .openUnsettled⟩
    let modestRepaired : WholeHistorySummary := ⟨500, 0, .openUnsettled⟩
    aggregateTelosPrefers highAggUnrepaired modestRepaired ∧
    bearerRestorativeTelosPrefers modestRepaired highAggUnrepaired := by
  dsimp only [aggregateTelosPrefers, bearerRestorativeTelosPrefers]
  decide

/-- Shared realized history carrier mounting Rungs 1, 4, 5, 7, 8, and 9 onto
ONE concrete state space, with explicit forgetful projections moving downward
through the tower (while Rung 2 causal ablation is modeled directly in
`cardiacCausalModel`). This guarantees every non-lifting theorem compares states
inside the exact same universe rather than disconnected toy types. -/
structure StratifiedHistory where
  /-- Rung 1 coordinate: baseline physical rest state. -/
  physicalRestState : Int
  /-- Rung 4 coordinate: whether active disturbance-correcting feedback is present. -/
  activeFeedback : Bool
  /-- Rung 5 coordinate: developmental endpoint reached by the history. -/
  developmentalEndpoint : Bool
  /-- Rung 7 coordinate: subjective felt valence (`FeltValence`). -/
  feltValence : FeltValence
  /-- Rung 8 coordinate: welfare of the individual claimant. -/
  claimantWelfare : Int
  /-- Rung 8/9 coordinate: total aggregate welfare. -/
  aggregateWelfare : Int
  /-- Rung 9 coordinate: count of injured bearers left unrepaired. -/
  unrepairedBearers : Nat
  /-- Layer 0 / Rung 9 coordinate: foundational subject status. -/
  rootSubject : RootSubjectStatus
  deriving DecidableEq

/-- Forgetful projection down to Rung 1: retains only `physicalRestState`. -/
def StratifiedHistory.forgetToRung1 (h : StratifiedHistory) : Int := h.physicalRestState
/-- Forgetful projection down to Rung 4: retains physical rest state and active feedback flag. -/
def StratifiedHistory.forgetToRung4 (h : StratifiedHistory) : Int × Bool := (h.physicalRestState, h.activeFeedback)
/-- Forgetful projection down to pre-experiential Rungs 1, 4, and 5 (forgetting felt valence and above). -/
def StratifiedHistory.forgetToRung7 (h : StratifiedHistory) : Int × Bool × Bool :=
  (h.physicalRestState, h.activeFeedback, h.developmentalEndpoint)
/-- Forgetful projection extracting the Rung 8 moral allocation scenario (with floor `0`). -/
def StratifiedHistory.forgetToRung8 (h : StratifiedHistory) : MoralObligationScenario :=
  ⟨h.claimantWelfare, h.aggregateWelfare, 0⟩
/-- Projection extracting the Rung 9 whole-history summary. -/
def StratifiedHistory.toRung9 (h : StratifiedHistory) : WholeHistorySummary :=
  ⟨h.aggregateWelfare, h.unrepairedBearers, h.rootSubject⟩

/-- **Non-Lifting Separations on One Shared History Carrier.**
Plain English: Proves that lower-rung equality NEVER forces higher-rung equality:
1. **Rung 1 does not lift to Rung 4:** Two histories share rest state `0`, yet
   one lacks active feedback and the other has it.
2. **Rungs 1, 4, and 5 do not lift to Rung 7:** Two histories match on physical
   rest, feedback, and developmental endpoint, yet one feels aversive and the
   other feels neutral.
3. **Rungs 1 through 8 do not lift to Rung 9 subjecthood:** Two histories match
   on every lower physical, biological, experiential, and moral field, yet one
   has `.impersonalLaw` and the other has `.personalSubject`.
Boundary: Proves structural independence between rungs; it does not deny that
real empirical laws can correlate rungs when tested via certified bridges. -/
theorem stratified_history_non_lifting_separations :
    (∃ h₁ h₂ : StratifiedHistory, h₁.forgetToRung1 = h₂.forgetToRung1 ∧ h₁.activeFeedback ≠ h₂.activeFeedback) ∧
    (∃ h₁ h₂ : StratifiedHistory, h₁.forgetToRung7 = h₂.forgetToRung7 ∧ h₁.feltValence ≠ h₂.feltValence) ∧
    (∃ h₁ h₂ : StratifiedHistory,
      h₁.forgetToRung7 = h₂.forgetToRung7 ∧
      h₁.forgetToRung8 = h₂.forgetToRung8 ∧
      h₁.rootSubject ≠ h₂.rootSubject) := by
  refine ⟨⟨⟨0, false, false, .neutral, 0, 10, 0, .openUnsettled⟩,
           ⟨0, true, false, .neutral, 0, 10, 0, .openUnsettled⟩, rfl, by decide⟩,
          ⟨⟨0, true, true, .aversive, 0, 10, 0, .openUnsettled⟩,
           ⟨0, true, true, .neutral, 0, 10, 0, .openUnsettled⟩, rfl, by decide⟩,
          ⟨⟨0, true, true, .neutral, 1, 10, 0, .impersonalLaw⟩,
           ⟨0, true, true, .neutral, 1, 10, 0, .personalSubject⟩, rfl, rfl, by decide⟩⟩

/-! ## 5. Target Repair vs. Display Override & Retained Surjective Bridge Failure -/

/-- Simple diagnostic state separating real underlying damage (`targetInjury`)
from an external status indicator (`reportedHealthy`). -/
structure DisplayVsRepairState where
  /-- Actual remaining injury count (`0` means genuinely healed). -/
  targetInjury : Nat
  /-- Outward dashboard flag claiming the system is healthy. -/
  reportedHealthy : Bool
  deriving DecidableEq, Repr

/-- **Display Override vs. Genuine Target Repair.**
Plain English: Flipping a dashboard flag from `false` to `true` makes the
outward report identical to a healed state while leaving the underlying injury
completely unchanged (`3 > 0`). Genuine repair reduces `targetInjury` to `0`. -/
theorem display_override_achieves_zero_target_repair :
    let initial : DisplayVsRepairState := ⟨3, false⟩
    let displayOverride : DisplayVsRepairState := { initial with reportedHealthy := true }
    let genuineRepair : DisplayVsRepairState := ⟨0, true⟩
    displayOverride.reportedHealthy = genuineRepair.reportedHealthy ∧
    displayOverride.targetInjury = initial.targetInjury ∧
    0 < displayOverride.targetInjury ∧
    genuineRepair.targetInjury = 0 := by
  decide

/-- Interventional causal model of passive equilibrium: stays healthy (`true`)
when unperturbed (`false`), but fails (`false`) when perturbed (`true`). -/
def passiveEquilibriumModel : CausalModel Bool Bool where
  kernel perturbed := if perturbed then diracBool false else diracBool true

/-- Interventional causal model of active regulation: remains inside its viable
band (`true`) both when unperturbed (`false`) and after perturbation (`true`). -/
def activeRegulationModel : CausalModel Bool Bool where
  kernel _ := diracBool true

/-- **Failure of the Naive Identity Bridge Under Perturbation.**
Plain English: Under the unperturbed state (`false`), passive equilibrium and
active regulation agree with `l1Dist = 0`. Once you perturb the system (`true`),
they diverge maximally (`l1Dist = 2`), so no exact identity bridge (`q = id, ω = id`)
can equate them. -/
theorem naiveEquilibriumBridge_fails_under_perturbation :
    l1Dist (pushforward id (passiveEquilibriumModel.kernel false))
           (activeRegulationModel.kernel false) = 0 ∧
    l1Dist (pushforward id (passiveEquilibriumModel.kernel true))
           (activeRegulationModel.kernel true) = 2 ∧
    ¬ ∃ B : InterventionalBridge passiveEquilibriumModel activeRegulationModel 0,
      B.q = id ∧ B.ω = id := by
  have hRest : l1Dist (pushforward id (passiveEquilibriumModel.kernel false))
      (activeRegulationModel.kernel false) = 0 := by
    simp [l1Dist, pushforward, passiveEquilibriumModel, activeRegulationModel, diracBool]
  have hPert : l1Dist (pushforward id (passiveEquilibriumModel.kernel true))
      (activeRegulationModel.kernel true) = 2 := by
    simp [l1Dist, pushforward, passiveEquilibriumModel, activeRegulationModel, diracBool] <;>
      norm_num
  refine ⟨hRest, hPert, ?_⟩
  rintro ⟨B, hq, hω⟩
  have h := B.consistent true
  rw [hq, hω] at h
  change l1Dist (pushforward id (passiveEquilibriumModel.kernel true))
    (activeRegulationModel.kernel true) ≤ 0 at h
  rw [hPert] at h
  norm_num at h

/-- **Stronger Non-Degeneracy Obstruction (Closes the Constant-`q` Loophole).**
Plain English: Even if you allow arbitrary relabelings `q` and `ω` (not just
`id`) and any error budget `ε < 2`, NO `SurjectiveInterventionalBridge` can map
`passiveEquilibriumModel` onto `activeRegulationModel`. Because `q` must hit
`false`, whichever lower outcome maps to `false` forces an L1 error of `2`
against active regulation's `diracBool true`, contradicting `ε < 2`.
Boundary: Proves that Rung 1 passive equilibrium cannot be bridged to Rung 4
active regulation without collapsing outcomes non-surjectively. -/
theorem no_surjective_bridge_passive_to_active {ε : Rat} (hε : ε < 2) :
    ¬ Nonempty (SurjectiveInterventionalBridge passiveEquilibriumModel activeRegulationModel ε) := by
  rintro ⟨B⟩
  rcases B.qSurjective false with ⟨x₀, hx₀⟩
  have hDist : ∀ b : Bool, B.q b = false →
      l1Dist (pushforward B.q (diracBool b)) (diracBool true) = 2 := by
    intro b hqb
    have hpf : (pushforward B.q (diracBool b)).prob = (diracBool false).prob := by
      funext y
      cases b <;> cases y <;> simp [pushforward, diracBool, hqb]
    unfold l1Dist
    rw [hpf]
    simp [diracBool] <;> norm_num
  cases x₀ with
  | false =>
    have h := B.consistent true
    change l1Dist (pushforward B.q (diracBool false)) (diracBool true) ≤ ε at h
    rw [hDist false hx₀] at h
    linarith
  | true =>
    have h := B.consistent false
    change l1Dist (pushforward B.q (diracBool true)) (diracBool true) ≤ ε at h
    rw [hDist true hx₀] at h
    linarith

/-! ## 6. Upward Constraints from Biology, Thermodynamics, and Attention

The separations above say that a lower description leaves a higher one open.
The theorems in this section run the other way. Each states a condition at a
lower level that the higher level cannot do without, using the dynamics already
proved in the biology, physics, and mind modules. -/

/-- **Rung 4 from below: regulation needs a feedback gain strictly between `0` and `2`.**
Plain English: Take the proportional feedback law `x ↦ x + gain * (target - x)`
and start it away from its target.
1. The trajectory converges to the target if and only if `0 < gain < 2`.
2. Inside that window it enters every band around the target, however narrow.
3. The error after `n` steps is exactly `|1 - gain| ^ n` times the initial error.
4. At gain `0` the law is the identity, which is the passive rest of Rung 1.
5. So a zero-gain system that is displaced never returns.
6. At negative gain the error grows without bound.
The regulatory target of Rung 4 is therefore not a free label on a system: the
lower-level gain decides whether the system has one. -/
theorem rung4_regulation_requires_feedback_gain_window :
    (∀ gain target initial : ℝ, initial ≠ target →
      (Filter.Tendsto
          (DDF.Biology.GeneRegulatoryNetworksAndHomeostasis.trajectory gain target initial)
          Filter.atTop (nhds target) ↔ 0 < gain ∧ gain < 2)) ∧
    (∀ gain target initial : ℝ, 0 < gain ∧ gain < 2 → ∀ ε : ℝ, 0 < ε →
      ∃ k : ℕ,
        |DDF.Biology.GeneRegulatoryNetworksAndHomeostasis.trajectory gain target initial k -
          target| < ε) ∧
    (∀ (gain target initial : ℝ) (n : ℕ),
      |DDF.Biology.GeneRegulatoryNetworksAndHomeostasis.trajectory gain target initial n -
          target| = |1 - gain| ^ n * |initial - target|) ∧
    (∀ target x : ℝ,
      DDF.Biology.GeneRegulatoryNetworksAndHomeostasis.feedback 0 target x = x) ∧
    (∀ target initial : ℝ, initial ≠ target →
      ¬ Filter.Tendsto
          (DDF.Biology.GeneRegulatoryNetworksAndHomeostasis.trajectory 0 target initial)
          Filter.atTop (nhds target)) ∧
    (∀ gain target initial : ℝ, gain < 0 → initial ≠ target →
      Filter.Tendsto
        (fun n : ℕ =>
          |DDF.Biology.GeneRegulatoryNetworksAndHomeostasis.trajectory gain target initial n -
            target|)
        Filter.atTop Filter.atTop) :=
  ⟨fun _ _ _ displaced =>
      DDF.Biology.GeneRegulatoryNetworksAndHomeostasis.attraction_iff displaced,
   fun _ target initial window ε hε =>
      ((tendsto_order.1
        (DDF.Biology.GeneRegulatoryNetworksAndHomeostasis.negative_feedback_stability
          window target initial).1).2 ε hε).exists,
   fun gain target initial n =>
      DDF.Biology.GeneRegulatoryNetworksAndHomeostasis.absolute_error gain target initial n,
   fun target x =>
      (by simp [DDF.Biology.GeneRegulatoryNetworksAndHomeostasis.feedback]),
   fun _ _ displaced stays =>
      lt_irrefl (0 : ℝ)
        ((DDF.Biology.GeneRegulatoryNetworksAndHomeostasis.attraction_iff displaced).mp stays).1,
   fun _ _ _ runaway displaced =>
      (DDF.Biology.GeneRegulatoryNetworksAndHomeostasis.positive_feedback_runaway
        runaway displaced).2⟩

/-- **Rung 5 from below: an endpoint is held exactly while shocks stay under the barrier.**
Plain English: On any developmental landscape, a history that starts on the
healthy branch stays there through visit `n` if and only if every shock before
visit `n` is no larger than the barrier at the visit where it lands. The
developmental endpoint of Rung 5 is fixed by the record of shocks against
barriers, so the landscape below constrains which endpoints a history can
reach. -/
theorem rung5_endpoint_held_iff_shocks_under_barrier
    (L : DDF.Biology.DevelopmentalMorphogenesisAndCanalization.Landscape)
    (input : ℕ → DDF.Biology.DevelopmentalMorphogenesisAndCanalization.Input)
    (start n : ℕ) :
    (∀ k ≤ n,
        DDF.Biology.DevelopmentalMorphogenesisAndCanalization.trajectory L input start
          DDF.Biology.DevelopmentalMorphogenesisAndCanalization.Branch.healthy k =
        DDF.Biology.DevelopmentalMorphogenesisAndCanalization.Branch.healthy) ↔
      ∀ k < n, |(input (start + k)).shock| ≤ L.barrier (start + k) :=
  DDF.Biology.DevelopmentalMorphogenesisAndCanalization.canalization_stability L input start n

/-- **Rung 5 from below: the snapshot separation has a canalized instance.**
Plain English: `rung5_same_snapshot_opposite_developmental_endpoints` used a
two-point toy. Here the same separation is produced by real landscape dynamics.
Two histories on the affine landscape take the same early shock and show the
same impaired snapshot at visit one. The history that then receives support of
size `3` is back on the healthy branch at visit two, and the history that
receives none stays impaired. The endpoint depends on the later input, and the
landscape says by how much. -/
theorem rung5_canalized_histories_share_snapshot_and_diverge :
    ∃ (w : DevelopmentalEndpointWitness NNReal
          DDF.Biology.DevelopmentalMorphogenesisAndCanalization.Branch
          DDF.Biology.DevelopmentalMorphogenesisAndCanalization.Branch)
      (h₁ h₂ : NNReal),
      w.snapshot h₁ = w.snapshot h₂ ∧ w.endpoint h₁ ≠ w.endpoint h₂ := by
  have early :=
    DDF.Biology.DevelopmentalMorphogenesisAndCanalization.assisted_and_unassisted_traces.1
  have late :=
    DDF.Biology.DevelopmentalMorphogenesisAndCanalization.assisted_and_unassisted_traces.2 0
  have assisted :
      DDF.Biology.DevelopmentalMorphogenesisAndCanalization.trajectory
        DDF.Biology.DevelopmentalMorphogenesisAndCanalization.affineLandscape
        (DDF.Biology.DevelopmentalMorphogenesisAndCanalization.twoVisitInput 3) 0
        DDF.Biology.DevelopmentalMorphogenesisAndCanalization.Branch.healthy 2 =
      DDF.Biology.DevelopmentalMorphogenesisAndCanalization.Branch.healthy := late.1
  have unassisted :
      DDF.Biology.DevelopmentalMorphogenesisAndCanalization.trajectory
        DDF.Biology.DevelopmentalMorphogenesisAndCanalization.affineLandscape
        (DDF.Biology.DevelopmentalMorphogenesisAndCanalization.twoVisitInput 0) 0
        DDF.Biology.DevelopmentalMorphogenesisAndCanalization.Branch.healthy 2 =
      DDF.Biology.DevelopmentalMorphogenesisAndCanalization.Branch.impaired := late.2
  refine ⟨⟨fun a =>
        DDF.Biology.DevelopmentalMorphogenesisAndCanalization.trajectory
          DDF.Biology.DevelopmentalMorphogenesisAndCanalization.affineLandscape
          (DDF.Biology.DevelopmentalMorphogenesisAndCanalization.twoVisitInput a) 0
          DDF.Biology.DevelopmentalMorphogenesisAndCanalization.Branch.healthy 1,
      fun a =>
        DDF.Biology.DevelopmentalMorphogenesisAndCanalization.trajectory
          DDF.Biology.DevelopmentalMorphogenesisAndCanalization.affineLandscape
          (DDF.Biology.DevelopmentalMorphogenesisAndCanalization.twoVisitInput a) 0
          DDF.Biology.DevelopmentalMorphogenesisAndCanalization.Branch.healthy 2⟩,
    3, 0, (early 3).trans (early 0).symm, fun same => ?_⟩
  have clash :
      DDF.Biology.DevelopmentalMorphogenesisAndCanalization.Branch.healthy =
        DDF.Biology.DevelopmentalMorphogenesisAndCanalization.Branch.impaired :=
    assisted.symm.trans (same.trans unassisted)
  cases clash

open MeasureTheory in
/-- **The thermodynamic price of regulation.**
Plain English: Suppose a system ends a window with lower internal entropy than
it began with, and the second law holds for the system together with its
reservoir. Then the entropy exported to the reservoir is at least the size of
the internal decrease, that export is strictly positive, and a strictly
positive amount of energy was dissipated over the window. Holding or restoring
an ordered state, which is what Rung 4 regulation does, is never free. -/
theorem regulation_pays_entropy_export
    (F : DDF.Physics.InformationThermodynamicsAndLife.ReservoirFlux)
    {S : ℝ → ℝ} {a b : ℝ} (ordered : S b < S a) (law : 0 ≤ F.totalChange S a b) :
    |S b - S a| ≤ F.entropyExport a b ∧ 0 < F.entropyExport a b ∧
      0 < ∫ t in a..b, F.power t := by
  have paid := (F.secondLaw_iff_export ordered.le).mp law
  exact ⟨paid, lt_of_lt_of_le (abs_pos.mpr (sub_ne_zero.mpr ordered.ne)) paid,
    F.energy_pos_of_decrease ordered law⟩

/-- **Regulation needs a live dissipative current.**
Plain English: Over a forward window, the price above cannot be paid by a
reservoir that receives nothing. At some moment in the window the dissipated
power is strictly positive. -/
theorem regulation_requires_live_dissipation
    (F : DDF.Physics.InformationThermodynamicsAndLife.ReservoirFlux)
    {S : ℝ → ℝ} {a b : ℝ} (forward : a < b) (ordered : S b < S a)
    (law : 0 ≤ F.totalChange S a b) :
    ∃ t ∈ Set.Icc a b, 0 < F.power t :=
  (F.export_pos_iff forward).mp (regulation_pays_entropy_export F ordered law).2.1

/-- **The budget price of attention.**
Plain English: Attention is modeled as a finite budget `B` split across four
channels. If the threat channel holds all but `ε` of the budget, then
exploration, relational nuance, and executive reflection share at most `ε`
between them, and the amount by which an expectation on the exploration channel
can be revised toward a new observation is at most the fraction `ε / (1 + ε)`
of the discrepancy. Flexible goal pursuit at Rung 6 and appraisal at Rung 7
draw on those three channels, so a locked budget bounds them from below the
level at which they are described. -/
theorem attention_lock_bounds_revision {B ε : ℝ}
    (a : DDF.MindAndLanguage.PredictiveMindAndAttention.Allocation
      DDF.MindAndLanguage.PredictiveMindAndAttention.Channel B)
    (lock : B - ε ≤ a.grant .threat) :
    a.grant .exploration + a.grant .relationalNuance + a.grant .executiveReflection ≤ ε ∧
    ∀ m x : ℝ,
      |DDF.MindAndLanguage.PredictiveMindAndAttention.ratioMean m x (a.grant .exploration) - m| ≤
        ε / (1 + ε) * |x - m| :=
  ⟨DDF.MindAndLanguage.PredictiveMindAndAttention.threat_lock_bounds_three a lock,
   fun m x =>
     DDF.MindAndLanguage.PredictiveMindAndAttention.Allocation.revision_bound a
       (show DDF.MindAndLanguage.PredictiveMindAndAttention.Channel.exploration ≠
          DDF.MindAndLanguage.PredictiveMindAndAttention.Channel.threat by decide)
       lock m x⟩

/-- **Upward constraints, collected.**
Plain English: One statement for downstream use. The gain window decides
whether a displaced proportional controller regulates, canalized dynamics
realize the Rung 5 snapshot separation, any entropy-lowering regulation exports
at least as much entropy as it removes, and a locked attention budget caps the
three remaining channels. -/
theorem canonicalPurposeTower_upward_constraints_verified :
    (∀ gain target initial : ℝ, initial ≠ target →
      (Filter.Tendsto
          (DDF.Biology.GeneRegulatoryNetworksAndHomeostasis.trajectory gain target initial)
          Filter.atTop (nhds target) ↔ 0 < gain ∧ gain < 2)) ∧
    (∃ (w : DevelopmentalEndpointWitness NNReal
          DDF.Biology.DevelopmentalMorphogenesisAndCanalization.Branch
          DDF.Biology.DevelopmentalMorphogenesisAndCanalization.Branch)
      (h₁ h₂ : NNReal),
      w.snapshot h₁ = w.snapshot h₂ ∧ w.endpoint h₁ ≠ w.endpoint h₂) ∧
    (∀ (F : DDF.Physics.InformationThermodynamicsAndLife.ReservoirFlux)
        (S : ℝ → ℝ) (a b : ℝ), S b < S a → 0 ≤ F.totalChange S a b →
      |S b - S a| ≤ F.entropyExport a b ∧ 0 < F.entropyExport a b) ∧
    (∀ (B ε : ℝ)
        (a : DDF.MindAndLanguage.PredictiveMindAndAttention.Allocation
          DDF.MindAndLanguage.PredictiveMindAndAttention.Channel B),
      B - ε ≤ a.grant .threat →
      a.grant .exploration + a.grant .relationalNuance + a.grant .executiveReflection ≤ ε) :=
  ⟨rung4_regulation_requires_feedback_gain_window.1,
   rung5_canalized_histories_share_snapshot_and_diverge,
   fun F _ _ _ ordered law =>
     ⟨(regulation_pays_entropy_export F ordered law).1,
      (regulation_pays_entropy_export F ordered law).2.1⟩,
   fun _ _ a lock => (attention_lock_bounds_revision a lock).1⟩

/-! ## 7. Master Purpose Tower Verification Theorem -/

/-- Master verification bundle for the separation half of the tower: 11 spine
nodes, Layer 0 representation invariance on the physical probability ratio,
quantum no-cloning, Rung 2 cardiac ablation, Rung 4 passive vs. active
divergence, Rung 8 monotone narrowing under Postulate `N`, impossibility of any
surjective passive-to-active bridge at tolerance `1/2`, and exact rest (`0`)
vs. perturbation (`2`) L1 distances. The upward half is collected in
`canonicalPurposeTower_upward_constraints_verified`. -/
theorem canonicalPurposeTower_master_verified :
    allCanonicalNodes.length = 11 ∧
    (∀ (M : Layer0GroundingModel Bool (Fin 3) Bool Bool) (s₂ : RootSubjectStatus),
      (M.reground finiteHierarchy s₂).physProb true / M.physProb true = 1) ∧
    (∀ blank : Qubit, ¬ ∃ L : Ket (Fin 2 × Fin 2) →ₗ[ℂ] Ket (Fin 2 × Fin 2),
      L (tensor ketZero blank) = tensor ketZero ketZero ∧
      L (tensor ketOne blank) = tensor ketOne ketOne ∧
      L (tensor ketPlus blank) = tensor ketPlus ketPlus) ∧
    (l1Dist (cardiacCausalModel.kernel (true, true)) (cardiacCausalModel.kernel (false, true)) = 2 ∧
     l1Dist (cardiacCausalModel.kernel (true, true)) (cardiacCausalModel.kernel (true, false)) = 0) ∧
    (passiveEquilibriumStep 0 = activeThermostatStep 0 ∧
     ∀ k, passiveEquilibriumStep^[k] 2 = 2 ∧ ¬ (passiveEquilibriumStep^[k] 2 ≤ 1)) ∧
    (∀ s : MoralObligationScenario, s.admissible true → s.admissible false) ∧
    (¬ Nonempty (SurjectiveInterventionalBridge passiveEquilibriumModel activeRegulationModel (1 / 2))) ∧
    l1Dist (pushforward id (passiveEquilibriumModel.kernel false)) (activeRegulationModel.kernel false) = 0 ∧
    l1Dist (pushforward id (passiveEquilibriumModel.kernel true)) (activeRegulationModel.kernel true) = 2 :=
  ⟨allCanonicalNodes_length,
   fun M s₂ => (layer0_non_competition_invariance M finiteHierarchy s₂).2.2 true,
   informational_quantum_substrate_verified.1,
   rung2_separates_causal_role_from_side_effect,
   ⟨rung4_passive_equilibrium_differs_from_active_regulation.1,
    rung4_passive_equilibrium_differs_from_active_regulation.2.2⟩,
   adding_N_monotonically_narrows_admissible,
   no_surjective_bridge_passive_to_active (by norm_num),
   naiveEquilibriumBridge_fails_under_perturbation.1,
   naiveEquilibriumBridge_fails_under_perturbation.2.1⟩

end DDF.Reality.CanonicalPurposeTower
