import Mathlib.Tactic
import Mathlib.CategoryTheory.Functor.FullyFaithful
import DDF.Foundations.InformationAndCoding
import DDF.Physics.ThermodynamicsEntropyAndArrowOfTime
import DDF.FrontierDiscovery.HallMarriageNonFungibleAllocationBoundary

/-!
# Five-Rung Information Escalation Ladder Without Category Collapse

This module formalizes strict mathematical separation countermodels across five
progressively richer notions of information:

1. **Rung 1 (Shannon symbol statistics):** input, output, and joint probability laws,
   Shannon entropies in bits, and mutual information `I(X; Y)`.
2. **Rung 2 (Physical thermodynamic embodiment):** logical reversibility versus
   irreversible 2-to-1 erasure and the isothermal Landauer heat dissipation floor.
3. **Rung 3 (Biological viability-relative semantic information):** Kolchinsky-Wolpert
   viability drop under marginal-preserving scrambling of environment-sensor correlations.
4. **Rung 4 (Propositional truth accuracy and semantic profile):** agreement mass between
   internal representations and actual world states under asymmetric survival payoffs.
5. **Rung 5 (Non-fungible personal continuity and bearer redress):** single-use bearer
   matching and exclusive-identity allocation under faithful duplication of Rungs 1-4.

For every adjacent step, and consequently for every strict pair of rungs `r < s` among
all five rungs (all ten strict pairs), we construct explicit finite witnesses agreeing
identically on all lower rungs while separating strictly on the higher rung. We combine
these witnesses into a unified process-category hierarchy proving that for every strict
pair `r < s`, the canonical collapse functor `collapseFunctor r s` is not faithful, no
functor respecting its rung-`r` identifications and no post-composition recovers
faithfulness, and no reconstruction functor inverts the collapse even up to natural
isomorphism.

## Scope and Boundary Notes

- **Discrete finite models:** All Shannon entropies, mutual informations, and physical
  state transitions are formalized over finite alphabets (`Bool`, `Bool × Bool`,
  `(Bool × Bool) × Bool`), using base-2 Shannon entropy from
  `DDF.Foundations.InformationAndCoding`.
- **Thermodynamic boundary (Rung 1 vs Rung 2):** The Landauer dissipation floor is derived
  from the ideal isothermal bath entropy balance `0 ≤ (kB * log 2) * (H_after - H_before) + Q / T`
  for deterministic transitions on finite microstate distributions. Non-isothermal protocols
  and non-degenerate logical energy levels lie outside this idealized balance.
- **Viability boundary (Rung 1 & Rung 2 vs Rung 3):** Viability-relative semantic
  information is measured by the Kolchinsky-Wolpert marginal-preserving scrambling
  intervention `j ↦ firstMarginal j × secondMarginal j`. Continuous-time metabolic
  dynamics and partial scrambling paths are not required for the separation countermodel.
- **Truth versus viability boundary (Rung 3 vs Rung 4):** Divergence between biological
  viability and propositional truth accuracy is proved both parametrically in the
  asymmetric-cost regime `(1 - p) * c_fa < p * c_miss` (for `p < 1/2`) and globally over
  all four deterministic binary cue policies, alongside an exact equal-viability collision
  with distinct truth accuracies.
- **Non-fungibility boundary (Rung 4 vs Rung 5):** Bearer redress and exclusive-identity
  matching link directly to `DDF.FrontierDiscovery.HallMarriageNonFungibleAllocationBoundary`
  (`UnitRedress`, `unit_redress_iff`, and `no_cloning`). The countermodel isolates
  numerical identity of the bearer independently of any qualitative or propositional
  difference.
- **Categorical boundary (Master Theorem):** Faithfulness and natural-isomorphism
  non-recovery are proved in the process categories `RungCategory r` whose morphisms from
  input to output interfaces are the cumulative rung-`r` observables instantiated directly
  by the four concrete separation witnesses. The obstructions apply to the canonical
  observable-forgetting collapse functors `collapseFunctor r s`, all functors respecting
  their rung-`r` identifications, all post-compositions, and all candidate reconstruction
  functors, rather than to arbitrary structure-ignoring set maps between observable types.
-/

namespace DDF.FrontierDiscovery.InformationEscalationLadderSeparation

open Finset
open scoped BigOperators
open DDF.Foundations.InformationAndCoding
open DDF.FrontierDiscovery.HallMarriageNonFungibleAllocationBoundary

/-! ## Computable Finite Operations and Rung Index -/

/-- The five strictly ordered rungs of the information escalation ladder. -/
inductive Rung : Type where
  | shannon
  | physical
  | viability
  | semantic
  | personal
  deriving DecidableEq

/-- Numerical rank of each rung from `1` (Shannon statistics) to `5` (non-fungible bearer). -/
def Rung.rank : Rung → ℕ
  | .shannon   => 1
  | .physical  => 2
  | .viability => 3
  | .semantic  => 4
  | .personal  => 5

/-- Logically reversible CNOT gate on `(visible, scratch)`: preserves the visible symbol
and toggles the internal scratch bit conditioned on the visible symbol. -/
def opReversible (s : Bool × Bool) : Bool × Bool := (s.1, xor s.1 s.2)

/-- Logically irreversible 2-to-1 reset on the scratch bit: preserves the visible symbol
identically while collapsing both scratch values to `false`. -/
def opReset (s : Bool × Bool) : Bool × Bool := (s.1, false)

/-- Symmetric 2-to-1 reset collapsing the scratch bit to `true` while preserving the visible
symbol identically. -/
def opResetTrue (s : Bool × Bool) : Bool × Bool := (s.1, true)

/-- Logically reversible CNOT measurement coupling a sensor bit to the viability-critical
environmental feature `e.1`. -/
def physMeasureViable (z : (Bool × Bool) × Bool) : (Bool × Bool) × Bool :=
  (z.1, xor z.2 z.1.1)

/-- Logically reversible CNOT measurement coupling a sensor bit to the viability-irrelevant
nuisance feature `e.2`. -/
def physMeasureNuisance (z : (Bool × Bool) × Bool) : (Bool × Bool) × Bool :=
  (z.1, xor z.2 z.1.2)

/-- Constant internal signaling policy always emitting `b`. -/
def constPolicy (b : Bool) : Bool → Bool := fun _ ↦ b

/-- Bayes-optimal truth-maximizing policy in the rare-predator regime: always reports safe. -/
def policyAlwaysSafe : Bool → Bool := constPolicy false

/-- Hyperactive false-alarm policy: always reports predator present. -/
def policyHyperactiveAlarm : Bool → Bool := constPolicy true

/-- Cue-following policy: reports the raw noisy sensory cue directly. -/
def policyFollowCue : Bool → Bool := id

/-- Cue-inverting policy: reports the negation of the raw noisy sensory cue. -/
def policyInvertCue : Bool → Bool := Bool.not

/-- Fixed four-bit propositional profile used in the canonical Rung 5 witness. -/
def defaultPropositions : Fin 4 → Bool := fun i ↦ decide (i.val % 2 = 0)

noncomputable section

/-! ## Elementary Entropy Building Blocks -/

private theorem log_two_pos : 0 < Real.log 2 :=
  Real.log_pos (by norm_num)

private theorem logb_two_four : Real.logb 2 4 = 2 := by
  have h4 : (4 : ℝ) = 2 ^ (2 : ℕ) := by norm_num
  rw [h4, Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
  norm_num

private theorem entropyTerm_zero : entropyTerm 0 = 0 := by
  simp [entropyTerm]

private theorem entropyTerm_half : entropyTerm (1 / 2) = 1 / 2 := by
  rw [entropyTerm_eq, one_div, Real.logb_inv, Real.logb_self_eq_one (by norm_num)]
  norm_num

private theorem entropyTerm_quarter : entropyTerm (1 / 4) = 1 / 2 := by
  rw [entropyTerm_eq, one_div, Real.logb_inv, logb_two_four]
  norm_num

/-!
## Section 1: Rung 1 (Shannon Statistics) != Rung 2 (Physical Thermodynamic Cost)

We construct two physical operations `opReversible` and `opReset` acting on a two-bit
`(visible, scratch)` physical register initialized uniformly (`twoBitUniform`).
Both induce the exact same visible input distribution (`fairBit`), visible output
distribution (`fairBit`), visible joint channel (`bscJoint fairBit 0`), visible symbol
entropies (`1` bit each), and visible mutual information (`1` bit). Yet `opReversible`
is bijective with Landauer dissipation floor `0`, whereas `opReset` is a 2-to-1 reset
requiring positive isothermal heat dissipation at least `kB * T * Real.log 2 > 0`.
-/

section Rung1VsRung2

/-- Pushforward of a finite probability mass function along a deterministic state map. -/
def pushforward {α : Type*} [Fintype α] [DecidableEq α]
    (f : α → α) (p : α → ℝ) (y : α) : ℝ :=
  ∑ x, if f x = y then p x else 0

theorem pushforward_isProbabilityOn {α : Type*} [Fintype α] [DecidableEq α]
    (f : α → α) {p : α → ℝ} (hp : IsProbabilityOn univ p) :
    IsProbabilityOn univ (pushforward f p) := by
  refine ⟨fun y _ ↦ sum_nonneg fun x _ ↦ ite_nonneg (hp.1 x (mem_univ x)) le_rfl, ?_⟩
  unfold pushforward
  rw [sum_comm]
  simp only [sum_ite_eq, mem_univ, ite_true]
  exact hp.2

theorem pushforward_equiv {α : Type*} [Fintype α] [DecidableEq α]
    (e : Equiv.Perm α) (p : α → ℝ) :
    pushforward e p = p ∘ e.symm := by
  funext y
  unfold pushforward
  have hcond : ∀ x : α, (if e x = y then p x else 0) = if x = e.symm y then p x else 0 := by
    intro x
    simp only [Equiv.apply_eq_iff_eq_symm_apply]
  simp only [hcond, sum_ite_eq', mem_univ, ite_true, Function.comp_apply]

theorem pushforward_involutive {α : Type*} [Fintype α] [DecidableEq α]
    {f : α → α} (hf : Function.Involutive f) (p : α → ℝ) (y : α) :
    pushforward f p y = p (f y) := by
  unfold pushforward
  have hcond : ∀ x : α, (if f x = y then p x else 0) = if x = f y then p x else 0 := by
    intro x
    have hiff : f x = y ↔ x = f y :=
      ⟨fun h ↦ by rw [← hf x, h], fun h ↦ by rw [h, hf y]⟩
    simp only [hiff]
  simp only [hcond, sum_ite_eq', mem_univ, ite_true]

/-- Any logically reversible (bijective) deterministic operation preserves physical
state-space Shannon entropy exactly. -/
theorem entropy_pushforward_bijective {α : Type*} [Fintype α] [DecidableEq α]
    {f : α → α} (hf : Function.Bijective f) (p : α → ℝ) :
    entropy univ (pushforward f p) = entropy univ p := by
  let e : Equiv.Perm α := Equiv.ofBijective f hf
  have hpush : pushforward f p = p ∘ e.symm := pushforward_equiv e p
  rw [hpush]
  exact entropy_relabel e p

/-- Ideal isothermal total entropy balance (in energy per temperature units) for a finite
physical state transition from `before` to `after` depositing heat `Q` into a bath at
temperature `T`. -/
def stateIsothermalEntropyChange {α : Type*} [Fintype α]
    (kB T Q : ℝ) (before after : α → ℝ) : ℝ :=
  (kB * Real.log 2) * (entropy univ after - entropy univ before) + Q / T

/-- On a single Boolean register, `stateIsothermalEntropyChange` coincides definitionally
with `DDF.Physics.ThermodynamicsEntropyAndArrowOfTime.isothermalEntropyChange`. -/
theorem stateIsothermalEntropyChange_bool_eq (kB T Q : ℝ) (before after : Bool → ℝ) :
    stateIsothermalEntropyChange kB T Q before after =
      DDF.Physics.ThermodynamicsEntropyAndArrowOfTime.isothermalEntropyChange
        kB T Q before after :=
  rfl

/-- Landauer heat dissipation lower bound (in energy units) for a deterministic operation `f`
acting on initial physical distribution `p` at bath temperature `T`. -/
def landauerLowerBound {α : Type*} [Fintype α] [DecidableEq α]
    (kB T : ℝ) (p : α → ℝ) (f : α → α) : ℝ :=
  kB * T * Real.log 2 * (entropy univ p - entropy univ (pushforward f p))

/-- Under isothermal second-law balance (`0 ≤ ΔS_total`), dissipated heat `Q` must meet
or exceed the Landauer lower bound. -/
theorem isothermal_second_law_iff_landauer {α : Type*} [Fintype α] [DecidableEq α]
    (kB : ℝ) {T : ℝ} (hT : 0 < T) (Q : ℝ) (p : α → ℝ) (f : α → α) :
    0 ≤ stateIsothermalEntropyChange kB T Q p (pushforward f p) ↔
      landauerLowerBound kB T p f ≤ Q := by
  unfold stateIsothermalEntropyChange landauerLowerBound
  have heq :
      kB * Real.log 2 * (entropy univ (pushforward f p) - entropy univ p) =
        -(kB * Real.log 2 * (entropy univ p - entropy univ (pushforward f p))) := by
    ring
  have hmul :
      kB * Real.log 2 * (entropy univ p - entropy univ (pushforward f p)) * T =
        kB * T * Real.log 2 * (entropy univ p - entropy univ (pushforward f p)) := by
    ring
  constructor <;> intro h
  · have h1 : kB * Real.log 2 * (entropy univ p - entropy univ (pushforward f p)) ≤ Q / T := by
      linarith [h, heq]
    have h2 := (le_div_iff₀ hT).mp h1
    linarith [h2, hmul]
  · have h1 : kB * Real.log 2 * (entropy univ p - entropy univ (pushforward f p)) * T ≤ Q := by
      linarith [h, hmul]
    have h2 : kB * Real.log 2 * (entropy univ p - entropy univ (pushforward f p)) ≤ Q / T :=
      (le_div_iff₀ hT).mpr h1
    linarith [h2, heq]

/-- Every logically reversible (bijective) operation has Landauer dissipation floor `0`. -/
theorem landauerLowerBound_bijective {α : Type*} [Fintype α] [DecidableEq α]
    (kB T : ℝ) (p : α → ℝ) {f : α → α} (hf : Function.Bijective f) :
    landauerLowerBound kB T p f = 0 := by
  unfold landauerLowerBound
  rw [entropy_pushforward_bijective hf p, sub_self, mul_zero]

/-- Uniform physical distribution on a two-bit `(visible, scratch)` register (`1/4` each). -/
def twoBitUniform : Bool × Bool → ℝ := fun _ ↦ 1 / 4

theorem twoBitUniform_isProbabilityOn : IsProbabilityOn univ twoBitUniform := by
  refine ⟨fun _ _ ↦ by norm_num [twoBitUniform], ?_⟩
  norm_num [twoBitUniform, Fintype.sum_prod_type, Fintype.sum_bool]

theorem entropy_twoBitUniform : entropy univ twoBitUniform = 2 := by
  have hcard : (univ : Finset (Bool × Bool)).card = 4 := by decide
  have hunif : twoBitUniform = uniformMass (univ : Finset (Bool × Bool)) := by
    funext _
    simp only [twoBitUniform, uniformMass, hcard]
    norm_num
  rw [hunif, entropy_uniform (univ_nonempty : (univ : Finset (Bool × Bool)).Nonempty),
      hcard, Nat.cast_ofNat]
  exact logb_two_four

theorem opReversible_involutive : Function.Involutive opReversible := by
  intro ⟨x, a⟩
  cases x <;> cases a <;> rfl

theorem opReversible_bijective : Function.Bijective opReversible :=
  ⟨fun s t h ↦ by
     have h' := congrArg opReversible h
     rwa [opReversible_involutive s, opReversible_involutive t] at h',
   fun s ↦ ⟨opReversible s, opReversible_involutive s⟩⟩

theorem opReset_two_to_one (x : Bool) :
    (univ.filter fun s : Bool × Bool ↦ opReset s = (x, false)).card = 2 := by
  cases x <;> decide

theorem opReset_not_bijective : ¬ Function.Bijective opReset := by
  intro h
  have hne : (false, false) ≠ (false, true) := by decide
  exact hne (h.1 (show opReset (false, false) = opReset (false, true) from rfl))

/-- Induced visible-symbol joint distribution `(input_visible, output_visible)` of a
physical operation `f` acting on initial two-bit state law `p`. -/
def visibleJoint (p : Bool × Bool → ℝ) (f : Bool × Bool → Bool × Bool) (xy : Bool × Bool) : ℝ :=
  ∑ s : Bool × Bool, if s.1 = xy.1 ∧ (f s).1 = xy.2 then p s else 0

theorem visibleJoint_eq_identity_channel {f : Bool × Bool → Bool × Bool}
    (hf : ∀ s, (f s).1 = s.1) :
    visibleJoint twoBitUniform f = bscJoint fairBit 0 := by
  funext ⟨x, y⟩
  cases x <;> cases y <;>
    simp [hf, visibleJoint, twoBitUniform, Fintype.sum_prod_type, Fintype.sum_bool,
      bscJoint, channelJoint, bscRow, fairBit] <;> norm_num

theorem visibleJoint_opReversible_eq_opReset :
    visibleJoint twoBitUniform opReversible = visibleJoint twoBitUniform opReset := by
  rw [visibleJoint_eq_identity_channel (f := opReversible) (fun _ ↦ rfl),
      visibleJoint_eq_identity_channel (f := opReset) (fun _ ↦ rfl)]

theorem pushforward_opReset_apply (s : Bool × Bool) :
    pushforward opReset twoBitUniform s = if s.2 = false then 1 / 2 else 0 := by
  rcases s with ⟨x, a⟩
  cases x <;> cases a <;>
    simp [pushforward, opReset, twoBitUniform, Fintype.sum_prod_type, Fintype.sum_bool] <;>
    norm_num

theorem entropy_pushforward_opReset :
    entropy univ (pushforward opReset twoBitUniform) = 1 := by
  have hpush : pushforward opReset twoBitUniform =
      fun s : Bool × Bool ↦ if s.2 = false then (1 / 2 : ℝ) else 0 :=
    funext pushforward_opReset_apply
  rw [hpush]
  unfold entropy
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, ite_true, if_neg (by decide : true ≠ false),
      entropyTerm_zero, entropyTerm_half]
  norm_num

theorem landauerLowerBound_opReset (kB T : ℝ) :
    landauerLowerBound kB T twoBitUniform opReset = kB * T * Real.log 2 := by
  unfold landauerLowerBound
  rw [entropy_twoBitUniform, entropy_pushforward_opReset]
  ring

theorem pushforward_opResetTrue_apply (s : Bool × Bool) :
    pushforward opResetTrue twoBitUniform s = if s.2 = true then 1 / 2 else 0 := by
  rcases s with ⟨x, a⟩
  cases x <;> cases a <;>
    simp [pushforward, opResetTrue, twoBitUniform, Fintype.sum_prod_type, Fintype.sum_bool] <;>
    norm_num

theorem entropy_pushforward_opResetTrue :
    entropy univ (pushforward opResetTrue twoBitUniform) = 1 := by
  have hpush : pushforward opResetTrue twoBitUniform =
      fun s : Bool × Bool ↦ if s.2 = true then (1 / 2 : ℝ) else 0 :=
    funext pushforward_opResetTrue_apply
  rw [hpush]
  unfold entropy
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, ite_true, if_neg (by decide : false ≠ true),
      entropyTerm_zero, entropyTerm_half]
  norm_num

theorem landauerLowerBound_opResetTrue (kB T : ℝ) :
    landauerLowerBound kB T twoBitUniform opResetTrue = kB * T * Real.log 2 := by
  unfold landauerLowerBound
  rw [entropy_twoBitUniform, entropy_pushforward_opResetTrue]
  ring

/-- **Rung 1 != Rung 2 Separation Theorem.**
Two physical operations (`opReversible` and `opReset`) induce identical visible Shannon
input, output, and joint probability distributions, identical symbol entropies (`1` bit),
and identical mutual information (`1` bit). Yet `opReversible` is logically reversible
with Landauer dissipation floor `0` (zero heat satisfies the isothermal second law),
whereas `opReset` is a logically irreversible 2-to-1 reset with strictly positive Landauer
dissipation floor `kB * T * Real.log 2 > 0` (zero heat violates the isothermal second law). -/
theorem same_shannon_distribution_different_physical_cost
    {kB T : ℝ} (hkB : 0 < kB) (hT : 0 < T) :
    visibleJoint twoBitUniform opReversible = visibleJoint twoBitUniform opReset ∧
    firstMarginal (visibleJoint twoBitUniform opReversible) =
      firstMarginal (visibleJoint twoBitUniform opReset) ∧
    secondMarginal (visibleJoint twoBitUniform opReversible) =
      secondMarginal (visibleJoint twoBitUniform opReset) ∧
    entropy univ (firstMarginal (visibleJoint twoBitUniform opReversible)) = 1 ∧
    entropy univ (secondMarginal (visibleJoint twoBitUniform opReversible)) = 1 ∧
    mutualInformation (visibleJoint twoBitUniform opReversible) = 1 ∧
    Function.Bijective opReversible ∧
    ¬ Function.Bijective opReset ∧
    (∀ x : Bool, (univ.filter fun s : Bool × Bool ↦ opReset s = (x, false)).card = 2) ∧
    landauerLowerBound kB T twoBitUniform opReversible = 0 ∧
    landauerLowerBound kB T twoBitUniform opReset = kB * T * Real.log 2 ∧
    0 < landauerLowerBound kB T twoBitUniform opReset ∧
    0 ≤ stateIsothermalEntropyChange kB T 0 twoBitUniform (pushforward opReversible twoBitUniform) ∧
    stateIsothermalEntropyChange kB T 0 twoBitUniform (pushforward opReset twoBitUniform) < 0 := by
  have hvis : visibleJoint twoBitUniform opReversible = bscJoint fairBit 0 :=
    visibleJoint_eq_identity_channel (fun _ ↦ rfl)
  have hLrev : landauerLowerBound kB T twoBitUniform opReversible = 0 :=
    landauerLowerBound_bijective kB T twoBitUniform opReversible_bijective
  have hLres : landauerLowerBound kB T twoBitUniform opReset = kB * T * Real.log 2 :=
    landauerLowerBound_opReset kB T
  have hpos : 0 < kB * T * Real.log 2 := mul_pos (mul_pos hkB hT) log_two_pos
  refine ⟨visibleJoint_opReversible_eq_opReset,
    congrArg firstMarginal visibleJoint_opReversible_eq_opReset,
    congrArg secondMarginal visibleJoint_opReversible_eq_opReset, ?_, ?_, ?_,
    opReversible_bijective, opReset_not_bijective, opReset_two_to_one,
    hLrev, hLres, by rw [hLres]; exact hpos, ?_, ?_⟩
  · rw [hvis, firstMarginal_bscJoint, entropy_fairBit]
  · rw [hvis, secondMarginal_fair_bscJoint, entropy_fairBit]
  · rw [hvis, mutualInformation_fair_bscJoint]
    simp [binaryEntropy]
  · exact (isothermal_second_law_iff_landauer kB hT 0 twoBitUniform opReversible).mpr hLrev.le
  · unfold stateIsothermalEntropyChange
    rw [entropy_pushforward_opReset, entropy_twoBitUniform, zero_div, add_zero]
    have hkbLog : 0 < kB * Real.log 2 := mul_pos hkB log_two_pos
    have hneg : kB * Real.log 2 * (1 - 2) = -(kB * Real.log 2) := by ring
    linarith

/-- Non-reducibility of Rung 2 to Rung 1: no function of the complete visible Shannon
statistics `(visibleJoint, H_in, H_out, I)` recovers the physical Landauer dissipation floor. -/
theorem no_shannon_readout_of_landauer_cost {kB T : ℝ} (hkB : 0 < kB) (hT : 0 < T) :
    ¬ ∃ costOf : (Bool × Bool → ℝ) → ℝ → ℝ → ℝ → ℝ,
      ∀ f : Bool × Bool → Bool × Bool,
        costOf (visibleJoint twoBitUniform f)
          (entropy univ (firstMarginal (visibleJoint twoBitUniform f)))
          (entropy univ (secondMarginal (visibleJoint twoBitUniform f)))
          (mutualInformation (visibleJoint twoBitUniform f)) =
        landauerLowerBound kB T twoBitUniform f := by
  rintro ⟨costOf, hcost⟩
  have h1 := hcost opReversible
  have h2 := hcost opReset
  rw [visibleJoint_opReversible_eq_opReset] at h1
  have heq : landauerLowerBound kB T twoBitUniform opReversible =
      landauerLowerBound kB T twoBitUniform opReset := h1.symm.trans h2
  rw [landauerLowerBound_bijective kB T twoBitUniform opReversible_bijective,
      landauerLowerBound_opReset] at heq
  have hpos : 0 < kB * T * Real.log 2 := mul_pos (mul_pos hkB hT) log_two_pos
  linarith

end Rung1VsRung2

/-!
## Section 2: Rung 1 & Rung 2 != Rung 3 (Kolchinsky-Wolpert Viability-Relative Information)

The environment state space is `Bool × Bool`, where the first coordinate `e.1` is a
viability-critical feature and the second coordinate `e.2` is a viability-irrelevant
nuisance bit. Channels `chViable` and `chNuisance` correlate identically with `e.1` and
`e.2` respectively: both have identical marginals, identical entropies, identical Shannon
mutual information (`1` bit), and identical reversible zero-Landauer physical realizations.
Under the Kolchinsky-Wolpert marginal-preserving scrambling intervention, scrambling
`chViable` drops organism viability strictly across any survival threshold `τ ∈ (1/2, 1)`
(from `1` to `1/2`), whereas scrambling `chNuisance` leaves viability completely unchanged
(`1/2 = 1/2`).
-/

section Rung1And2VsRung3

/-- Sensor channel correlating faithfully with the viability-critical coordinate `e.1`. -/
def chViable (e : Bool × Bool) (y : Bool) : ℝ := if y = e.1 then 1 else 0

/-- Sensor channel correlating identically with the viability-irrelevant nuisance bit `e.2`. -/
def chNuisance (e : Bool × Bool) (y : Bool) : ℝ := if y = e.2 then 1 else 0

theorem chViable_stochastic (e : Bool × Bool) : IsProbabilityOn univ (chViable e) :=
  (pointMass_isProbabilityOn_iff univ e.1).2 (mem_univ e.1)

theorem chNuisance_stochastic (e : Bool × Bool) : IsProbabilityOn univ (chNuisance e) :=
  (pointMass_isProbabilityOn_iff univ e.2).2 (mem_univ e.2)

/-- Joint environment-sensor probability law for `chViable`. -/
def jointViable : (Bool × Bool) × Bool → ℝ := channelJoint twoBitUniform chViable

/-- Joint environment-sensor probability law for `chNuisance`. -/
def jointNuisance : (Bool × Bool) × Bool → ℝ := channelJoint twoBitUniform chNuisance

theorem jointViable_isProbabilityOn : IsProbabilityOn univ jointViable :=
  channelJoint_isProbabilityOn twoBitUniform_isProbabilityOn chViable_stochastic

theorem jointNuisance_isProbabilityOn : IsProbabilityOn univ jointNuisance :=
  channelJoint_isProbabilityOn twoBitUniform_isProbabilityOn chNuisance_stochastic

theorem firstMarginal_channelJoint {α β : Type*} [Fintype β]
    (p : α → ℝ) {rows : α → β → ℝ} (hr : ∀ x, IsProbabilityOn univ (rows x)) :
    firstMarginal (channelJoint p rows) = p := by
  funext x
  simp [firstMarginal, channelJoint, ← Finset.mul_sum, (hr x).2]

theorem jointNuisance_eq_relabel_jointViable :
    jointNuisance = relabelJoint (Equiv.prodComm Bool Bool) (Equiv.refl Bool) jointViable := by
  funext ⟨⟨e₁, e₂⟩, y⟩
  simp [jointNuisance, jointViable, relabelJoint, channelJoint, twoBitUniform, chViable, chNuisance]

theorem secondMarginal_jointViable : secondMarginal jointViable = fairBit := by
  funext y
  cases y <;>
    simp [secondMarginal, jointViable, channelJoint, twoBitUniform, chViable, fairBit,
      Fintype.sum_prod_type, Fintype.sum_bool] <;> norm_num

theorem secondMarginal_jointNuisance : secondMarginal jointNuisance = fairBit := by
  rw [jointNuisance_eq_relabel_jointViable, secondMarginal_relabel]
  simpa using secondMarginal_jointViable

theorem entropy_jointViable : entropy univ jointViable = 2 := by
  unfold entropy jointViable channelJoint twoBitUniform chViable
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, ite_true, if_neg (by decide : true ≠ false),
      if_neg (by decide : false ≠ true), mul_one, mul_zero,
      entropyTerm_quarter, entropyTerm_zero]
  norm_num

theorem mutualInformation_jointViable : mutualInformation jointViable = 1 := by
  unfold mutualInformation conditionalEntropy
  rw [show firstMarginal jointViable = twoBitUniform from
        firstMarginal_channelJoint twoBitUniform chViable_stochastic,
      secondMarginal_jointViable, entropy_twoBitUniform, entropy_fairBit, entropy_jointViable]
  norm_num

theorem mutualInformation_jointNuisance : mutualInformation jointNuisance = 1 := by
  rw [jointNuisance_eq_relabel_jointViable, mutualInformation_relabel,
      mutualInformation_jointViable]

/-- Initial product state on `(environment, blank sensor)` with sensor initialized to `false`. -/
def initialBlankState (z : (Bool × Bool) × Bool) : ℝ :=
  twoBitUniform z.1 * if z.2 = false then 1 else 0

theorem physMeasureViable_involutive : Function.Involutive physMeasureViable := by
  intro ⟨⟨e₁, e₂⟩, y⟩
  cases e₁ <;> cases e₂ <;> cases y <;> rfl

theorem physMeasureViable_bijective : Function.Bijective physMeasureViable :=
  ⟨fun s t h ↦ by
     have h' := congrArg physMeasureViable h
     rwa [physMeasureViable_involutive s, physMeasureViable_involutive t] at h',
   fun s ↦ ⟨physMeasureViable s, physMeasureViable_involutive s⟩⟩

theorem physMeasureNuisance_involutive : Function.Involutive physMeasureNuisance := by
  intro ⟨⟨e₁, e₂⟩, y⟩
  cases e₁ <;> cases e₂ <;> cases y <;> rfl

theorem physMeasureNuisance_bijective : Function.Bijective physMeasureNuisance :=
  ⟨fun s t h ↦ by
     have h' := congrArg physMeasureNuisance h
     rwa [physMeasureNuisance_involutive s, physMeasureNuisance_involutive t] at h',
   fun s ↦ ⟨physMeasureNuisance s, physMeasureNuisance_involutive s⟩⟩

theorem pushforward_physMeasureViable :
    pushforward physMeasureViable initialBlankState = jointViable := by
  funext ⟨⟨e₁, e₂⟩, y⟩
  rw [pushforward_involutive physMeasureViable_involutive]
  cases e₁ <;> cases e₂ <;> cases y <;>
    simp [initialBlankState, physMeasureViable, jointViable, channelJoint, chViable]

theorem pushforward_physMeasureNuisance :
    pushforward physMeasureNuisance initialBlankState = jointNuisance := by
  funext ⟨⟨e₁, e₂⟩, y⟩
  rw [pushforward_involutive physMeasureNuisance_involutive]
  cases e₁ <;> cases e₂ <;> cases y <;>
    simp [initialBlankState, physMeasureNuisance, jointNuisance, channelJoint, chNuisance]

/-- Kolchinsky-Wolpert marginal-preserving scrambling intervention: replaces a joint law
by the independent product of its marginals, destroying all mutual information while
keeping both marginals unchanged. -/
def scramble {α β : Type*} [Fintype α] [Fintype β] (j : α × β → ℝ) (z : α × β) : ℝ :=
  firstMarginal j z.1 * secondMarginal j z.2

theorem scramble_isProbabilityOn {α β : Type*} [Fintype α] [Fintype β]
    {j : α × β → ℝ} (hj : IsProbabilityOn univ j) :
    IsProbabilityOn univ (scramble j) :=
  product_isProbabilityOn (firstMarginal_isProbabilityOn hj) (secondMarginal_isProbabilityOn hj)

theorem firstMarginal_scramble {α β : Type*} [Fintype α] [Fintype β]
    {j : α × β → ℝ} (hj : IsProbabilityOn univ j) :
    firstMarginal (scramble j) = firstMarginal j := by
  funext x
  simp [firstMarginal, scramble, ← Finset.mul_sum, (secondMarginal_isProbabilityOn hj).2]

theorem secondMarginal_scramble {α β : Type*} [Fintype α] [Fintype β]
    {j : α × β → ℝ} (hj : IsProbabilityOn univ j) :
    secondMarginal (scramble j) = secondMarginal j := by
  funext y
  simp [secondMarginal, scramble, ← Finset.sum_mul, (firstMarginal_isProbabilityOn hj).2]

theorem mutualInformation_scramble {α β : Type*} [Fintype α] [Fintype β]
    {j : α × β → ℝ} (hj : IsProbabilityOn univ j) :
    mutualInformation (scramble j) = 0 := by
  rw [mutualInformation_eq_zero_iff (scramble_isProbabilityOn hj)]
  intro z
  rw [firstMarginal_scramble hj, secondMarginal_scramble hj]
  rfl

/-- Organism viability payoff: survival (`1`) iff sensor-driven action `y` matches the
viability-critical bit `e.1`; completely invariant under the nuisance bit `e.2`. -/
def envSurvival (e : Bool × Bool) (y : Bool) : ℝ := if y = e.1 then 1 else 0

/-- Expected biological viability under an environment-sensor joint law `j`. -/
def expectedViability (j : (Bool × Bool) × Bool → ℝ) : ℝ :=
  ∑ z, j z * envSurvival z.1 z.2

/-- Kolchinsky-Wolpert viability-relative semantic gain: viability lost when the
environment-sensor correlation is scrambled while holding both marginals fixed. -/
def semanticViabilityGain (j : (Bool × Bool) × Bool → ℝ) : ℝ :=
  expectedViability j - expectedViability (scramble j)

theorem expectedViability_jointViable : expectedViability jointViable = 1 := by
  unfold expectedViability jointViable channelJoint twoBitUniform chViable envSurvival
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp [Fintype.sum_bool] <;> norm_num

theorem expectedViability_scramble_jointViable :
    expectedViability (scramble jointViable) = 1 / 2 := by
  unfold expectedViability scramble envSurvival
  rw [show firstMarginal jointViable = twoBitUniform from
        firstMarginal_channelJoint twoBitUniform chViable_stochastic,
      secondMarginal_jointViable]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp [Fintype.sum_bool, twoBitUniform, fairBit] <;> norm_num

theorem expectedViability_jointNuisance : expectedViability jointNuisance = 1 / 2 := by
  unfold expectedViability jointNuisance channelJoint twoBitUniform chNuisance envSurvival
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp [Fintype.sum_bool] <;> norm_num

theorem expectedViability_scramble_jointNuisance :
    expectedViability (scramble jointNuisance) = 1 / 2 := by
  unfold expectedViability scramble envSurvival
  rw [show firstMarginal jointNuisance = twoBitUniform from
        firstMarginal_channelJoint twoBitUniform chNuisance_stochastic,
      secondMarginal_jointNuisance]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp [Fintype.sum_bool, twoBitUniform, fairBit] <;> norm_num

theorem semanticViabilityGain_jointViable : semanticViabilityGain jointViable = 1 / 2 := by
  unfold semanticViabilityGain
  rw [expectedViability_jointViable, expectedViability_scramble_jointViable]
  norm_num

theorem semanticViabilityGain_jointNuisance : semanticViabilityGain jointNuisance = 0 := by
  unfold semanticViabilityGain
  rw [expectedViability_jointNuisance, expectedViability_scramble_jointNuisance]
  norm_num

/-- **Rung 1 (& Rung 2) != Rung 3 Separation Theorem (Kolchinsky-Wolpert).**
Channels `chViable` and `chNuisance` on the same state space have identical marginals
(hence identical marginal Shannon entropies), identical mutual information (`1` bit),
and reversible (`physMeasureViable_bijective`, `physMeasureNuisance_bijective`)
zero-Landauer physical realizations. Yet for every survival threshold `τ ∈ (1/2, 1)`,
scrambling `chViable` strictly drops organism viability from above `τ` (`1`) to below `τ`
(`1/2`) with semantic viability gain `1/2`, while scrambling `chNuisance` leaves viability
completely unchanged (`1/2 = 1/2`, zero semantic gain). -/
theorem same_mutual_info_opposite_viability (kB T : ℝ)
    {τ : ℝ} (hτ_lo : 1 / 2 < τ) (hτ_hi : τ < 1) :
    mutualInformation jointViable = mutualInformation jointNuisance ∧
    mutualInformation jointViable = 1 ∧
    firstMarginal jointViable = firstMarginal jointNuisance ∧
    secondMarginal jointViable = secondMarginal jointNuisance ∧
    landauerLowerBound kB T initialBlankState physMeasureViable = 0 ∧
    landauerLowerBound kB T initialBlankState physMeasureNuisance = 0 ∧
    pushforward physMeasureViable initialBlankState = jointViable ∧
    pushforward physMeasureNuisance initialBlankState = jointNuisance ∧
    mutualInformation (scramble jointViable) = 0 ∧
    mutualInformation (scramble jointNuisance) = 0 ∧
    τ < expectedViability jointViable ∧
    expectedViability (scramble jointViable) < τ ∧
    semanticViabilityGain jointViable = 1 / 2 ∧
    expectedViability (scramble jointNuisance) = expectedViability jointNuisance ∧
    semanticViabilityGain jointNuisance = 0 := by
  refine ⟨by rw [mutualInformation_jointViable, mutualInformation_jointNuisance],
    mutualInformation_jointViable,
    by rw [show firstMarginal jointViable = twoBitUniform from
             firstMarginal_channelJoint twoBitUniform chViable_stochastic,
           show firstMarginal jointNuisance = twoBitUniform from
             firstMarginal_channelJoint twoBitUniform chNuisance_stochastic],
    by rw [secondMarginal_jointViable, secondMarginal_jointNuisance],
    landauerLowerBound_bijective kB T initialBlankState physMeasureViable_bijective,
    landauerLowerBound_bijective kB T initialBlankState physMeasureNuisance_bijective,
    pushforward_physMeasureViable,
    pushforward_physMeasureNuisance,
    mutualInformation_scramble jointViable_isProbabilityOn,
    mutualInformation_scramble jointNuisance_isProbabilityOn,
    by rw [expectedViability_jointViable]; exact hτ_hi,
    by rw [expectedViability_scramble_jointViable]; exact hτ_lo,
    semanticViabilityGain_jointViable,
    by rw [expectedViability_scramble_jointNuisance, expectedViability_jointNuisance],
    semanticViabilityGain_jointNuisance⟩

/-- Non-reducibility of Rung 3 to Rungs 1-2: no function of `(H_E, H_Y, I(E;Y), landauerFloor)`
can determine either expected viability or Kolchinsky-Wolpert semantic viability gain. -/
theorem no_shannon_physical_readout_of_viability (kB T : ℝ) :
    (¬ ∃ expOf : ℝ → ℝ → ℝ → ℝ → ℝ,
      expOf (entropy univ (firstMarginal jointViable))
        (entropy univ (secondMarginal jointViable))
        (mutualInformation jointViable)
        (landauerLowerBound kB T initialBlankState physMeasureViable) =
        expectedViability jointViable ∧
      expOf (entropy univ (firstMarginal jointNuisance))
        (entropy univ (secondMarginal jointNuisance))
        (mutualInformation jointNuisance)
        (landauerLowerBound kB T initialBlankState physMeasureNuisance) =
        expectedViability jointNuisance) ∧
    (¬ ∃ viabOf : ℝ → ℝ → ℝ → ℝ → ℝ,
      viabOf (entropy univ (firstMarginal jointViable))
        (entropy univ (secondMarginal jointViable))
        (mutualInformation jointViable)
        (landauerLowerBound kB T initialBlankState physMeasureViable) =
        semanticViabilityGain jointViable ∧
      viabOf (entropy univ (firstMarginal jointNuisance))
        (entropy univ (secondMarginal jointNuisance))
        (mutualInformation jointNuisance)
        (landauerLowerBound kB T initialBlankState physMeasureNuisance) =
        semanticViabilityGain jointNuisance) := by
  constructor
  · rintro ⟨expOf, hv, hn⟩
    rw [show firstMarginal jointViable = twoBitUniform from
          firstMarginal_channelJoint twoBitUniform chViable_stochastic,
        secondMarginal_jointViable, mutualInformation_jointViable,
        landauerLowerBound_bijective kB T initialBlankState physMeasureViable_bijective,
        expectedViability_jointViable] at hv
    rw [show firstMarginal jointNuisance = twoBitUniform from
          firstMarginal_channelJoint twoBitUniform chNuisance_stochastic,
        secondMarginal_jointNuisance, mutualInformation_jointNuisance,
        landauerLowerBound_bijective kB T initialBlankState physMeasureNuisance_bijective,
        expectedViability_jointNuisance] at hn
    have heq : (1 : ℝ) = 1 / 2 := hv.symm.trans hn
    norm_num at heq
  · rintro ⟨viabOf, hv, hn⟩
    rw [show firstMarginal jointViable = twoBitUniform from
          firstMarginal_channelJoint twoBitUniform chViable_stochastic,
        secondMarginal_jointViable, mutualInformation_jointViable,
        landauerLowerBound_bijective kB T initialBlankState physMeasureViable_bijective,
        semanticViabilityGain_jointViable] at hv
    rw [show firstMarginal jointNuisance = twoBitUniform from
          firstMarginal_channelJoint twoBitUniform chNuisance_stochastic,
        secondMarginal_jointNuisance, mutualInformation_jointNuisance,
        landauerLowerBound_bijective kB T initialBlankState physMeasureNuisance_bijective,
        semanticViabilityGain_jointNuisance] at hn
    have heq : (1 / 2 : ℝ) = 0 := hv.symm.trans hn
    norm_num at heq

end Rung1And2VsRung3

/-!
## Section 3: Rung 3 (Biological Viability) != Rung 4 (Propositional Truth Accuracy)

Under rare-predator priors (`p < 1/2`) and asymmetric survival costs (`c_miss > c_fa`),
a hyperactive false-alarm signal (`policyHyperactiveAlarm`) strictly increases short-run
biological viability over the factual truth-maximizing policy (`policyAlwaysSafe`) while
strictly decreasing factual truth accuracy (`agreementMass id`). At `(p = 1/5, ε = 1/4,
c_fa = 1/20, c_miss = 1)`, maximizing biological viability over all four deterministic
cue policies uniquely selects the global minimizer of truth accuracy, and conversely.
Moreover, at the indifference ratio `c_fa = 1/4, c_miss = 1`, both constant policies
achieve identical Rungs 1-3 observables (including identical viability `4/5`) while
having strictly different truth accuracy (`4/5` vs `1/5`).
-/

section Rung3VsRung4

/-- Binary predator prior: `p` on `true` (predator present), `1 - p` on `false` (safe). -/
def predatorPrior (p : ℝ) (w : Bool) : ℝ := if w then p else 1 - p

theorem predatorPrior_isProbabilityOn {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    IsProbabilityOn univ (predatorPrior p) := by
  refine ⟨fun w _ ↦ ?_, ?_⟩
  · cases w <;> simp [predatorPrior, hp.1, sub_nonneg.mpr hp.2]
  · rw [Fintype.sum_bool]
    simp [predatorPrior] <;> ring

/-- Joint distribution of `(world predator state, noisy binary sensory cue)` with flip error `ε`. -/
def predatorCueJoint (p ε : ℝ) : Bool × Bool → ℝ :=
  bscJoint (predatorPrior p) ε

theorem predatorCueJoint_isProbabilityOn {p ε : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) (hε : ε ∈ Set.Icc (0 : ℝ) 1) :
    IsProbabilityOn univ (predatorCueJoint p ε) :=
  bscJoint_isProbabilityOn (predatorPrior_isProbabilityOn hp) hε

/-- Joint distribution of `(world state, internal alarm representation)` induced by
signaling policy `π : Bool → Bool`. -/
def policyReportJoint (p ε : ℝ) (π : Bool → Bool) (wy : Bool × Bool) : ℝ :=
  ∑ s : Bool, if π s = wy.2 then predatorCueJoint p ε (wy.1, s) else 0

/-- Propositional truth accuracy of signaling policy `π`: exact `agreementMass` between
the internal representation and the true world state. -/
def policyTruthAccuracy (p ε : ℝ) (π : Bool → Bool) : ℝ :=
  agreementMass id (policyReportJoint p ε π)

theorem policyTruthAccuracy_eq (p ε : ℝ) (π : Bool → Bool) :
    policyTruthAccuracy p ε π =
      ∑ ws : Bool × Bool, if π ws.2 = ws.1 then predatorCueJoint p ε ws else 0 := by
  unfold policyTruthAccuracy agreementMass policyReportJoint
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  apply sum_congr rfl
  intro w _
  dsimp only
  simp only [id_eq, sum_ite_eq', mem_univ, ite_true]

/-- Asymmetric survival payoff given actual predator state `w` and internal alarm state `r`,
with false-alarm cost `c_fa` and missed-predator cost `c_miss`. -/
def predatorSurvivalPayoff (c_fa c_miss : ℝ) (w r : Bool) : ℝ :=
  if w then (if r then 1 else 1 - c_miss) else (if r then 1 - c_fa else 1)

/-- Expected biological viability of signaling policy `π`. -/
def policyViability (p ε c_fa c_miss : ℝ) (π : Bool → Bool) : ℝ :=
  ∑ ws : Bool × Bool, predatorCueJoint p ε ws * predatorSurvivalPayoff c_fa c_miss ws.1 (π ws.2)

/-- Expected biological viability evaluated directly on a `(world, report)` joint law. -/
def reportJointViability (c_fa c_miss : ℝ) (j : Bool × Bool → ℝ) : ℝ :=
  ∑ wy : Bool × Bool, j wy * predatorSurvivalPayoff c_fa c_miss wy.1 wy.2

/-- Kolchinsky-Wolpert viability-relative semantic gain of a `(world, report)` joint law. -/
def reportViabilityGain (c_fa c_miss : ℝ) (j : Bool × Bool → ℝ) : ℝ :=
  reportJointViability c_fa c_miss j - reportJointViability c_fa c_miss (scramble j)

theorem reportJointViability_policyReportJoint (p ε c_fa c_miss : ℝ) (π : Bool → Bool) :
    reportJointViability c_fa c_miss (policyReportJoint p ε π) =
      policyViability p ε c_fa c_miss π := by
  unfold reportJointViability policyViability policyReportJoint
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  apply sum_congr rfl
  intro w _
  dsimp only
  simp only [sum_mul, ite_mul, zero_mul]
  rw [sum_comm]
  simp only [sum_ite_eq, mem_univ, ite_true]

theorem policyReportJoint_const (p ε : ℝ) (b : Bool) (wy : Bool × Bool) :
    policyReportJoint p ε (constPolicy b) wy =
      predatorPrior p wy.1 * (if wy.2 = b then 1 else 0) := by
  rcases wy with ⟨w, y⟩
  unfold policyReportJoint constPolicy predatorCueJoint bscJoint channelJoint bscRow predatorPrior
  simp only [Fintype.sum_bool]
  cases w <;> cases y <;> cases b <;> simp <;> ring

theorem policyReportJoint_const_isProbabilityOn {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (ε : ℝ) (b : Bool) :
    IsProbabilityOn univ (policyReportJoint p ε (constPolicy b)) := by
  have heq : policyReportJoint p ε (constPolicy b) =
      fun wy : Bool × Bool ↦ predatorPrior p wy.1 * (if wy.2 = b then 1 else 0) :=
    funext (policyReportJoint_const p ε b)
  rw [heq]
  exact product_isProbabilityOn (predatorPrior_isProbabilityOn hp)
    ((pointMass_isProbabilityOn_iff univ b).2 (mem_univ b))

theorem firstMarginal_policyReportJoint_const (p ε : ℝ) (b : Bool) :
    firstMarginal (policyReportJoint p ε (constPolicy b)) = predatorPrior p := by
  funext w
  unfold firstMarginal
  simp only [policyReportJoint_const]
  rw [Fintype.sum_bool]
  cases b <;> simp

theorem secondMarginal_policyReportJoint_const (p ε : ℝ) (b : Bool) :
    secondMarginal (policyReportJoint p ε (constPolicy b)) = fun y ↦ if y = b then 1 else 0 := by
  funext y
  unfold secondMarginal
  simp only [policyReportJoint_const]
  rw [Fintype.sum_bool]
  by_cases hy : y = b <;> simp [predatorPrior, hy] <;> ring

theorem entropy_secondMarginal_policyReportJoint_const (p ε : ℝ) (b : Bool) :
    entropy univ (secondMarginal (policyReportJoint p ε (constPolicy b))) = 0 := by
  rw [secondMarginal_policyReportJoint_const]
  exact entropy_pointMass univ b

theorem mutualInformation_policyReportJoint_const {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (ε : ℝ) (b : Bool) :
    mutualInformation (policyReportJoint p ε (constPolicy b)) = 0 := by
  rw [mutualInformation_eq_zero_iff (policyReportJoint_const_isProbabilityOn hp ε b)]
  intro wy
  rw [policyReportJoint_const, firstMarginal_policyReportJoint_const,
      secondMarginal_policyReportJoint_const]

theorem scramble_policyReportJoint_const (p ε : ℝ) (b : Bool) :
    scramble (policyReportJoint p ε (constPolicy b)) = policyReportJoint p ε (constPolicy b) := by
  funext wy
  unfold scramble
  rw [firstMarginal_policyReportJoint_const, secondMarginal_policyReportJoint_const,
      policyReportJoint_const]

theorem reportViabilityGain_const (p ε c_fa c_miss : ℝ) (b : Bool) :
    reportViabilityGain c_fa c_miss (policyReportJoint p ε (constPolicy b)) = 0 := by
  unfold reportViabilityGain
  rw [scramble_policyReportJoint_const, sub_self]

theorem policyTruthAccuracy_alwaysSafe (p ε : ℝ) :
    policyTruthAccuracy p ε policyAlwaysSafe = 1 - p := by
  rw [policyTruthAccuracy_eq]
  unfold policyAlwaysSafe constPolicy predatorCueJoint bscJoint channelJoint bscRow predatorPrior
  rw [Fintype.sum_prod_type]
  simp [Fintype.sum_bool] <;> ring

theorem policyTruthAccuracy_hyperactiveAlarm (p ε : ℝ) :
    policyTruthAccuracy p ε policyHyperactiveAlarm = p := by
  rw [policyTruthAccuracy_eq]
  unfold policyHyperactiveAlarm constPolicy predatorCueJoint bscJoint channelJoint bscRow
    predatorPrior
  rw [Fintype.sum_prod_type]
  simp [Fintype.sum_bool] <;> ring

theorem policyTruthAccuracy_followCue (p ε : ℝ) :
    policyTruthAccuracy p ε policyFollowCue = 1 - ε := by
  rw [policyTruthAccuracy_eq]
  unfold policyFollowCue predatorCueJoint bscJoint channelJoint bscRow predatorPrior
  rw [Fintype.sum_prod_type]
  simp [Fintype.sum_bool] <;> ring

theorem policyTruthAccuracy_invertCue (p ε : ℝ) :
    policyTruthAccuracy p ε policyInvertCue = ε := by
  rw [policyTruthAccuracy_eq]
  unfold policyInvertCue predatorCueJoint bscJoint channelJoint bscRow predatorPrior
  rw [Fintype.sum_prod_type]
  simp [Fintype.sum_bool] <;> ring

theorem policyViability_alwaysSafe (p ε c_fa c_miss : ℝ) :
    policyViability p ε c_fa c_miss policyAlwaysSafe = 1 - p * c_miss := by
  unfold policyViability policyAlwaysSafe constPolicy predatorCueJoint bscJoint channelJoint
    bscRow predatorPrior predatorSurvivalPayoff
  rw [Fintype.sum_prod_type]
  simp [Fintype.sum_bool] <;> ring

theorem policyViability_hyperactiveAlarm (p ε c_fa c_miss : ℝ) :
    policyViability p ε c_fa c_miss policyHyperactiveAlarm = 1 - (1 - p) * c_fa := by
  unfold policyViability policyHyperactiveAlarm constPolicy predatorCueJoint bscJoint channelJoint
    bscRow predatorPrior predatorSurvivalPayoff
  rw [Fintype.sum_prod_type]
  simp [Fintype.sum_bool] <;> ring

theorem policyViability_followCue (p ε c_fa c_miss : ℝ) :
    policyViability p ε c_fa c_miss policyFollowCue =
      1 - p * ε * c_miss - (1 - p) * ε * c_fa := by
  unfold policyViability policyFollowCue predatorCueJoint bscJoint channelJoint bscRow
    predatorPrior predatorSurvivalPayoff
  rw [Fintype.sum_prod_type]
  simp [Fintype.sum_bool] <;> ring

theorem policyViability_invertCue (p ε c_fa c_miss : ℝ) :
    policyViability p ε c_fa c_miss policyInvertCue =
      1 - p * (1 - ε) * c_miss - (1 - p) * (1 - ε) * c_fa := by
  unfold policyViability policyInvertCue predatorCueJoint bscJoint channelJoint bscRow
    predatorPrior predatorSurvivalPayoff
  rw [Fintype.sum_prod_type]
  simp [Fintype.sum_bool] <;> ring

private theorem eq_of_bool_fun (π : Bool → Bool) :
    π = policyAlwaysSafe ∨ π = policyHyperactiveAlarm ∨
    π = policyFollowCue ∨ π = policyInvertCue := by
  cases h0 : π false <;> cases h1 : π true
  · left; funext b; cases b <;> assumption
  · right; right; left; funext b; cases b <;> assumption
  · right; right; right; funext b; cases b <;> assumption
  · right; left; funext b; cases b <;> assumption

/-- Parametric Rung 3 vs Rung 4 divergence: whenever predators are rare (`p < 1/2`) and
asymmetric costs satisfy `(1 - p) * c_fa < p * c_miss`, hyperactive false-alarm bias
strictly increases biological viability while strictly decreasing factual truth accuracy. -/
theorem hyperactive_bias_parametric_divergence {p ε c_fa c_miss : ℝ}
    (hp_lt : p < 1 / 2) (hasym : (1 - p) * c_fa < p * c_miss) :
    policyViability p ε c_fa c_miss policyAlwaysSafe <
      policyViability p ε c_fa c_miss policyHyperactiveAlarm ∧
    policyTruthAccuracy p ε policyHyperactiveAlarm <
      policyTruthAccuracy p ε policyAlwaysSafe := by
  rw [policyViability_alwaysSafe, policyViability_hyperactiveAlarm,
      policyTruthAccuracy_hyperactiveAlarm, policyTruthAccuracy_alwaysSafe]
  constructor <;> linarith

/-- **Rung 3 != Rung 4 Separation Theorem (Viability Maximization vs Truth Accuracy).**
At predator prior `p = 1/5`, cue error `ε = 1/4`, false-alarm cost `c_fa = 1/20`, and
missed-predator cost `c_miss = 1` (so `c_fa < c_miss`), maximizing biological viability
over all deterministic cue policies `π : Bool → Bool` uniquely selects
`policyHyperactiveAlarm` (viability `24/25`), which is simultaneously the unique global
minimizer of factual truth accuracy (`1/5`). Conversely, maximizing factual truth accuracy
uniquely selects `policyAlwaysSafe` (accuracy `4/5`), which is simultaneously the unique
global minimizer of biological viability (`4/5`). -/
theorem viability_maximization_diverges_from_truth_accuracy :
    (1 / 20 : ℝ) < 1 ∧
    policyViability (1 / 5) (1 / 4) (1 / 20) 1 policyAlwaysSafe <
      policyViability (1 / 5) (1 / 4) (1 / 20) 1 policyHyperactiveAlarm ∧
    policyTruthAccuracy (1 / 5) (1 / 4) policyHyperactiveAlarm <
      policyTruthAccuracy (1 / 5) (1 / 4) policyAlwaysSafe ∧
    (∀ π : Bool → Bool, π ≠ policyHyperactiveAlarm →
      policyViability (1 / 5) (1 / 4) (1 / 20) 1 π <
        policyViability (1 / 5) (1 / 4) (1 / 20) 1 policyHyperactiveAlarm) ∧
    (∀ π : Bool → Bool, π ≠ policyHyperactiveAlarm →
      policyTruthAccuracy (1 / 5) (1 / 4) policyHyperactiveAlarm <
        policyTruthAccuracy (1 / 5) (1 / 4) π) ∧
    (∀ π : Bool → Bool, π ≠ policyAlwaysSafe →
      policyTruthAccuracy (1 / 5) (1 / 4) π <
        policyTruthAccuracy (1 / 5) (1 / 4) policyAlwaysSafe) ∧
    (∀ π : Bool → Bool, π ≠ policyAlwaysSafe →
      policyViability (1 / 5) (1 / 4) (1 / 20) 1 policyAlwaysSafe <
        policyViability (1 / 5) (1 / 4) (1 / 20) 1 π) := by
  refine ⟨by norm_num, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [policyViability_alwaysSafe, policyViability_hyperactiveAlarm]; norm_num
  · rw [policyTruthAccuracy_hyperactiveAlarm, policyTruthAccuracy_alwaysSafe]; norm_num
  · intro π hne
    rcases eq_of_bool_fun π with rfl | rfl | rfl | rfl
    · rw [policyViability_alwaysSafe, policyViability_hyperactiveAlarm]; norm_num
    · exact absurd rfl hne
    · rw [policyViability_followCue, policyViability_hyperactiveAlarm]; norm_num
    · rw [policyViability_invertCue, policyViability_hyperactiveAlarm]; norm_num
  · intro π hne
    rcases eq_of_bool_fun π with rfl | rfl | rfl | rfl
    · rw [policyTruthAccuracy_hyperactiveAlarm, policyTruthAccuracy_alwaysSafe]; norm_num
    · exact absurd rfl hne
    · rw [policyTruthAccuracy_hyperactiveAlarm, policyTruthAccuracy_followCue]; norm_num
    · rw [policyTruthAccuracy_hyperactiveAlarm, policyTruthAccuracy_invertCue]; norm_num
  · intro π hne
    rcases eq_of_bool_fun π with rfl | rfl | rfl | rfl
    · exact absurd rfl hne
    · rw [policyTruthAccuracy_hyperactiveAlarm, policyTruthAccuracy_alwaysSafe]; norm_num
    · rw [policyTruthAccuracy_followCue, policyTruthAccuracy_alwaysSafe]; norm_num
    · rw [policyTruthAccuracy_invertCue, policyTruthAccuracy_alwaysSafe]; norm_num
  · intro π hne
    rcases eq_of_bool_fun π with rfl | rfl | rfl | rfl
    · exact absurd rfl hne
    · rw [policyViability_alwaysSafe, policyViability_hyperactiveAlarm]; norm_num
    · rw [policyViability_alwaysSafe, policyViability_followCue]; norm_num
    · rw [policyViability_alwaysSafe, policyViability_invertCue]; norm_num

/-- Exact Rung 3 collision separating Rung 4: at `p = 1/5, ε = 1/4, c_fa = 1/4, c_miss = 1`,
`policyAlwaysSafe` and `policyHyperactiveAlarm` agree on the input world-state marginal,
input and output Shannon entropies, mutual information (`0`), Landauer erasure cost (of the
corresponding 2-to-1 resets `opReset` and `opResetTrue`), expected viability (`4/5`), and
Kolchinsky-Wolpert semantic gain (`0`), yet disagree strictly on propositional truth
accuracy (`4/5` vs `1/5`). -/
theorem same_viability_different_truth_accuracy (kB T : ℝ) :
    firstMarginal (policyReportJoint (1 / 5) (1 / 4) policyAlwaysSafe) =
      firstMarginal (policyReportJoint (1 / 5) (1 / 4) policyHyperactiveAlarm) ∧
    entropy univ (secondMarginal (policyReportJoint (1 / 5) (1 / 4) policyAlwaysSafe)) = 0 ∧
    entropy univ (secondMarginal (policyReportJoint (1 / 5) (1 / 4) policyHyperactiveAlarm)) = 0 ∧
    mutualInformation (policyReportJoint (1 / 5) (1 / 4) policyAlwaysSafe) = 0 ∧
    mutualInformation (policyReportJoint (1 / 5) (1 / 4) policyHyperactiveAlarm) = 0 ∧
    landauerLowerBound kB T twoBitUniform opReset =
      landauerLowerBound kB T twoBitUniform opResetTrue ∧
    policyViability (1 / 5) (1 / 4) (1 / 4) 1 policyAlwaysSafe = 4 / 5 ∧
    policyViability (1 / 5) (1 / 4) (1 / 4) 1 policyHyperactiveAlarm = 4 / 5 ∧
    reportViabilityGain (1 / 4) 1 (policyReportJoint (1 / 5) (1 / 4) policyAlwaysSafe) = 0 ∧
    reportViabilityGain (1 / 4) 1 (policyReportJoint (1 / 5) (1 / 4) policyHyperactiveAlarm) = 0 ∧
    policyTruthAccuracy (1 / 5) (1 / 4) policyAlwaysSafe = 4 / 5 ∧
    policyTruthAccuracy (1 / 5) (1 / 4) policyHyperactiveAlarm = 1 / 5 ∧
    policyTruthAccuracy (1 / 5) (1 / 4) policyAlwaysSafe ≠
      policyTruthAccuracy (1 / 5) (1 / 4) policyHyperactiveAlarm := by
  have hp : (1 / 5 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  refine ⟨by rw [policyAlwaysSafe, policyHyperactiveAlarm,
                 firstMarginal_policyReportJoint_const, firstMarginal_policyReportJoint_const],
    entropy_secondMarginal_policyReportJoint_const (1 / 5) (1 / 4) false,
    entropy_secondMarginal_policyReportJoint_const (1 / 5) (1 / 4) true,
    mutualInformation_policyReportJoint_const hp (1 / 4) false,
    mutualInformation_policyReportJoint_const hp (1 / 4) true,
    by rw [landauerLowerBound_opReset, landauerLowerBound_opResetTrue],
    by rw [policyViability_alwaysSafe]; norm_num,
    by rw [policyViability_hyperactiveAlarm]; norm_num,
    reportViabilityGain_const (1 / 5) (1 / 4) (1 / 4) 1 false,
    reportViabilityGain_const (1 / 5) (1 / 4) (1 / 4) 1 true,
    by rw [policyTruthAccuracy_alwaysSafe]; norm_num,
    policyTruthAccuracy_hyperactiveAlarm (1 / 5) (1 / 4),
    by rw [policyTruthAccuracy_alwaysSafe, policyTruthAccuracy_hyperactiveAlarm]; norm_num⟩

/-- Non-reducibility of Rung 4 to Rungs 1-3: no function of `(H_W, H_R, I(W;R), viability,
viabilityGain)` can recover propositional truth accuracy. -/
theorem no_viability_readout_of_truth_accuracy :
    ¬ ∃ truthOf : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ,
      ∀ π : Bool → Bool,
        truthOf (entropy univ (firstMarginal (policyReportJoint (1 / 5) (1 / 4) π)))
          (entropy univ (secondMarginal (policyReportJoint (1 / 5) (1 / 4) π)))
          (mutualInformation (policyReportJoint (1 / 5) (1 / 4) π))
          (policyViability (1 / 5) (1 / 4) (1 / 4) 1 π)
          (reportViabilityGain (1 / 4) 1 (policyReportJoint (1 / 5) (1 / 4) π)) =
        policyTruthAccuracy (1 / 5) (1 / 4) π := by
  rintro ⟨truthOf, htruth⟩
  obtain ⟨hfm, hhs, hha, his, hia, _, hvs, hva, hgs, hga, _, _, hne⟩ :=
    same_viability_different_truth_accuracy 1 1
  have h1 := htruth policyAlwaysSafe
  have h2 := htruth policyHyperactiveAlarm
  rw [hfm, hhs, his, hvs, hgs] at h1
  rw [hha, hia, hva, hga] at h2
  exact hne (h1.symm.trans h2)

end Rung3VsRung4

/-!
## Section 4: Rung 4 (Semantic Bitstring / Truthful Copy) != Rung 5 (Non-Fungible Bearer)

We construct an agent record bundling complete Rungs 1-4 observables (Shannon channel,
reversible physical implementation, biological viability, and propositional truth profile)
together with a Rung 5 non-fungible bearer identity. Duplicating the profile onto a fresh
bearer preserves 100% of Rung 1, Rung 2, Rung 3, and Rung 4 data, yet fails both
single-claim bearer redress (`UnitRedress`, via `unit_redress_iff`) and exclusive-identity
matching (via `HallMarriageNonFungibleAllocationBoundary.no_cloning`).
-/

section Rung4VsRung5

/-- Complete finite agent profile spanning Rungs 1 through 5. -/
structure PersonalAgent where
  channelLaw : Bool × Bool → ℝ
  physicalOp : Bool × Bool → Bool × Bool
  viabilityPayoff : Bool × Bool → ℝ
  propositions : Fin 4 → Bool
  bearer : Bool

def PersonalAgent.inputEntropy (a : PersonalAgent) : ℝ :=
  entropy univ (firstMarginal a.channelLaw)

def PersonalAgent.outputEntropy (a : PersonalAgent) : ℝ :=
  entropy univ (secondMarginal a.channelLaw)

def PersonalAgent.mutualInfo (a : PersonalAgent) : ℝ :=
  mutualInformation a.channelLaw

def PersonalAgent.physicalCost (kB T : ℝ) (a : PersonalAgent) : ℝ :=
  landauerLowerBound kB T twoBitUniform a.physicalOp

def PersonalAgent.viability (a : PersonalAgent) : ℝ :=
  ∑ z : Bool × Bool, a.channelLaw z * a.viabilityPayoff z

def PersonalAgent.viabilityGain (a : PersonalAgent) : ℝ :=
  a.viability - ∑ z : Bool × Bool, scramble a.channelLaw z * a.viabilityPayoff z

def PersonalAgent.truthAccuracy (a : PersonalAgent) : ℝ :=
  agreementMass id a.channelLaw

/-- Original personal bearer (`false`) with noiseless truth channel (`bscJoint fairBit 0`),
reversible physical implementation (`opReversible`), maximal biological viability (`1`),
and propositional profile `props`. -/
def originalAgent (props : Fin 4 → Bool) : PersonalAgent where
  channelLaw := bscJoint fairBit 0
  physicalOp := opReversible
  viabilityPayoff := fun z ↦ if z.2 = z.1 then 1 else 0
  propositions := props
  bearer := false

/-- Faithful semantic duplicate transferred onto a distinct fresh bearer (`!a.bearer`),
preserving 100% of Rungs 1 through 4. -/
def duplicateToFreshBearer (a : PersonalAgent) : PersonalAgent :=
  { a with bearer := !a.bearer }

theorem originalAgent_inputEntropy (props : Fin 4 → Bool) :
    (originalAgent props).inputEntropy = 1 := by
  unfold PersonalAgent.inputEntropy originalAgent
  dsimp only
  rw [firstMarginal_bscJoint, entropy_fairBit]

theorem originalAgent_outputEntropy (props : Fin 4 → Bool) :
    (originalAgent props).outputEntropy = 1 := by
  unfold PersonalAgent.outputEntropy originalAgent
  dsimp only
  rw [secondMarginal_fair_bscJoint, entropy_fairBit]

theorem originalAgent_mutualInfo (props : Fin 4 → Bool) :
    (originalAgent props).mutualInfo = 1 := by
  unfold PersonalAgent.mutualInfo originalAgent
  dsimp only
  rw [mutualInformation_fair_bscJoint]
  simp [binaryEntropy]

theorem originalAgent_physicalCost (kB T : ℝ) (props : Fin 4 → Bool) :
    (originalAgent props).physicalCost kB T = 0 :=
  landauerLowerBound_bijective kB T twoBitUniform opReversible_bijective

theorem originalAgent_viability (props : Fin 4 → Bool) :
    (originalAgent props).viability = 1 := by
  unfold PersonalAgent.viability originalAgent
  dsimp only
  rw [Fintype.sum_prod_type]
  simp [Fintype.sum_bool, bscJoint, channelJoint, bscRow, fairBit] <;> norm_num

theorem originalAgent_viabilityGain (props : Fin 4 → Bool) :
    (originalAgent props).viabilityGain = 1 / 2 := by
  unfold PersonalAgent.viabilityGain
  rw [originalAgent_viability]
  unfold originalAgent scramble
  dsimp only
  rw [firstMarginal_bscJoint, secondMarginal_fair_bscJoint, Fintype.sum_prod_type]
  simp [Fintype.sum_bool, fairBit] <;> norm_num

theorem originalAgent_truthAccuracy (props : Fin 4 → Bool) :
    (originalAgent props).truthAccuracy = 1 := by
  unfold PersonalAgent.truthAccuracy originalAgent
  dsimp only
  rw [agreementMass_fair_bscJoint]
  norm_num

/-- **Rung 4 != Rung 5 Separation Theorem (Semantic Copy vs Non-Fungible Bearer).**
Duplicating `originalAgent props` onto a fresh bearer preserves 100% of Shannon statistics
(`channelLaw`, `inputEntropy = 1`, `outputEntropy = 1`, `mutualInfo = 1`), 100% of
physical thermodynamic cost (`physicalCost = 0`), 100% of biological viability
(`viability = 1`, `viabilityGain = 1/2`), and 100% of propositional truth content
(`propositions`, `truthAccuracy = 1`). Yet the faithful copy fails non-fungible bearer
redress for the original bearer (`¬ UnitRedress orig.bearer copy.bearer`), and assigning
both the original and the copy to the unique historical identity slot violates Hall
no-cloning (`¬ Feasible (fun _ : Bool ↦ {orig.bearer})`). -/
theorem faithful_semantic_copy_fails_nonfungible_identity
    (kB T : ℝ) (props : Fin 4 → Bool) :
    let orig := originalAgent props
    let copy := duplicateToFreshBearer orig
    copy.channelLaw = orig.channelLaw ∧
    copy.inputEntropy = orig.inputEntropy ∧ orig.inputEntropy = 1 ∧
    copy.outputEntropy = orig.outputEntropy ∧ orig.outputEntropy = 1 ∧
    copy.mutualInfo = orig.mutualInfo ∧ orig.mutualInfo = 1 ∧
    copy.physicalCost kB T = orig.physicalCost kB T ∧ orig.physicalCost kB T = 0 ∧
    copy.viability = orig.viability ∧ orig.viability = 1 ∧
    copy.viabilityGain = orig.viabilityGain ∧ orig.viabilityGain = 1 / 2 ∧
    copy.propositions = orig.propositions ∧
    copy.truthAccuracy = orig.truthAccuracy ∧ orig.truthAccuracy = 1 ∧
    UnitRedress orig.bearer orig.bearer ∧
    ¬ UnitRedress orig.bearer copy.bearer ∧
    ¬ Feasible (fun _ : Bool ↦ ({orig.bearer} : Finset Bool)) := by
  dsimp only
  refine ⟨rfl, rfl, originalAgent_inputEntropy props,
    rfl, originalAgent_outputEntropy props,
    rfl, originalAgent_mutualInfo props,
    rfl, originalAgent_physicalCost kB T props,
    rfl, originalAgent_viability props,
    rfl, originalAgent_viabilityGain props,
    rfl, rfl, originalAgent_truthAccuracy props,
    (unit_redress_iff _ _).mpr rfl, ?_, ?_⟩
  · rw [unit_redress_iff]
    change ¬ true = false
    decide
  · exact no_cloning (eligible := fun _ : Bool ↦ ({(originalAgent props).bearer} : Finset Bool))
      (a := false) (b := true) (by decide) (originalAgent props).bearer
      (Finset.Subset.refl _) (Finset.Subset.refl _)

/-- Non-reducibility of Rung 5 to Rungs 1-4: no predicate depending solely on the complete
Rungs 1-4 profile `(channelLaw, physicalOp, viabilityPayoff, propositions)` can decide
non-fungible bearer redress. -/
theorem no_rungs1to4_readout_of_bearer_redress (props : Fin 4 → Bool) :
    ¬ ∃ judge : (Bool × Bool → ℝ) → (Bool × Bool → Bool × Bool) →
        (Bool × Bool → ℝ) → (Fin 4 → Bool) → Prop,
      ∀ a : PersonalAgent,
        judge a.channelLaw a.physicalOp a.viabilityPayoff a.propositions ↔
          UnitRedress (originalAgent props).bearer a.bearer := by
  rintro ⟨judge, hjudge⟩
  let orig := originalAgent props
  let copy := duplicateToFreshBearer orig
  have h1 : judge orig.channelLaw orig.physicalOp orig.viabilityPayoff orig.propositions :=
    (hjudge orig).mpr ((unit_redress_iff _ _).mpr rfl)
  have h2 : UnitRedress orig.bearer copy.bearer := (hjudge copy).mp h1
  exact (by decide : true ≠ false) ((unit_redress_iff _ _).mp h2)

end Rung4VsRung5

/-!
## Section 5: Unified Five-Rung Process Categories and Master Non-Collapse Theorem

We organize the five rungs into cumulative observable structures `Rung1Obs` through
`Rung5Obs`, package each rung as a small process category `RungCategory r` with canonical
collapse functors `collapseFunctor r s h : RungCategory s ⥤ RungCategory r` for `r ≤ s`,
and instantiate each rung directly from the four concrete separation witnesses proved in
Sections 1 through 4. This yields the Master Non-Collapse Theorem across all ten strict
rung pairs `r < s`.
-/

section FiveRungCategory

open CategoryTheory

universe v u v₁ v₂ v₃ u₁ u₂ u₃

/-- Rung 1 observable: Shannon input entropy, output entropy, and mutual information. -/
structure Rung1Obs : Type where
  inputEntropy : ℝ
  outputEntropy : ℝ
  mutualInfo : ℝ

/-- Rung 2 observable: Rung 1 plus physical Landauer dissipation floor. -/
structure Rung2Obs : Type extends Rung1Obs where
  landauerFloor : ℝ

/-- Rung 3 observable: Rung 2 plus biological expected viability and Kolchinsky-Wolpert gain. -/
structure Rung3Obs : Type extends Rung2Obs where
  viability : ℝ
  viabilityGain : ℝ

/-- Rung 4 observable: Rung 3 plus propositional truth accuracy and semantic bitstring. -/
structure Rung4Obs : Type extends Rung3Obs where
  truthAccuracy : ℝ
  propositions : Fin 4 → Bool

/-- Rung 5 observable: Rung 4 plus non-fungible bearer redress satisfaction. -/
structure Rung5Obs : Type extends Rung4Obs where
  bearerRedress : Prop

private theorem Rung1Obs.eq_of_fields {a b : Rung1Obs}
    (h1 : a.inputEntropy = b.inputEntropy)
    (h2 : a.outputEntropy = b.outputEntropy)
    (h3 : a.mutualInfo = b.mutualInfo) : a = b := by
  cases a; cases b; cases h1; cases h2; cases h3; rfl

private theorem Rung2Obs.eq_of_fields {a b : Rung2Obs}
    (h1 : a.toRung1Obs = b.toRung1Obs)
    (h2 : a.landauerFloor = b.landauerFloor) : a = b := by
  cases a; cases b; cases h1; cases h2; rfl

private theorem Rung3Obs.eq_of_fields {a b : Rung3Obs}
    (h1 : a.toRung2Obs = b.toRung2Obs)
    (h2 : a.viability = b.viability)
    (h3 : a.viabilityGain = b.viabilityGain) : a = b := by
  cases a; cases b; cases h1; cases h2; cases h3; rfl

/-- Observable type indexed by rung. -/
def RungObs : Rung → Type
  | .shannon   => Rung1Obs
  | .physical  => Rung2Obs
  | .viability => Rung3Obs
  | .semantic  => Rung4Obs
  | .personal  => Rung5Obs

/-- Canonical forgetful projection from rung `s` observables down to rung `r` observables. -/
def projectObs : (r s : Rung) → r.rank ≤ s.rank → RungObs s → RungObs r
  | .shannon,   .shannon,   _, x => x
  | .shannon,   .physical,  _, x => x.toRung1Obs
  | .shannon,   .viability, _, x => x.toRung2Obs.toRung1Obs
  | .shannon,   .semantic,  _, x => x.toRung3Obs.toRung2Obs.toRung1Obs
  | .shannon,   .personal,  _, x => x.toRung4Obs.toRung3Obs.toRung2Obs.toRung1Obs
  | .physical,  .physical,  _, x => x
  | .physical,  .viability, _, x => x.toRung2Obs
  | .physical,  .semantic,  _, x => x.toRung3Obs.toRung2Obs
  | .physical,  .personal,  _, x => x.toRung4Obs.toRung3Obs.toRung2Obs
  | .viability, .viability, _, x => x
  | .viability, .semantic,  _, x => x.toRung3Obs
  | .viability, .personal,  _, x => x.toRung4Obs.toRung3Obs
  | .semantic,  .semantic,  _, x => x
  | .semantic,  .personal,  _, x => x.toRung4Obs
  | .personal,  .personal,  _, x => x
  | .physical,  .shannon,   h, _ => absurd h (by decide)
  | .viability, .shannon,   h, _ => absurd h (by decide)
  | .viability, .physical,  h, _ => absurd h (by decide)
  | .semantic,  .shannon,   h, _ => absurd h (by decide)
  | .semantic,  .physical,  h, _ => absurd h (by decide)
  | .semantic,  .viability, h, _ => absurd h (by decide)
  | .personal,  .shannon,   h, _ => absurd h (by decide)
  | .personal,  .physical,  h, _ => absurd h (by decide)
  | .personal,  .viability, h, _ => absurd h (by decide)
  | .personal,  .semantic,  h, _ => absurd h (by decide)

/-- Objects of the process category at rung `r`: `false` denotes the source/input interface
and `true` denotes the target/output interface. -/
structure RungCategory (r : Rung) : Type where
  endpoint : Bool

/-- Morphisms in `RungCategory r`: unique identities on each endpoint and rung-`r`
informational process observables from input (`false`) to output (`true`). -/
def RungHom (r : Rung) : RungCategory r → RungCategory r → Type
  | ⟨false⟩, ⟨false⟩ => PUnit
  | ⟨true⟩,  ⟨true⟩  => PUnit
  | ⟨false⟩, ⟨true⟩  => RungObs r
  | ⟨true⟩,  ⟨false⟩ => PEmpty

def RungHom.id (r : Rung) : ∀ X : RungCategory r, RungHom r X X
  | ⟨false⟩ => PUnit.unit
  | ⟨true⟩  => PUnit.unit

def RungHom.comp {r : Rung} :
    ∀ {X Y Z : RungCategory r}, RungHom r X Y → RungHom r Y Z → RungHom r X Z
  | ⟨false⟩, ⟨false⟩, ⟨false⟩, _, _ => PUnit.unit
  | ⟨false⟩, ⟨false⟩, ⟨true⟩,  _, g => g
  | ⟨false⟩, ⟨true⟩,  ⟨true⟩,  f, _ => f
  | ⟨true⟩,  ⟨true⟩,  ⟨true⟩,  _, _ => PUnit.unit
  | ⟨false⟩, ⟨true⟩,  ⟨false⟩, _, g => PEmpty.elim g
  | ⟨true⟩,  ⟨false⟩, _,       f, _ => PEmpty.elim f
  | ⟨true⟩,  ⟨true⟩,  ⟨false⟩, _, g => PEmpty.elim g

instance (r : Rung) : CategoryTheory.Category.{0} (RungCategory r) where
  Hom := RungHom r
  id := RungHom.id r
  comp := RungHom.comp
  id_comp := by
    rintro ⟨a⟩ ⟨b⟩ f
    cases a <;> cases b
    all_goals first | rfl | exact Subsingleton.elim _ _ | exact PEmpty.elim f
  comp_id := by
    rintro ⟨a⟩ ⟨b⟩ f
    cases a <;> cases b
    all_goals first | rfl | exact Subsingleton.elim _ _ | exact PEmpty.elim f
  assoc := by
    rintro ⟨a⟩ ⟨b⟩ ⟨c⟩ ⟨d⟩ f g h
    cases a <;> cases b <;> cases c <;> cases d
    all_goals first | rfl | exact PEmpty.elim f | exact PEmpty.elim g | exact PEmpty.elim h

def RungHom.map (r s : Rung) (h : r.rank ≤ s.rank) :
    ∀ {X Y : RungCategory s}, RungHom s X Y → RungHom r ⟨X.endpoint⟩ ⟨Y.endpoint⟩
  | ⟨false⟩, ⟨false⟩, _ => PUnit.unit
  | ⟨true⟩,  ⟨true⟩,  _ => PUnit.unit
  | ⟨false⟩, ⟨true⟩,  x => projectObs r s h x
  | ⟨true⟩,  ⟨false⟩, x => PEmpty.elim x

/-- Canonical collapse functor projecting rung-`s` informational processes onto rung `r`. -/
def collapseFunctor (r s : Rung) (h : r.rank ≤ s.rank) :
    RungCategory s ⥤ RungCategory r where
  obj X := ⟨X.endpoint⟩
  map := RungHom.map r s h
  map_id := by
    rintro ⟨a⟩
    cases a <;> rfl
  map_comp := by
    rintro ⟨a⟩ ⟨b⟩ ⟨c⟩ f g
    cases a <;> cases b <;> cases c
    all_goals first | rfl | exact PEmpty.elim f | exact PEmpty.elim g

theorem collapseFunctor_map_process (r s : Rung) (h : r.rank ≤ s.rank) (x : RungObs s) :
    (collapseFunctor r s h).map (X := ⟨false⟩) (Y := ⟨true⟩) x = projectObs r s h x :=
  rfl

/-! ### Embedding the Four Concrete Countermodels into the Five-Rung Ladder -/

/-- Rung 2 observable extracted directly from a Section 1 physical operation (at `kB = 1, T = 1`). -/
def obsOfPhysicalOp (f : Bool × Bool → Bool × Bool) : Rung2Obs where
  inputEntropy  := entropy univ (firstMarginal (visibleJoint twoBitUniform f))
  outputEntropy := entropy univ (secondMarginal (visibleJoint twoBitUniform f))
  mutualInfo    := mutualInformation (visibleJoint twoBitUniform f)
  landauerFloor := landauerLowerBound 1 1 twoBitUniform f

private theorem obsOfPhysicalOp_toRung1Obs_eq :
    (obsOfPhysicalOp opReversible).toRung1Obs = (obsOfPhysicalOp opReset).toRung1Obs := by
  dsimp only [obsOfPhysicalOp]
  rw [visibleJoint_opReversible_eq_opReset]

private theorem obsOfPhysicalOp_ne :
    obsOfPhysicalOp opReversible ≠ obsOfPhysicalOp opReset := by
  intro h
  have hL : landauerLowerBound 1 1 twoBitUniform opReversible =
      landauerLowerBound 1 1 twoBitUniform opReset := congrArg Rung2Obs.landauerFloor h
  rw [landauerLowerBound_bijective 1 1 twoBitUniform opReversible_bijective,
      landauerLowerBound_opReset] at hL
  simp only [one_mul] at hL
  linarith [log_two_pos]

/-- Rung 3 observable extracted directly from a Section 2 environment-sensor joint law
and its physical measurement realization. -/
def obsOfSensorChannel (j : (Bool × Bool) × Bool → ℝ)
    (phys : (Bool × Bool) × Bool → (Bool × Bool) × Bool) : Rung3Obs where
  inputEntropy  := entropy univ (firstMarginal j)
  outputEntropy := entropy univ (secondMarginal j)
  mutualInfo    := mutualInformation j
  landauerFloor := landauerLowerBound 1 1 initialBlankState phys
  viability     := expectedViability j
  viabilityGain := semanticViabilityGain j

private theorem obsOfSensorChannel_toRung2Obs_eq :
    (obsOfSensorChannel jointViable physMeasureViable).toRung2Obs =
      (obsOfSensorChannel jointNuisance physMeasureNuisance).toRung2Obs := by
  apply Rung2Obs.eq_of_fields
  · apply Rung1Obs.eq_of_fields
    · dsimp only [obsOfSensorChannel]
      rw [show firstMarginal jointViable = twoBitUniform from
            firstMarginal_channelJoint twoBitUniform chViable_stochastic,
          show firstMarginal jointNuisance = twoBitUniform from
            firstMarginal_channelJoint twoBitUniform chNuisance_stochastic]
    · dsimp only [obsOfSensorChannel]
      rw [secondMarginal_jointViable, secondMarginal_jointNuisance]
    · dsimp only [obsOfSensorChannel]
      rw [mutualInformation_jointViable, mutualInformation_jointNuisance]
  · dsimp only [obsOfSensorChannel]
    rw [landauerLowerBound_bijective 1 1 initialBlankState physMeasureViable_bijective,
        landauerLowerBound_bijective 1 1 initialBlankState physMeasureNuisance_bijective]

private theorem obsOfSensorChannel_ne :
    obsOfSensorChannel jointViable physMeasureViable ≠
      obsOfSensorChannel jointNuisance physMeasureNuisance := by
  intro h
  have hv : expectedViability jointViable = expectedViability jointNuisance :=
    congrArg Rung3Obs.viability h
  rw [expectedViability_jointViable, expectedViability_jointNuisance] at hv
  norm_num at hv

/-- Rung 4 observable extracted directly from a Section 3 predator signaling policy
at the equal-viability point `(p = 1/5, ε = 1/4, c_fa = 1/4, c_miss = 1)`. -/
def obsOfSignalPolicy (π : Bool → Bool) (phys : Bool × Bool → Bool × Bool) : Rung4Obs where
  inputEntropy  := entropy univ (firstMarginal (policyReportJoint (1 / 5) (1 / 4) π))
  outputEntropy := entropy univ (secondMarginal (policyReportJoint (1 / 5) (1 / 4) π))
  mutualInfo    := mutualInformation (policyReportJoint (1 / 5) (1 / 4) π)
  landauerFloor := landauerLowerBound 1 1 twoBitUniform phys
  viability     := policyViability (1 / 5) (1 / 4) (1 / 4) 1 π
  viabilityGain := reportViabilityGain (1 / 4) 1 (policyReportJoint (1 / 5) (1 / 4) π)
  truthAccuracy := policyTruthAccuracy (1 / 5) (1 / 4) π
  propositions  := defaultPropositions

private theorem obsOfSignalPolicy_toRung3Obs_eq :
    (obsOfSignalPolicy policyAlwaysSafe opReset).toRung3Obs =
      (obsOfSignalPolicy policyHyperactiveAlarm opResetTrue).toRung3Obs := by
  obtain ⟨hfm, hhs, hha, his, hia, hlan, hvs, hva, hgs, hga, _, _, _⟩ :=
    same_viability_different_truth_accuracy 1 1
  apply Rung3Obs.eq_of_fields
  · apply Rung2Obs.eq_of_fields
    · apply Rung1Obs.eq_of_fields
      · dsimp only [obsOfSignalPolicy]
        rw [hfm]
      · dsimp only [obsOfSignalPolicy]
        rw [hhs, hha]
      · dsimp only [obsOfSignalPolicy]
        rw [his, hia]
    · dsimp only [obsOfSignalPolicy]
      exact hlan
  · dsimp only [obsOfSignalPolicy]
    rw [hvs, hva]
  · dsimp only [obsOfSignalPolicy]
    rw [hgs, hga]

private theorem obsOfSignalPolicy_ne :
    obsOfSignalPolicy policyAlwaysSafe opReset ≠
      obsOfSignalPolicy policyHyperactiveAlarm opResetTrue := by
  intro h
  have ht : policyTruthAccuracy (1 / 5) (1 / 4) policyAlwaysSafe =
      policyTruthAccuracy (1 / 5) (1 / 4) policyHyperactiveAlarm :=
    congrArg Rung4Obs.truthAccuracy h
  rw [policyTruthAccuracy_alwaysSafe, policyTruthAccuracy_hyperactiveAlarm] at ht
  norm_num at ht

/-- Rung 5 observable extracted directly from a Section 4 personal agent against a named
redress claimant. -/
def obsOfPersonalAgent (claimant : Bool) (a : PersonalAgent) : Rung5Obs where
  inputEntropy  := a.inputEntropy
  outputEntropy := a.outputEntropy
  mutualInfo    := a.mutualInfo
  landauerFloor := a.physicalCost 1 1
  viability     := a.viability
  viabilityGain := a.viabilityGain
  truthAccuracy := a.truthAccuracy
  propositions  := a.propositions
  bearerRedress := UnitRedress claimant a.bearer

private theorem obsOfPersonalAgent_ne (props : Fin 4 → Bool) :
    obsOfPersonalAgent false (originalAgent props) ≠
      obsOfPersonalAgent false (duplicateToFreshBearer (originalAgent props)) := by
  intro h
  have hred : UnitRedress false false = UnitRedress false true :=
    congrArg Rung5Obs.bearerRedress h
  have htrue : UnitRedress false true := Eq.mp hred ((unit_redress_iff false false).mpr rfl)
  exact (by decide : true ≠ false) ((unit_redress_iff false true).mp htrue)

/-- Universal strict separation across all ten ordered pairs `r < s` of the five-rung ladder. -/
theorem rung_obs_separation (r s : Rung) (h : r.rank < s.rank) :
    ∃ x y : RungObs s, x ≠ y ∧ projectObs r s h.le x = projectObs r s h.le y := by
  cases s with
  | shannon =>
    cases r <;> exact absurd h (by decide)
  | physical =>
    refine ⟨obsOfPhysicalOp opReversible, obsOfPhysicalOp opReset,
      obsOfPhysicalOp_ne, ?_⟩
    cases r with
    | shannon => exact obsOfPhysicalOp_toRung1Obs_eq
    | _ => exact absurd h (by decide)
  | viability =>
    refine ⟨obsOfSensorChannel jointViable physMeasureViable,
      obsOfSensorChannel jointNuisance physMeasureNuisance,
      obsOfSensorChannel_ne, ?_⟩
    cases r with
    | shannon => exact congrArg Rung2Obs.toRung1Obs obsOfSensorChannel_toRung2Obs_eq
    | physical => exact obsOfSensorChannel_toRung2Obs_eq
    | _ => exact absurd h (by decide)
  | semantic =>
    refine ⟨obsOfSignalPolicy policyAlwaysSafe opReset,
      obsOfSignalPolicy policyHyperactiveAlarm opResetTrue,
      obsOfSignalPolicy_ne, ?_⟩
    cases r with
    | shannon =>
      exact congrArg (fun u ↦ u.toRung2Obs.toRung1Obs) obsOfSignalPolicy_toRung3Obs_eq
    | physical => exact congrArg Rung3Obs.toRung2Obs obsOfSignalPolicy_toRung3Obs_eq
    | viability => exact obsOfSignalPolicy_toRung3Obs_eq
    | _ => exact absurd h (by decide)
  | personal =>
    refine ⟨obsOfPersonalAgent false (originalAgent defaultPropositions),
      obsOfPersonalAgent false (duplicateToFreshBearer (originalAgent defaultPropositions)),
      obsOfPersonalAgent_ne defaultPropositions, ?_⟩
    cases r with
    | shannon => rfl
    | physical => rfl
    | viability => rfl
    | semantic => rfl
    | personal => exact absurd h (by decide)

/-- Any functor `F` that identifies every pair of parallel morphisms already identified by
`U` cannot be faithful when `U` has a morphism collision. -/
theorem not_faithful_of_factors_through_collision
    {C : Type u₁} [CategoryTheory.Category.{v₁} C]
    {D : Type u₂} [CategoryTheory.Category.{v₂} D]
    {E : Type u₃} [CategoryTheory.Category.{v₃} E]
    (U : C ⥤ D) (F : C ⥤ E) {X Y : C} {f g : X ⟶ Y}
    (hne : f ≠ g) (hcoll : U.map f = U.map g)
    (hfactor : ∀ {A B : C} (u v : A ⟶ B), U.map u = U.map v → F.map u = F.map v) :
    ¬ F.Faithful := by
  intro hF
  exact hne (hF.map_injective (hfactor f g hcoll))

/-- A single morphism collision obstructs every proposed reconstruction functor `R`,
even up to natural isomorphism `U ⋙ R ≅ 𝟭 C`. -/
theorem no_reconstruction_of_collision
    {C : Type u₁} [CategoryTheory.Category.{v₁} C]
    {D : Type u₂} [CategoryTheory.Category.{v₂} D]
    (U : C ⥤ D) {X Y : C} {f g : X ⟶ Y}
    (hne : f ≠ g) (hcoll : U.map f = U.map g)
    (R : D ⥤ C) : ¬ Nonempty (U ⋙ R ≅ 𝟭 C) := by
  rintro ⟨e⟩
  have hU : U.Faithful := CategoryTheory.Functor.Faithful.of_comp_iso e
  exact hne (hU.map_injective hcoll)

/-- For every strict pair of rungs `r < s`, the canonical collapse functor
`collapseFunctor r s h.le` is not faithful. -/
theorem collapseFunctor_not_faithful (r s : Rung) (h : r.rank < s.rank) :
    ¬ (collapseFunctor r s h.le).Faithful := by
  obtain ⟨x, y, hne, hproj⟩ := rung_obs_separation r s h
  let f : (⟨false⟩ : RungCategory s) ⟶ ⟨true⟩ := x
  let g : (⟨false⟩ : RungCategory s) ⟶ ⟨true⟩ := y
  have hfg : f ≠ g := hne
  have hcoll : (collapseFunctor r s h.le).map f = (collapseFunctor r s h.le).map g := hproj
  exact not_faithful_of_factors_through_collision
    (collapseFunctor r s h.le) (collapseFunctor r s h.le) hfg hcoll (fun _ _ huv ↦ huv)

/-- **Master Non-Collapse Theorem: The Five-Rung Information Escalation Ladder Without
Category Collapse.**
Combines all four concrete separation countermodels with the universal categorical
non-collapse obstruction across all ten strict rung pairs `r < s`:
1. Rung 1 != Rung 2: identical Shannon distributions, zero versus positive Landauer floor.
2. Rung 1 & Rung 2 != Rung 3: identical mutual information and zero Landauer cost,
   opposite Kolchinsky-Wolpert viability response under scrambling.
3. Rung 3 != Rung 4: hyperactive false-alarm bias strictly increases biological viability
   while strictly decreasing factual truth accuracy, and equal viability fails to determine
   factual truth accuracy.
4. Rung 4 != Rung 5: faithful semantic duplication preserves 100% of Rungs 1-4 while
   failing non-fungible bearer redress and Hall exclusive-identity matching.
5. For every strict pair of rungs `r < s`, no collapse functor from `RungCategory s`
   through `RungCategory r` is faithful (neither `collapseFunctor r s h.le`, nor any
   post-composition `collapseFunctor r s h.le ⋙ G`, nor any functor respecting rung-`r`
   indistinguishability), and no reconstruction functor `R : RungCategory r ⥤ RungCategory s`
   inverts the collapse even up to natural isomorphism. -/
theorem five_rung_information_ladder_strictly_separated
    {kB T τ : ℝ} (hkB : 0 < kB) (hT : 0 < T) (hτ_lo : 1 / 2 < τ) (hτ_hi : τ < 1)
    (props : Fin 4 → Bool) :
    (visibleJoint twoBitUniform opReversible = visibleJoint twoBitUniform opReset ∧
      landauerLowerBound kB T twoBitUniform opReversible = 0 ∧
      0 < landauerLowerBound kB T twoBitUniform opReset) ∧
    (mutualInformation jointViable = mutualInformation jointNuisance ∧
      landauerLowerBound kB T initialBlankState physMeasureViable =
        landauerLowerBound kB T initialBlankState physMeasureNuisance ∧
      expectedViability (scramble jointViable) < τ ∧ τ < expectedViability jointViable ∧
      expectedViability (scramble jointNuisance) = expectedViability jointNuisance) ∧
    (policyViability (1 / 5) (1 / 4) (1 / 20) 1 policyAlwaysSafe <
        policyViability (1 / 5) (1 / 4) (1 / 20) 1 policyHyperactiveAlarm ∧
      policyTruthAccuracy (1 / 5) (1 / 4) policyHyperactiveAlarm <
        policyTruthAccuracy (1 / 5) (1 / 4) policyAlwaysSafe ∧
      policyViability (1 / 5) (1 / 4) (1 / 4) 1 policyAlwaysSafe =
        policyViability (1 / 5) (1 / 4) (1 / 4) 1 policyHyperactiveAlarm ∧
      policyTruthAccuracy (1 / 5) (1 / 4) policyAlwaysSafe ≠
        policyTruthAccuracy (1 / 5) (1 / 4) policyHyperactiveAlarm) ∧
    ((duplicateToFreshBearer (originalAgent props)).channelLaw =
        (originalAgent props).channelLaw ∧
      (duplicateToFreshBearer (originalAgent props)).physicalCost kB T =
        (originalAgent props).physicalCost kB T ∧
      (duplicateToFreshBearer (originalAgent props)).viability =
        (originalAgent props).viability ∧
      (duplicateToFreshBearer (originalAgent props)).viabilityGain =
        (originalAgent props).viabilityGain ∧
      (duplicateToFreshBearer (originalAgent props)).propositions =
        (originalAgent props).propositions ∧
      (duplicateToFreshBearer (originalAgent props)).truthAccuracy =
        (originalAgent props).truthAccuracy ∧
      UnitRedress (originalAgent props).bearer (originalAgent props).bearer ∧
      ¬ UnitRedress (originalAgent props).bearer
          (duplicateToFreshBearer (originalAgent props)).bearer ∧
      ¬ Feasible (fun _ : Bool ↦ ({(originalAgent props).bearer} : Finset Bool))) ∧
    (∀ (r s : Rung) (h : r.rank < s.rank),
      ¬ (collapseFunctor r s h.le).Faithful ∧
      (∀ (E : Type u) [CategoryTheory.Category.{v} E] (F : RungCategory s ⥤ E),
        (∀ {X Y : RungCategory s} (m₁ m₂ : X ⟶ Y),
          (collapseFunctor r s h.le).map m₁ = (collapseFunctor r s h.le).map m₂ →
            F.map m₁ = F.map m₂) →
        ¬ F.Faithful) ∧
      (∀ (E : Type u) [CategoryTheory.Category.{v} E] (G : RungCategory r ⥤ E),
        ¬ (collapseFunctor r s h.le ⋙ G).Faithful) ∧
      (∀ (R : RungCategory r ⥤ RungCategory s),
        ¬ Nonempty (collapseFunctor r s h.le ⋙ R ≅ 𝟭 (RungCategory s)))) := by
  obtain ⟨hvis, _, _, _, _, _, _, _, _, hLrev, _, hLpos, _, _⟩ :=
    same_shannon_distribution_different_physical_cost hkB hT
  obtain ⟨hmi, _, _, _, hLv, hLn, _, _, _, _, hviab_hi, hviab_lo, _, hnuis_eq, _⟩ :=
    same_mutual_info_opposite_viability kB T hτ_lo hτ_hi
  obtain ⟨_, hviab_div, htruth_div, _, _, _, _⟩ :=
    viability_maximization_diverges_from_truth_accuracy
  obtain ⟨_, _, _, _, _, _, hvs, hva, _, _, _, _, htruth_ne⟩ :=
    same_viability_different_truth_accuracy kB T
  obtain ⟨hch, _, _, _, _, _, _, hphys_eq, _, hviab_eq, _, hgain_eq, _, hprops_eq, hacc_eq, _,
      hred_ok, hred_fail, hno_clone⟩ :=
    faithful_semantic_copy_fails_nonfungible_identity kB T props
  refine ⟨⟨hvis, hLrev, hLpos⟩,
    ⟨hmi, by rw [hLv, hLn], hviab_lo, hviab_hi, hnuis_eq⟩,
    ⟨hviab_div, htruth_div, by rw [hvs, hva], htruth_ne⟩,
    ⟨hch, hphys_eq, hviab_eq, hgain_eq, hprops_eq, hacc_eq, hred_ok, hred_fail, hno_clone⟩,
    fun r s h ↦ ?_⟩
  obtain ⟨x, y, hne, hproj⟩ := rung_obs_separation r s h
  let f : (⟨false⟩ : RungCategory s) ⟶ ⟨true⟩ := x
  let g : (⟨false⟩ : RungCategory s) ⟶ ⟨true⟩ := y
  have hfg : f ≠ g := hne
  have hcoll : (collapseFunctor r s h.le).map f = (collapseFunctor r s h.le).map g := hproj
  refine ⟨collapseFunctor_not_faithful r s h, ?_, ?_, ?_⟩
  · intro E _ F hfactor
    exact not_faithful_of_factors_through_collision
      (collapseFunctor r s h.le) F hfg hcoll hfactor
  · intro E _ G
    exact not_faithful_of_factors_through_collision
      (collapseFunctor r s h.le) (collapseFunctor r s h.le ⋙ G) hfg hcoll
      (fun _ _ huv ↦ G.congr_map huv)
  · intro R
    exact no_reconstruction_of_collision (collapseFunctor r s h.le) hfg hcoll R

end FiveRungCategory

end

end DDF.FrontierDiscovery.InformationEscalationLadderSeparation
