import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Convex.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.SDiff
import Mathlib.Order.Max
import Mathlib.Tactic
import Mathlib.Topology.Order.DenselyOrdered

/-!
# Partial-Order Non-Valorization, Anti-Perverse-Withholding, and Consummated Authorship

This module formalizes three connected structural results across order theory, decision theory,
and institutional ethics:

1. **Partial-Order Non-Valorization and Authentic Desire Transformation**:
   - On any `LinearOrder` over whole-life valuations comparing distinct lives `L_0 ≠ L_red`
     (an uninjured counterfactual life versus a redeemed post-injury life), trichotomy forces
     either `L_0 < L_red` (valorizing the injury as net-better than never having been injured)
     or `L_red < L_0` (denying `L_red` maximal, undominated sufficiency)
     (`total_order_forces_valorization_or_insufficiency_dilemma`).
   - Passing to a `PartialOrder` resolves the dilemma completely. Both an explicit three-element
     poset (`LifeValuation`) and a two-dimensional Pareto-frontier product order
     (`FeasibleLifeProfile`) satisfy all four desiderata jointly: the unredeemed injured state
     lies strictly below both `uninjured` and `redeemed`, neither `uninjured ≤ redeemed` nor
     `redeemed ≤ uninjured` holds, and both `uninjured` and `redeemed` are strictly maximal
     (`partial_order_reconciles_redeemed_maximality_and_non_valorization`,
     `product_order_reconciles_redeemed_maximality_and_non_valorization`).
   - Modeling a desire as `(deepObjectiveGood, immediateForm, nonSubstitutableBearer)`,
     authentic realignment (allowing immediate form to change while preserving the deeper
     objective good and any non-substitutable personal bearer) is strictly disjoint from
     adaptive-preference capture (downgrading the objective good or erasing/swapping a
     non-substitutable bearer), with constructive separation witnesses for all three capture modes
     (`authentic_realignment_separates_from_adaptive_capture`).

2. **Two-Period Anti-Perverse-Withholding Theorem**:
   - In a two-period witness decision (`proclaim` versus `withhold`) with postmortem
     reconciliation expectation `q_post * U_term`, culpable-rejection probability `p`,
     conditional terminal loss `Delta_risk`, and intrinsic present value `u_now` of mortal
     communion, true worship, and renewed common life:
     - When `u_now = 0`, withholding strictly dominates proclamation for every `p > 0` and
       `Delta_risk > 0` (`zero_present_value_makes_withholding_strictly_dominant`).
     - Proclamation strictly dominates withholding if and only if `u_now > p * Delta_risk`
       (`honest_witness_dominates_withholding_iff_present_value_above_threshold`).
     - Under universal restorative convergence (`Delta_risk = 0`), every strictly positive
       present value `u_now > 0` makes proclamation strictly dominant unconditionally
       (`zero_terminal_risk_makes_any_positive_present_value_dominant`).

3. **Consummated Non-Evil Creative Authorship, Positional-Utility Non-Injury, and
   Inability-vs-Culpable Recommission Asymmetry**:
   - For a finite choice menu `M` partitioned into disjoint `GoodOptions` and `EvilOptions`,
     removing all evil options (`M' = M \ EvilOptions`) leaves `M' ∩ EvilOptions = ∅` while
     preserving `2 ≤ M'.card`, incomparable good-choice cardinality, authentic personal
     authorship, and the absence of a greatest element in `M'`
     (`good_only_settled_will_preserves_authentic_authorship`).
   - Given an early worker's agreed wage `W` and a late worker's strictly lower proportional
     benchmark `w_prop < W`, granting the late worker the full generous wage `W` produces zero
     injury under every non-positional utility `U(w_self, w_other) = f(w_self)`, whereas injury
     `U W W < U W w_prop` holds if and only if the positional slope (and, for affine-positional
     utilities, the partial derivative `∂U / ∂w_other`) is strictly negative, and for general
     differentiable utilities on `[w_prop, W]` requires an interior point with
     `∂U / ∂w_other < 0` by the Mean Value Theorem
     (`equal_generosity_injures_early_worker_only_under_positional_utility`).
   - Under a unified institutional commission rule requiring restored personal standing,
     cause-appropriate readiness, and non-revocation of a valid successor's lawfully held office,
     healing after `temporaryInability` restores eligibility for `originalOffice`, whereas
     repentance after `culpableForfeitureWithValidSuccessor` restores personal standing,
     preserves the lawful successor's hold on `originalOffice`, blocks displacement of
     `originalOffice`, and grants eligibility for every distinct fresh commission
     `freshOffice ≠ originalOffice` (`inability_vs_culpable_recommission_asymmetry`).
-/

namespace DDF.FrontierDiscovery.PartialOrderNonValorizationAndConsummatedAuthorship

/-! ## Part I: Partial-Order Non-Valorization and Authentic Desire Transformation -/

section PartialOrderNonValorization

/-- Two elements in an ordered type are mutually incomparable when neither lies below the other. -/
def Incomparable {α : Type*} [LE α] (x y : α) : Prop :=
  ¬ (x ≤ y) ∧ ¬ (y ≤ x)

/-- An element `x` is strictly maximal when no distinct element lies above it. -/
def StrictlyMaximal {α : Type*} [LE α] (x : α) : Prop :=
  ∀ y : α, x ≤ y → y = x

/-- In any `PartialOrder`, `StrictlyMaximal x` coincides with Mathlib's `IsMax x`. -/
theorem strictlyMaximal_iff_isMax {α : Type*} [PartialOrder α] (x : α) :
    StrictlyMaximal x ↔ IsMax x := by
  constructor
  · intro h y hxy
    exact le_of_eq (h y hxy)
  · intro h y hxy
    exact le_antisymm (h hxy) hxy

/-- Impossibility on any total linear order: comparing an uninjured counterfactual life `L_0`
and a distinct redeemed post-injury life `L_red` (`L_0 ≠ L_red`) on a `LinearOrder` forces
either `L_0 < L_red` (valorizing the injury as net-better than the uninjured life and denying
`L_0` maximality) or `L_red < L_0` (denying `L_red` maximal, undominated sufficiency). -/
theorem total_order_forces_valorization_or_insufficiency_dilemma
    {L : Type*} [LinearOrder L] (L_0 L_red : L) (hne : L_0 ≠ L_red) :
    (L_0 < L_red ∧ ¬ StrictlyMaximal L_0) ∨
    (L_red < L_0 ∧ ¬ StrictlyMaximal L_red) := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · left
    exact ⟨hlt, fun hmax => hne (hmax L_red hlt.le).symm⟩
  · right
    exact ⟨hgt, fun hmax => hne (hmax L_0 hgt.le)⟩

/-- In any linear order, distinct whole-life valuations cannot satisfy both weak
non-valorization (`¬ (L_0 < L_red)`) and maximal sufficiency (`StrictlyMaximal L_red`). -/
theorem total_order_forbids_joint_non_valorization_and_maximality
    {L : Type*} [LinearOrder L] (L_0 L_red : L) (hne : L_0 ≠ L_red) :
    ¬ (¬ (L_0 < L_red) ∧ StrictlyMaximal L_red) := by
  rintro ⟨hnotlt, hmax⟩
  rcases total_order_forces_valorization_or_insufficiency_dilemma L_0 L_red hne with
    ⟨hlt, _⟩ | ⟨_, hnotmax⟩
  · exact hnotlt hlt
  · exact hnotmax hmax

/-- In any linear order, distinct elements can neither be mutually incomparable nor both
strictly maximal. -/
theorem total_order_forbids_incomparable_or_dual_maxima
    {L : Type*} [LinearOrder L] (L_0 L_red : L) (hne : L_0 ≠ L_red) :
    ¬ Incomparable L_0 L_red ∧ ¬ (StrictlyMaximal L_0 ∧ StrictlyMaximal L_red) := by
  constructor
  · rintro ⟨h1, h2⟩
    rcases le_total L_0 L_red with h | h
    · exact h1 h
    · exact h2 h
  · rintro ⟨hmax0, hmaxR⟩
    rcases total_order_forces_valorization_or_insufficiency_dilemma L_0 L_red hne with
      ⟨_, hnot0⟩ | ⟨_, hnotR⟩
    · exact hnot0 hmax0
    · exact hnotR hmaxR

/-- Three-element whole-life valuation poset placing `unredeemedInjured` strictly below two
maximal, mutually incomparable whole-life valuations: `uninjured` and `redeemed`. -/
inductive LifeValuation where
  | unredeemedInjured
  | uninjured
  | redeemed
  deriving DecidableEq

instance : PartialOrder LifeValuation where
  le a b := a = b ∨ a = .unredeemedInjured
  le_refl _ := Or.inl rfl
  le_trans _ _ _ hab hbc := by
    rcases hab with rfl | ha
    · exact hbc
    · exact Or.inr ha
  le_antisymm _ _ hab hba := by
    rcases hab with rfl | ha
    · rfl
    · rcases hba with rfl | hb
      · rfl
      · exact ha.trans hb.symm

/-- Partial-order resolution: on the explicit three-element poset `LifeValuation`, all four
desiderata hold jointly:
1. `unredeemedInjured < uninjured` and `unredeemedInjured < redeemed` (injury is strictly bad),
2. `¬ (uninjured ≤ redeemed)` (non-valorization of injury),
3. `¬ (redeemed ≤ uninjured)` (undominated sufficiency of the redeemed life),
4. Both `uninjured` and `redeemed` are distinct, strictly maximal (`IsMax`) elements. -/
theorem partial_order_reconciles_redeemed_maximality_and_non_valorization :
    LifeValuation.unredeemedInjured < LifeValuation.uninjured ∧
    LifeValuation.unredeemedInjured < LifeValuation.redeemed ∧
    ¬ (LifeValuation.uninjured ≤ LifeValuation.redeemed) ∧
    ¬ (LifeValuation.redeemed ≤ LifeValuation.uninjured) ∧
    LifeValuation.uninjured ≠ LifeValuation.redeemed ∧
    StrictlyMaximal LifeValuation.uninjured ∧
    StrictlyMaximal LifeValuation.redeemed ∧
    IsMax LifeValuation.uninjured ∧
    IsMax LifeValuation.redeemed := by
  have hnotUR : ¬ (LifeValuation.uninjured ≤ LifeValuation.redeemed) := by
    intro h
    rcases h with h | h <;> cases h
  have hnotRU : ¬ (LifeValuation.redeemed ≤ LifeValuation.uninjured) := by
    intro h
    rcases h with h | h <;> cases h
  have hltU : LifeValuation.unredeemedInjured < LifeValuation.uninjured :=
    lt_iff_le_not_ge.mpr ⟨Or.inr rfl, fun h => by rcases h with h | h <;> cases h⟩
  have hltR : LifeValuation.unredeemedInjured < LifeValuation.redeemed :=
    lt_iff_le_not_ge.mpr ⟨Or.inr rfl, fun h => by rcases h with h | h <;> cases h⟩
  have hmaxU : StrictlyMaximal LifeValuation.uninjured := by
    intro x hx
    rcases hx with h | h
    · exact h.symm
    · cases h
  have hmaxR : StrictlyMaximal LifeValuation.redeemed := by
    intro x hx
    rcases hx with h | h
    · exact h.symm
    · cases h
  exact ⟨hltU, hltR, hnotUR, hnotRU, by decide, hmaxU, hmaxR,
    (strictlyMaximal_iff_isMax _).mp hmaxU, (strictlyMaximal_iff_isMax _).mp hmaxR⟩

/-- Multi-dimensional Pareto-frontier realization of the same partial-order structure on
`(injuryFreeScore, redeemedRelationalDepth) : ℕ × ℕ` restricted to the feasible frontier
`injuryFreeScore + redeemedRelationalDepth ≤ 1`. -/
abbrev FeasibleLifeProfile := { p : ℕ × ℕ // p.1 + p.2 ≤ 1 }

/-- Unredeemed injured profile `(0, 0)` on the feasible product frontier. -/
def unredeemedProfile : FeasibleLifeProfile := ⟨(0, 0), by decide⟩

/-- Never-injured profile `(1, 0)` on the feasible product frontier. -/
def uninjuredProfile : FeasibleLifeProfile := ⟨(1, 0), by decide⟩

/-- Redeemed post-injury profile `(0, 1)` on the feasible product frontier. -/
def redeemedProfile : FeasibleLifeProfile := ⟨(0, 1), by decide⟩

/-- The two-dimensional product order on `FeasibleLifeProfile` reconciles condemnation of
unredeemed injury, non-valorization, mutual incomparability, and dual strict maximality. -/
theorem product_order_reconciles_redeemed_maximality_and_non_valorization :
    unredeemedProfile < uninjuredProfile ∧
    unredeemedProfile < redeemedProfile ∧
    ¬ (uninjuredProfile ≤ redeemedProfile) ∧
    ¬ (redeemedProfile ≤ uninjuredProfile) ∧
    StrictlyMaximal uninjuredProfile ∧
    StrictlyMaximal redeemedProfile := by
  have hltU : unredeemedProfile < uninjuredProfile :=
    lt_iff_le_not_ge.mpr
      ⟨Subtype.coe_le_coe.mp (Prod.le_def.mpr ⟨Nat.zero_le 1, Nat.zero_le 0⟩), fun h => by
        have h1 : (1 : ℕ) ≤ 0 := (Prod.le_def.mp (Subtype.coe_le_coe.mpr h)).1
        omega⟩
  have hltR : unredeemedProfile < redeemedProfile :=
    lt_iff_le_not_ge.mpr
      ⟨Subtype.coe_le_coe.mp (Prod.le_def.mpr ⟨Nat.zero_le 0, Nat.zero_le 1⟩), fun h => by
        have h2 : (1 : ℕ) ≤ 0 := (Prod.le_def.mp (Subtype.coe_le_coe.mpr h)).2
        omega⟩
  have hnotUR : ¬ (uninjuredProfile ≤ redeemedProfile) := fun h => by
    have h1 : (1 : ℕ) ≤ 0 := (Prod.le_def.mp (Subtype.coe_le_coe.mpr h)).1
    omega
  have hnotRU : ¬ (redeemedProfile ≤ uninjuredProfile) := fun h => by
    have h2 : (1 : ℕ) ≤ 0 := (Prod.le_def.mp (Subtype.coe_le_coe.mpr h)).2
    omega
  have hmaxU : StrictlyMaximal uninjuredProfile := by
    intro ⟨⟨a, b⟩, hsum⟩ hle
    have hsum' : a + b ≤ 1 := hsum
    have ha : 1 ≤ a := (Prod.le_def.mp (Subtype.coe_le_coe.mpr hle)).1
    have ha1 : a = 1 := by omega
    have hb0 : b = 0 := by omega
    exact Subtype.ext (Prod.ext ha1 hb0)
  have hmaxR : StrictlyMaximal redeemedProfile := by
    intro ⟨⟨a, b⟩, hsum⟩ hle
    have hsum' : a + b ≤ 1 := hsum
    have hb : 1 ≤ b := (Prod.le_def.mp (Subtype.coe_le_coe.mpr hle)).2
    have ha0 : a = 0 := by omega
    have hb1 : b = 1 := by omega
    exact Subtype.ext (Prod.ext ha0 hb1)
  exact ⟨hltU, hltR, hnotUR, hnotRU, hmaxU, hmaxR⟩

/-- A structured desire carrying its deeper objective good, its immediate contingent form, and
an optional non-substitutable personal bearer. -/
structure Desire (Good Form Bearer : Type*) where
  deepObjectiveGood : Good
  immediateForm : Form
  nonSubstitutableBearer : Option Bearer

/-- Authentic desire realignment preserves both the deeper objective good and any
non-substitutable personal bearer while allowing the immediate form to change. -/
def AuthenticRealignment {Good Form Bearer : Type*}
    (d₁ d₂ : Desire Good Form Bearer) : Prop :=
  d₂.deepObjectiveGood = d₁.deepObjectiveGood ∧
  d₂.nonSubstitutableBearer = d₁.nonSubstitutableBearer

/-- Erasure or substitution of a non-substitutable personal bearer present in `d₁`. -/
def BearerErasedOrSwapped {Good Form Bearer : Type*}
    (d₁ d₂ : Desire Good Form Bearer) : Prop :=
  ∃ b : Bearer, d₁.nonSubstitutableBearer = some b ∧
    (d₂.nonSubstitutableBearer = none ∨
     ∃ b' : Bearer, b' ≠ b ∧ d₂.nonSubstitutableBearer = some b')

/-- Equivalent characterization of bearer erasure or substitution: `d₁` carries `some b` and
`d₂` fails to preserve `some b`. -/
theorem bearerErasedOrSwapped_iff {Good Form Bearer : Type*}
    (d₁ d₂ : Desire Good Form Bearer) :
    BearerErasedOrSwapped d₁ d₂ ↔
      ∃ b : Bearer, d₁.nonSubstitutableBearer = some b ∧
        d₂.nonSubstitutableBearer ≠ some b := by
  rcases d₂ with ⟨_, _, opt₂⟩
  constructor
  · rintro ⟨b, h1, hnone | ⟨b', hne, hsome⟩⟩
    · refine ⟨b, h1, ?_⟩
      rw [hnone]
      intro h
      cases h
    · refine ⟨b, h1, ?_⟩
      rw [hsome]
      intro h
      cases h
      exact hne rfl
  · rintro ⟨b, h1, hne⟩
    refine ⟨b, h1, ?_⟩
    cases opt₂ with
    | none => exact Or.inl rfl
    | some b' =>
      right
      refine ⟨b', ?_, rfl⟩
      intro hEq
      exact hne (congrArg some hEq)

/-- Adaptive-preference capture escapes frustration either by downgrading the deeper objective
good or by erasing or swapping a non-substitutable personal bearer. -/
def AdaptivePreferenceCapture {Good Form Bearer : Type*} [LT Good]
    (d₁ d₂ : Desire Good Form Bearer) : Prop :=
  d₂.deepObjectiveGood < d₁.deepObjectiveGood ∨ BearerErasedOrSwapped d₁ d₂

/-- Strict disjointness: over any preordered space of objective goods, no desire transition
can simultaneously be an authentic realignment and an adaptive-preference capture. -/
theorem authenticRealignment_disjoint_adaptivePreferenceCapture
    {Good Form Bearer : Type*} [Preorder Good]
    (d₁ d₂ : Desire Good Form Bearer) :
    ¬ (AuthenticRealignment d₁ d₂ ∧ AdaptivePreferenceCapture d₁ d₂) := by
  rintro ⟨⟨hGood, hBearer⟩, hLower | ⟨b, h1, hnone | ⟨b', hne, hsome⟩⟩⟩
  · rw [hGood] at hLower
    exact lt_irrefl _ hLower
  · have hEq : (none : Option Bearer) = some b := hnone.symm.trans (hBearer.trans h1)
    cases hEq
  · have hEq : some b' = some b := hsome.symm.trans (hBearer.trans h1)
    cases hEq
    exact hne rfl

/-- Constructive separation between authentic desire realignment and adaptive-preference
capture: they are strictly disjoint across all preordered good spaces, and from one baseline
desire an explicit form-changing authentic realignment is realized alongside all three
adaptive-capture modes (downgraded objective good, erased bearer, and swapped bearer). -/
theorem authentic_realignment_separates_from_adaptive_capture :
    (∀ {Good Form Bearer : Type} [Preorder Good] (d₁ d₂ : Desire Good Form Bearer),
      ¬ (AuthenticRealignment d₁ d₂ ∧ AdaptivePreferenceCapture d₁ d₂)) ∧
    ∃ (d₀ d_auth d_lower d_erase d_swap : Desire ℕ Bool Bool),
      (d_auth.immediateForm ≠ d₀.immediateForm ∧
        AuthenticRealignment d₀ d_auth ∧ ¬ AdaptivePreferenceCapture d₀ d_auth) ∧
      (AdaptivePreferenceCapture d₀ d_lower ∧ ¬ AuthenticRealignment d₀ d_lower) ∧
      (AdaptivePreferenceCapture d₀ d_erase ∧ ¬ AuthenticRealignment d₀ d_erase) ∧
      (AdaptivePreferenceCapture d₀ d_swap ∧ ¬ AuthenticRealignment d₀ d_swap) := by
  refine ⟨by
      intro _ _ _ _ d₁ d₂
      exact authenticRealignment_disjoint_adaptivePreferenceCapture d₁ d₂, ?_⟩
  let d₀ : Desire ℕ Bool Bool := ⟨10, false, some false⟩
  let d_auth : Desire ℕ Bool Bool := ⟨10, true, some false⟩
  let d_lower : Desire ℕ Bool Bool := ⟨5, true, some false⟩
  let d_erase : Desire ℕ Bool Bool := ⟨10, true, none⟩
  let d_swap : Desire ℕ Bool Bool := ⟨10, true, some true⟩
  have hAuth : AuthenticRealignment d₀ d_auth := ⟨rfl, rfl⟩
  have hLower : AdaptivePreferenceCapture d₀ d_lower := Or.inl (show (5 : ℕ) < 10 by omega)
  have hErase : AdaptivePreferenceCapture d₀ d_erase :=
    Or.inr ⟨false, rfl, Or.inl rfl⟩
  have hSwap : AdaptivePreferenceCapture d₀ d_swap :=
    Or.inr ⟨false, rfl, Or.inr ⟨true, by decide, rfl⟩⟩
  refine ⟨d₀, d_auth, d_lower, d_erase, d_swap,
    ⟨show true ≠ false by decide, hAuth,
      fun h => authenticRealignment_disjoint_adaptivePreferenceCapture d₀ d_auth ⟨hAuth, h⟩⟩,
    ⟨hLower,
      fun h => authenticRealignment_disjoint_adaptivePreferenceCapture d₀ d_lower ⟨h, hLower⟩⟩,
    ⟨hErase,
      fun h => authenticRealignment_disjoint_adaptivePreferenceCapture d₀ d_erase ⟨h, hErase⟩⟩,
    ⟨hSwap,
      fun h => authenticRealignment_disjoint_adaptivePreferenceCapture d₀ d_swap ⟨h, hSwap⟩⟩⟩

end PartialOrderNonValorization

/-! ## Part II: Two-Period Anti-Perverse-Withholding Theorem -/

section AntiPerverseWithholding

/-- Two-period witness decision between present proclamation (`proclaim`) and withholding
present testimony (`withhold`). -/
inductive WitnessAction where
  | proclaim
  | withhold
  deriving DecidableEq

/-- Parameters for the two-period witness decision model:
- `U_term`: terminal reconciliation payoff,
- `q_post`: postmortem encounter expectation weight under nonculpable ignorance,
- `p`: probability of culpable rejection under present proclamation,
- `Delta_risk`: conditional terminal expectation reduction upon culpable rejection,
- `u_now`: intrinsic present value of mortal communion, true worship, and renewed common life. -/
structure WitnessDecisionModel where
  U_term : ℝ
  q_post : ℝ
  p : ℝ
  Delta_risk : ℝ
  u_now : ℝ

/-- Expected total payoff of each action in the two-period witness decision model. -/
noncomputable def expectedPayoff (m : WitnessDecisionModel) : WitnessAction → ℝ
  | .proclaim => m.q_post * m.U_term - m.p * m.Delta_risk + m.u_now
  | .withhold => m.q_post * m.U_term

/-- Equivalent two-branch mixture representation of proclamation payoff: with probability
`1 - p` terminal expectation stays at `q_post * U_term`, and with probability `p` culpable
rejection incurs terminal loss `Delta_risk`, plus intrinsic present value `u_now`. -/
theorem expectedPayoff_proclaim_eq_two_branch_mixture (m : WitnessDecisionModel) :
    expectedPayoff m .proclaim =
      (1 - m.p) * (m.q_post * m.U_term) +
        m.p * (m.q_post * m.U_term - m.Delta_risk) + m.u_now := by
  simp only [expectedPayoff]
  ring

/-- Exact expected-payoff advantage of proclamation over withholding. -/
theorem expectedPayoff_proclaim_sub_withhold (m : WitnessDecisionModel) :
    expectedPayoff m .proclaim - expectedPayoff m .withhold =
      m.u_now - m.p * m.Delta_risk := by
  simp only [expectedPayoff]
  ring

/-- Zero-present-value perverse-withholding dominance: when present mortal communion and
worship carry zero intrinsic value (`u_now = 0`), every strictly positive rejection
probability `p > 0` and terminal loss `Delta_risk > 0` make withholding strictly dominant
over proclamation. -/
theorem zero_present_value_makes_withholding_strictly_dominant
    (m : WitnessDecisionModel)
    (hp : 0 < m.p) (hDelta : 0 < m.Delta_risk) (hu : m.u_now = 0) :
    expectedPayoff m .withhold > expectedPayoff m .proclaim := by
  have hrisk : 0 < m.p * m.Delta_risk := mul_pos hp hDelta
  simp only [expectedPayoff, hu]
  linarith

/-- Exact intrinsic-present-value dominance threshold: present proclamation strictly dominates
withholding if and only if intrinsic present value `u_now` strictly exceeds expected culpable
rejection loss `p * Delta_risk`. -/
theorem honest_witness_dominates_withholding_iff_present_value_above_threshold
    (m : WitnessDecisionModel) :
    expectedPayoff m .proclaim > expectedPayoff m .withhold ↔
      m.u_now > m.p * m.Delta_risk := by
  simp only [expectedPayoff]
  constructor <;> intro h <;> linarith

/-- Complete threshold trichotomy for positive rejection risk `p > 0` and `Delta_risk > 0`:
the threshold `p * Delta_risk` is strictly positive, withholding dominates strictly below it,
both actions tie at it, and proclamation dominates strictly above it. -/
theorem witness_decision_threshold_trichotomy
    (m : WitnessDecisionModel) (hp : 0 < m.p) (hDelta : 0 < m.Delta_risk) :
    0 < m.p * m.Delta_risk ∧
    (m.u_now < m.p * m.Delta_risk → expectedPayoff m .withhold > expectedPayoff m .proclaim) ∧
    (m.u_now = m.p * m.Delta_risk → expectedPayoff m .proclaim = expectedPayoff m .withhold) ∧
    (m.u_now > m.p * m.Delta_risk → expectedPayoff m .proclaim > expectedPayoff m .withhold) := by
  refine ⟨mul_pos hp hDelta, ?_, ?_, ?_⟩
  · intro h
    simp only [expectedPayoff]
    linarith
  · intro h
    simp only [expectedPayoff]
    linarith
  · intro h
    simp only [expectedPayoff]
    linarith

/-- Restorative-convergence corollary: when universal restorative convergence eliminates
permanent terminal loss (`Delta_risk = 0`), any strictly positive intrinsic present value
`u_now > 0` makes present proclamation strictly dominate withholding unconditionally. -/
theorem zero_terminal_risk_makes_any_positive_present_value_dominant
    (m : WitnessDecisionModel) (hDelta : m.Delta_risk = 0) (hu : 0 < m.u_now) :
    expectedPayoff m .proclaim > expectedPayoff m .withhold := by
  rw [honest_witness_dominates_withholding_iff_present_value_above_threshold, hDelta, mul_zero]
  exact hu

/-- Postmortem-certainty specialization (`q_post = 1`, `Delta_risk = U_term - U_rej`):
withholding yields `U_term` and proclamation yields `(1 - p) * U_term + p * U_rej + u_now`,
so proclamation strictly dominates withholding if and only if `u_now > p * (U_term - U_rej)`. -/
theorem postmortem_certainty_witness_dominance
    (U_term U_rej p u_now : ℝ) :
    let m : WitnessDecisionModel :=
      { U_term := U_term, q_post := 1, p := p, Delta_risk := U_term - U_rej, u_now := u_now }
    expectedPayoff m .withhold = U_term ∧
    expectedPayoff m .proclaim = (1 - p) * U_term + p * U_rej + u_now ∧
    (expectedPayoff m .proclaim > expectedPayoff m .withhold ↔
      u_now > p * (U_term - U_rej)) := by
  intro m
  refine ⟨?_, ?_, ?_⟩
  · simp only [m, expectedPayoff]
    ring
  · simp only [m, expectedPayoff]
    ring
  · exact honest_witness_dominates_withholding_iff_present_value_above_threshold m

end AntiPerverseWithholding

/-! ## Part III: Consummated Authorship, Positional-Utility Non-Injury, and Recommission Asymmetry -/

section ConsummatedNonEvilAuthorship

/-- A finite option set is pairwise incomparable (an antichain) when no distinct options
in it are comparable under the partial order. -/
def PairwiseIncomparable {Opt : Type*} [LE Opt] (S : Finset Opt) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, x ≠ y → Incomparable x y

/-- Authentic personal authorship over a finite admissible menu `M` relative to `GoodOptions`:
the menu contains at least two fitting good options, and those good options are pairwise
incomparable so choice is non-trivial and not collapsed to a single scalar maximum. -/
def AuthenticAuthorship {Opt : Type*} [DecidableEq Opt] [PartialOrder Opt]
    (M GoodOptions : Finset Opt) : Prop :=
  2 ≤ (M ∩ GoodOptions).card ∧ PairwiseIncomparable (M ∩ GoodOptions)

/-- When `M` is partitioned into disjoint `GoodOptions` and `EvilOptions`, removing all evil
options leaves exactly `M ∩ GoodOptions`. -/
theorem sdiff_evil_eq_inter_good {Opt : Type*} [DecidableEq Opt]
    (M GoodOptions EvilOptions : Finset Opt)
    (hDisj : Disjoint GoodOptions EvilOptions)
    (hCover : M ⊆ GoodOptions ∪ EvilOptions) :
    M \ EvilOptions = M ∩ GoodOptions := by
  ext x
  simp only [Finset.mem_sdiff, Finset.mem_inter]
  constructor
  · rintro ⟨hxM, hxNotEvil⟩
    have hxCov : x ∈ GoodOptions ∪ EvilOptions := hCover hxM
    rcases Finset.mem_union.mp hxCov with hxGood | hxEvil
    · exact ⟨hxM, hxGood⟩
    · exact False.elim (hxNotEvil hxEvil)
  · rintro ⟨hxM, hxGood⟩
    exact ⟨hxM, Finset.disjoint_left.mp hDisj hxGood⟩

/-- No finite antichain with at least two elements possesses a greatest element, so choice
within it cannot be collapsed to a single dominating optimum. -/
theorem no_greatest_of_two_le_pairwiseIncomparable {Opt : Type*} [PartialOrder Opt]
    {S : Finset Opt} (hcard : 2 ≤ S.card) (hinc : PairwiseIncomparable S) :
    ¬ ∃ top ∈ S, ∀ y ∈ S, y ≤ top := by
  rintro ⟨top, htop, hmax⟩
  have hlt : 1 < S.card := by omega
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp hlt
  by_cases hxt : x = top
  · have hyt : y ≠ top := fun h => hxy (hxt.trans h.symm)
    exact (hinc y hy top htop hyt).1 (hmax y hy)
  · exact (hinc x hx top htop hxt).1 (hmax x hx)

/-- Consummated non-evil creative authorship theorem: removing every evil option from a
partitioned menu `M` (forming the settled good-only menu `M' = M \ EvilOptions`) removes all
evil options (`M' ∩ EvilOptions = ∅`) while preserving `2 ≤ M'.card`, incomparable choice
cardinality, authentic personal authorship, and the absence of a greatest element in `M'`. -/
theorem good_only_settled_will_preserves_authentic_authorship
    {Opt : Type*} [DecidableEq Opt] [PartialOrder Opt]
    (M GoodOptions EvilOptions : Finset Opt)
    (hDisj : Disjoint GoodOptions EvilOptions)
    (hCover : M ⊆ GoodOptions ∪ EvilOptions)
    (hAuth : AuthenticAuthorship M GoodOptions) :
    let M' := M \ EvilOptions
    M' ∩ EvilOptions = ∅ ∧
    M' ⊆ GoodOptions ∧
    M'.card = (M ∩ GoodOptions).card ∧
    2 ≤ M'.card ∧
    AuthenticAuthorship M' GoodOptions ∧
    ¬ ∃ top ∈ M', ∀ y ∈ M', y ≤ top := by
  intro M'
  have hEq : M' = M ∩ GoodOptions := sdiff_evil_eq_inter_good M GoodOptions EvilOptions hDisj hCover
  have hEmpty : M' ∩ EvilOptions = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro x hx
    have hx' := Finset.mem_inter.mp hx
    exact (Finset.mem_sdiff.mp hx'.1).2 hx'.2
  have hSubGood : M' ⊆ GoodOptions := by
    intro x hx
    rw [hEq] at hx
    exact (Finset.mem_inter.mp hx).2
  have hInterId : M' ∩ GoodOptions = M ∩ GoodOptions := by
    ext x
    rw [hEq]
    simp only [Finset.mem_inter]
    exact ⟨fun h => h.1, fun h => ⟨h, h.2⟩⟩
  have hCardEq : M'.card = (M ∩ GoodOptions).card := congrArg Finset.card hEq
  have hTwo : 2 ≤ M'.card := by
    rw [hCardEq]
    exact hAuth.1
  have hAuth' : AuthenticAuthorship M' GoodOptions := by
    dsimp only [AuthenticAuthorship]
    rw [hInterId]
    exact hAuth
  have hInc' : PairwiseIncomparable M' := by
    rw [hEq]
    exact hAuth.2
  have hNoTop : ¬ ∃ top ∈ M', ∀ y ∈ M', y ≤ top :=
    no_greatest_of_two_le_pairwiseIncomparable hTwo hInc'
  exact ⟨hEmpty, hSubGood, hCardEq, hTwo, hAuth', hNoTop⟩

/-- Constructive finite witness realizing consummated non-evil creative authorship on
two incomparable creative goods `(1, 0)` and `(0, 1)` after removing the evil option `(0, 0)`. -/
theorem consummated_creative_authorship_witness :
    ∃ (M GoodOptions EvilOptions : Finset (ℕ × ℕ)),
      Disjoint GoodOptions EvilOptions ∧
      M ⊆ GoodOptions ∪ EvilOptions ∧
      AuthenticAuthorship M GoodOptions ∧
      (M \ EvilOptions) ∩ EvilOptions = ∅ ∧
      2 ≤ (M \ EvilOptions).card ∧
      AuthenticAuthorship (M \ EvilOptions) GoodOptions ∧
      ¬ ∃ top ∈ M \ EvilOptions, ∀ y ∈ M \ EvilOptions, y ≤ top := by
  let g₁ : ℕ × ℕ := (1, 0)
  let g₂ : ℕ × ℕ := (0, 1)
  let e₀ : ℕ × ℕ := (0, 0)
  let GoodOptions : Finset (ℕ × ℕ) := {g₁, g₂}
  let EvilOptions : Finset (ℕ × ℕ) := {e₀}
  let M : Finset (ℕ × ℕ) := {e₀, g₁, g₂}
  have hgne : g₁ ≠ g₂ := show (1, 0) ≠ (0, 1) by decide
  have hDisj : Disjoint GoodOptions EvilOptions := by
    rw [Finset.disjoint_left]
    intro x hxG hxE
    simp only [GoodOptions, EvilOptions, Finset.mem_insert, Finset.mem_singleton] at hxG hxE
    rcases hxG with rfl | rfl
    · have hne : g₁ ≠ e₀ := show (1, 0) ≠ (0, 0) by decide
      exact hne hxE
    · have hne : g₂ ≠ e₀ := show (0, 1) ≠ (0, 0) by decide
      exact hne hxE
  have hCover : M ⊆ GoodOptions ∪ EvilOptions := by
    intro x hx
    simp only [M, GoodOptions, EvilOptions, Finset.mem_union,
      Finset.mem_insert, Finset.mem_singleton] at hx ⊢
    rcases hx with rfl | rfl | rfl
    · exact Or.inr rfl
    · exact Or.inl (Or.inl rfl)
    · exact Or.inl (Or.inr rfl)
  have hInter : M ∩ GoodOptions = GoodOptions := by
    ext x
    simp only [M, GoodOptions, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · exact fun h => h.2
    · rintro (rfl | rfl)
      · exact ⟨Or.inr (Or.inl rfl), Or.inl rfl⟩
      · exact ⟨Or.inr (Or.inr rfl), Or.inr rfl⟩
  have hAuth : AuthenticAuthorship M GoodOptions := by
    dsimp only [AuthenticAuthorship]
    rw [hInter]
    refine ⟨?_, ?_⟩
    · exact le_of_eq (Finset.card_pair hgne).symm
    · intro x hx y hy hne
      simp only [GoodOptions, Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact False.elim (hne rfl)
      · exact ⟨fun h => by have h1 : (1 : ℕ) ≤ 0 := (Prod.le_def.mp h).1; omega,
          fun h => by have h2 : (1 : ℕ) ≤ 0 := (Prod.le_def.mp h).2; omega⟩
      · exact ⟨fun h => by have h2 : (1 : ℕ) ≤ 0 := (Prod.le_def.mp h).2; omega,
          fun h => by have h1 : (1 : ℕ) ≤ 0 := (Prod.le_def.mp h).1; omega⟩
      · exact False.elim (hne rfl)
  obtain ⟨hEmpty, _, _, hTwo, hAuth', hNoTop⟩ :=
    good_only_settled_will_preserves_authentic_authorship M GoodOptions EvilOptions
      hDisj hCover hAuth
  exact ⟨M, GoodOptions, EvilOptions, hDisj, hCover, hAuth, hEmpty, hTwo, hAuth', hNoTop⟩

end ConsummatedNonEvilAuthorship

section VineyardPositionalUtility

/-- A utility `U(w_self, w_other)` is non-positional (absolute-good) when it depends solely
on the agent's own wage `w_self` and not on the other worker's wage `w_other`. -/
def NonPositional (U : ℝ → ℝ → ℝ) : Prop :=
  ∃ f : ℝ → ℝ, ∀ w_self w_other : ℝ, U w_self w_other = f w_self

/-- Average positional-comparison slope of `U` in `w_other` as the late worker's pay increases
from the proportional benchmark `w_prop` to the full equal generous wage `W`. -/
noncomputable def positionalSlope (U : ℝ → ℝ → ℝ) (w_self w_prop W : ℝ) : ℝ :=
  (U w_self W - U w_self w_prop) / (W - w_prop)

/-- A utility with separable affine positional sensitivity `β` to another worker's wage:
`U(w_self, w_other) = f(w_self) + β * w_other`, whose partial derivative `∂U / ∂w_other`
equals `β` everywhere. -/
def AffinePositionalUtility (U : ℝ → ℝ → ℝ) (f : ℝ → ℝ) (β : ℝ) : Prop :=
  ∀ w_self w_other : ℝ, U w_self w_other = f w_self + β * w_other

/-- Every non-positional (absolute-good) utility suffers zero injury when the late worker
receives the full generous wage `W` rather than `w_prop`, and has identically zero partial
derivative with respect to the other worker's wage. -/
theorem nonPositional_zero_injury (U : ℝ → ℝ → ℝ) (hNP : NonPositional U)
    (W w_prop : ℝ) :
    U W W = U W w_prop ∧
    U W w_prop - U W W = 0 ∧
    ¬ (U W W < U W w_prop) ∧
    ∀ y : ℝ, deriv (fun z => U W z) y = 0 := by
  rcases hNP with ⟨f, hf⟩
  have hEq : U W W = U W w_prop := by rw [hf W W, hf W w_prop]
  refine ⟨hEq, by linarith, by linarith, fun y => ?_⟩
  have hfun : (fun z => U W z) = fun _ => f W := funext fun z => hf W z
  rw [hfun]
  exact deriv_const y (f W)

/-- For any affine-positional utility `U(w_self, w_other) = f(w_self) + β * w_other` and
`w_prop < W`, the partial derivative `∂U / ∂w_other` equals `β` everywhere, and generosity
to the late worker injures the early worker if and only if `β < 0`, equivalently
`∂U / ∂w_other < 0`. -/
theorem affinePositional_deriv_and_injury_iff (U : ℝ → ℝ → ℝ) (f : ℝ → ℝ) (β : ℝ)
    (hAff : AffinePositionalUtility U f β) {W w_prop : ℝ} (hlt : w_prop < W) :
    (∀ y : ℝ, deriv (fun z => U W z) y = β) ∧
    (U W W < U W w_prop ↔ β < 0) ∧
    (∀ y : ℝ, U W W < U W w_prop ↔ deriv (fun z => U W z) y < 0) := by
  have hderiv : ∀ y : ℝ, deriv (fun z => U W z) y = β := by
    intro y
    have hfun : (fun z => U W z) = fun z => f W + β * z := funext fun z => hAff W z
    rw [hfun]
    have hmul : HasDerivAt (fun z : ℝ => β * z) β y := hasDerivAt_const_mul β
    have hadd : HasDerivAt (fun z : ℝ => f W + β * z) β y :=
      (hasDerivAt_const_add_iff (f W)).mpr hmul
    exact hadd.deriv
  have hiff : U W W < U W w_prop ↔ β < 0 := by
    rw [hAff W W, hAff W w_prop]
    have hpos : 0 < W - w_prop := by linarith
    constructor
    · intro h
      have hmul : β * (W - w_prop) < 0 := by
        rw [mul_sub]
        linarith
      by_contra hnonneg
      have hge : 0 ≤ β := le_of_not_gt hnonneg
      have hprod : 0 ≤ β * (W - w_prop) := mul_nonneg hge hpos.le
      linarith
    · intro hneg
      have hmul : β * (W - w_prop) < 0 := mul_neg_of_neg_of_pos hneg hpos
      rw [mul_sub] at hmul
      linarith
  exact ⟨hderiv, hiff, fun y => by rw [hderiv y]; exact hiff⟩

/-- General differentiable Vineyard characterization via Lagrange's Mean Value Theorem:
for any utility `U(w_self, w_other)` continuous on `[w_prop, W]` and differentiable on
`(w_prop, W)` in `w_other` (with `w_prop < W`):
1. Injury `U W W < U W w_prop` forces an interior point `c ∈ (w_prop, W)` with
   `∂U / ∂w_other(c) < 0`.
2. Conversely, `∂U / ∂w_other < 0` on `(w_prop, W)` forces strict injury `U W W < U W w_prop`.
3. Non-envious preferences (`∂U / ∂w_other ≥ 0` on `(w_prop, W)`) guarantee zero injury
   (`U W w_prop ≤ U W W`), and strictly charitable preferences (`∂U / ∂w_other > 0`) guarantee
   strict gain (`U W w_prop < U W W`). -/
theorem differentiable_vineyard_injury_mvt (U : ℝ → ℝ → ℝ) {W w_prop : ℝ} (hlt : w_prop < W)
    (hcont : ContinuousOn (fun z => U W z) (Set.Icc w_prop W))
    (hdiff : DifferentiableOn ℝ (fun z => U W z) (Set.Ioo w_prop W)) :
    (U W W < U W w_prop → ∃ c ∈ Set.Ioo w_prop W, deriv (fun z => U W z) c < 0) ∧
    ((∀ c ∈ Set.Ioo w_prop W, deriv (fun z => U W z) c < 0) → U W W < U W w_prop) ∧
    ((∀ c ∈ Set.Ioo w_prop W, 0 ≤ deriv (fun z => U W z) c) → U W w_prop ≤ U W W) ∧
    ((∀ c ∈ Set.Ioo w_prop W, 0 < deriv (fun z => U W z) c) → U W w_prop < U W W) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hinj
    obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope (fun z => U W z) hlt hcont hdiff
    refine ⟨c, hc, ?_⟩
    rw [hslope]
    exact div_neg_of_neg_of_pos (by linarith) (by linarith)
  · intro hneg
    have hanti : StrictAntiOn (fun z => U W z) (Set.Icc w_prop W) :=
      strictAntiOn_of_deriv_neg (convex_Icc w_prop W) hcont (by
        intro x hx
        rw [interior_Icc] at hx
        exact hneg x hx)
    exact hanti ⟨le_rfl, hlt.le⟩ ⟨hlt.le, le_rfl⟩ hlt
  · intro hnonneg
    have hmono : MonotoneOn (fun z => U W z) (Set.Icc w_prop W) :=
      monotoneOn_of_deriv_nonneg (convex_Icc w_prop W) hcont
        (by rw [interior_Icc]; exact hdiff)
        (by
          intro x hx
          rw [interior_Icc] at hx
          exact hnonneg x hx)
    exact hmono ⟨le_rfl, hlt.le⟩ ⟨hlt.le, le_rfl⟩ hlt.le
  · intro hpos
    have hsmono : StrictMonoOn (fun z => U W z) (Set.Icc w_prop W) :=
      strictMonoOn_of_deriv_pos (convex_Icc w_prop W) hcont (by
        intro x hx
        rw [interior_Icc] at hx
        exact hpos x hx)
    exact hsmono ⟨le_rfl, hlt.le⟩ ⟨hlt.le, le_rfl⟩ hlt

/-- Vineyard positional-utility non-injury theorem:
given the early worker's agreed wage `W` and the late worker's strictly lower proportional
benchmark `w_prop < W`:
1. Every non-positional (absolute-good) utility `U(w_self, w_other) = f(w_self)` has
   identically unchanged utility (`U W W = U W w_prop`, zero injury).
2. For any utility `U`, injury `U W W < U W w_prop` holds if and only if its positional
   comparison slope `positionalSlope U W w_prop W` is strictly negative.
3. For any affine-positional utility `U(w_self, w_other) = f(w_self) + β * w_other`, injury
   `U W W < U W w_prop` holds if and only if the partial derivative `∂U / ∂w_other` is
   strictly negative (`deriv (fun z => U W z) W < 0`).
4. For any utility `U` continuous on `[w_prop, W]` and differentiable on `(w_prop, W)` in
   `w_other`, injury `U W W < U W w_prop` forces an interior point `c ∈ (w_prop, W)` where
   `∂U / ∂w_other(c) < 0`. -/
theorem equal_generosity_injures_early_worker_only_under_positional_utility
    {W w_prop : ℝ} (hlt : w_prop < W) :
    (∀ U : ℝ → ℝ → ℝ, NonPositional U →
      U W W = U W w_prop ∧ U W w_prop - U W W = 0) ∧
    (∀ U : ℝ → ℝ → ℝ, U W W < U W w_prop ↔ positionalSlope U W w_prop W < 0) ∧
    (∀ (U : ℝ → ℝ → ℝ) (f : ℝ → ℝ) (β : ℝ), AffinePositionalUtility U f β →
      (U W W < U W w_prop ↔ deriv (fun z => U W z) W < 0)) ∧
    (∀ U : ℝ → ℝ → ℝ,
      ContinuousOn (fun z => U W z) (Set.Icc w_prop W) →
      DifferentiableOn ℝ (fun z => U W z) (Set.Ioo w_prop W) →
      U W W < U W w_prop →
      ∃ c ∈ Set.Ioo w_prop W, deriv (fun z => U W z) c < 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro U hNP
    have h := nonPositional_zero_injury U hNP W w_prop
    exact ⟨h.1, h.2.1⟩
  · intro U
    dsimp only [positionalSlope]
    have hpos : 0 < W - w_prop := by linarith
    constructor
    · intro hinj
      exact div_neg_of_neg_of_pos (by linarith) hpos
    · intro hneg
      have hmul : ((U W W - U W w_prop) / (W - w_prop)) * (W - w_prop) < 0 :=
        mul_neg_of_neg_of_pos hneg hpos
      rw [div_mul_cancel₀ _ (ne_of_gt hpos)] at hmul
      linarith
  · intro U f β hAff
    exact (affinePositional_deriv_and_injury_iff U f β hAff hlt).2.2 W
  · intro U hcont hdiff hinj
    exact (differentiable_vineyard_injury_mvt U hlt hcont hdiff).1 hinj

/-- Concrete three-way Vineyard preference contrast at `W = 1`, `w_prop = 1 / 4`:
an absolute-good evaluator experiences zero injury, a positional-envy evaluator (`β = -1 / 2`)
experiences strict injury, and a charitable evaluator (`β = 1 / 2`) experiences strict gain. -/
theorem vineyard_three_way_evaluator_contrast :
    let U_abs : ℝ → ℝ → ℝ := fun w_self _ => w_self
    let U_envy : ℝ → ℝ → ℝ := fun w_self w_other => w_self + (-1 / 2 : ℝ) * w_other
    let U_char : ℝ → ℝ → ℝ := fun w_self w_other => w_self + (1 / 2 : ℝ) * w_other
    NonPositional U_abs ∧
    U_abs 1 1 = U_abs 1 (1 / 4) ∧
    deriv (fun z => U_envy 1 z) 1 < 0 ∧
    U_envy 1 1 < U_envy 1 (1 / 4) ∧
    0 < deriv (fun z => U_char 1 z) 1 ∧
    U_char 1 (1 / 4) < U_char 1 1 := by
  intro U_abs U_envy U_char
  have hNP : NonPositional U_abs := ⟨id, fun _ _ => rfl⟩
  have hEnvyAff : AffinePositionalUtility U_envy id (-1 / 2) := fun _ _ => rfl
  have hCharAff : AffinePositionalUtility U_char id (1 / 2) := fun _ _ => rfl
  have hlt : (1 / 4 : ℝ) < 1 := by norm_num
  have hEnvy := affinePositional_deriv_and_injury_iff U_envy id (-1 / 2) hEnvyAff hlt
  have hChar := affinePositional_deriv_and_injury_iff U_char id (1 / 2) hCharAff hlt
  refine ⟨hNP, rfl, ?_, ?_, ?_, ?_⟩
  · rw [hEnvy.1 1]
    norm_num
  · exact hEnvy.2.1.mpr (by norm_num)
  · rw [hChar.1 1]
    norm_num
  · simp only [U_char]
    norm_num

end VineyardPositionalUtility

section InabilityVsCulpableRecommission

/-- Two structurally distinct removal causes from an institutional office. -/
inductive RemovalCause where
  | temporaryInability
  | culpableForfeitureWithValidSuccessor
  deriving DecidableEq

/-- Institutional state of a former officeholder after removal from `originalOffice`. -/
structure OfficeRemovalState (Agent Office : Type*) where
  originalOffice : Office
  priorHolder : Agent
  cause : RemovalCause
  /-- Lawful successor currently holding `originalOffice`, if the office has been transferred. -/
  currentHolder : Option Agent
  /-- Whether personal standing in the community is restored. -/
  standingRestored : Bool
  /-- Whether temporary inability has been healed. -/
  healed : Bool
  /-- Whether genuine repentance has occurred after culpable forfeiture. -/
  repented : Bool

/-- Initial post-removal state under temporary inability: no displacing successor has taken
permanent title to `originalOffice`, personal standing remains intact, and healing is pending. -/
def afterTemporaryInability {Agent Office : Type*}
    (originalOffice : Office) (priorHolder : Agent) :
    OfficeRemovalState Agent Office where
  originalOffice := originalOffice
  priorHolder := priorHolder
  cause := .temporaryInability
  currentHolder := none
  standingRestored := true
  healed := false
  repented := false

/-- Initial post-removal state under culpable forfeiture where a valid `successor` lawfully
holds `originalOffice`. -/
def afterCulpableForfeiture {Agent Office : Type*}
    (originalOffice : Office) (priorHolder successor : Agent) :
    OfficeRemovalState Agent Office where
  originalOffice := originalOffice
  priorHolder := priorHolder
  cause := .culpableForfeitureWithValidSuccessor
  currentHolder := some successor
  standingRestored := false
  healed := false
  repented := false

/-- Healing transition: marks `healed := true` and `standingRestored := true` without
altering `currentHolder`. -/
def applyHealing {Agent Office : Type*}
    (s : OfficeRemovalState Agent Office) : OfficeRemovalState Agent Office :=
  { s with healed := true, standingRestored := true }

/-- Repentance transition: marks `repented := true` and restores personal standing
(`standingRestored := true`) while leaving `currentHolder` strictly unchanged so no valid
successor's lawfully transferred office is revoked. -/
def applyRepentance {Agent Office : Type*}
    (s : OfficeRemovalState Agent Office) : OfficeRemovalState Agent Office :=
  { s with repented := true, standingRestored := true }

/-- Unified institutional commission-eligibility rule: an agent in state `s` is eligible for
`office` when:
1. personal standing is restored (`s.standingRestored = true`),
2. cause-specific readiness holds (`temporaryInability → healed = true`,
   `culpableForfeitureWithValidSuccessor → repented = true`), and
3. commissioning into `office` does not revoke a valid successor's lawful hold on
   `s.originalOffice`. -/
def EligibleForCommission {Agent Office : Type*}
    (s : OfficeRemovalState Agent Office) (office : Office) : Prop :=
  s.standingRestored = true ∧
  (s.cause = .temporaryInability → s.healed = true) ∧
  (s.cause = .culpableForfeitureWithValidSuccessor → s.repented = true) ∧
  (office = s.originalOffice → ∀ succ, s.currentHolder = some succ → succ = s.priorHolder)

/-- Non-revocation predicate asserting that `successor` lawfully holds `s.originalOffice`. -/
def LawfullyHoldsOriginalOffice {Agent Office : Type*}
    (s : OfficeRemovalState Agent Office) (successor : Agent) : Prop :=
  s.currentHolder = some successor

/-- Under `temporaryInability`, eligibility is withheld while unhealed and restored cleanly
for `originalOffice` once healing (`healed = true`) occurs. -/
theorem temporaryInability_healing_restores_original_office
    {Agent Office : Type*} (orig : Office) (prior : Agent) :
    let s₀ := afterTemporaryInability orig prior
    let s₁ := applyHealing s₀
    ¬ EligibleForCommission s₀ orig ∧
    s₁.healed = true ∧
    s₁.standingRestored = true ∧
    EligibleForCommission s₁ orig := by
  dsimp only
  refine ⟨?_, rfl, rfl, ⟨rfl, fun _ => rfl, ?_, ?_⟩⟩
  · intro h
    have hHealed : false = true := h.2.1 rfl
    cases hHealed
  · intro hCause
    have hNe : RemovalCause.temporaryInability = .culpableForfeitureWithValidSuccessor := hCause
    cases hNe
  · intro _ succ hHolder
    have hNone : (none : Option Agent) = some succ := hHolder
    cases hNone

/-- Under `culpableForfeitureWithValidSuccessor` (where `successor ≠ prior` lawfully holds
`orig`), all commission eligibility is blocked prior to repentance, while repentance restores
personal standing, preserves non-revocation of the valid successor's `orig`, blocks reclaiming
`orig`, and characterizes eligible commissions exactly as every distinct fresh office
`fresh ≠ orig`. -/
theorem culpableForfeiture_repentance_restores_standing_and_fresh_commission
    {Agent Office : Type*} (orig : Office) (prior successor : Agent)
    (hSucc : successor ≠ prior) :
    let t₀ := afterCulpableForfeiture orig prior successor
    let t₁ := applyRepentance t₀
    (∀ o : Office, ¬ EligibleForCommission t₀ o) ∧
    t₁.repented = true ∧
    t₁.standingRestored = true ∧
    LawfullyHoldsOriginalOffice t₁ successor ∧
    ¬ EligibleForCommission t₁ orig ∧
    ∀ fresh : Office, EligibleForCommission t₁ fresh ↔ fresh ≠ orig := by
  dsimp only
  refine ⟨?_, rfl, rfl, rfl, ?_, ?_⟩
  · intro _ h
    have hStand : false = true := h.1
    cases hStand
  · intro h
    have hEq : successor = prior := h.2.2.2 rfl successor rfl
    exact hSucc hEq
  · intro fresh
    constructor
    · intro h hEq
      exact hSucc (h.2.2.2 hEq successor rfl)
    · intro hne
      refine ⟨rfl, ?_, fun _ => rfl, ?_⟩
      · intro hCause
        have hNe : RemovalCause.culpableForfeitureWithValidSuccessor = .temporaryInability := hCause
        cases hNe
      · intro hEq
        exact False.elim (hne hEq)

/-- Inability-vs-culpable office recommission asymmetry theorem:
for any distinct offices `freshOffice ≠ originalOffice` and distinct agents
`successor ≠ priorHolder`:
1. Under `temporaryInability`, healing (`healed = true`) restores eligibility for
   `originalOffice` cleanly.
2. Under `culpableForfeitureWithValidSuccessor` (where `successor` lawfully holds
   `originalOffice`), repentance restores personal standing, preserves non-revocation of the
   valid successor's transferred `originalOffice`, denies displacement of `originalOffice`,
   and grants eligibility for the distinct fresh commission `freshOffice`. -/
theorem inability_vs_culpable_recommission_asymmetry
    {Agent Office : Type*}
    (originalOffice freshOffice : Office) (hFresh : freshOffice ≠ originalOffice)
    (priorHolder successor : Agent) (hSucc : successor ≠ priorHolder) :
    let s_healed := applyHealing (afterTemporaryInability originalOffice priorHolder)
    let t_repented := applyRepentance
      (afterCulpableForfeiture originalOffice priorHolder successor)
    s_healed.healed = true ∧
    s_healed.standingRestored = true ∧
    EligibleForCommission s_healed originalOffice ∧
    t_repented.repented = true ∧
    t_repented.standingRestored = true ∧
    LawfullyHoldsOriginalOffice t_repented successor ∧
    ¬ EligibleForCommission t_repented originalOffice ∧
    EligibleForCommission t_repented freshOffice := by
  dsimp only
  obtain ⟨_, hHealed, hStandS, hEligOrig⟩ :=
    temporaryInability_healing_restores_original_office originalOffice priorHolder
  obtain ⟨_, hRep, hStandT, hLawful, hNotOrig, hIffFresh⟩ :=
    culpableForfeiture_repentance_restores_standing_and_fresh_commission
      originalOffice priorHolder successor hSucc
  exact ⟨hHealed, hStandS, hEligOrig, hRep, hStandT, hLawful, hNotOrig,
    (hIffFresh freshOffice).mpr hFresh⟩

/-- Concrete non-vacuity witness on two distinct offices (`false` vs `true`) and two distinct
agents (`false` prior holder vs `true` lawful successor). -/
theorem inability_vs_culpable_recommission_witness :
    let s_healed := applyHealing (afterTemporaryInability false false)
    let t_repented := applyRepentance (afterCulpableForfeiture false false true)
    EligibleForCommission s_healed false ∧
    t_repented.standingRestored = true ∧
    LawfullyHoldsOriginalOffice t_repented true ∧
    ¬ EligibleForCommission t_repented false ∧
    EligibleForCommission t_repented true := by
  dsimp only
  obtain ⟨_, _, hOrig, _, hStandT, hLawful, hNotOrig, hFresh⟩ :=
    inability_vs_culpable_recommission_asymmetry (Agent := Bool) (Office := Bool)
      false true (by decide) false true (by decide)
  exact ⟨hOrig, hStandT, hLawful, hNotOrig, hFresh⟩

end InabilityVsCulpableRecommission

end DDF.FrontierDiscovery.PartialOrderNonValorizationAndConsummatedAuthorship
