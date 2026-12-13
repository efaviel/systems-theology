import DDF.Meta.KernelHygieneAndVacuityAudit
import DDF.UnifiedReality.CrossLayerSpine.CrossLayerConstraintDiscovery
import DDF.UnifiedReality.MindBioAndFormation.BioPlanetaryAndClinicalMirage
import DDF.FrontierDiscovery.ConcurrentDualAxisDiscernmentAndCorporateEquilibria
import DDF.UnifiedReality.MindBioAndFormation.ThermoBioEconCoupling
import DDF.DeepReality.OptimalControlAndBellmanOptimality
import Mathlib.Probability.Distributions.Exponential
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.BorelCantelli
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecificLimits.Normed
import Lean.Util.CollectAxioms

/-!
# Contingent k-Implementation, Thermodynamic-Credit Stochastic Ruin, and Sharp Forestry Cutoffs

This module establishes three cross-layer formal collisions over Mathlib and existing DDF modules:

1. **Zero-Realized-Cost Contingent k-Implementation Rescuing Captured Hosts (Selected Equilibrium)**:
   Formalizes Monderer-Tennenholtz singleton k-implementation with nonnegative contingent transfer
   schedules `T : (Fin n → Action) → Fin n → ℝ≥0`, weak-dominance implementation, realized
   equilibrium payment, and Nikaido-Isoda unilateral deviation regret. Proves the minimal
   realized-cost singleton k-implementation theorem showing that the least realized spend equals
   the Nikaido-Isoda regret and vanishes identically at every pure Nash equilibrium. Colliding
   directly with `ConcurrentDualAxisDiscernmentAndCorporateEquilibria.capturePayoff` and
   `DDF.UnifiedReality.MindBioAndFormation.BioPlanetaryAndClinicalMirage.coherenceHost` at `n = 6` (`v = 1/72`, where
   unconditional `fundedExit` fails), proves `allDisclose` is already a pure Nash equilibrium with
   zero regret and constructs an explicit off-equilibrium disclosure indemnity schedule that weakly
   dominantly implements `allDisclose`, strictly eliminates `allComply`, and incurs zero realized
   spend at the **selected `allDisclose` equilibrium**, preserving `100%` of the host restoration
   budget `v = 1/72` on that equilibrium. A companion caveat theorem
   (`coherenceHost_n6_second_equilibrium_collateral_risk`) explicitly certifies that weak-dominance
   implementation also admits an alternative mixed pure Nash equilibrium (1 complier, 5 disclosers)
   whose contingent payment `3601/720` strictly exceeds `v = 1/72`, isolating why equilibrium
   selection, strict-dominance margins, or external escrow sizing is required for equilibrium-wide
   collateral guarantees.

2. **Thermodynamic-Credit Pollaczek-Khinchine Volterra Ruin Series Floor and Weak-Ruin Process**:
   Derives the exact exponential Pollaczek-Khinchine compound-geometric Volterra series identity
   from first principles via iterated Volterra integral convolutions (`iteratedExpCum`), defective
   Volterra contraction uniqueness (`volterra_contraction_unique`), and
   `pkStrictRuin ρ β u = ρ * Real.exp (-(1 - ρ) * β * u)` on the valid subcritical domain
   `0 < ρ < 1, 0 < β, 0 ≤ u` (with `pkStrictRuin ρ β 0 = ρ`), paired with the measure-theoretic
   zero-reserve ultimate weak-ruin `= 1` theorem (`canonicalExpProduct_zero_weakRuin`) and
   almost-sure non-explosion of cumulative exponential arrival epochs
   (`canonicalExpProduct_ae_nonExplosive`) on the canonical exponential product space
   `Measure.infinitePi (fun _ : ℕ => (expMeasure lam).prod (expMeasure β))`. Connecting the Volterra
   renewal integral equation to the continuous-time process-level strict ruin event
   `{ω | ∃ t ≥ 0, R(t, ω) < 0}` is a separate process-level step not proved in this module.
   Colliding directly with `DDF.UnifiedReality.MindBioAndFormation.ThermoBioEconCoupling.thermo_bio_econ_frontier_master`, proves the exact
   funded-premium Volterra buffer equivalence `pkStrictRuin ρActual β u ≤ ε ↔ ruinBufferFloor ≤ u`
   (for `0 < ε < ρActual`) using actual incurred entropy expenditure `actualEntropyCost`, together
   with the optimistic upper bound on available premium (and necessary lower bound on required
   buffer) obtained by substituting the TUR lower bound `turFloor`, plus an explicit witness
   (`tur_lower_bound_optimistic_net_profit_gap_witness`) showing that substituting `turFloor` alone
   can reverse the net-profit test. Exhibits the canonical zero-buffer deterministic mirage witness
   (`lam = 1, β = 2, B = 10`, total deterministic + incurred entropy load `9`, `c = 1`, `ρ = 1/2`,
   `ProtectedPayoff` holds at `u = 0` while the Volterra series is `1/2`, measure-theoretic weak
   ruin is `1`, and bounding the Volterra series at most `1/20` requires `u ≥ Real.log 10`), and
   proves scalar load-sensitivity divergence of `ruinBufferFloor` to `+∞` as residual premium
   approaches `lam / β` from above.

3. **Infinite-Horizon Sharp Forestry Cutoff, Random-Maturation Value Reversal, and Constrained-MDP
   Deterministic Breakdown**:
   Upgrades `OptimalControlAndBellmanOptimality.MaturingStock.rotation_beats_immediate` by proving
   convergence of rotation along even horizons `2 * n` (with immediate harvest equal to `1` at
   every positive horizon `k + 1`) and the exact infinite-horizon two-step rotation cutoff
   `Real.sqrt 5 - 2 < β` (strictly sharpening `1/4` with an explicit sub-quarter witness
   `β = 6/25`), proves a strict value-ordering reversal at `β = 1/4` comparing deterministic
   two-step rotation (`16/15 > 1`) against immediate harvest (`1`), persistent (fully correlated)
   `{2, 3}` random maturation (`208/315 < 1`), and i.i.d. independent-cycle `{2, 3}` random
   maturation (`80/123 < 1`), and proves a sharp constrained-MDP deterministic optimality breakdown
   witness on a two-action finite MDP with one terminal safety constraint where randomized mixing
   attains `5/2` while every safe deterministic policy is capped at `1`.

## Apache-2.0 Attribution

Parts of Section 1 (weak dominance, singleton k-implementation, Nikaido-Isoda regret lower bounds,
and the constructive optimal contingent transfer schedule) are adapted from Google DeepMind's
Apache-2.0 `formal-papers` (`PaperLib.Optimization.GameTheory.KImplementation`,
Copyright 2026 Google LLC, Apache License 2.0).

Parts of Section 2 (defective Volterra contraction uniqueness, exponential Volterra integral
solution verification, and canonical exponential product-space zero-reserve weak ruin) are adapted
from Google DeepMind's Apache-2.0 `formal-papers`
(`PaperLib.Probability.Renewal.PollaczekKhinchine.Volterra` and
`PaperLib.Probability.Renewal.PollaczekKhinchine.Ruin`,
Copyright 2026 Google LLC, Apache License 2.0).
-/

namespace DDF.UnifiedReality.JusticeAndInstitutions.ContingentKImplementationAndStochasticRuin

noncomputable section

open Finset Filter MeasureTheory Set ProbabilityTheory
open scoped BigOperators NNReal ENNReal Topology

/-! ## Section 1: Zero-Realized-Cost Contingent k-Implementation and Host Rescue -/

section ContingentKImplementation

/-- Nonnegative contingent transfer schedule assigning a nonnegative payment to each player `i`
at each action profile `s : Fin n → Action`. -/
abbrev TransferSchedule (n : ℕ) (Action : Type) := (Fin n → Action) → Fin n → ℝ≥0

/-- Payoff profile augmented by a nonnegative contingent transfer schedule `T`. -/
def transferPayoff {n : ℕ} {Action : Type}
    (u : Fin n → (Fin n → Action) → ℝ) (T : TransferSchedule n Action)
    (i : Fin n) (s : Fin n → Action) : ℝ :=
  u i s + (T s i : ℝ)

/-- Pure-strategy Nash equilibrium in a finite normal-form game over `Fin n`. -/
def IsNormalFormNash {n : ℕ} {Action : Type}
    (u : Fin n → (Fin n → Action) → ℝ) (sStar : Fin n → Action) : Prop :=
  ∀ (i : Fin n) (a' : Action), u i (Function.update sStar i a') ≤ u i sStar

/-- Action `y` weakly dominates action `z` for player `i` across all action profiles. -/
def WeaklyDominates {n : ℕ} {Action : Type}
    (u : Fin n → (Fin n → Action) → ℝ) (i : Fin n) (y z : Action) : Prop :=
  (∀ s : Fin n → Action, u i (Function.update s i z) ≤ u i (Function.update s i y)) ∧
  ∃ s : Fin n → Action, u i (Function.update s i z) < u i (Function.update s i y)

/-- Action `y` is weakly dominant for player `i` if it weakly dominates every distinct action. -/
def IsWeaklyDominant {n : ℕ} {Action : Type}
    (u : Fin n → (Fin n → Action) → ℝ) (i : Fin n) (y : Action) : Prop :=
  ∀ z : Action, z ≠ y → WeaklyDominates u i y z

/-- Monderer-Tennenholtz singleton k-implementation: nonnegative transfer schedule `T` makes
`sStar i` weakly dominant for every player `i` in `transferPayoff u T`. -/
def IsSingletonKImplementation {n : ℕ} {Action : Type}
    (u : Fin n → (Fin n → Action) → ℝ) (sStar : Fin n → Action)
    (T : TransferSchedule n Action) : Prop :=
  ∀ i : Fin n, IsWeaklyDominant (transferPayoff u T) i (sStar i)

/-- Total realized equilibrium payment `∑ i, (T sStar i : ℝ)` paid at target profile `sStar`. -/
def realizedPayment {n : ℕ} {Action : Type}
    (T : TransferSchedule n Action) (sStar : Fin n → Action) : ℝ :=
  ∑ i : Fin n, (T sStar i : ℝ)

/-- Per-player unilateral deviation regret `sup_{a'} (u_i(a', s_{-i}) - u_i(s))` on a finite
nonempty action space. -/
def playerRegret {n : ℕ} {Action : Type} [Fintype Action] [Nonempty Action]
    (u : Fin n → (Fin n → Action) → ℝ) (i : Fin n) (s : Fin n → Action) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun a' => u i (Function.update s i a') - u i s)

/-- Aggregate Nikaido-Isoda unilateral deviation regret `∑ i, playerRegret u i s`. -/
def nikaidoIsodaRegret {n : ℕ} {Action : Type} [Fintype Action] [Nonempty Action]
    (u : Fin n → (Fin n → Action) → ℝ) (s : Fin n → Action) : ℝ :=
  ∑ i : Fin n, playerRegret u i s

theorem playerRegret_nonneg {n : ℕ} {Action : Type} [Fintype Action] [Nonempty Action]
    (u : Fin n → (Fin n → Action) → ℝ) (i : Fin n) (s : Fin n → Action) :
    0 ≤ playerRegret u i s := by
  have h0 : u i (Function.update s i (s i)) - u i s = 0 := by
    rw [Function.update_eq_self, sub_self]
  rw [← h0]
  exact Finset.le_sup' (f := fun a' => u i (Function.update s i a') - u i s) (Finset.mem_univ (s i))

theorem playerRegret_eq_max_zero {n : ℕ} {Action : Type} [Fintype Action] [Nonempty Action]
    (u : Fin n → (Fin n → Action) → ℝ) (i : Fin n) (s : Fin n → Action) :
    playerRegret u i s =
      max 0 (Finset.univ.sup' Finset.univ_nonempty
        (fun a' => u i (Function.update s i a') - u i s)) :=
  (max_eq_right (playerRegret_nonneg u i s)).symm

theorem deviation_gain_le_playerRegret {n : ℕ} {Action : Type} [Fintype Action] [Nonempty Action]
    (u : Fin n → (Fin n → Action) → ℝ) (i : Fin n) (s : Fin n → Action) (a' : Action) :
    u i (Function.update s i a') - u i s ≤ playerRegret u i s :=
  Finset.le_sup' (f := fun b => u i (Function.update s i b) - u i s) (Finset.mem_univ a')

theorem playerRegret_eq_zero_iff {n : ℕ} {Action : Type} [Fintype Action] [Nonempty Action]
    (u : Fin n → (Fin n → Action) → ℝ) (i : Fin n) (s : Fin n → Action) :
    playerRegret u i s = 0 ↔ ∀ a' : Action, u i (Function.update s i a') ≤ u i s := by
  constructor
  · intro h0 a'
    have hle := deviation_gain_le_playerRegret u i s a'
    linarith
  · intro hle
    apply le_antisymm _ (playerRegret_nonneg u i s)
    exact Finset.sup'_le _ _ fun a' _ => sub_nonpos.mpr (hle a')

theorem nikaidoIsodaRegret_eq_zero_iff_isNormalFormNash
    {n : ℕ} {Action : Type} [Fintype Action] [Nonempty Action]
    (u : Fin n → (Fin n → Action) → ℝ) (sStar : Fin n → Action) :
    nikaidoIsodaRegret u sStar = 0 ↔ IsNormalFormNash u sStar := by
  unfold nikaidoIsodaRegret IsNormalFormNash
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ => playerRegret_nonneg u i sStar)]
  constructor
  · intro h i a'
    exact (playerRegret_eq_zero_iff u i sStar).mp (h i (Finset.mem_univ i)) a'
  · intro h i _
    exact (playerRegret_eq_zero_iff u i sStar).mpr (h i)

theorem IsSingletonKImplementation.isNormalFormNash
    {n : ℕ} {Action : Type} {u : Fin n → (Fin n → Action) → ℝ}
    {sStar : Fin n → Action} {T : TransferSchedule n Action}
    (h : IsSingletonKImplementation u sStar T) :
    IsNormalFormNash (transferPayoff u T) sStar := by
  intro i a'
  by_cases ha : a' = sStar i
  · subst ha
    rw [Function.update_eq_self]
  · have hdom := (h i a' ha).1 sStar
    simpa only [Function.update_eq_self] using hdom

theorem playerRegret_le_of_isSingletonKImplementation
    {n : ℕ} {Action : Type} [Fintype Action] [Nonempty Action]
    {u : Fin n → (Fin n → Action) → ℝ} {sStar : Fin n → Action}
    {T : TransferSchedule n Action}
    (h : IsSingletonKImplementation u sStar T) (i : Fin n) :
    playerRegret u i sStar ≤ (T sStar i : ℝ) := by
  have hNash := h.isNormalFormNash
  unfold playerRegret
  refine Finset.sup'_le _ _ fun a' _ => ?_
  have hle : u i (Function.update sStar i a') + (T (Function.update sStar i a') i : ℝ) ≤
      u i sStar + (T sStar i : ℝ) := hNash i a'
  have hnn : (0 : ℝ) ≤ (T (Function.update sStar i a') i : ℝ) := (T _ i).coe_nonneg
  linarith

theorem nikaidoIsodaRegret_le_realizedPayment_of_isSingletonKImplementation
    {n : ℕ} {Action : Type} [Fintype Action] [Nonempty Action]
    {u : Fin n → (Fin n → Action) → ℝ} {sStar : Fin n → Action}
    {T : TransferSchedule n Action}
    (h : IsSingletonKImplementation u sStar T) :
    nikaidoIsodaRegret u sStar ≤ realizedPayment T sStar := by
  unfold nikaidoIsodaRegret realizedPayment
  exact Finset.sum_le_sum fun i _ => playerRegret_le_of_isSingletonKImplementation h i

/-- Constructive Monderer-Tennenholtz optimal contingent transfer schedule implementing `sStar`:
pays `0` whenever `s i ≠ sStar i`, pays exact unilateral regret `playerRegret u i sStar` at
`s = sStar`, and pays `playerRegret u i s + 1` at off-equilibrium profiles `s ≠ sStar` where
`s i = sStar i`. -/
def optimalSingletonTransfer {n : ℕ} {Action : Type} [Fintype Action] [Nonempty Action]
    [DecidableEq Action] (u : Fin n → (Fin n → Action) → ℝ) (sStar : Fin n → Action) :
    TransferSchedule n Action :=
  fun s i =>
    if s i = sStar i then
      if s = sStar then
        ⟨playerRegret u i sStar, playerRegret_nonneg u i sStar⟩
      else
        ⟨playerRegret u i s + 1, by linarith [playerRegret_nonneg u i s]⟩
    else
      0

theorem optimalSingletonTransfer_apply_self
    {n : ℕ} {Action : Type} [Fintype Action] [Nonempty Action] [DecidableEq Action]
    (u : Fin n → (Fin n → Action) → ℝ) (sStar : Fin n → Action) (i : Fin n) :
    (optimalSingletonTransfer u sStar sStar i : ℝ) = playerRegret u i sStar := by
  simp [optimalSingletonTransfer]
  rfl

theorem optimalSingletonTransfer_apply_ne
    {n : ℕ} {Action : Type} [Fintype Action] [Nonempty Action] [DecidableEq Action]
    (u : Fin n → (Fin n → Action) → ℝ) (sStar : Fin n → Action) {s : Fin n → Action}
    {i : Fin n} (h : s i ≠ sStar i) :
    (optimalSingletonTransfer u sStar s i : ℝ) = 0 := by
  simp [optimalSingletonTransfer, h]

theorem optimalSingletonTransfer_apply_eq_of_ne
    {n : ℕ} {Action : Type} [Fintype Action] [Nonempty Action] [DecidableEq Action]
    (u : Fin n → (Fin n → Action) → ℝ) (sStar : Fin n → Action) {s : Fin n → Action}
    {i : Fin n} (hi : s i = sStar i) (hs : s ≠ sStar) :
    (optimalSingletonTransfer u sStar s i : ℝ) = playerRegret u i s + 1 := by
  simp [optimalSingletonTransfer, hi, hs]
  rfl

theorem isSingletonKImplementation_optimalSingletonTransfer
    {n : ℕ} (hn : 2 ≤ n) {Action : Type} [Fintype Action] [DecidableEq Action]
    [Nontrivial Action] (u : Fin n → (Fin n → Action) → ℝ) (sStar : Fin n → Action) :
    IsSingletonKImplementation u sStar (optimalSingletonTransfer u sStar) := by
  intro i z hz
  refine ⟨?_, ?_⟩
  · intro s
    unfold transferPayoff
    have hTz : (optimalSingletonTransfer u sStar (Function.update s i z) i : ℝ) = 0 :=
      optimalSingletonTransfer_apply_ne u sStar (by simpa only [Function.update_self] using hz)
    have hgain : u i (Function.update s i z) - u i (Function.update s i (sStar i)) ≤
        playerRegret u i (Function.update s i (sStar i)) := by
      have h := deviation_gain_le_playerRegret u i (Function.update s i (sStar i)) z
      simpa only [Function.update_idem] using h
    rw [hTz]
    by_cases hEq : Function.update s i (sStar i) = sStar
    · rw [hEq, optimalSingletonTransfer_apply_self]
      rw [hEq] at hgain
      linarith
    · rw [optimalSingletonTransfer_apply_eq_of_ne u sStar (Function.update_self i (sStar i) s) hEq]
      linarith
  · have hne_j : ∃ j : Fin n, j ≠ i := by
      by_cases hi : i.val = 0
      · exact ⟨⟨1, by omega⟩, fun h => by have hv : (1 : ℕ) = i.val := congrArg Fin.val h; omega⟩
      · exact ⟨⟨0, by omega⟩, fun h => by have hv : (0 : ℕ) = i.val := congrArg Fin.val h; omega⟩
    obtain ⟨j, hji⟩ := hne_j
    obtain ⟨aAlt, haAlt⟩ := exists_ne (sStar j)
    refine ⟨Function.update sStar j aAlt, ?_⟩
    unfold transferPayoff
    let sAlt := Function.update sStar j aAlt
    have hupd_ne : Function.update sAlt i (sStar i) ≠ sStar := by
      intro hEq
      have hj := congrFun hEq j
      rw [Function.update_of_ne hji] at hj
      dsimp only [sAlt] at hj
      rw [Function.update_self] at hj
      exact haAlt hj
    have hTz : (optimalSingletonTransfer u sStar (Function.update sAlt i z) i : ℝ) = 0 :=
      optimalSingletonTransfer_apply_ne u sStar (by simpa only [Function.update_self] using hz)
    have hTs : (optimalSingletonTransfer u sStar (Function.update sAlt i (sStar i)) i : ℝ) =
        playerRegret u i (Function.update sAlt i (sStar i)) + 1 :=
      optimalSingletonTransfer_apply_eq_of_ne u sStar (Function.update_self i (sStar i) sAlt)
        hupd_ne
    have hgain : u i (Function.update sAlt i z) - u i (Function.update sAlt i (sStar i)) ≤
        playerRegret u i (Function.update sAlt i (sStar i)) := by
      have h := deviation_gain_le_playerRegret u i (Function.update sAlt i (sStar i)) z
      simpa only [Function.update_idem] using h
    rw [hTz, hTs]
    linarith

theorem realizedPayment_optimalSingletonTransfer
    {n : ℕ} {Action : Type} [Fintype Action] [Nonempty Action] [DecidableEq Action]
    (u : Fin n → (Fin n → Action) → ℝ) (sStar : Fin n → Action) :
    realizedPayment (optimalSingletonTransfer u sStar) sStar = nikaidoIsodaRegret u sStar := by
  unfold realizedPayment nikaidoIsodaRegret
  exact Finset.sum_congr rfl fun i _ => optimalSingletonTransfer_apply_self u sStar i

/-- **Minimal Realized-Cost Singleton k-Implementation Theorem**: in any finite game with `2 ≤ n`
players and nontrivial action spaces, the minimum realized equilibrium payment across all
nonnegative singleton k-implementations of `sStar` is attained by `optimalSingletonTransfer` and
equals `∑ i, max 0 (sup_{a'} (u_i(a', s*_{-i}) - u_i(s*))) = nikaidoIsodaRegret u sStar`. -/
theorem isLeast_realizedPayment_singletonKImplementation
    {n : ℕ} (hn : 2 ≤ n) {Action : Type} [Fintype Action] [DecidableEq Action]
    [Nontrivial Action] (u : Fin n → (Fin n → Action) → ℝ) (sStar : Fin n → Action) :
    IsLeast {p : ℝ | ∃ T : TransferSchedule n Action,
        IsSingletonKImplementation u sStar T ∧ realizedPayment T sStar = p}
      (∑ i : Fin n, max 0 (Finset.univ.sup' Finset.univ_nonempty
        (fun a' => u i (Function.update sStar i a') - u i sStar))) := by
  have hEq : (∑ i : Fin n, max 0 (Finset.univ.sup' Finset.univ_nonempty
      (fun a' => u i (Function.update sStar i a') - u i sStar))) = nikaidoIsodaRegret u sStar := by
    unfold nikaidoIsodaRegret
    exact Finset.sum_congr rfl fun i _ => (playerRegret_eq_max_zero u i sStar).symm
  rw [hEq]
  refine ⟨⟨optimalSingletonTransfer u sStar,
    isSingletonKImplementation_optimalSingletonTransfer hn u sStar,
    realizedPayment_optimalSingletonTransfer u sStar⟩, ?_⟩
  rintro p ⟨T, hT, rfl⟩
  exact nikaidoIsodaRegret_le_realizedPayment_of_isSingletonKImplementation hT

/-- **Zero Minimum Realized Spend Characterization**: in any finite game with `2 ≤ n` players
and nontrivial action spaces, the minimum realized equilibrium payment across all nonnegative
singleton k-implementations of `sStar` equals `0` if and only if `sStar` is already a pure Nash
equilibrium of `u`. -/
theorem isLeast_realizedPayment_zero_iff_nash
    {n : ℕ} (hn : 2 ≤ n) {Action : Type} [Fintype Action] [DecidableEq Action]
    [Nontrivial Action] (u : Fin n → (Fin n → Action) → ℝ) (sStar : Fin n → Action) :
    IsLeast {p : ℝ | ∃ T : TransferSchedule n Action,
        IsSingletonKImplementation u sStar T ∧ realizedPayment T sStar = p} 0 ↔
      IsNormalFormNash u sStar := by
  have hLeast := isLeast_realizedPayment_singletonKImplementation hn u sStar
  have hEq : (∑ i : Fin n, max 0 (Finset.univ.sup' Finset.univ_nonempty
      (fun a' => u i (Function.update sStar i a') - u i sStar))) = nikaidoIsodaRegret u sStar := by
    unfold nikaidoIsodaRegret
    exact Finset.sum_congr rfl fun i _ => (playerRegret_eq_max_zero u i sStar).symm
  rw [hEq] at hLeast
  constructor
  · intro h0
    exact (nikaidoIsodaRegret_eq_zero_iff_isNormalFormNash u sStar).mp (hLeast.unique h0)
  · intro hNash
    rwa [(nikaidoIsodaRegret_eq_zero_iff_isNormalFormNash u sStar).mpr hNash] at hLeast

/-- **Zero-Realized-Cost Nash k-Implementation Theorem**: whenever `sStar` is already a pure Nash
equilibrium of `u`, `optimalSingletonTransfer u sStar` weakly dominantly implements `sStar` at
exact realized equilibrium spend `0`, paying `0` to every player on `sStar`. -/
theorem zero_realized_cost_kImplementation_of_nash
    {n : ℕ} (hn : 2 ≤ n) {Action : Type} [Fintype Action] [DecidableEq Action]
    [Nontrivial Action] {u : Fin n → (Fin n → Action) → ℝ} {sStar : Fin n → Action}
    (hNash : IsNormalFormNash u sStar) :
    IsSingletonKImplementation u sStar (optimalSingletonTransfer u sStar) ∧
    realizedPayment (optimalSingletonTransfer u sStar) sStar = 0 ∧
    (∀ i : Fin n, (optimalSingletonTransfer u sStar sStar i : ℝ) = 0) := by
  have hReg0 : nikaidoIsodaRegret u sStar = 0 :=
    (nikaidoIsodaRegret_eq_zero_iff_isNormalFormNash u sStar).mpr hNash
  refine ⟨isSingletonKImplementation_optimalSingletonTransfer hn u sStar,
    (realizedPayment_optimalSingletonTransfer u sStar).trans hReg0, fun i => ?_⟩
  rw [optimalSingletonTransfer_apply_self]
  exact (playerRegret_eq_zero_iff u i sStar).mpr (hNash i)

/-! ### Collision 1B: Direct Rescue of `coherenceHost` at `n = 6` (`v = 1/72`) -/

open DDF.FrontierDiscovery.ConcurrentDualAxisDiscernmentAndCorporateEquilibria
open DDF.UnifiedReality.MindBioAndFormation.BioPlanetaryAndClinicalMirage
open DDF.FrontierDiscovery.LocalVsGlobalViabilityOptimizationDivergence

private instance instFintypeOfficeAction : Fintype OfficeAction :=
  ⟨{.comply, .disclose}, fun a => by cases a <;> simp⟩

private instance instNontrivialOfficeAction : Nontrivial OfficeAction :=
  ⟨⟨.comply, .disclose, fun h => OfficeAction.noConfusion h⟩⟩

private theorem deviate_eq_update {n : ℕ} (a : Fin n → OfficeAction) (i : Fin n)
    (act : OfficeAction) :
    deviate a i act = Function.update a i act := by
  funext j
  by_cases hji : j = i
  · subst hji; simp [deviate]
  · simp [deviate, hji]

/-- Under nonnegative harm, harm sensitivity, and compliance sanction, `allDisclose` is already a
pure Nash equilibrium of `capturePayoff` with zero Nikaido-Isoda unilateral deviation regret. -/
theorem capturePayoff_allDisclose_isNormalFormNash_and_zero_regret
    {n : ℕ} {h₀ : ℝ} (hh₀ : 0 ≤ h₀) (w r s : Fin n → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hs : ∀ i, 0 ≤ s i) :
    IsNormalFormNash (capturePayoff h₀ w r s) allDisclose ∧
    nikaidoIsodaRegret (capturePayoff h₀ w r s) allDisclose = 0 := by
  have hNash : IsNormalFormNash (capturePayoff h₀ w r s) allDisclose := by
    intro i act
    rw [← deviate_eq_update]
    cases act with
    | disclose =>
      exact le_of_eq (congrArg (capturePayoff h₀ w r s i) (deviate_eq_self allDisclose i))
    | comply =>
      rw [capturePayoff_deviate_allDisclose_comply, capturePayoff_allDisclose]
      have hwh : 0 ≤ w i * h₀ := mul_nonneg (hw i) hh₀
      linarith [hs i]
  exact ⟨hNash, (nikaidoIsodaRegret_eq_zero_iff_isNormalFormNash _ _).mpr hNash⟩

/-- Explicit off-equilibrium whistleblower indemnity schedule: compensates any disclosing officer
by `r i + bonus` strictly when at least one peer complies, and pays `0` whenever all peers disclose
or when officer `i` complies. -/
def contingentWhistleblowerIndemnity {n : ℕ} (r : Fin n → ℝ) (hr : ∀ i, 0 ≤ r i)
    (bonus : ℝ) (hbonus : 0 < bonus) : TransferSchedule n OfficeAction :=
  fun a i =>
    if a i = .disclose ∧ ∃ j : Fin n, a j = .comply then
      ⟨r i + bonus, by linarith [hr i]⟩
    else
      0

theorem contingentWhistleblowerIndemnity_realized_zero {n : ℕ} (r : Fin n → ℝ)
    (hr : ∀ i, 0 ≤ r i) (bonus : ℝ) (hbonus : 0 < bonus) :
    realizedPayment (contingentWhistleblowerIndemnity r hr bonus hbonus) allDisclose = 0 := by
  unfold realizedPayment
  apply Finset.sum_eq_zero
  intro i _
  have hnot : ¬ (allDisclose i = .disclose ∧ ∃ j : Fin n, allDisclose j = .comply) := by
    rintro ⟨_, j, hj⟩
    exact OfficeAction.noConfusion hj
  simp [contingentWhistleblowerIndemnity, hnot]

/-- **Explicit Contingent Whistleblower Indemnity Theorem**: for any `n ≥ 2` and nonnegative
`h₀, w, r, s`, `contingentWhistleblowerIndemnity r hr bonus hbonus` weakly dominantly implements
`allDisclose` in `capturePayoff h₀ w r s`, strictly eliminates `allComply` as a pure Nash
equilibrium, and incurs `0` realized equilibrium payment at `allDisclose`. -/
theorem contingent_indemnity_implements_allDisclose
    {n : ℕ} (hn : 2 ≤ n) {h₀ : ℝ} (hh₀ : 0 ≤ h₀) (w r s : Fin n → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hr : ∀ i, 0 ≤ r i) (hs : ∀ i, 0 ≤ s i)
    {bonus : ℝ} (hbonus : 0 < bonus) :
    let T := contingentWhistleblowerIndemnity r hr bonus hbonus
    IsSingletonKImplementation (capturePayoff h₀ w r s) allDisclose T ∧
    ¬ IsNormalFormNash (transferPayoff (capturePayoff h₀ w r s) T) allComply ∧
    realizedPayment T allDisclose = 0 := by
  intro T
  have hstrict_of_peer : ∀ (i : Fin n) (a : Fin n → OfficeAction),
      (∃ j : Fin n, j ≠ i ∧ a j = .comply) →
      transferPayoff (capturePayoff h₀ w r s) T i (Function.update a i .comply) <
        transferPayoff (capturePayoff h₀ w r s) T i (Function.update a i .disclose) := by
    intro i a ⟨j, hji, hjc⟩
    let aC := Function.update a i .comply
    let aD := Function.update a i .disclose
    have haCi : aC i = .comply := Function.update_self i .comply a
    have haDi : aD i = .disclose := Function.update_self i .disclose a
    have haDj : aD j = .comply := by
      dsimp only [aD]; rw [Function.update_of_ne hji]; exact hjc
    have hTC : (T aC i : ℝ) = 0 := by
      have hnot : ¬ (aC i = .disclose ∧ ∃ k : Fin n, aC k = .comply) := by
        intro h; rw [haCi] at h; exact OfficeAction.noConfusion h.1
      simp [T, contingentWhistleblowerIndemnity, hnot]
    have hTD : (T aD i : ℝ) = r i + bonus := by
      have hyes : aD i = .disclose ∧ ∃ k : Fin n, aD k = .comply := ⟨haDi, j, haDj⟩
      simp [T, contingentWhistleblowerIndemnity, hyes]
      rfl
    have haC_eq : deviate aC i .disclose = aD := by
      rw [deviate_eq_update]
      funext k
      dsimp only [aC, aD]
      by_cases hk : k = i
      · subst hk; simp
      · simp [hk]
    have hstep := captureHarm_step_of_comply h₀ aC i haCi
    rw [haC_eq] at hstep
    have hc_ge : 1 ≤ complyCount aC := by
      have hm := complyCount_deviate_of_comply_to_disclose aC i haCi
      omega
    have h2c : (0 : ℝ) ≤ 2 * (complyCount aC : ℝ) - 1 := by
      have hcR : (1 : ℝ) ≤ (complyCount aC : ℝ) := by exact_mod_cast hc_ge
      linarith
    have hharm_le : captureHarm h₀ aD ≤ captureHarm h₀ aC := by
      have hprod : 0 ≤ h₀ * (2 * (complyCount aC : ℝ) - 1) := mul_nonneg hh₀ h2c
      linarith
    have hpayC : capturePayoff h₀ w r s i aC = -(w i * captureHarm h₀ aC) - s i := by
      have hnot : ¬ (aC i = .disclose ∧ ∃ k : Fin n, aC k = .comply) := by
        intro h; rw [haCi] at h; exact OfficeAction.noConfusion h.1
      dsimp only [capturePayoff]
      rw [ite_eq_right hnot, ite_eq_left haCi]
      ring
    have hpayD : capturePayoff h₀ w r s i aD = -(w i * captureHarm h₀ aD) - r i := by
      have hyes : aD i = .disclose ∧ ∃ k : Fin n, aD k = .comply := ⟨haDi, j, haDj⟩
      have hnotc : ¬ (aD i = .comply) := by rw [haDi]; intro h; exact OfficeAction.noConfusion h
      dsimp only [capturePayoff]
      rw [ite_eq_left hyes, ite_eq_right hnotc]
      ring
    unfold transferPayoff
    change capturePayoff h₀ w r s i aC + (T aC i : ℝ) <
      capturePayoff h₀ w r s i aD + (T aD i : ℝ)
    rw [hpayC, hpayD, hTC, hTD]
    have hwh : w i * captureHarm h₀ aD ≤ w i * captureHarm h₀ aC :=
      mul_le_mul_of_nonneg_left hharm_le (hw i)
    linarith [hs i]
  have hImpl : IsSingletonKImplementation (capturePayoff h₀ w r s) allDisclose T := by
    intro i z hz
    have hz_comply : z = .comply := by
      cases z with
      | comply => rfl
      | disclose => exact (hz rfl).elim
    subst hz_comply
    refine ⟨?_, ?_⟩
    · intro a
      by_cases hpeer : ∃ j : Fin n, j ≠ i ∧ a j = .comply
      · exact (hstrict_of_peer i a hpeer).le
      · push Not at hpeer
        have hD_all : Function.update a i .disclose = allDisclose := by
          funext j
          by_cases hji : j = i
          · subst hji; simp [allDisclose]
          · rw [Function.update_of_ne hji]
            cases h : a j with
            | disclose => rfl
            | comply => exact (hpeer j hji h).elim
        have hC_dev : Function.update a i .comply = deviate allDisclose i .comply := by
          rw [deviate_eq_update]
          funext j
          by_cases hji : j = i
          · subst hji; simp
          · rw [Function.update_of_ne hji, Function.update_of_ne hji]
            cases h : a j with
            | disclose => rfl
            | comply => exact (hpeer j hji h).elim
        unfold transferPayoff
        change capturePayoff h₀ w r s i (Function.update a i .comply) +
            (T (Function.update a i .comply) i : ℝ) ≤
          capturePayoff h₀ w r s i (Function.update a i .disclose) +
            (T (Function.update a i .disclose) i : ℝ)
        rw [hD_all, hC_dev]
        have hTD : (T allDisclose i : ℝ) = 0 := by
          have hnot : ¬ (allDisclose i = .disclose ∧ ∃ k : Fin n, allDisclose k = .comply) := by
            rintro ⟨_, k, hk⟩; exact OfficeAction.noConfusion hk
          simp [T, contingentWhistleblowerIndemnity, hnot]
        have hTC : (T (deviate allDisclose i .comply) i : ℝ) = 0 := by
          have hnot : ¬ (deviate allDisclose i .comply i = .disclose ∧
              ∃ k : Fin n, deviate allDisclose i .comply k = .comply) := by
            intro h; have h1 := h.1; rw [deviate_self] at h1; exact OfficeAction.noConfusion h1
          simp [T, contingentWhistleblowerIndemnity, hnot]
        rw [capturePayoff_deviate_allDisclose_comply, capturePayoff_allDisclose, hTD, hTC]
        have hwh : 0 ≤ w i * h₀ := mul_nonneg (hw i) hh₀
        linarith [hs i]
    · obtain ⟨j, hji⟩ := exists_ne_of_two_le hn i
      exact ⟨allComply, hstrict_of_peer i allComply ⟨j, hji, rfl⟩⟩
  have hNoComply : ¬ IsNormalFormNash (transferPayoff (capturePayoff h₀ w r s) T) allComply := by
    intro hNash
    let i0 : Fin n := ⟨0, by omega⟩
    obtain ⟨j, hji⟩ := exists_ne_of_two_le hn i0
    have hlt := hstrict_of_peer i0 allComply ⟨j, hji, rfl⟩
    have hupdC : Function.update (allComply (n := n)) i0 .comply = allComply :=
      Function.update_eq_self i0 allComply
    rw [hupdC] at hlt
    exact (not_le_of_gt hlt) (hNash i0 .disclose)
  exact ⟨hImpl, hNoComply, contingentWhistleblowerIndemnity_realized_zero r hr bonus hbonus⟩

/-- Contingent k-implementation exit predicate parallel to `fundedExit`, scoped to the
**selected `allDisclose` equilibrium**: a host allocation `γ ∈ [0, v]` keeps the host active while
a nonnegative contingent transfer schedule `T` weakly dominantly implements `allDisclose`, strictly
eliminates `allComply`, and stays within total realized budget
`γ + realizedPayment T allDisclose ≤ v` at the selected `allDisclose` outcome. Note that this
predicate prices only `allDisclose` and does not constrain realized payments at alternative pure
Nash equilibria of `transferPayoff G.payoff T`. -/
def ContingentlyFundedExit {n : ℕ} (p : HostParams) (v : ℚ)
    (roles : Fin n → RoleTuple) (h₀ : ℝ) (w r : Fin n → ℝ)
    (access secrecy : Bool) (msg : String) : Prop :=
  let G := captureGame roles h₀ w r (fun _ => 0) access secrecy msg
  ∃ (γ : ℚ) (T : TransferSchedule n OfficeAction),
    γ ∈ Set.Icc 0 v ∧
    hostActive n p γ ∧
    IsSingletonKImplementation G.payoff allDisclose T ∧
    ¬ IsNormalFormNash (transferPayoff G.payoff T) allComply ∧
    (γ : ℝ) + realizedPayment T allDisclose ≤ (v : ℝ)

/-- **Rescue of `coherenceHost` at `n = 6` (`v = 1/72`) on the Selected `allDisclose`
Equilibrium**: on the exact parameters of `coherence_allocation_witness` (from
`BioPlanetaryAndClinicalMirage`) where unconditional `fundedExit` fails at `n = 6`, `allDisclose`
is already a pure Nash equilibrium with zero Nikaido-Isoda regret, and the explicit contingent
whistleblower indemnity weakly dominantly implements `allDisclose`, eliminates `allComply`, and
keeps `γ = 1/72` (`100%` of `v = 1/72` retained intact) with `0` realized spend **at the selected
`allDisclose` equilibrium**. See `coherenceHost_n6_second_equilibrium_collateral_risk` for the
companion caveat showing that an alternative mixed pure Nash equilibrium under `T` incurs
contingent payment `3601/720 > 1/72`. -/
theorem coherenceHost_n6_contingent_kimpl_rescue :
    ∃ role : RoleTuple,
      ¬ fundedExit coherenceHost (1 / 72) (n := 6) (fun _ => role) 0 (fun _ => 0)
          (fun _ => 1 / 3600) true false "" ∧
      IsNormalFormNash
        (capturePayoff (n := 6) 0 (fun _ => 0) (fun _ => 1 / 3600) (fun _ => 0)) allDisclose ∧
      nikaidoIsodaRegret
        (capturePayoff (n := 6) 0 (fun _ => 0) (fun _ => 1 / 3600) (fun _ => 0)) allDisclose = 0 ∧
      hostActive 6 coherenceHost (1 / 72) ∧
      ContingentlyFundedExit coherenceHost (1 / 72) (n := 6) (fun _ => role) 0 (fun _ => 0)
        (fun _ => 1 / 3600) true false "" ∧
      (let T := contingentWhistleblowerIndemnity (n := 6) (fun _ => 1 / 3600)
          (fun _ => by norm_num) 1 zero_lt_one;
        IsSingletonKImplementation
          (capturePayoff (n := 6) 0 (fun _ => 0) (fun _ => 1 / 3600) (fun _ => 0)) allDisclose T ∧
        ¬ IsNormalFormNash
          (transferPayoff (capturePayoff (n := 6) 0 (fun _ => 0) (fun _ => 1 / 3600) (fun _ => 0)) T)
          allComply ∧
        realizedPayment T allDisclose = 0 ∧
        ((1 / 72 : ℚ) : ℝ) - realizedPayment T allDisclose = ((1 / 72 : ℚ) : ℝ)) := by
  let role : RoleTuple :=
    ⟨1, 1, 1, 1, 0, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num, by norm_num⟩
  have hFail : ¬ fundedExit coherenceHost (1 / 72) (n := 6) (fun _ => role) 0 (fun _ => 0)
      (fun _ => 1 / 3600) true false "" := by
    intro h
    exact (by decide : ¬ 6 ≤ 5) ((coherence_capture_cutoff 6 (by decide) _).1 h)
  have hNash0 := capturePayoff_allDisclose_isNormalFormNash_and_zero_regret (n := 6)
    (le_refl (0 : ℝ)) (fun _ => 0) (fun _ => 1 / 3600) (fun _ => 0)
    (fun _ => le_refl 0) (fun _ => le_refl 0)
  have hHost : hostActive 6 coherenceHost (1 / 72) :=
    (coherence_allocation_witness).2.2.2.2.1
  let T := contingentWhistleblowerIndemnity (n := 6) (fun _ => 1 / 3600)
    (fun _ => by norm_num) 1 zero_lt_one
  have hRescue := contingent_indemnity_implements_allDisclose (n := 6) (by decide)
    (le_refl (0 : ℝ)) (fun _ => 0) (fun _ => 1 / 3600) (fun _ => 0)
    (fun _ => le_refl 0) (fun _ => by norm_num) (fun _ => le_refl 0) zero_lt_one
  have hCFE : ContingentlyFundedExit coherenceHost (1 / 72) (n := 6) (fun _ => role) 0
      (fun _ => 0) (fun _ => 1 / 3600) true false "" :=
    ⟨1 / 72, T, ⟨by norm_num, le_rfl⟩, hHost, hRescue.1, hRescue.2.1,
      by rw [hRescue.2.2, add_zero]⟩
  exact ⟨role, hFail, hNash0.1, hNash0.2, hHost, hCFE, hRescue.1, hRescue.2.1, hRescue.2.2,
    by rw [hRescue.2.2, sub_zero]⟩

/-- **Second-Equilibrium Collateral Risk Caveat (`n = 6`, `v = 1/72`)**: under the exact six-officer
parameters and contingent whistleblower indemnity schedule `T` of
`coherenceHost_n6_contingent_kimpl_rescue`, weak-dominance implementation of `allDisclose` does
not make `allDisclose` the unique pure Nash equilibrium. The mixed profile `loneComplier` (officer
`0` complies while officers `1..5` disclose) is also a pure Nash equilibrium (officer `0` is
indifferent at `0` while each discloser earns `1` versus `0` by switching), and its realized
contingent payment is `3601 / 720`, strictly exceeding the entire host budget `v = 1 / 72`.
Therefore zero realized spend and full budget preservation apply strictly to the selected
`allDisclose` equilibrium; equilibrium-wide collateral guarantees require equilibrium selection,
strict-dominance margins (such as positive compliance sanction or harm sensitivity), or external
escrow collateral sizing. -/
theorem coherenceHost_n6_second_equilibrium_collateral_risk :
    let u := capturePayoff (n := 6) 0 (fun _ => 0) (fun _ => 1 / 3600) (fun _ => 0)
    let T := contingentWhistleblowerIndemnity (n := 6) (fun _ => 1 / 3600)
      (fun _ => by norm_num) 1 zero_lt_one
    let loneComplier : Fin 6 → OfficeAction := fun i => if i = 0 then .comply else .disclose
    loneComplier ≠ allDisclose ∧
    loneComplier ≠ allComply ∧
    IsNormalFormNash (transferPayoff u T) loneComplier ∧
    realizedPayment T loneComplier = 3601 / 720 ∧
    ((1 / 72 : ℚ) : ℝ) < realizedPayment T loneComplier := by
  intro u T loneComplier
  have hneD : loneComplier ≠ allDisclose := by
    intro h
    have h0 := congrFun h 0
    simp [loneComplier, allDisclose] at h0
  have hneC : loneComplier ≠ allComply := by
    intro h
    have h1 := congrFun h 1
    simp [loneComplier, allComply] at h1
  have htp : ∀ (i : Fin 6) (a : Fin 6 → OfficeAction),
      transferPayoff u T i a =
        if a i = .disclose ∧ ∃ j : Fin 6, a j = .comply then 1 else 0 := by
    intro i a
    unfold transferPayoff u T capturePayoff contingentWhistleblowerIndemnity
    by_cases hcond : a i = .disclose ∧ ∃ j : Fin 6, a j = .comply
    · simp only [hcond, ite_self]
      change -(0 * captureHarm 0 a) - 1 / 3600 - 0 + (1 / 3600 + 1) = 1
      norm_num
    · simp [hcond]
  have hNash : IsNormalFormNash (transferPayoff u T) loneComplier := by
    intro i act
    rw [htp, htp]
    by_cases hi : i = 0
    · subst hi
      have hnot0 : ¬ (loneComplier 0 = .disclose ∧ ∃ j : Fin 6, loneComplier j = .comply) := by
        intro h; simp [loneComplier] at h
      rw [ite_eq_right hnot0]
      cases act with
      | comply =>
        have hnotC : ¬ (Function.update loneComplier 0 .comply 0 = .disclose ∧
            ∃ j : Fin 6, Function.update loneComplier 0 .comply j = .comply) := by
          intro h; simp at h
        rw [ite_eq_right hnotC]
      | disclose =>
        have hnotD : ¬ (Function.update loneComplier 0 .disclose 0 = .disclose ∧
            ∃ j : Fin 6, Function.update loneComplier 0 .disclose j = .comply) := by
          rintro ⟨_, j, hj⟩
          by_cases hj0 : j = 0
          · subst hj0; simp at hj
          · rw [Function.update_of_ne hj0] at hj
            simp [loneComplier, hj0] at hj
        rw [ite_eq_right hnotD]
    · have hyes : loneComplier i = .disclose ∧ ∃ j : Fin 6, loneComplier j = .comply :=
        ⟨by simp [loneComplier, hi], 0, by simp [loneComplier]⟩
      rw [ite_eq_left hyes]
      split_ifs <;> norm_num
  have hT_eval : ∀ i : Fin 6,
      (T loneComplier i : ℝ) = if i = 0 then 0 else 1 / 3600 + 1 := by
    intro i
    by_cases hi : i = 0
    · subst hi
      have hnot0 : ¬ (loneComplier 0 = .disclose ∧ ∃ j : Fin 6, loneComplier j = .comply) := by
        intro h; simp [loneComplier] at h
      simp [T, contingentWhistleblowerIndemnity, hnot0]
    · have hyes : loneComplier i = .disclose ∧ ∃ j : Fin 6, loneComplier j = .comply :=
        ⟨by simp [loneComplier, hi], 0, by simp [loneComplier]⟩
      simp [T, contingentWhistleblowerIndemnity, hyes, hi]
      rfl
  have hpay : realizedPayment T loneComplier = 3601 / 720 := by
    unfold realizedPayment
    rw [Fin.sum_univ_six]
    simp only [hT_eval]
    norm_num
  exact ⟨hneD, hneC, hNash, hpay, by rw [hpay]; norm_num⟩

end ContingentKImplementation

/-! ## Section 2: Thermodynamic-Credit Pollaczek-Khinchine Stochastic Ruin Buffer Floor -/

section PollaczekKhinchineAndThermoRuin

/-- Exponential integrated-tail density kernel `k(s) = β * exp(-β * s)` on `(0, ∞)` and `0` on
`(-∞, 0]`. -/
def expKernel (β s : ℝ) : ℝ :=
  if 0 < s then β * Real.exp (-β * s) else 0

theorem expKernel_nonneg {β : ℝ} (hβ : 0 < β) (s : ℝ) : 0 ≤ expKernel β s := by
  unfold expKernel
  split_ifs
  · positivity
  · exact le_rfl

theorem measurable_expKernel (β : ℝ) : Measurable (expKernel β) := by
  unfold expKernel
  exact Measurable.ite measurableSet_Ioi
    (measurable_const.mul ((measurable_const.mul measurable_id).exp)) measurable_const

theorem integrable_expKernel {β : ℝ} (hβ : 0 < β) : Integrable (expKernel β) volume := by
  have hEq : expKernel β = (Set.Ioi (0 : ℝ)).indicator (fun s => β * Real.exp (-β * s)) := by
    ext s; simp [expKernel, Set.indicator]
  rw [hEq, integrable_indicator_iff measurableSet_Ioi]
  exact (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hβ) 0).const_mul β

theorem integral_expKernel_eq_one {β : ℝ} (hβ : 0 < β) : ∫ s, expKernel β s = 1 := by
  have hEq : expKernel β = (Set.Ioi (0 : ℝ)).indicator (fun s => β * Real.exp (-β * s)) := by
    ext s; simp [expKernel, Set.indicator]
  rw [hEq, integral_indicator measurableSet_Ioi]
  have hderiv : ∀ x ∈ Set.Ioi (0 : ℝ),
      HasDerivAt (fun s => -Real.exp (-β * s)) (β * Real.exp (-β * x)) x := fun x _ => by
    simpa only [neg_mul] using hasDerivAt_neg_exp_mul_exp (r := β) (x := x)
  have htend : Tendsto (fun s => -Real.exp (-β * s)) atTop (𝓝 0) := by
    have hlin : Tendsto (fun s => -β * s) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hβ) tendsto_id
    simpa only [Function.comp_def, neg_zero] using (Real.tendsto_exp_atBot.comp hlin).neg
  have hcont : ContinuousWithinAt (fun s => -Real.exp (-β * s)) (Set.Ici 0) 0 :=
    (Continuous.neg (Real.continuous_exp.comp
      (continuous_const.mul continuous_id))).continuousWithinAt
  have hint := integral_Ioi_of_hasDerivAt_of_tendsto hcont hderiv
    ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hβ) 0).const_mul β) htend
  simpa only [mul_zero, Real.exp_zero, sub_neg_eq_add, zero_add] using hint

private theorem intervalIntegral_exp_neg_mul {a u : ℝ} (ha : a ≠ 0) :
    (∫ s in (0 : ℝ)..u, Real.exp (-a * s)) = (1 - Real.exp (-a * u)) / a := by
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) u,
      HasDerivAt (fun s => -Real.exp (-a * s) / a) (Real.exp (-a * x)) x := fun x _ => by
    have h1 := (hasDerivAt_neg_exp_mul_exp (r := a) (x := x)).div_const a
    convert h1 using 1
    · funext s; simp only [neg_mul]
    · simp only [neg_mul]; field_simp [ha]
  have hint : IntervalIntegrable (fun s => Real.exp (-a * s)) volume 0 u :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 u
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [mul_zero, Real.exp_zero]
  ring

/-- **Contraction uniqueness for defective Volterra renewal equations**: for `0 ≤ ρ < 1` and a
measurable nonnegative integrable kernel `k` with `∫ x, k x ≤ 1`, any two bounded measurable
solutions of `f u = c₀ + ρ * ∫ s in Set.Ioc 0 u, f (u - s) * k s` on `[0, ∞)` agree identically. -/
theorem volterra_contraction_unique {c₀ ρ B : ℝ} {k f₁ f₂ : ℝ → ℝ}
    (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) (hk_m : Measurable k)
    (hk_nn : ∀ x, 0 ≤ k x) (hk_int : Integrable k volume) (hk_le : ∫ x, k x ≤ 1)
    (hf₁_m : Measurable f₁) (hf₂_m : Measurable f₂)
    (hf₁_b : ∀ u ≥ 0, |f₁ u| ≤ B) (hf₂_b : ∀ u ≥ 0, |f₂ u| ≤ B)
    (hf₁_eq : ∀ u ≥ 0, f₁ u = c₀ + ρ * ∫ s in Set.Ioc 0 u, f₁ (u - s) * k s)
    (hf₂_eq : ∀ u ≥ 0, f₂ u = c₀ + ρ * ∫ s in Set.Ioc 0 u, f₂ (u - s) * k s) :
    ∀ u ≥ 0, f₁ u = f₂ u := by
  let d : ℝ → ℝ := fun u => |f₁ u - f₂ u|
  have hd_bdd : BddAbove (d '' Set.Ici 0) := ⟨2 * B, fun _ ⟨u, hu, h⟩ =>
    h ▸ (abs_sub _ _).trans (by linarith [hf₁_b u hu, hf₂_b u hu])⟩
  set M := sSup (d '' Set.Ici 0)
  have hM_nn : 0 ≤ M := (abs_nonneg _).trans (le_csSup hd_bdd ⟨0, Set.mem_Ici.mpr le_rfl, rfl⟩)
  have h_prod_int : ∀ g : ℝ → ℝ, Measurable g → (∀ u ≥ 0, |g u| ≤ B) → ∀ u ≥ 0,
      IntegrableOn (fun s => g (u - s) * k s) (Set.Ioc 0 u) := fun g hg_m hg_b u _ =>
    (hk_int.integrableOn.const_mul B).mono'
      (((hg_m.comp (measurable_const.sub measurable_id)).mul hk_m).aestronglyMeasurable)
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
        rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (hk_nn s)]
        exact mul_le_mul_of_nonneg_right (hg_b _ (sub_nonneg.mpr hs.2)) (hk_nn s))
  have hM_le : M ≤ ρ * M := by
    refine csSup_le (Set.nonempty_Ici.image d) ?_
    rintro _ ⟨u, hu : 0 ≤ u, rfl⟩
    have hi1 := h_prod_int f₁ hf₁_m hf₁_b u hu
    have hi2 := h_prod_int f₂ hf₂_m hf₂_b u hu
    have h_sub : f₁ u - f₂ u = ρ * ∫ s in Set.Ioc 0 u, (f₁ (u - s) - f₂ (u - s)) * k s := by
      have h_int_sub := integral_sub hi1 hi2
      simp_rw [← sub_mul] at h_int_sub
      linarith [hf₁_eq u hu, hf₂_eq u hu, congrArg (ρ * ·) h_int_sub]
    calc |f₁ u - f₂ u|
        = ρ * |∫ s in Set.Ioc 0 u, (f₁ (u - s) - f₂ (u - s)) * k s| := by
          rw [h_sub, abs_mul, abs_of_nonneg hρ₀]
      _ ≤ ρ * ∫ s in Set.Ioc 0 u, |(f₁ (u - s) - f₂ (u - s)) * k s| :=
          mul_le_mul_of_nonneg_left abs_integral_le_integral_abs hρ₀
      _ ≤ ρ * ∫ s in Set.Ioc 0 u, M * k s :=
          mul_le_mul_of_nonneg_left (setIntegral_mono_on
            (by simpa only [IntegrableOn, Pi.sub_apply, Real.norm_eq_abs, sub_mul] using
              (hi1.sub hi2).norm)
            (hk_int.integrableOn.const_mul M) measurableSet_Ioc fun s hs => by
              rw [abs_mul, abs_of_nonneg (hk_nn s)]
              exact mul_le_mul_of_nonneg_right
                (le_csSup hd_bdd ⟨u - s, sub_nonneg.mpr hs.2, rfl⟩) (hk_nn s)) hρ₀
      _ = ρ * M * ∫ s in Set.Ioc 0 u, k s := by rw [integral_const_mul, mul_assoc]
      _ ≤ ρ * M * 1 := mul_le_mul_of_nonneg_left
          ((setIntegral_le_integral hk_int (ae_of_all _ hk_nn)).trans hk_le) (mul_nonneg hρ₀ hM_nn)
      _ = ρ * M := mul_one _
  exact fun u hu => sub_eq_zero.mp (abs_nonpos_iff.mp
    ((by nlinarith : M = 0) ▸ le_csSup hd_bdd ⟨u, hu, rfl⟩))

/-- Iterated Volterra cumulative integral convolutions `F_e^{*n}(u)` of the exponential integrated
tail kernel `expKernel β`. -/
def iteratedExpCum (β : ℝ) : ℕ → ℝ → ℝ
  | 0, u => if 0 ≤ u then 1 else 0
  | n + 1, u => if 0 ≤ u then ∫ s in Set.Ioc 0 u, iteratedExpCum β n (u - s) * expKernel β s else 0

/-- Exact Erlang closed-form identity for the `n`-fold Volterra integral convolution of the
exponential claim kernel:
`iteratedExpCum β n u = 1 - exp(-β * u) * ∑_{k < n} (β * u)^k / k!`. -/
theorem iteratedExpCum_eq_one_sub_erlang {β : ℝ} (hβ : 0 < β) (n : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    iteratedExpCum β n u =
      1 - Real.exp (-β * u) * ∑ k ∈ Finset.range n, (β * u) ^ k / (k.factorial : ℝ) := by
  induction n generalizing u with
  | zero =>
    simp [iteratedExpCum, hu]
  | succ n ih =>
    rw [iteratedExpCum, ite_eq_left hu]
    have hcongr : Set.EqOn
        (fun s => iteratedExpCum β n (u - s) * expKernel β s)
        (fun s => β * Real.exp (-β * s) -
          Real.exp (-β * u) *
            ∑ k ∈ Finset.range n, (β ^ (k + 1) / (k.factorial : ℝ)) * (u - s) ^ k)
        (Set.Ioc 0 u) := fun s hs => by
      dsimp only
      have hsv : 0 ≤ u - s := sub_nonneg.mpr hs.2
      rw [ih hsv, expKernel, ite_eq_left hs.1]
      have hexp : Real.exp (-β * (u - s)) * Real.exp (-β * s) = Real.exp (-β * u) := by
        rw [← Real.exp_add]; congr 1; ring
      have hterm :
          (Real.exp (-β * (u - s)) *
            ∑ k ∈ Finset.range n, (β * (u - s)) ^ k / (k.factorial : ℝ)) *
            (β * Real.exp (-β * s)) =
          Real.exp (-β * u) *
            ∑ k ∈ Finset.range n, (β ^ (k + 1) / (k.factorial : ℝ)) * (u - s) ^ k := by
        calc
          _ = (Real.exp (-β * (u - s)) * Real.exp (-β * s)) *
                (β * ∑ k ∈ Finset.range n, (β * (u - s)) ^ k / (k.factorial : ℝ)) := by ring
          _ = Real.exp (-β * u) *
                ∑ k ∈ Finset.range n, β * ((β * (u - s)) ^ k / (k.factorial : ℝ)) := by
              rw [hexp, Finset.mul_sum]
          _ = _ := by
              congr 1
              apply Finset.sum_congr rfl
              intro k _
              rw [mul_pow, pow_succ]
              ring
      calc
        (1 - Real.exp (-β * (u - s)) *
            ∑ k ∈ Finset.range n, (β * (u - s)) ^ k / (k.factorial : ℝ)) *
            (β * Real.exp (-β * s))
          = β * Real.exp (-β * s) -
              (Real.exp (-β * (u - s)) *
                ∑ k ∈ Finset.range n, (β * (u - s)) ^ k / (k.factorial : ℝ)) *
                (β * Real.exp (-β * s)) := by ring
        _ = _ := by rw [hterm]
    rw [setIntegral_congr_fun measurableSet_Ioc hcongr, ← intervalIntegral.integral_of_le hu]
    have hInt1 : IntervalIntegrable (fun s => β * Real.exp (-β * s)) volume 0 u :=
      (continuous_const.mul (Real.continuous_exp.comp
        (continuous_const.mul continuous_id))).intervalIntegrable 0 u
    have hIntTerm : ∀ k ∈ Finset.range n, IntervalIntegrable
        (fun s => (β ^ (k + 1) / (k.factorial : ℝ)) * (u - s) ^ k) volume 0 u := fun k _ =>
      (continuous_const.mul ((continuous_const.sub continuous_id).pow k)).intervalIntegrable 0 u
    have hInt2 : IntervalIntegrable (fun s => Real.exp (-β * u) *
        ∑ k ∈ Finset.range n, (β ^ (k + 1) / (k.factorial : ℝ)) * (u - s) ^ k) volume 0 u :=
      Continuous.intervalIntegrable (by fun_prop) 0 u
    rw [intervalIntegral.integral_sub hInt1 hInt2, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, intervalIntegral_exp_neg_mul hβ.ne',
      mul_div_cancel₀ _ hβ.ne', intervalIntegral.integral_finsetSum hIntTerm]
    have hsum_eval :
        (∑ k ∈ Finset.range n,
          ∫ s in (0 : ℝ)..u, (β ^ (k + 1) / (k.factorial : ℝ)) * (u - s) ^ k) =
        ∑ k ∈ Finset.range n, (β * u) ^ (k + 1) / ((k + 1).factorial : ℝ) := by
      apply Finset.sum_congr rfl
      intro k _
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_comp_sub_left (fun x => x ^ k) u, sub_self, sub_zero,
        integral_pow, zero_pow (Nat.succ_ne_zero k), sub_zero]
      have hfac : ((k + 1).factorial : ℝ) = ((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ) := by
        exact_mod_cast Nat.factorial_succ k
      have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
      have hkf : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      rw [hfac, mul_pow]
      field_simp [hk1, hkf]
      push_cast
      ring
    rw [hsum_eval, Finset.sum_range_succ']
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one]
    ring

theorem iteratedExpCum_bounds {β : ℝ} (hβ : 0 < β) (n : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ iteratedExpCum β n u ∧ iteratedExpCum β n u ≤ 1 := by
  rw [iteratedExpCum_eq_one_sub_erlang hβ n hu]
  have hsum_nn : 0 ≤ ∑ k ∈ Finset.range n, (β * u) ^ k / (k.factorial : ℝ) :=
    Finset.sum_nonneg fun k _ => by positivity
  have hsum_le : (∑ k ∈ Finset.range n, (β * u) ^ k / (k.factorial : ℝ)) ≤ Real.exp (β * u) := by
    have h := Real.sum_le_exp_of_nonneg (mul_nonneg hβ.le hu) n
    simpa only [div_eq_mul_inv] using h
  have hprod_le : Real.exp (-β * u) *
      (∑ k ∈ Finset.range n, (β * u) ^ k / (k.factorial : ℝ)) ≤ 1 := by
    calc Real.exp (-β * u) * (∑ k ∈ Finset.range n, (β * u) ^ k / (k.factorial : ℝ))
        ≤ Real.exp (-β * u) * Real.exp (β * u) :=
          mul_le_mul_of_nonneg_left hsum_le (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add]; simp
  exact ⟨by linarith, by linarith [mul_nonneg (Real.exp_pos (-β * u)).le hsum_nn]⟩

/-- Pollaczek-Khinchine compound-geometric Volterra ruin series built directly from the iterated
exponential ladder-height convolutions:
`ψ(u) = (1 - ρ) * ∑' n : ℕ, ρ ^ n * (1 - F_e^{*n}(u))`.

Valid parameter domain: `0 < ρ < 1`, `0 < β`, and `0 ≤ u`. Outside this subcritical domain
(for example at critical load `ρ = 1`, where `1 - ρ = 0`), this total real-valued definition
takes convention-dependent junk values and is excluded by all theorems below.

Scope note: this definition is the exact Pollaczek-Khinchine compound-geometric Volterra series;
identifying its survival complement with the continuous-time process-level strict ruin event
`{ω | ∃ t ≥ 0, R(t, ω) < 0}` of the canonical Cramér-Lundberg risk process is a separate
process-level step not proved in this module. -/
def pkStrictRuin (ρ β u : ℝ) : ℝ :=
  (1 - ρ) * ∑' n : ℕ, ρ ^ n * (1 - iteratedExpCum β n u)

/-- Exponential survival function `φ_exp(u) = 1 - ρ * exp(-(1 - ρ) * β * u)`. -/
def expSurvival (ρ β u : ℝ) : ℝ :=
  1 - ρ * Real.exp (-(1 - ρ) * β * u)

/-- Direct calculus verification that `expSurvival ρ β` satisfies the Cramér-Lundberg defective
Volterra renewal equation for `expKernel β`. -/
theorem expSurvival_satisfies_volterra {ρ β : ℝ} (hρ₀ : 0 < ρ) (hβ : 0 < β) {u : ℝ} (hu : 0 ≤ u) :
    expSurvival ρ β u =
      (1 - ρ) + ρ * ∫ s in Set.Ioc 0 u, expSurvival ρ β (u - s) * expKernel β s := by
  have hcongr : Set.EqOn
      (fun s => expSurvival ρ β (u - s) * expKernel β s)
      (fun s => β * Real.exp (-β * s) -
        (ρ * β * Real.exp (-(1 - ρ) * β * u)) * Real.exp (-(ρ * β) * s))
      (Set.Ioc 0 u) := fun s hs => by
    dsimp only [expSurvival]
    rw [expKernel, ite_eq_left hs.1]
    have hexp : Real.exp (-(1 - ρ) * β * (u - s)) * Real.exp (-β * s) =
        Real.exp (-(1 - ρ) * β * u) * Real.exp (-(ρ * β) * s) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    linear_combination -(ρ * β) * hexp
  have hI1 : IntervalIntegrable (fun s => β * Real.exp (-β * s)) volume 0 u :=
    (Continuous.intervalIntegrable (by fun_prop) 0 u)
  have hI2 : IntervalIntegrable
      (fun s => (ρ * β * Real.exp (-(1 - ρ) * β * u)) * Real.exp (-(ρ * β) * s)) volume 0 u :=
    (Continuous.intervalIntegrable (by fun_prop) 0 u)
  rw [setIntegral_congr_fun measurableSet_Ioc hcongr, ← intervalIntegral.integral_of_le hu,
    intervalIntegral.integral_sub hI1 hI2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral_exp_neg_mul hβ.ne',
    intervalIntegral_exp_neg_mul (mul_pos hρ₀ hβ).ne']
  have hexp_sum : Real.exp (-(1 - ρ) * β * u) * Real.exp (-(ρ * β) * u) = Real.exp (-β * u) := by
    rw [← Real.exp_add]; congr 1; ring
  dsimp only [expSurvival]
  field_simp [hρ₀.ne', hβ.ne']
  simp only [neg_mul] at hexp_sum ⊢
  linear_combination -ρ * hexp_sum

/-- **Pollaczek-Khinchine Compound-Geometric Volterra Series Identity**: on the valid subcritical
domain `0 < ρ < 1`, `0 < β`, and `0 ≤ u`, the compound-geometric ladder-height ruin series
`pkStrictRuin ρ β u` equals the exact exponential closed form `ρ * exp(-(1 - ρ) * β * u)`.
General uniqueness of bounded measurable solutions to the exponential defective Volterra renewal
equation is established separately in `volterra_contraction_unique` and
`volterra_unique_exponential_ruin`. Connecting this Volterra series to the continuous-time
process-level strict ruin probability `P{ω | ∃ t ≥ 0, R(t, ω) < 0}` is a separate process-level
step not proved here. -/
theorem pkStrictRuin_eq_closed_form {ρ β u : ℝ} (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1) (hβ : 0 < β)
    (hu : 0 ≤ u) :
    pkStrictRuin ρ β u = ρ * Real.exp (-(1 - ρ) * β * u) := by
  have hsum_F : ∀ v ≥ 0, Summable fun n : ℕ => ρ ^ n * iteratedExpCum β n v := fun v hv =>
    Summable.of_nonneg_of_le
      (fun n => mul_nonneg (pow_nonneg hρ₀.le n) (iteratedExpCum_bounds hβ n hv).1)
      (fun n => mul_le_of_le_one_right (pow_nonneg hρ₀.le n) (iteratedExpCum_bounds hβ n hv).2)
      (summable_geometric_of_lt_one hρ₀.le hρ₁)
  have hsum_tail : ∀ v ≥ 0, Summable fun n : ℕ => ρ ^ n * (1 - iteratedExpCum β n v) := fun v hv =>
    Summable.of_nonneg_of_le
      (fun n => mul_nonneg (pow_nonneg hρ₀.le n) (sub_nonneg.mpr (iteratedExpCum_bounds hβ n hv).2))
      (fun n => mul_le_of_le_one_right (pow_nonneg hρ₀.le n)
        (by linarith [(iteratedExpCum_bounds hβ n hv).1]))
      (summable_geometric_of_lt_one hρ₀.le hρ₁)
  let φ_pk : ℝ → ℝ := fun v => if 0 ≤ v then (1 - ρ) * ∑' n : ℕ, ρ ^ n * iteratedExpCum β n v else 0
  have hφ_pk_eq_one_sub : ∀ v ≥ 0, φ_pk v = 1 - pkStrictRuin ρ β v := fun v hv => by
    dsimp only [φ_pk, pkStrictRuin]
    rw [ite_eq_left hv]
    have hadd := (hsum_F v hv).tsum_add (hsum_tail v hv)
    have hgeom : (∑' n : ℕ, (ρ ^ n * iteratedExpCum β n v + ρ ^ n * (1 - iteratedExpCum β n v))) =
        (1 - ρ)⁻¹ := by
      rw [← tsum_geometric_of_lt_one hρ₀.le hρ₁]
      exact tsum_congr fun n => by ring
    rw [hgeom] at hadd
    have hmul := congrArg ((1 - ρ) * ·) hadd
    rw [mul_inv_cancel₀ (sub_ne_zero.mpr hρ₁.ne')] at hmul
    linarith
  have hiter_meas : ∀ n : ℕ, Measurable (iteratedExpCum β n) := fun n => by
    have hEq : iteratedExpCum β n = fun v =>
        if 0 ≤ v then 1 - Real.exp (-β * v) *
          ∑ k ∈ Finset.range n, (β * v) ^ k / (k.factorial : ℝ) else 0 := by
      ext v
      by_cases hv : 0 ≤ v
      · rw [ite_eq_left hv, iteratedExpCum_eq_one_sub_erlang hβ n hv]
      · cases n <;> simp [iteratedExpCum, hv]
    rw [hEq]
    refine Measurable.ite measurableSet_Ici ?_ measurable_const
    have hsum_m : Measurable (fun v : ℝ =>
        ∑ k ∈ Finset.range n, (β * v) ^ k / (k.factorial : ℝ)) := by fun_prop
    exact measurable_const.sub (((measurable_const.mul measurable_id).exp).mul hsum_m)
  have hφ_pk_meas : Measurable φ_pk := by
    refine measurable_of_tendsto_metrizable
      (f := fun N v => if 0 ≤ v then (1 - ρ) * ∑ n ∈ Finset.range N, ρ ^ n * iteratedExpCum β n v else 0)
      (fun N => Measurable.ite measurableSet_Ici
        (measurable_const.mul (Finset.measurable_sum (Finset.range N) fun n _ =>
          measurable_const.mul (hiter_meas n))) measurable_const) ?_
    rw [tendsto_pi_nhds]
    intro v
    dsimp only [φ_pk]
    by_cases hv : 0 ≤ v
    · simp only [ite_eq_left hv]
      exact (hsum_F v hv).hasSum.tendsto_sum_nat.const_mul (1 - ρ)
    · simp only [ite_eq_right hv]
      exact tendsto_const_nhds
  have hφ_pk_b : ∀ v ≥ 0, |φ_pk v| ≤ 1 := fun v hv => by
    have hnn : 0 ≤ φ_pk v := by
      dsimp only [φ_pk]; rw [ite_eq_left hv]
      exact mul_nonneg (sub_nonneg.mpr hρ₁.le)
        (tsum_nonneg fun n => mul_nonneg (pow_nonneg hρ₀.le n) (iteratedExpCum_bounds hβ n hv).1)
    have hle : φ_pk v ≤ 1 := by
      rw [hφ_pk_eq_one_sub v hv]
      have hpk_nn : 0 ≤ pkStrictRuin ρ β v :=
        mul_nonneg (sub_nonneg.mpr hρ₁.le) (tsum_nonneg fun n =>
          mul_nonneg (pow_nonneg hρ₀.le n) (sub_nonneg.mpr (iteratedExpCum_bounds hβ n hv).2))
      linarith
    rw [abs_of_nonneg hnn]
    exact hle
  have hφ_pk_vol : ∀ v ≥ 0,
      φ_pk v = (1 - ρ) + ρ * ∫ s in Set.Ioc 0 v, φ_pk (v - s) * expKernel β s := fun v hv => by
    dsimp only [φ_pk]
    rw [ite_eq_left hv, (hsum_F v hv).tsum_eq_zero_add, pow_zero, iteratedExpCum, ite_eq_left hv,
      mul_one, mul_add, mul_one]
    congr 1
    let ν_v := volume.restrict (Set.Ioc (0 : ℝ) v)
    let F : ℕ → ℝ → ℝ := fun n s =>
      (1 - ρ) * (ρ ^ n * (iteratedExpCum β n (v - s) * expKernel β s))
    have hF_bound : ∀ n, ∀ s ∈ Set.Ioc 0 v, ‖F n s‖ ≤ (1 - ρ) * ρ ^ n * expKernel β s :=
      fun n s hs => by
        have hsv : 0 ≤ v - s := sub_nonneg.mpr hs.2
        have hFnn : 0 ≤ F n s := mul_nonneg (sub_nonneg.mpr hρ₁.le)
          (mul_nonneg (pow_nonneg hρ₀.le n)
            (mul_nonneg (iteratedExpCum_bounds hβ n hsv).1 (expKernel_nonneg hβ s)))
        rw [Real.norm_of_nonneg hFnn]
        dsimp only [F]
        have hmul := mul_le_of_le_one_left (expKernel_nonneg hβ s)
          (iteratedExpCum_bounds hβ n hsv).2
        have hstep := mul_le_mul_of_nonneg_left hmul (pow_nonneg hρ₀.le n)
        have hstep2 := mul_le_mul_of_nonneg_left hstep (sub_nonneg.mpr hρ₁.le)
        linarith
    have hF_int : ∀ n : ℕ, Integrable (F n) ν_v := fun n =>
      ((integrable_expKernel hβ).integrableOn.const_mul ((1 - ρ) * ρ ^ n)).mono'
        ((((hiter_meas n).comp (measurable_const.sub measurable_id)).mul
          (measurable_expKernel β)).const_mul _ |>.const_mul _ |>.aestronglyMeasurable)
        (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs; exact hF_bound n s hs)
    have hF_norm_sum : Summable fun n : ℕ => ∫ s, ‖F n s‖ ∂ν_v :=
      Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _) (fun n =>
        calc (∫ s, ‖F n s‖ ∂ν_v)
            ≤ ∫ s in Set.Ioc 0 v, ((1 - ρ) * ρ ^ n) * expKernel β s :=
              setIntegral_mono_on (hF_int n).norm
                ((integrable_expKernel hβ).integrableOn.const_mul _)
                measurableSet_Ioc (hF_bound n)
          _ = ((1 - ρ) * ρ ^ n) * ∫ s in Set.Ioc 0 v, expKernel β s := integral_const_mul _ _
          _ ≤ ((1 - ρ) * ρ ^ n) * 1 := mul_le_mul_of_nonneg_left
              ((setIntegral_le_integral (integrable_expKernel hβ)
                (ae_of_all _ (expKernel_nonneg hβ))).trans (integral_expKernel_eq_one hβ).le)
              (mul_nonneg (sub_nonneg.mpr hρ₁.le) (pow_nonneg hρ₀.le n))
          _ = (1 - ρ) * ρ ^ n := mul_one _)
        ((summable_geometric_of_lt_one hρ₀.le hρ₁).mul_left (1 - ρ))
    have h_lhs : (1 - ρ) * ∑' n : ℕ, ρ ^ (n + 1) * iteratedExpCum β (n + 1) v =
        ρ * ∑' n : ℕ, ∫ s, F n s ∂ν_v := by
      rw [← tsum_mul_left, ← tsum_mul_left]
      exact tsum_congr fun n => by
        rw [iteratedExpCum, ite_eq_left hv, pow_succ']
        dsimp only [F, ν_v]
        rw [integral_const_mul, integral_const_mul]
        ring
    rw [h_lhs, integral_tsum_of_summable_integral_norm hF_int hF_norm_sum]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs => ?_
    have hsv : 0 ≤ v - s := sub_nonneg.mpr hs.2
    rw [ite_eq_left hsv]
    dsimp only [F]
    rw [tsum_mul_left, mul_assoc, ← tsum_mul_right]
    congr 1
    exact tsum_congr fun n => by ring
  have hexp_b : ∀ v ≥ 0, |expSurvival ρ β v| ≤ 1 := fun v hv => by
    dsimp only [expSurvival]
    have h1 : 0 ≤ (1 - ρ) * β * v := mul_nonneg (mul_nonneg (sub_nonneg.mpr hρ₁.le) hβ.le) hv
    have h2 : ρ * Real.exp (-(1 - ρ) * β * v) ≤ 1 :=
      (mul_le_of_le_one_right hρ₀.le (Real.exp_le_one_iff.mpr (by linarith))).trans hρ₁.le
    rw [abs_of_nonneg (by linarith)]
    linarith [show 0 ≤ ρ * Real.exp (-(1 - ρ) * β * v) by positivity]
  have hexp_m : Measurable (expSurvival ρ β) :=
    measurable_const.sub (measurable_const.mul ((measurable_const.mul measurable_id).exp))
  have hEq := volterra_contraction_unique hρ₀.le hρ₁ (B := 1)
    (measurable_expKernel β) (expKernel_nonneg hβ) (integrable_expKernel hβ)
    (integral_expKernel_eq_one hβ).le hφ_pk_meas hexp_m hφ_pk_b hexp_b hφ_pk_vol
    (fun v hv => expSurvival_satisfies_volterra hρ₀ hβ hv) u hu
  rw [hφ_pk_eq_one_sub u hu] at hEq
  dsimp only [expSurvival] at hEq
  linarith

/-- **Exponential Volterra Renewal Uniqueness Identity**: for `0 < ρ < 1` and `0 < β`, any
measurable function `φ : ℝ → ℝ` satisfying the uniform unit bound `∀ u ≥ 0, |φ u| ≤ 1` and the
exponential Cramér-Lundberg defective Volterra renewal equation on `u ≥ 0` satisfies
`1 - φ u = pkStrictRuin ρ β u = ρ * exp(-(1 - ρ) * β * u)` for all `u ≥ 0`, and in particular
`1 - φ 0 = ρ`. Note that the renewal integral equation for `φ` is taken as a hypothesis here;
deriving that renewal equation for the continuous-time process-level strict survival probability
`u ↦ 1 - P{ω | ∃ t ≥ 0, R(t, ω) < 0}` is a separate process-level step not proved here. -/
theorem volterra_unique_exponential_ruin {ρ β : ℝ} {φ : ℝ → ℝ}
    (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1) (hβ : 0 < β)
    (hφ_m : Measurable φ) (hφ_b : ∀ u ≥ 0, |φ u| ≤ 1)
    (hφ_vol : ∀ u ≥ 0, φ u = (1 - ρ) + ρ * ∫ s in Set.Ioc 0 u, φ (u - s) * expKernel β s) :
    (∀ u ≥ 0, 1 - φ u = pkStrictRuin ρ β u ∧ 1 - φ u = ρ * Real.exp (-(1 - ρ) * β * u)) ∧
    1 - φ 0 = ρ := by
  have hexp_b : ∀ v ≥ 0, |expSurvival ρ β v| ≤ 1 := fun v hv => by
    dsimp only [expSurvival]
    have h1 : 0 ≤ (1 - ρ) * β * v := mul_nonneg (mul_nonneg (sub_nonneg.mpr hρ₁.le) hβ.le) hv
    have h2 : ρ * Real.exp (-(1 - ρ) * β * v) ≤ 1 :=
      (mul_le_of_le_one_right hρ₀.le (Real.exp_le_one_iff.mpr (by linarith))).trans hρ₁.le
    rw [abs_of_nonneg (by linarith)]
    linarith [show 0 ≤ ρ * Real.exp (-(1 - ρ) * β * v) by positivity]
  have hexp_m : Measurable (expSurvival ρ β) :=
    measurable_const.sub (measurable_const.mul ((measurable_const.mul measurable_id).exp))
  have huniq := volterra_contraction_unique hρ₀.le hρ₁ (B := 1)
    (measurable_expKernel β) (expKernel_nonneg hβ) (integrable_expKernel hβ)
    (integral_expKernel_eq_one hβ).le hφ_m hexp_m hφ_b hexp_b hφ_vol
    (fun v hv => expSurvival_satisfies_volterra hρ₀ hβ hv)
  refine ⟨fun u hu => ?_, ?_⟩
  · have hEq := huniq u hu
    dsimp only [expSurvival] at hEq
    have hpk := pkStrictRuin_eq_closed_form hρ₀ hρ₁ hβ hu
    exact ⟨by linarith, by linarith⟩
  · have hEq := huniq 0 le_rfl
    dsimp only [expSurvival] at hEq
    simp only [mul_zero, Real.exp_zero, mul_one] at hEq
    linarith

theorem pkStrictRuin_zero {ρ β : ℝ} (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1) (hβ : 0 < β) :
    pkStrictRuin ρ β 0 = ρ := by
  rw [pkStrictRuin_eq_closed_form hρ₀ hρ₁ hβ le_rfl]
  simp

/-! ### Genuine Cramér-Lundberg Stochastic Risk Process, Non-Explosion, and Canonical Zero-Reserve Weak Ruin = 1 -/

/-- Cramér-Lundberg risk reserve process `R(t, ω) = u + c * t - ∑_{i < N(t, ω)} U_i(ω)`. -/
def clRiskReserve {Ω : Type} (u c : ℝ) (N : ℝ → Ω → ℕ) (U : ℕ → Ω → ℝ) (t : ℝ) (ω : Ω) : ℝ :=
  u + c * t - ∑ i ∈ Finset.range (N t ω), U i ω

/-- Locally finite / non-explosive arrival epochs: `T_arr k ω → +∞` as `k → ∞`, excluding Zeno
accumulation where infinitely many arrivals occur before a finite time `t`. -/
def IsNonExplosiveEpochs {Ω : Type} (T_arr : ℕ → Ω → ℝ) (ω : Ω) : Prop :=
  Filter.Tendsto (fun k : ℕ => T_arr k ω) atTop atTop

/-- Arrival-epoch counting process `N(t, ω) = sSup {k : ℕ | T_arr k ω ≤ t}`.

Domain guard: because `sSup` on `ℕ` defaults to `0` on unbounded sets (such as Zeno sequences
accumulating below `t`), `clArrivalCount T_arr t ω` is meaningful as an arrival count only on
locally finite / non-explosive paths satisfying `IsNonExplosiveEpochs T_arr ω` (or
`BddAbove {k : ℕ | T_arr k ω ≤ t}`). On every non-explosive path with `T_arr 0 ω ≤ t`,
`clArrivalCount_isGreatest_of_nonExplosive` certifies that `clArrivalCount T_arr t ω` is genuinely
the greatest arrival index `k` with `T_arr k ω ≤ t`, and `canonicalExpProduct_ae_nonExplosive`
proves almost-sure non-explosion on the canonical exponential product space. -/
def clArrivalCount {Ω : Type} (T_arr : ℕ → Ω → ℝ) (t : ℝ) (ω : Ω) : ℕ :=
  sSup {k : ℕ | T_arr k ω ≤ t}

/-- On any non-explosive arrival epoch path (`T_arr k ω → +∞`) with `T_arr 0 ω ≤ t`, the set of
arrivals up to time `t` is bounded above and `clArrivalCount T_arr t ω` is its greatest element. -/
theorem clArrivalCount_isGreatest_of_nonExplosive {Ω : Type} {T_arr : ℕ → Ω → ℝ} {t : ℝ} {ω : Ω}
    (hnonexp : IsNonExplosiveEpochs T_arr ω) (h0 : T_arr 0 ω ≤ t) :
    BddAbove {k : ℕ | T_arr k ω ≤ t} ∧
    IsGreatest {k : ℕ | T_arr k ω ≤ t} (clArrivalCount T_arr t ω) := by
  have hev : ∀ᶠ k : ℕ in atTop, t + 1 ≤ T_arr k ω :=
    (Filter.tendsto_atTop.mp hnonexp) (t + 1)
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp hev
  have hbdd : BddAbove {k : ℕ | T_arr k ω ≤ t} := ⟨K, fun k hk => by
    by_contra hgt
    have hle : K ≤ k := Nat.le_of_not_ge hgt
    have := hK k hle
    linarith [show T_arr k ω ≤ t from hk]⟩
  have hne : {k : ℕ | T_arr k ω ≤ t}.Nonempty := ⟨0, h0⟩
  refine ⟨hbdd, ?_, fun k hk => le_csSup hbdd hk⟩
  exact Nat.sSup_mem hne hbdd

/-- Ultimate weak ruin event `{ω | ∃ t ≥ 0, R(t, ω) ≤ 0}`. -/
def clWeakRuinEvent {Ω : Type} (u c : ℝ) (N : ℝ → Ω → ℕ) (U : ℕ → Ω → ℝ) : Set Ω :=
  {ω | ∃ t ≥ 0, clRiskReserve u c N U t ω ≤ 0}

/-- Ultimate weak ruin probability under a probability measure `P` (requiring
`[IsProbabilityMeasure P]` so the value is guaranteed to lie in `[0, 1]`). -/
def clWeakRuinProb {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (u c : ℝ) (N : ℝ → Ω → ℕ) (U : ℕ → Ω → ℝ) : ℝ :=
  P.real (clWeakRuinEvent u c N U)

/-- Any ultimate weak ruin probability under a probability measure lies in `[0, 1]`. -/
theorem clWeakRuinProb_mem_Icc {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (u c : ℝ) (N : ℝ → Ω → ℕ) (U : ℕ → Ω → ℝ) :
    clWeakRuinProb P u c N U ∈ Set.Icc (0 : ℝ) 1 := by
  unfold clWeakRuinProb
  exact ⟨measureReal_nonneg, (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ⟩

private theorem expMeasure_Iic_zero {r : ℝ} (hr : 0 < r) :
    expMeasure r (Set.Iic (0 : ℝ)) = 0 := by
  have hcdf : cdf (expMeasure r) 0 = 0 := by
    rw [cdf_expMeasure_eq hr 0]
    simp
  have : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  rw [cdf_eq_real, measureReal_def] at hcdf
  exact (ENNReal.toReal_eq_zero_iff _).mp hcdf |>.resolve_right (measure_ne_top _ _)

private theorem canonicalExpProduct_ae_pos {lam β : ℝ} (hlam : 0 < lam) (hβ : 0 < β) :
    let P_exp := Measure.infinitePi fun _ : ℕ => (expMeasure lam).prod (expMeasure β)
    ∀ᵐ ω ∂P_exp, ∀ i : ℕ, 0 < (ω i).1 := by
  let _ : IsProbabilityMeasure (expMeasure lam) := isProbabilityMeasure_expMeasure hlam
  let _ : IsProbabilityMeasure (expMeasure β) := isProbabilityMeasure_expMeasure hβ
  let P_exp := Measure.infinitePi fun _ : ℕ => (expMeasure lam).prod (expMeasure β)
  rw [ae_all_iff]
  intro i
  have hmp : MeasurePreserving (fun ω : ℕ → ℝ × ℝ => (ω i).1) P_exp (expMeasure lam) :=
    measurePreserving_fst.comp
      (measurePreserving_eval_infinitePi (fun _ : ℕ => (expMeasure lam).prod (expMeasure β)) i)
  rw [ae_iff]
  have hset : {ω : ℕ → ℝ × ℝ | ¬ 0 < (ω i).1} =
      (fun ω : ℕ → ℝ × ℝ => (ω i).1) ⁻¹' Set.Iic (0 : ℝ) := by
    ext ω; simp [not_lt]
  rw [hset, hmp.measure_preimage measurableSet_Iic.nullMeasurableSet, expMeasure_Iic_zero hlam]

/-- **Almost-Sure Non-Explosion of Canonical Exponential Arrival Epochs**: on the canonical
exponential product probability space
`Measure.infinitePi (fun _ : ℕ => (expMeasure lam).prod (expMeasure β))`, the cumulative
inter-arrival epochs `T_arr k ω = ∑ i ∈ Finset.range k, (ω i).1` diverge to `+∞` almost surely
(by the second Borel-Cantelli lemma on the independent events `{1 ≤ (ω n).1}`), ruling out Zeno
accumulation for `clArrivalCount` at all finite times `t`. -/
theorem canonicalExpProduct_ae_nonExplosive {lam β : ℝ} (hlam : 0 < lam) (hβ : 0 < β) :
    let P_exp := Measure.infinitePi fun _ : ℕ => (expMeasure lam).prod (expMeasure β)
    let T_exp : ℕ → (ℕ → ℝ × ℝ) → ℝ := fun k ω => ∑ i ∈ Finset.range k, (ω i).1
    ∀ᵐ ω ∂P_exp, IsNonExplosiveEpochs T_exp ω := by
  let _ : IsProbabilityMeasure (expMeasure lam) := isProbabilityMeasure_expMeasure hlam
  let _ : IsProbabilityMeasure (expMeasure β) := isProbabilityMeasure_expMeasure hβ
  let P_exp := Measure.infinitePi fun _ : ℕ => (expMeasure lam).prod (expMeasure β)
  let T_exp : ℕ → (ℕ → ℝ × ℝ) → ℝ := fun k ω => ∑ i ∈ Finset.range k, (ω i).1
  have hae_pos : ∀ᵐ ω ∂P_exp, ∀ i : ℕ, 0 < (ω i).1 := canonicalExpProduct_ae_pos hlam hβ
  let s : ℕ → Set (ℕ → ℝ × ℝ) := fun n => (fun ω : ℕ → ℝ × ℝ => (ω n).1) ⁻¹' Set.Ici (1 : ℝ)
  have hsm : ∀ n : ℕ, MeasurableSet (s n) := fun n =>
    measurableSet_Ici.preimage (measurable_fst.comp (measurable_pi_apply n))
  have hindFun : ProbabilityTheory.iIndepFun (fun (n : ℕ) (ω : ℕ → ℝ × ℝ) => (ω n).1) P_exp :=
    ProbabilityTheory.iIndepFun_infinitePi
      (P := fun _ : ℕ => (expMeasure lam).prod (expMeasure β))
      (X := fun (_ : ℕ) (p : ℝ × ℝ) => p.1) (fun _ => measurable_fst)
  have hindSet : ProbabilityTheory.iIndepSet s P_exp := by
    rw [ProbabilityTheory.iIndepSet_iff_meas_biInter hsm]
    intro S
    exact hindFun.meas_biInter (s := s) (fun i _ => ⟨Set.Ici (1 : ℝ), measurableSet_Ici, rfl⟩)
  have hmeas_one : expMeasure lam (Set.Ici (1 : ℝ)) ≠ 0 := by
    have hcdf : cdf (expMeasure lam) 1 = 1 - Real.exp (-lam * 1) := by
      rw [cdf_expMeasure_eq hlam 1]
      simp
    have hlt1 : (expMeasure lam).real (Set.Iic (1 : ℝ)) < 1 := by
      rw [← cdf_eq_real, hcdf]
      linarith [Real.exp_pos (-lam * 1)]
    have hne1 : expMeasure lam (Set.Iic (1 : ℝ)) ≠ 1 := by
      intro heq
      have hreal : (expMeasure lam).real (Set.Iic (1 : ℝ)) = 1 := by
        rw [measureReal_def, heq]; simp
      linarith
    have hcompl_ne : expMeasure lam (Set.Iic (1 : ℝ))ᶜ ≠ 0 := by
      intro hzero
      have h1 : expMeasure lam (Set.Iic (1 : ℝ)) + expMeasure lam (Set.Iic (1 : ℝ))ᶜ = 1 := by
        rw [measure_add_measure_compl measurableSet_Iic, measure_univ]
      rw [hzero, add_zero] at h1
      exact hne1 h1
    intro hIci0
    apply hcompl_ne
    exact measure_mono_null (fun x hx => by
      simp only [Set.mem_compl_iff, Set.mem_Iic, not_le] at hx
      exact hx.le) hIci0
  have hmeas_sn : ∀ n : ℕ, P_exp (s n) = expMeasure lam (Set.Ici (1 : ℝ)) := fun n => by
    have hmp : MeasurePreserving (fun ω : ℕ → ℝ × ℝ => (ω n).1) P_exp (expMeasure lam) :=
      measurePreserving_fst.comp
        (measurePreserving_eval_infinitePi (fun _ : ℕ => (expMeasure lam).prod (expMeasure β)) n)
    exact hmp.measure_preimage measurableSet_Ici.nullMeasurableSet
  have hsum_top : ∑' n : ℕ, P_exp (s n) = ⊤ := by
    simp_rw [hmeas_sn]
    exact ENNReal.tsum_const_eq_top_of_ne_zero hmeas_one
  have hlim1 : P_exp (Filter.limsup s atTop) = 1 :=
    ProbabilityTheory.measure_limsup_eq_one hsm hindSet hsum_top
  have hae_lim : ∀ᵐ ω ∂P_exp, ω ∈ Filter.limsup s atTop := by
    rw [ae_iff]
    have hmeas_lim : MeasurableSet (Filter.limsup s atTop) := by
      rw [Filter.limsup_eq_iInf_iSup_of_nat]
      exact MeasurableSet.iInter fun n => MeasurableSet.iUnion fun k =>
        MeasurableSet.iUnion fun _ => hsm k
    have hsum1 : P_exp (Filter.limsup s atTop) + P_exp (Filter.limsup s atTop)ᶜ = 1 := by
      rw [measure_add_measure_compl hmeas_lim, measure_univ]
    rw [hlim1] at hsum1
    have hcompl0 : P_exp (Filter.limsup s atTop)ᶜ = 0 :=
      (ENNReal.add_right_inj (by simp : (1 : ℝ≥0∞) ≠ ⊤)).mp (hsum1.trans (add_zero 1).symm)
    simpa only [Set.compl_def] using hcompl0
  filter_upwards [hae_pos, hae_lim] with ω hpos hlim
  have hfreq : ∃ᶠ n : ℕ in atTop, 1 ≤ (ω n).1 := by
    simpa [s, Filter.mem_limsup_iff_frequently_mem] using hlim
  have hstep : ∀ m : ℕ, ∃ K : ℕ, (m : ℝ) ≤ T_exp K ω := by
    intro m
    induction m with
    | zero => exact ⟨0, by simp [T_exp]⟩
    | succ m ih =>
      obtain ⟨K, hK⟩ := ih
      obtain ⟨n, hnK, hn1⟩ := Filter.frequently_atTop.mp hfreq K
      refine ⟨n + 1, ?_⟩
      have hmono : T_exp K ω ≤ T_exp n ω := by
        dsimp only [T_exp]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hnK)
          (fun i _ _ => (hpos i).le)
      have hsucc : T_exp (n + 1) ω = T_exp n ω + (ω n).1 := by
        dsimp only [T_exp]
        rw [Finset.sum_range_succ]
      push_cast
      linarith
  rw [IsNonExplosiveEpochs, Filter.tendsto_atTop]
  intro M
  obtain ⟨K, hK⟩ := hstep (Nat.ceil (max M 0))
  refine Filter.eventually_atTop.mpr ⟨K, fun k hk => ?_⟩
  have hmono : T_exp K ω ≤ T_exp k ω := by
    dsimp only [T_exp]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hk)
      (fun i _ _ => (hpos i).le)
  have hMle : M ≤ (Nat.ceil (max M 0) : ℝ) :=
    (le_max_left M 0).trans (Nat.le_ceil (max M 0))
  linarith

/-- **Canonical Exponential Product Zero-Reserve Weak Ruin**: on the canonical product probability
space `Measure.infinitePi (fun _ : ℕ => (expMeasure lam).prod (expMeasure β))`, the zero-reserve
ultimate weak ruin event is null-measurable and has probability `1` identically, separating this
measure-theoretic weak-ruin result (`= 1`) from the Pollaczek-Khinchine compound-geometric Volterra
series value at zero reserve (`pkStrictRuin ρ β 0 = ρ < 1`). -/
theorem canonicalExpProduct_zero_weakRuin {lam β : ℝ} (hlam : 0 < lam) (hβ : 0 < β) (c : ℝ) :
    let _ : IsProbabilityMeasure (expMeasure lam) := isProbabilityMeasure_expMeasure hlam
    let _ : IsProbabilityMeasure (expMeasure β) := isProbabilityMeasure_expMeasure hβ
    let P_exp := Measure.infinitePi fun _ : ℕ => (expMeasure lam).prod (expMeasure β)
    let N_exp := clArrivalCount fun k (ω : ℕ → ℝ × ℝ) => ∑ i ∈ Finset.range k, (ω i).1
    let U_exp : ℕ → (ℕ → ℝ × ℝ) → ℝ := fun i ω => (ω i).2
    NullMeasurableSet (clWeakRuinEvent 0 c N_exp U_exp) P_exp ∧
    clWeakRuinProb P_exp 0 c N_exp U_exp = 1 := by
  let _ : IsProbabilityMeasure (expMeasure lam) := isProbabilityMeasure_expMeasure hlam
  let _ : IsProbabilityMeasure (expMeasure β) := isProbabilityMeasure_expMeasure hβ
  let P_exp := Measure.infinitePi fun _ : ℕ => (expMeasure lam).prod (expMeasure β)
  let N_exp := clArrivalCount fun k (ω : ℕ → ℝ × ℝ) => ∑ i ∈ Finset.range k, (ω i).1
  let U_exp : ℕ → (ℕ → ℝ × ℝ) → ℝ := fun i ω => (ω i).2
  have hae_pos : ∀ᵐ ω ∂P_exp, ∀ i : ℕ, 0 < (ω i).1 := canonicalExpProduct_ae_pos hlam hβ
  have hae_mem : clWeakRuinEvent 0 c N_exp U_exp =ᵐ[P_exp] Set.univ := by
    rw [ae_eq_univ]
    refine measure_mono_null ?_ (ae_iff.mp hae_pos)
    intro ω hnot hall
    apply hnot
    refine ⟨0, le_rfl, ?_⟩
    have hN0 : N_exp 0 ω = 0 := by
      unfold N_exp clArrivalCount
      have hS : {k : ℕ | (∑ i ∈ Finset.range k, (ω i).1) ≤ 0} = {0} := by
        ext k
        simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
        refine ⟨fun hk => ?_, fun hk => by simp [hk]⟩
        by_contra hk0
        have hpos : 0 < ∑ i ∈ Finset.range k, (ω i).1 :=
          Finset.sum_pos (fun i _ => hall i)
            (Finset.nonempty_range_iff.mpr hk0)
        linarith
      rw [hS, csSup_singleton]
    simp [clRiskReserve, hN0]
  refine ⟨NullMeasurableSet.congr (MeasurableSet.univ.nullMeasurableSet) hae_mem.symm, ?_⟩
  show P_exp.real (clWeakRuinEvent 0 c N_exp U_exp) = 1
  rw [measureReal_congr hae_mem, probReal_univ]

/-! ### Collision 2B: Exact Stochastic Ruin Buffer Floor and 4-Domain ThermoBioEcon Collision -/

/-- Relative exponential claim-to-premium load ratio `ρ = λ / (β * c)`. -/
def expClaimLoad (lam β c : ℝ) : ℝ :=
  lam / (β * c)

/-- Exact Pollaczek-Khinchine Volterra initial-reserve buffer floor required to bound the
compound-geometric ruin series `pkStrictRuin ρ β u` at most `ε`.

Valid parameter domain: `0 < lam`, `0 < β`, `0 < c`, `lam < β * c` (so `0 < ρ < 1` where
`ρ = expClaimLoad lam β c`), and `0 < ε < ρ` (giving a strictly positive floor; at `ε = ρ`,
`u = 0` already satisfies `pkStrictRuin ρ β 0 = ρ ≤ ε`). Outside this subcritical domain
(for example at critical load `lam = β * c`, where `0⁻¹ = 0`), this total real-valued formula
takes convention-dependent junk values and is excluded by all theorems below. -/
def ruinBufferFloor (lam β c ε : ℝ) : ℝ :=
  ((1 - expClaimLoad lam β c) * β)⁻¹ * Real.log (expClaimLoad lam β c / ε)

/-- **Exact Pollaczek-Khinchine Volterra Reserve Buffer Floor Theorem**: under subcritical
exponential claim load (`0 < lam`, `0 < β`, `0 < c`, `lam < β * c`, `ρ = lam / (β * c)`), for any
ruin tolerance `0 < ε < ρ` and nonnegative initial reserve `0 ≤ u`, the Pollaczek-Khinchine
compound-geometric Volterra ruin series satisfies `pkStrictRuin ρ β u ≤ ε` (at most `ε`) if and
only if `u ≥ ((1 - ρ) * β)⁻¹ * Real.log (ρ / ε) > 0`. -/
theorem stochastic_ruin_buffer_floor_iff {lam β c ε u : ℝ}
    (hlam : 0 < lam) (hβ : 0 < β) (hc : 0 < c) (hnet : lam < β * c)
    (hε : 0 < ε) (hερ : ε < expClaimLoad lam β c) (hu : 0 ≤ u) :
    let ρ := expClaimLoad lam β c
    0 < ruinBufferFloor lam β c ε ∧
    (pkStrictRuin ρ β u ≤ ε ↔ ruinBufferFloor lam β c ε ≤ u) := by
  intro ρ
  have hρ_pos : 0 < ρ := div_pos hlam (mul_pos hβ hc)
  have hρ_lt1 : ρ < 1 := (div_lt_one (mul_pos hβ hc)).mpr hnet
  have hrate_pos : 0 < (1 - ρ) * β := mul_pos (sub_pos.mpr hρ_lt1) hβ
  have hlog_pos : 0 < Real.log (ρ / ε) := Real.log_pos ((one_lt_div hε).mpr hερ)
  refine ⟨mul_pos (inv_pos.mpr hrate_pos) hlog_pos, ?_⟩
  rw [pkStrictRuin_eq_closed_form hρ_pos hρ_lt1 hβ hu]
  unfold ruinBufferFloor
  change ρ * Real.exp (-(1 - ρ) * β * u) ≤ ε ↔ ((1 - ρ) * β)⁻¹ * Real.log (ρ / ε) ≤ u
  calc
    ρ * Real.exp (-(1 - ρ) * β * u) ≤ ε
      ↔ Real.exp (-(1 - ρ) * β * u) ≤ ε / ρ := by
          rw [le_div_iff₀ hρ_pos, mul_comm]
    _ ↔ -(1 - ρ) * β * u ≤ Real.log (ε / ρ) :=
          (Real.le_log_iff_exp_le (div_pos hε hρ_pos)).symm
    _ ↔ -Real.log (ε / ρ) ≤ (1 - ρ) * β * u := by
          constructor <;> intro h <;> linarith
    _ ↔ Real.log (ρ / ε) ≤ (1 - ρ) * β * u := by
          rw [← Real.log_inv, inv_div]
    _ ↔ ((1 - ρ) * β)⁻¹ * Real.log (ρ / ε) ≤ u := by
          rw [inv_mul_le_iff₀ hrate_pos]

/-- **Scalar Load-Sensitivity Reserve Blowup Theorem**: as net residual premium `c` decreases
toward `lam / β` from above, or equivalently as a free scalar load parameter `L : ℝ` increases
toward the critical net-profit margin `B - fixedOther - lam / β` from below, the required
Pollaczek-Khinchine Volterra reserve floor `ruinBufferFloor` diverges to `+∞`. Because `L` is an
unconstrained real scalar sensitivity parameter, realizing this divergence through nonnegative
physical TUR entropy expenditure additionally requires `B - fixedOther > lam / β` and a feasible
family of TUR loads approaching that margin. -/
theorem tur_load_pushes_ruin_buffer_to_top {lam β ε B fixedOther : ℝ}
    (hlam : 0 < lam) (hβ : 0 < β) (hε0 : 0 < ε) (hε1 : ε < 1) :
    Tendsto (fun c => ruinBufferFloor lam β c ε)
      (𝓝[>] (lam / β)) atTop ∧
    Tendsto (fun L => ruinBufferFloor lam β (B - fixedOther - L) ε)
      (𝓝[<] (B - fixedOther - lam / β)) atTop := by
  have hcrit_pos : 0 < lam / β := div_pos hlam hβ
  have hrho_lim : Tendsto (fun c => expClaimLoad lam β c) (𝓝[>] (lam / β)) (𝓝 1) := by
    have hcont : ContinuousAt (fun c => lam / (β * c)) (lam / β) :=
      continuousAt_const.div (continuousAt_const.mul continuousAt_id)
        (mul_pos hβ hcrit_pos).ne'
    have hval : lam / (β * (lam / β)) = 1 := by field_simp [hlam.ne', hβ.ne']
    simpa only [expClaimLoad, hval] using hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hlog_lim : Tendsto (fun c => Real.log (expClaimLoad lam β c / ε))
      (𝓝[>] (lam / β)) (𝓝 (Real.log (1 / ε))) := by
    have hdiv : Tendsto (fun c => expClaimLoad lam β c / ε) (𝓝[>] (lam / β)) (𝓝 (1 / ε)) :=
      hrho_lim.div_const ε
    exact (Real.continuousAt_log (div_pos zero_lt_one hε0).ne').tendsto.comp hdiv
  have hlog_pos : 0 < Real.log (1 / ε) := Real.log_pos ((one_lt_div hε0).mpr hε1)
  have hden_lim : Tendsto (fun c => (1 - expClaimLoad lam β c) * β)
      (𝓝[>] (lam / β)) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have h0 := ((tendsto_const_nhds (x := (1 : ℝ))).sub hrho_lim).mul_const β
      simpa only [sub_self, zero_mul] using h0
    · filter_upwards [self_mem_nhdsWithin] with c hc
      change 0 < (1 - lam / (β * c)) * β
      have hc_pos : 0 < c := hcrit_pos.trans hc
      have hlt : lam / (β * c) < 1 := by
        rw [div_lt_one (mul_pos hβ hc_pos)]
        exact (div_lt_iff₀ hβ).mp hc |> fun h => by linarith
      exact mul_pos (sub_pos.mpr hlt) hβ
  have hinv_top : Tendsto (fun c => ((1 - expClaimLoad lam β c) * β)⁻¹)
      (𝓝[>] (lam / β)) atTop :=
    Filter.Tendsto.inv_tendsto_nhdsGT_zero hden_lim
  have hc_top : Tendsto (fun c => ruinBufferFloor lam β c ε) (𝓝[>] (lam / β)) atTop :=
    Filter.Tendsto.atTop_mul_pos hlog_pos hinv_top hlog_lim
  have hmap : Tendsto (fun L => B - fixedOther - L)
      (𝓝[<] (B - fixedOther - lam / β)) (𝓝[>] (lam / β)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hcont : Continuous (fun L : ℝ => B - fixedOther - L) :=
        continuous_const.sub continuous_id
      have hval : B - fixedOther - (B - fixedOther - lam / β) = lam / β := by ring
      simpa only [hval] using
        (hcont.continuousAt (x := B - fixedOther - lam / β)).tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with L hL
      change lam / β < B - fixedOther - L
      linarith [show L < B - fixedOther - lam / β from hL]
  exact ⟨hc_top, hc_top.comp hmap⟩

open DDF.UnifiedReality.MindBioAndFormation.ThermoBioEconCoupling
open DDF.Economics.InequalityGiniAtkinsonAndPovertyFloors
open DDF.FrontierDiscovery.QuantumThermodynamicUncertaintyRelation
open DDF.FrontierDiscovery.ObservedCurrentTURAndRedundantResetHeat
open DDF.FrontierDiscovery.SafeJustCorridorRobustRepairAndSabbathConservation (SlotRole)

/-- **4-Domain Thermodynamic-Credit Pollaczek-Khinchine Volterra Ruin Floor Theorem**: colliding
`DDF.UnifiedReality.MindBioAndFormation.ThermoBioEconCoupling.thermo_bio_econ_frontier_master` (TUR binary-cost entropy floor `turFloor`,
Sabbath staffing conservation, household poverty floor, and compound debt service `rD`) with the
Pollaczek-Khinchine compound-geometric Volterra ruin series proves BOTH:
1. the exact funded-premium Volterra safety equivalence `pkStrictRuin ρActual β u ≤ ε ↔
   ruinBufferFloor lam β cActual ε ≤ u` using the **actual incurred entropy expenditure**
   `actualEntropyCost` (bounded below by `turFloor` and funded inside `price * H`), and
2. the **optimistic/necessary bound** obtained when substituting the TUR lower bound `turFloor`
   alone (`cActual ≤ cOptimistic`, `ρOptimistic ≤ ρActual`,
   `0 < ruinBufferFloor lam β cOptimistic ε ≤ ruinBufferFloor lam β cActual ε`, and
   `pkStrictRuin ρOptimistic β u ≤ pkStrictRuin ρActual β u`).

Because `turFloor ≤ actualEntropyCost`, substituting `turFloor` overstates available premium and
yields only a necessary (optimistic) lower bound on the required reserve; see
`tur_lower_bound_optimistic_net_profit_gap_witness` for an explicit witness where `cOptimistic`
passes the net-profit test while `cActual` fails it. -/
theorem thermo_credit_stochastic_ruin_floor
    {ι Ω Y : Type} [Fintype Ω] [Fintype Y] {n T : ℕ}
    (s : Finset ι) (floor income loss : ι → ℝ) (v : Fin n → Fin T → SlotRole)
    (P : PathLaw Ω) (r : Ω → Y) (σ : Y ≃ Y) (rev : ∀ x, r (P.reverse x) = σ (r x))
    (J : Y → ℝ) (odd : ∀ y, J (σ y) = -J y)
    {d m H B W price rate D actualEntropyCost lam β ε u : ℝ}
    (hd : 0 < d) (work : d ≤ (activeSlots v : ℝ) * P.mean (J ∘ r))
    (moment : P.second (J ∘ r) ≤ m) (budget : (activeSlots v : ℝ) * P.entropy ≤ H)
    (hp : 0 ≤ price) (hr : 0 < rate) (hD : 0 < D)
    (plan : ProtectedPayoff s floor income loss (B - W - price * H) rate D)
    (hcost_ge : price * ((activeSlots v : ℝ) * binaryCost (d / Real.sqrt m / (activeSlots v : ℝ))) ≤
      actualEntropyCost)
    (hcost_le : actualEntropyCost ≤ price * H)
    (hlam : 0 < lam) (hβ : 0 < β)
    (hnet_actual : lam < β * (B - (rate * D + povertyGap s floor (fun i => income i - loss i) + W +
      actualEntropyCost)))
    (hε : 0 < ε)
    (hερ_opt : ε < expClaimLoad lam β (B - (rate * D + povertyGap s floor (fun i => income i - loss i) +
      W + price * ((activeSlots v : ℝ) * binaryCost (d / Real.sqrt m / (activeSlots v : ℝ))))))
    (hu : 0 ≤ u) :
    let A : ℝ := activeSlots v
    let demand := d / Real.sqrt m
    let turFloor := price * (A * binaryCost (demand / A))
    let cActual := B - (rate * D + povertyGap s floor (fun i => income i - loss i) + W + actualEntropyCost)
    let cOptimistic := B - (rate * D + povertyGap s floor (fun i => income i - loss i) + W + turFloor)
    let ρActual := expClaimLoad lam β cActual
    let ρOptimistic := expClaimLoad lam β cOptimistic
    0 < cActual ∧
    cActual ≤ cOptimistic ∧
    demand < A ∧
    d ^ 2 ≤ A ^ 2 * observedPrecision P r * m ∧
    ρOptimistic ≤ ρActual ∧
    0 < ruinBufferFloor lam β cOptimistic ε ∧
    ruinBufferFloor lam β cOptimistic ε ≤ ruinBufferFloor lam β cActual ε ∧
    pkStrictRuin ρOptimistic β u ≤ pkStrictRuin ρActual β u ∧
    (pkStrictRuin ρActual β u ≤ ε ↔ ruinBufferFloor lam β cActual ε ≤ u) ∧
    (pkStrictRuin ρOptimistic β u ≤ ε ↔ ruinBufferFloor lam β cOptimistic ε ≤ u) := by
  obtain ⟨hstaff, hinfo, hcash⟩ :=
    thermo_bio_econ_frontier_master s floor income loss v P r σ rev J odd
      hd work moment budget hp hr hD plan
  let A : ℝ := activeSlots v
  let demand := d / Real.sqrt m
  let turFloor := price * (A * binaryCost (demand / A))
  let cActual := B - (rate * D + povertyGap s floor (fun i => income i - loss i) + W + actualEntropyCost)
  let cOptimistic := B - (rate * D + povertyGap s floor (fun i => income i - loss i) + W + turFloor)
  let ρActual := expClaimLoad lam β cActual
  let ρOptimistic := expClaimLoad lam β cOptimistic
  have hcash_plan : rate * D + povertyGap s floor (fun i => income i - loss i) < B - W - price * H := by
    have hiff := protected_payoff_iff s floor income loss
      ⟨1, zero_lt_one, fun _ => 0, continuous_const, fun _ => le_rfl⟩ 0 0 0 (B - W - price * H)
      rate D hr hD
    simp only [zero_mul, sub_zero] at hiff
    exact hiff.mp plan
  have hcActual_pos : 0 < cActual := by
    dsimp only [cActual]
    linarith [hcash_plan, hcost_le]
  have hc_le : cActual ≤ cOptimistic := by
    dsimp only [cActual, cOptimistic, turFloor, A, demand]
    linarith [hcost_ge]
  have hcOpt_pos : 0 < cOptimistic := hcActual_pos.trans_le hc_le
  have hnet_opt : lam < β * cOptimistic :=
    hnet_actual.trans_le (mul_le_mul_of_nonneg_left hc_le hβ.le)
  have hρ_le : ρOptimistic ≤ ρActual := by
    unfold ρOptimistic ρActual expClaimLoad
    exact div_le_div_of_nonneg_left hlam.le (mul_pos hβ hcActual_pos)
      (mul_le_mul_of_nonneg_left hc_le hβ.le)
  have hερ_actual : ε < ρActual := hερ_opt.trans_le hρ_le
  have hρOpt_pos : 0 < ρOptimistic := div_pos hlam (mul_pos hβ hcOpt_pos)
  have hρAct_pos : 0 < ρActual := div_pos hlam (mul_pos hβ hcActual_pos)
  have hρOpt_lt1 : ρOptimistic < 1 := (div_lt_one (mul_pos hβ hcOpt_pos)).mpr hnet_opt
  have hρAct_lt1 : ρActual < 1 := (div_lt_one (mul_pos hβ hcActual_pos)).mpr hnet_actual
  obtain ⟨hfloorOpt_pos, hiffOpt⟩ :=
    stochastic_ruin_buffer_floor_iff hlam hβ hcOpt_pos hnet_opt hε hερ_opt hu
  obtain ⟨_, hiffAct⟩ :=
    stochastic_ruin_buffer_floor_iff hlam hβ hcActual_pos hnet_actual hε hερ_actual hu
  have hfloor_le : ruinBufferFloor lam β cOptimistic ε ≤ ruinBufferFloor lam β cActual ε := by
    unfold ruinBufferFloor
    change ((1 - ρOptimistic) * β)⁻¹ * Real.log (ρOptimistic / ε) ≤
      ((1 - ρActual) * β)⁻¹ * Real.log (ρActual / ε)
    have hdenAct_pos : 0 < (1 - ρActual) * β := mul_pos (sub_pos.mpr hρAct_lt1) hβ
    have hden_le : (1 - ρActual) * β ≤ (1 - ρOptimistic) * β :=
      mul_le_mul_of_nonneg_right (by linarith) hβ.le
    have hinv_le : ((1 - ρOptimistic) * β)⁻¹ ≤ ((1 - ρActual) * β)⁻¹ :=
      inv_anti₀ hdenAct_pos hden_le
    have hdivOpt_pos : 0 < ρOptimistic / ε := div_pos hρOpt_pos hε
    have hdiv_le : ρOptimistic / ε ≤ ρActual / ε := div_le_div_of_nonneg_right hρ_le hε.le
    have hlogOpt_nn : 0 ≤ Real.log (ρOptimistic / ε) :=
      (Real.log_pos ((one_lt_div hε).mpr hερ_opt)).le
    have hlog_le : Real.log (ρOptimistic / ε) ≤ Real.log (ρActual / ε) :=
      Real.log_le_log hdivOpt_pos hdiv_le
    exact mul_le_mul hinv_le hlog_le hlogOpt_nn (inv_nonneg.mpr hdenAct_pos.le)
  have hpk_le : pkStrictRuin ρOptimistic β u ≤ pkStrictRuin ρActual β u := by
    rw [pkStrictRuin_eq_closed_form hρOpt_pos hρOpt_lt1 hβ hu,
      pkStrictRuin_eq_closed_form hρAct_pos hρAct_lt1 hβ hu]
    have hexp_le : Real.exp (-(1 - ρOptimistic) * β * u) ≤ Real.exp (-(1 - ρActual) * β * u) := by
      apply Real.exp_le_exp.mpr
      have hbu : 0 ≤ β * u := mul_nonneg hβ.le hu
      nlinarith
    exact mul_le_mul hρ_le hexp_le (Real.exp_pos _).le hρAct_pos.le
  exact ⟨hcActual_pos, hc_le, hstaff, hinfo, hρ_le, hfloorOpt_pos, hfloor_le, hpk_le, hiffAct, hiffOpt⟩

/-- Canonical two-state biased path law witnessing the TUR binary-cost entropy floor. -/
private def witnessPathLaw : PathLaw Bool where
  reverse := Equiv.boolNot
  involutive := Bool.not_not
  mass b := if b then 3 / 4 else 1 / 4
  positive b := by cases b <;> norm_num
  normalized := by norm_num [Fintype.sum_bool]

private theorem witnessPathLaw_props :
    let J : Bool → ℝ := fun b => if b then 1 else -1
    (∀ b, J (witnessPathLaw.reverse b) = -J b) ∧
    witnessPathLaw.mean J = 1 / 2 ∧
    witnessPathLaw.second J = 1 ∧
    witnessPathLaw.entropy = binaryCost (1 / 2) ∧
    0 < binaryCost (1 / 2) := by
  intro J
  have hodd : ∀ b, J (witnessPathLaw.reverse b) = -J b := fun b => by
    cases b <;> norm_num [J, witnessPathLaw]
  have hmean : witnessPathLaw.mean J = 1 / 2 := by
    unfold PathLaw.mean
    rw [Fintype.sum_bool]
    norm_num [witnessPathLaw, J]
  have hsec : witnessPathLaw.second J = 1 := by
    unfold PathLaw.second PathLaw.mean
    rw [Fintype.sum_bool]
    norm_num [witnessPathLaw, J]
  have hbc_pos : 0 < binaryCost (1 / 2) := by
    have hlt := twice_sq_le_binaryCost (x := 1 / 2) (by norm_num)
    linarith
  have hent : witnessPathLaw.entropy = binaryCost (1 / 2) := by
    rw [witnessPathLaw.entropy_as_cost, Fintype.sum_bool]
    have hw_t : witnessPathLaw.weight true = 1 / 2 := by
      norm_num [PathLaw.weight, PathLaw.reversedMass, witnessPathLaw]
    have hw_f : witnessPathLaw.weight false = 1 / 2 := by
      norm_num [PathLaw.weight, PathLaw.reversedMass, witnessPathLaw]
    have hb_t : witnessPathLaw.bias true = 1 / 2 := by
      norm_num [PathLaw.bias, PathLaw.reversedMass, witnessPathLaw]
    have hb_f : witnessPathLaw.bias false = -(1 / 2) := by
      norm_num [PathLaw.bias, PathLaw.reversedMass, witnessPathLaw]
    rw [hw_t, hw_f, hb_t, hb_f]
    have hbc_neg : binaryCost (-(1 / 2)) = binaryCost (1 / 2) := by
      unfold binaryCost
      ring_nf
    rw [hbc_neg]
    ring
  exact ⟨hodd, hmean, hsec, hent, hbc_pos⟩

/-- **Optimistic TUR Lower-Bound Net-Profit Gap Witness**: keeping `witnessPathLaw` and the exact
budget parameters of `zero_buffer_deterministic_mirage_witness` while lowering required throughput
to `d = 1/4` and setting `lam = 5/2`, `β = 2`, the actual incurred entropy cost remains `1`
(leaving funded residual premium `cActual = 1`, which fails the net-profit condition `5/2 < 2 * 1`),
whereas substituting only the TUR lower bound `turFloor = binaryCost (1/4) / binaryCost (1/2) < 1/2`
yields an optimistic residual premium `cOptimistic > 3/2` that passes `5/2 < 2 * cOptimistic`.
This certifies why the TUR lower bound alone gives only an optimistic/necessary bound rather than
a sufficient solvency certificate. -/
theorem tur_lower_bound_optimistic_net_profit_gap_witness :
    let price : ℝ := (binaryCost (1 / 2))⁻¹
    let turFloor : ℝ := price * binaryCost (1 / 4)
    let actualEntropyCost : ℝ := price * witnessPathLaw.entropy
    let cActual : ℝ := 10 - (2 + 1 + 5 + actualEntropyCost)
    let cOptimistic : ℝ := 10 - (2 + 1 + 5 + turFloor)
    actualEntropyCost = 1 ∧
    turFloor < 1 / 2 ∧
    cActual = 1 ∧
    (3 / 2 : ℝ) < cOptimistic ∧
    ¬ ((5 / 2 : ℝ) < 2 * cActual) ∧
    (5 / 2 : ℝ) < 2 * cOptimistic := by
  intro price turFloor actualEntropyCost cActual cOptimistic
  obtain ⟨_, _, _, hent, hbc_pos⟩ := witnessPathLaw_props
  have hact : actualEntropyCost = 1 := by
    dsimp only [actualEntropyCost, price]
    rw [hent, inv_mul_cancel₀ hbc_pos.ne']
  have hbc14 : binaryCost (1 / 4) = (1 / 4) * Real.log (5 / 3) := by
    unfold binaryCost
    have h1 : (1 : ℝ) + 1 / 4 = 5 / 4 := by norm_num
    have h2 : (1 : ℝ) - 1 / 4 = 3 / 4 := by norm_num
    rw [h1, h2, ← Real.log_div (by norm_num) (by norm_num)]
    norm_num
  have hbc12 : binaryCost (1 / 2) = (1 / 2) * Real.log 3 := by
    unfold binaryCost
    have h1 : (1 : ℝ) + 1 / 2 = 3 / 2 := by norm_num
    have h2 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
    rw [h1, h2, ← Real.log_div (by norm_num) (by norm_num)]
    norm_num
  have hbc_lt : binaryCost (1 / 4) < (1 / 2) * binaryCost (1 / 2) := by
    rw [hbc14, hbc12]
    have hlog : Real.log (5 / 3) < Real.log 3 := Real.log_lt_log (by norm_num) (by norm_num)
    linarith
  have htur_lt : turFloor < 1 / 2 := by
    dsimp only [turFloor, price]
    have h := mul_lt_mul_of_pos_left hbc_lt (inv_pos.mpr hbc_pos)
    have hcancel : (binaryCost (1 / 2))⁻¹ * ((1 / 2) * binaryCost (1 / 2)) = 1 / 2 := by
      field_simp [hbc_pos.ne']
    linarith
  have hcA : cActual = 1 := by dsimp only [cActual]; linarith
  have hcO : (3 / 2 : ℝ) < cOptimistic := by dsimp only [cOptimistic]; linarith
  exact ⟨hact, htur_lt, hcA, hcO, by linarith, by linarith⟩

/-- **Zero-Buffer Deterministic Mirage Witness**: on the canonical parameters `lam = 1`, `β = 2`,
`B = 10` with total deterministic recurring and incurred TUR entropy load equal to `9` (here the
incurred entropy cost equals the TUR floor `1`, so net residual premium is `c = 1 > 0` and claim
load is `ρ = 1/2`), deterministic `ProtectedPayoff` holds at zero initial reserve `u = 0`, yet the
Pollaczek-Khinchine compound-geometric Volterra ruin series evaluates to `1/2`, the
measure-theoretic zero-reserve ultimate weak ruin probability on the canonical exponential product
space is `1` (`100%`), and bounding the Volterra ruin series at most `1/20` (for `0 < 1/20 < ρ`)
requires initial reserve `u ≥ Real.log 10 > 0` (attaining `1/20` at `u = Real.log 10`), while the
scalar load-sensitivity reserve floor diverges to `+∞` as `L → (3/2)⁻`. -/
theorem zero_buffer_deterministic_mirage_witness :
    let _ : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure zero_lt_one
    let _ : IsProbabilityMeasure (expMeasure (2 : ℝ)) := isProbabilityMeasure_expMeasure (by norm_num)
    let s : Finset (Fin 1) := Finset.univ
    let floor : Fin 1 → ℝ := fun _ => 3
    let income : Fin 1 → ℝ := fun _ => 2
    let loss : Fin 1 → ℝ := fun _ => 0
    let v : Fin 1 → Fin 1 → SlotRole := fun _ _ => .activeService
    let price : ℝ := (binaryCost (1 / 2))⁻¹
    let H : ℝ := binaryCost (1 / 2)
    let turLoad : ℝ := price * ((activeSlots v : ℝ) *
      binaryCost ((1 / 2 : ℝ) / Real.sqrt 1 / (activeSlots v : ℝ)))
    let totalLoad : ℝ := (1 : ℝ) * 2 + povertyGap s floor (fun i => income i - loss i) + 5 + turLoad
    let c : ℝ := 10 - totalLoad
    let ρ : ℝ := expClaimLoad 1 2 c
    let P_exp := Measure.infinitePi fun _ : ℕ => (expMeasure 1).prod (expMeasure 2)
    let N_exp := clArrivalCount fun k (ω : ℕ → ℝ × ℝ) => ∑ i ∈ Finset.range k, (ω i).1
    let U_exp : ℕ → (ℕ → ℝ × ℝ) → ℝ := fun i ω => (ω i).2
    ProtectedPayoff s floor income loss (10 - 5 - price * H) 1 2 ∧
    turLoad = 1 ∧
    totalLoad = 9 ∧
    c = 1 ∧
    ρ = 1 / 2 ∧
    pkStrictRuin ρ 2 0 = 1 / 2 ∧
    clWeakRuinProb P_exp 0 c N_exp U_exp = 1 ∧
    ruinBufferFloor 1 2 c (1 / 20) = Real.log 10 ∧
    0 < ruinBufferFloor 1 2 c (1 / 20) ∧
    Tendsto (fun L => ruinBufferFloor 1 2 (10 - 8 - L) (1 / 20)) (𝓝[<] (3 / 2)) atTop := by
  intro _ _ s floor income loss v price H turLoad totalLoad c ρ P_exp N_exp U_exp
  obtain ⟨_, _, _, _, hbc_pos⟩ := witnessPathLaw_props
  have hA : (activeSlots v : ℝ) = 1 := by
    have hnat : activeSlots v = 1 := by decide
    exact_mod_cast hnat
  have htur : turLoad = 1 := by
    dsimp only [turLoad, price]
    rw [hA, Real.sqrt_one, div_one, div_one, one_mul, inv_mul_cancel₀ hbc_pos.ne']
  have hpH : price * H = 1 := inv_mul_cancel₀ hbc_pos.ne'
  have hgap : povertyGap s floor (fun i => income i - loss i) = 1 := by
    unfold povertyGap shortfall
    simp [s, floor, income, loss]
    norm_num
  have htot : totalLoad = 9 := by
    dsimp only [totalLoad]; rw [hgap, htur]; norm_num
  have hc : c = 1 := by dsimp only [c]; rw [htot]; norm_num
  have hρ : ρ = 1 / 2 := by dsimp only [ρ, expClaimLoad]; rw [hc]; norm_num
  have hPlan : ProtectedPayoff s floor income loss (10 - 5 - price * H) 1 2 := by
    have hiff := protected_payoff_iff s floor income loss
      ⟨1, zero_lt_one, fun _ => 0, continuous_const, fun _ => le_rfl⟩ 0 0 0 (10 - 5 - price * H) 1 2
      zero_lt_one (by norm_num)
    simp only [zero_mul, sub_zero] at hiff
    rw [hiff, hgap, hpH]
    norm_num
  have hstrict : pkStrictRuin ρ 2 0 = 1 / 2 := by
    rw [hρ]
    exact pkStrictRuin_zero (by norm_num) (by norm_num) (by norm_num)
  have hweak : clWeakRuinProb P_exp 0 c N_exp U_exp = 1 :=
    (canonicalExpProduct_zero_weakRuin zero_lt_one (by norm_num) c).2
  have hbuf : ruinBufferFloor 1 2 c (1 / 20) = Real.log 10 := by
    unfold ruinBufferFloor expClaimLoad
    rw [hc]
    norm_num
  have hbuf_pos : 0 < ruinBufferFloor 1 2 c (1 / 20) := by
    rw [hbuf]
    exact Real.log_pos (by norm_num)
  have hdiv : Tendsto (fun L => ruinBufferFloor 1 2 (10 - 8 - L) (1 / 20))
      (𝓝[<] (3 / 2)) atTop := by
    have h := (tur_load_pushes_ruin_buffer_to_top (lam := 1) (β := 2) (ε := 1 / 20)
      (B := 10) (fixedOther := 8) zero_lt_one (by norm_num) (by norm_num) (by norm_num)).2
    have hcrit : (10 : ℝ) - 8 - 1 / 2 = 3 / 2 := by norm_num
    rwa [hcrit] at h
  exact ⟨hPlan, htur, htot, hc, hρ, hstrict, hweak, hbuf, hbuf_pos, hdiv⟩

end PollaczekKhinchineAndThermoRuin

/-! ## Section 3: Sharp Infinite-Horizon Forestry Cutoff, Random-Maturation Reversal, and CMDP Breakdown -/

section ForestryAndConstrainedMDP

open DDF.DeepReality.OptimalControlAndBellmanOptimality
open DDF.DeepReality.OptimalControlAndBellmanOptimality.MaturingStock

/-- Exact infinite-horizon discounted value of two-step cyclic forest rotation starting from `young`:
`∑' k : ℕ, 4 * β * (β^2)^k = 4 * β / (1 - β^2)`. -/
def infiniteRotationValue (β : ℝ) : ℝ :=
  4 * β / (1 - β ^ 2)

/-- Exact infinite-horizon discounted value of immediate premature harvest from `young`: `1`. -/
def infiniteImmediateValue : ℝ := 1

/-- Finite-horizon rotation rollouts in `OptimalControlAndBellmanOptimality.MaturingStock.forest`
evaluated along even horizons `2 * n` converge as `n → ∞` to
`infiniteRotationValue β = 4 * β / (1 - β^2)`, while immediate premature harvest equals `1` at
every positive horizon `k + 1` (in particular at every positive even horizon `2 * (n + 1)`). -/
theorem forest_rotation_tendsto_infiniteRotationValue {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    Tendsto (fun n : ℕ => forest.payoff β .young (forest.rollout rotation (2 * n) .young))
      atTop (𝓝 (infiniteRotationValue β)) ∧
    (∀ k : ℕ, forest.payoff β .young (forest.rollout immediate (k + 1) .young) =
      infiniteImmediateValue) := by
  have hsq0 : 0 ≤ β ^ 2 := sq_nonneg β
  have hsq1 : β ^ 2 < 1 := by nlinarith
  have hgeom := hasSum_geometric_of_lt_one hsq0 hsq1
  have htend : Tendsto (fun n : ℕ => ∑ i ∈ Finset.range n, (β ^ 2) ^ i)
      atTop (𝓝 ((1 - β ^ 2)⁻¹)) := hgeom.tendsto_sum_nat
  have hmul : Tendsto (fun n : ℕ => 4 * β * ∑ i ∈ Finset.range n, (β ^ 2) ^ i)
      atTop (𝓝 (4 * β * (1 - β ^ 2)⁻¹)) := htend.const_mul (4 * β)
  refine ⟨?_, fun k => ?_⟩
  · refine hmul.congr fun n => ?_
    exact ((rotation_cycles β n).2).symm
  · exact (premature_harvest β k).2

/-- **Sharp Infinite-Horizon Forestry Cutoff Theorem**: for `0 ≤ β < 1`, the infinite-horizon
two-step cyclic rotation value `4 * β / (1 - β^2)` strictly beats immediate harvest (`1`) if and
only if `Real.sqrt 5 - 2 < β` (strictly sharpening the one-cycle `1/4 < β` bound of
`rotation_beats_immediate`). -/
theorem infinite_rotation_beats_immediate_iff {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    infiniteImmediateValue < infiniteRotationValue β ↔ Real.sqrt 5 - 2 < β := by
  unfold infiniteImmediateValue infiniteRotationValue
  have hden : 0 < 1 - β ^ 2 := by nlinarith
  rw [lt_div_iff₀ hden, one_mul]
  constructor
  · intro h
    have hsq : (5 : ℝ) < (β + 2) ^ 2 := by nlinarith
    have hlt : Real.sqrt 5 < β + 2 := by
      have h1 := Real.sqrt_lt_sqrt (by norm_num : (0 : ℝ) ≤ 5) hsq
      rwa [Real.sqrt_sq (by linarith : 0 ≤ β + 2)] at h1
    linarith
  · intro h
    have hlt : Real.sqrt 5 < β + 2 := by linarith
    have hsq : (Real.sqrt 5) ^ 2 < (β + 2) ^ 2 :=
      pow_lt_pow_left₀ hlt (Real.sqrt_nonneg 5) (by norm_num)
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)] at hsq
    nlinarith

/-- **Sub-Quarter Sharpness Witness (`β = 6/25 < 1/4`)**: proves `Real.sqrt 5 - 2 < 6/25 < 1/4`,
where single-cycle rotation loses (`24/25 < 1`), yet two-cycle rotation (`15864/15625 > 1`) and
infinite-horizon rotation (`600/589 > 1`) strictly beat immediate clearcut (`1`), establishing that
`1/4` is strictly sub-sharp. -/
theorem subquarter_rotation_dominance_witness :
    Real.sqrt 5 - 2 < (6 / 25 : ℝ) ∧
    (6 / 25 : ℝ) < 1 / 4 ∧
    forest.payoff (6 / 25) .young (forest.rollout rotation 2 .young) = 24 / 25 ∧
    forest.payoff (6 / 25) .young (forest.rollout rotation 2 .young) <
      forest.payoff (6 / 25) .young (forest.rollout immediate 2 .young) ∧
    forest.payoff (6 / 25) .young (forest.rollout immediate 4 .young) <
      forest.payoff (6 / 25) .young (forest.rollout rotation 4 .young) ∧
    infiniteRotationValue (6 / 25) = 600 / 589 ∧
    infiniteImmediateValue < infiniteRotationValue (6 / 25) := by
  have hcut : Real.sqrt 5 - 2 < (6 / 25 : ℝ) := by
    have hsq : (5 : ℝ) < (56 / 25 : ℝ) ^ 2 := by norm_num
    have hlt := Real.sqrt_lt_sqrt (by norm_num : (0 : ℝ) ≤ 5) hsq
    rw [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 56 / 25)] at hlt
    linarith
  have hrot1 : forest.payoff (6 / 25) .young (forest.rollout rotation 2 .young) = 24 / 25 := by
    have h := (rotation_cycles (6 / 25) 1).2
    norm_num at h
    exact h
  have himm1 : forest.payoff (6 / 25) .young (forest.rollout immediate 2 .young) = 1 :=
    (premature_harvest (6 / 25) 1).2
  have hrot2 : forest.payoff (6 / 25) .young (forest.rollout rotation 4 .young) = 15864 / 15625 := by
    have h := (rotation_cycles (6 / 25) 2).2
    norm_num [Finset.sum_range_succ] at h
    exact h
  have himm2 : forest.payoff (6 / 25) .young (forest.rollout immediate 4 .young) = 1 :=
    (premature_harvest (6 / 25) 3).2
  have hinf : infiniteRotationValue (6 / 25) = 600 / 589 := by
    unfold infiniteRotationValue; norm_num
  exact ⟨hcut, by norm_num, hrot1, by rw [hrot1, himm1]; norm_num,
    by rw [hrot2, himm2]; norm_num, hinf, by rw [hinf, infiniteImmediateValue]; norm_num⟩

/-- Exact **i.i.d. independent-cycle** discounted renewal value when each stand maturation cycle
draws an independent uniform duration `L ∈ {2, 3}` (harvesting `4` at step `L - 1` and regenerating
at step `L`; valid domain `0 ≤ β < 1`):
`V_iid(β) = ∑' k : ℕ, ((β^2 + β^3) / 2)^k * (2 * β + 2 * β^2) = (2 * β + 2 * β^2) / (1 - (β^2 + β^3)/2)`.

Scope note: this geometric-series factorization relies on independence across cycles. Compare
`persistentRandomMaturationValue`, where a single uniform duration `L ∈ {2, 3}` is drawn once and
reused across every cycle. -/
def uniformRandomMaturationValue (β : ℝ) : ℝ :=
  ∑' k : ℕ, ((β ^ 2 + β ^ 3) / 2) ^ k * (2 * β + 2 * β ^ 2)

theorem uniformRandomMaturationValue_closed_form {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    uniformRandomMaturationValue β = (2 * β + 2 * β ^ 2) / (1 - (β ^ 2 + β ^ 3) / 2) ∧
    uniformRandomMaturationValue β =
      (1 / 2) * (4 * β + β ^ 2 * uniformRandomMaturationValue β) +
      (1 / 2) * (4 * β ^ 2 + β ^ 3 * uniformRandomMaturationValue β) := by
  have hq0 : 0 ≤ (β ^ 2 + β ^ 3) / 2 := by positivity
  have hq1 : (β ^ 2 + β ^ 3) / 2 < 1 := by
    have h2 : β ^ 2 < 1 := by nlinarith
    have h3 : β ^ 3 < 1 := by nlinarith
    linarith
  have hval : uniformRandomMaturationValue β =
      (2 * β + 2 * β ^ 2) / (1 - (β ^ 2 + β ^ 3) / 2) := by
    unfold uniformRandomMaturationValue
    rw [tsum_mul_right, tsum_geometric_of_lt_one hq0 hq1, mul_comm, ← div_eq_mul_inv]
  have hden : 1 - (β ^ 2 + β ^ 3) / 2 ≠ 0 := by linarith
  have hden2 : 2 - β ^ 2 - β ^ 3 ≠ 0 := by linarith
  refine ⟨hval, ?_⟩
  rw [hval]
  have hfrac : (2 * β + 2 * β ^ 2) / (1 - (β ^ 2 + β ^ 3) / 2) =
      (4 * β + 4 * β ^ 2) / (2 - β ^ 2 - β ^ 3) := by
    have h1 : 1 - (β ^ 2 + β ^ 3) / 2 = (2 - β ^ 2 - β ^ 3) / 2 := by ring
    rw [h1, div_div_eq_mul_div]
    congr 1
    ring
  rw [hfrac]
  field_simp [hden2]
  ring

/-- Exact expected discounted renewal value when a single stand maturation duration `L ∈ {2, 3}`
is drawn uniformly once (`1/2` each) and persists across every cycle (fully correlated cycles; valid
domain `0 ≤ β < 1`):
`V_persist(β) = (1/2) * (4 * β / (1 - β^2)) + (1/2) * (4 * β^2 / (1 - β^3))`. -/
def persistentRandomMaturationValue (β : ℝ) : ℝ :=
  (1 / 2) * infiniteRotationValue β + (1 / 2) * (4 * β ^ 2 / (1 - β ^ 3))

/-- **Stochastic Maturation Value-Ordering Reversal at `β = 1/4`**: compares specified
infinite-horizon renewal values at `β = 1/4` (without claiming optimization over all admissible
state-dependent policies). Deterministic two-step rotation achieves `16/15 > 1`, beating immediate
harvest (`1`), whereas both the i.i.d. independent-cycle `{2, 3}` renewal value (`80/123`) and the
persistent (fully correlated) `{2, 3}` renewal value (`208/315`) strictly fall below `1`
(`80/123 < 208/315 < 1 < 16/15`), while also demonstrating that cross-cycle dependence strictly
shifts the expected renewal value (`80/123 < 208/315`). -/
theorem stochastic_maturation_reversal_at_quarter :
    uniformRandomMaturationValue (1 / 4) = 80 / 123 ∧
    persistentRandomMaturationValue (1 / 4) = 208 / 315 ∧
    infiniteRotationValue (1 / 4) = 16 / 15 ∧
    uniformRandomMaturationValue (1 / 4) < persistentRandomMaturationValue (1 / 4) ∧
    persistentRandomMaturationValue (1 / 4) < infiniteImmediateValue ∧
    uniformRandomMaturationValue (1 / 4) < infiniteImmediateValue ∧
    infiniteImmediateValue < infiniteRotationValue (1 / 4) := by
  have hrand := (uniformRandomMaturationValue_closed_form
    (β := 1 / 4) (by norm_num) (by norm_num)).1
  have hrand_val : uniformRandomMaturationValue (1 / 4) = 80 / 123 := by
    rw [hrand]; norm_num
  have hpers_val : persistentRandomMaturationValue (1 / 4) = 208 / 315 := by
    unfold persistentRandomMaturationValue infiniteRotationValue; norm_num
  have hdet_val : infiniteRotationValue (1 / 4) = 16 / 15 := by
    unfold infiniteRotationValue; norm_num
  exact ⟨hrand_val, hpers_val, hdet_val,
    by rw [hrand_val, hpers_val]; norm_num,
    by rw [hpers_val, infiniteImmediateValue]; norm_num,
    by rw [hrand_val, infiniteImmediateValue]; norm_num,
    (infinite_rotation_beats_immediate_iff (β := 1 / 4) (by norm_num) (by norm_num)).mpr
      (subquarter_rotation_dominance_witness.1.trans subquarter_rotation_dominance_witness.2.1)⟩

/-! ### Constrained-MDP Deterministic Optimality Breakdown Witness -/

/-- Two-action menu for the finite constrained Markov decision process. -/
inductive CMDPAction where
  | conservative
  | intensive
  deriving DecidableEq

private instance instFintypeCMDPAction : Fintype CMDPAction :=
  ⟨{.conservative, .intensive}, fun a => by cases a <;> simp⟩

/-- Three-state finite MDP carrier (`start`, `safeTerminal`, `hazardTerminal`). -/
inductive CMDPState where
  | start
  | safeTerminal
  | hazardTerminal
  deriving DecidableEq

private instance instFintypeCMDPState : Fintype CMDPState :=
  ⟨{.start, .safeTerminal, .hazardTerminal}, fun s => by cases s <;> simp⟩

/-- Transition kernel from `start` under `CMDPAction`:
`conservative` reaches `safeTerminal` with probability `1`;
`intensive` reaches `safeTerminal` with probability `1/2` and `hazardTerminal` with probability `1/2`. -/
def cmdpTransition : CMDPAction → CMDPState → ℝ
  | .conservative, .safeTerminal => 1
  | .intensive, .safeTerminal => 1 / 2
  | .intensive, .hazardTerminal => 1 / 2
  | _, _ => 0

/-- Immediate action reward from `start`: `conservative` pays `1`, `intensive` pays `4`. -/
def cmdpReward : CMDPAction → ℝ
  | .conservative => 1
  | .intensive => 4

/-- Terminal hazard indicator: `1` at `hazardTerminal`, `0` elsewhere. -/
def cmdpTerminalHazard : CMDPState → ℝ
  | .hazardTerminal => 1
  | _ => 0

/-- A randomized action policy `π : CMDPAction → ℝ` is a valid probability simplex point. -/
def IsRandomizedPolicy (π : CMDPAction → ℝ) : Prop :=
  (∀ a, 0 ≤ π a) ∧ (∑ a : CMDPAction, π a) = 1

/-- Embedding of any deterministic action `d : CMDPAction` as a Dirac randomized policy. -/
def detPolicy (d : CMDPAction) : CMDPAction → ℝ :=
  fun a => if a = d then 1 else 0

theorem detPolicy_isRandomized (d : CMDPAction) : IsRandomizedPolicy (detPolicy d) := by
  refine ⟨fun a => ?_, ?_⟩
  · unfold detPolicy; split_ifs <;> norm_num
  · unfold detPolicy
    rw [show (Finset.univ : Finset CMDPAction) = {.conservative, .intensive} from rfl,
      Finset.sum_pair (by decide)]
    cases d <;> norm_num

/-- Expected one-step reward of randomized policy `π` from `start`. -/
def cmdpExpectedReward (π : CMDPAction → ℝ) : ℝ :=
  ∑ a : CMDPAction, π a * cmdpReward a

/-- Expected terminal hazard probability of randomized policy `π` from `start`. -/
def cmdpExpectedHazard (π : CMDPAction → ℝ) : ℝ :=
  ∑ a : CMDPAction, π a * ∑ s' : CMDPState, cmdpTransition a s' * cmdpTerminalHazard s'

/-- Safety-constrained admissibility: valid randomized policy with expected terminal hazard
`≤ 1/4`. -/
def IsSafeCMDPPolicy (π : CMDPAction → ℝ) : Prop :=
  IsRandomizedPolicy π ∧ cmdpExpectedHazard π ≤ 1 / 4

/-- Optimal safe mixing policy placing `1/2` weight on `conservative` and `1/2` on `intensive`. -/
def optimalMixedPolicy : CMDPAction → ℝ := fun _ => 1 / 2

theorem cmdpExpectedReward_eval (π : CMDPAction → ℝ) :
    cmdpExpectedReward π = π .conservative + 4 * π .intensive := by
  unfold cmdpExpectedReward
  rw [show (Finset.univ : Finset CMDPAction) = {.conservative, .intensive} from rfl,
    Finset.sum_pair (by decide)]
  norm_num [cmdpReward]
  ring

theorem cmdpExpectedHazard_eval (π : CMDPAction → ℝ) :
    cmdpExpectedHazard π = (1 / 2) * π .intensive := by
  unfold cmdpExpectedHazard
  have hS : (Finset.univ : Finset CMDPState) = {.start, .safeTerminal, .hazardTerminal} := rfl
  rw [show (Finset.univ : Finset CMDPAction) = {.conservative, .intensive} from rfl,
    Finset.sum_pair (by decide), hS]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    reduceCtorEq, or_self, not_false_eq_true]
  norm_num [cmdpTransition, cmdpTerminalHazard]
  ring

/-- **Constrained-MDP Randomized Global Optimum**: under the terminal safety constraint
`cmdpExpectedHazard π ≤ 1/4`, the exact global maximum expected reward over all safe randomized
policies is `5/2`, attained by `optimalMixedPolicy`. -/
theorem cmdp_randomized_optimum_value :
    IsSafeCMDPPolicy optimalMixedPolicy ∧
    cmdpExpectedReward optimalMixedPolicy = 5 / 2 ∧
    IsGreatest {v : ℝ | ∃ π : CMDPAction → ℝ, IsSafeCMDPPolicy π ∧ cmdpExpectedReward π = v}
      (5 / 2) := by
  have hsum_opt : (∑ a : CMDPAction, optimalMixedPolicy a) = 1 := by
    rw [show (Finset.univ : Finset CMDPAction) = {.conservative, .intensive} from rfl,
      Finset.sum_pair (by decide)]
    norm_num [optimalMixedPolicy]
  have hsafe : IsSafeCMDPPolicy optimalMixedPolicy := by
    refine ⟨⟨fun _ => by norm_num [optimalMixedPolicy], hsum_opt⟩, ?_⟩
    rw [cmdpExpectedHazard_eval]
    norm_num [optimalMixedPolicy]
  have hval : cmdpExpectedReward optimalMixedPolicy = 5 / 2 := by
    rw [cmdpExpectedReward_eval]
    norm_num [optimalMixedPolicy]
  refine ⟨hsafe, hval, ⟨optimalMixedPolicy, hsafe, hval⟩, ?_⟩
  rintro v ⟨π, ⟨⟨_, hsum⟩, hhaz⟩, rfl⟩
  rw [show (Finset.univ : Finset CMDPAction) = {.conservative, .intensive} from rfl,
    Finset.sum_pair (by decide)] at hsum
  rw [cmdpExpectedHazard_eval] at hhaz
  rw [cmdpExpectedReward_eval]
  linarith

/-- **Constrained-MDP Deterministic Optimality Breakdown**: every safe deterministic policy on this
two-action MDP achieves reward exactly `1`, strictly below the randomized safe optimum `5/2`, so
no deterministic policy attains the constrained optimum. -/
theorem cmdp_deterministic_optimality_breakdown :
    (∀ d : CMDPAction, IsSafeCMDPPolicy (detPolicy d) → cmdpExpectedReward (detPolicy d) = 1) ∧
    (∀ d : CMDPAction, IsSafeCMDPPolicy (detPolicy d) →
      cmdpExpectedReward (detPolicy d) < cmdpExpectedReward optimalMixedPolicy) ∧
    ¬ ∃ d : CMDPAction, IsSafeCMDPPolicy (detPolicy d) ∧
      cmdpExpectedReward (detPolicy d) = 5 / 2 := by
  have hdet : ∀ d : CMDPAction, IsSafeCMDPPolicy (detPolicy d) →
      cmdpExpectedReward (detPolicy d) = 1 := by
    intro d hd
    cases d with
    | conservative =>
      rw [cmdpExpectedReward_eval]
      norm_num [detPolicy]
    | intensive =>
      have hhaz := hd.2
      rw [cmdpExpectedHazard_eval] at hhaz
      norm_num [detPolicy] at hhaz
  have hopt := cmdp_randomized_optimum_value.2.1
  refine ⟨hdet, fun d hd => by rw [hdet d hd, hopt]; norm_num, ?_⟩
  rintro ⟨d, hd, hEq⟩
  have h1 := hdet d hd
  linarith

end ForestryAndConstrainedMDP

/-! ## Section 4: Constructive Witnesses, Cross-Layer Transfers, and Master Theorem -/

#ddf_witness zero_realized_cost_kImplementation_of_nash :
    let u := DDF.FrontierDiscovery.ConcurrentDualAxisDiscernmentAndCorporateEquilibria.capturePayoff
      (n := 6) 0 (fun _ => 0) (fun _ => 1 / 3600) (fun _ => 0)
    let sStar := DDF.FrontierDiscovery.ConcurrentDualAxisDiscernmentAndCorporateEquilibria.allDisclose
      (n := 6)
    IsSingletonKImplementation u sStar (optimalSingletonTransfer u sStar) ∧
    realizedPayment (optimalSingletonTransfer u sStar) sStar = 0 ∧
    (∀ i : Fin 6, (optimalSingletonTransfer u sStar sStar i : ℝ) = 0) :=
  zero_realized_cost_kImplementation_of_nash (n := 6) (by decide)
    (capturePayoff_allDisclose_isNormalFormNash_and_zero_regret (n := 6) (le_refl 0)
      (fun _ => 0) (fun _ => 1 / 3600) (fun _ => 0) (fun _ => le_refl 0) (fun _ => le_refl 0)).1

#ddf_witness thermo_credit_stochastic_ruin_floor :
    let s : Finset (Fin 1) := Finset.univ
    let floor : Fin 1 → ℝ := fun _ => 3
    let income : Fin 1 → ℝ := fun _ => 2
    let loss : Fin 1 → ℝ := fun _ => 0
    let v : Fin 1 → Fin 1 →
      DDF.FrontierDiscovery.SafeJustCorridorRobustRepairAndSabbathConservation.SlotRole :=
      fun _ _ => .activeService
    let price : ℝ :=
      (DDF.FrontierDiscovery.QuantumThermodynamicUncertaintyRelation.binaryCost (1 / 2))⁻¹
    let A : ℝ := DDF.UnifiedReality.MindBioAndFormation.ThermoBioEconCoupling.activeSlots v
    let demand := (1 / 2 : ℝ) / Real.sqrt 1
    let turFloor := price * (A *
      DDF.FrontierDiscovery.QuantumThermodynamicUncertaintyRelation.binaryCost (demand / A))
    let actualEntropyCost := price * (A * witnessPathLaw.entropy)
    let cActual := 10 - ((1 : ℝ) * 2 +
      DDF.Economics.InequalityGiniAtkinsonAndPovertyFloors.povertyGap s floor
        (fun i => income i - loss i) + 5 + actualEntropyCost)
    let cOptimistic := 10 - ((1 : ℝ) * 2 +
      DDF.Economics.InequalityGiniAtkinsonAndPovertyFloors.povertyGap s floor
        (fun i => income i - loss i) + 5 + turFloor)
    let ρActual := expClaimLoad 1 2 cActual
    let ρOptimistic := expClaimLoad 1 2 cOptimistic
    0 < cActual ∧
    cActual ≤ cOptimistic ∧
    demand < A ∧
    (1 / 2 : ℝ) ^ 2 ≤ A ^ 2 *
      DDF.FrontierDiscovery.ObservedCurrentTURAndRedundantResetHeat.observedPrecision
        witnessPathLaw id * 1 ∧
    ρOptimistic ≤ ρActual ∧
    0 < ruinBufferFloor 1 2 cOptimistic (1 / 20) ∧
    ruinBufferFloor 1 2 cOptimistic (1 / 20) ≤ ruinBufferFloor 1 2 cActual (1 / 20) ∧
    pkStrictRuin ρOptimistic 2 0 ≤ pkStrictRuin ρActual 2 0 ∧
    (pkStrictRuin ρActual 2 0 ≤ 1 / 20 ↔ ruinBufferFloor 1 2 cActual (1 / 20) ≤ 0) ∧
    (pkStrictRuin ρOptimistic 2 0 ≤ 1 / 20 ↔ ruinBufferFloor 1 2 cOptimistic (1 / 20) ≤ 0) := by
  have hmirage := zero_buffer_deterministic_mirage_witness
  have hprops := witnessPathLaw_props
  have hA : (DDF.UnifiedReality.MindBioAndFormation.ThermoBioEconCoupling.activeSlots
      (fun (_ : Fin 1) (_ : Fin 1) =>
        DDF.FrontierDiscovery.SafeJustCorridorRobustRepairAndSabbathConservation.SlotRole.activeService) : ℝ) = 1 := by
    have hnat : DDF.UnifiedReality.MindBioAndFormation.ThermoBioEconCoupling.activeSlots
        (fun (_ : Fin 1) (_ : Fin 1) =>
          DDF.FrontierDiscovery.SafeJustCorridorRobustRepairAndSabbathConservation.SlotRole.activeService) = 1 := by
      decide
    exact_mod_cast hnat
  have hEqCost :
      (DDF.FrontierDiscovery.QuantumThermodynamicUncertaintyRelation.binaryCost (1 / 2))⁻¹ *
        ((DDF.UnifiedReality.MindBioAndFormation.ThermoBioEconCoupling.activeSlots
          (fun (_ : Fin 1) (_ : Fin 1) =>
            DDF.FrontierDiscovery.SafeJustCorridorRobustRepairAndSabbathConservation.SlotRole.activeService) : ℝ) *
          witnessPathLaw.entropy) =
      (DDF.FrontierDiscovery.QuantumThermodynamicUncertaintyRelation.binaryCost (1 / 2))⁻¹ *
        ((DDF.UnifiedReality.MindBioAndFormation.ThermoBioEconCoupling.activeSlots
          (fun (_ : Fin 1) (_ : Fin 1) =>
            DDF.FrontierDiscovery.SafeJustCorridorRobustRepairAndSabbathConservation.SlotRole.activeService) : ℝ) *
          DDF.FrontierDiscovery.QuantumThermodynamicUncertaintyRelation.binaryCost
            ((1 / 2 : ℝ) / Real.sqrt 1 /
              (DDF.UnifiedReality.MindBioAndFormation.ThermoBioEconCoupling.activeSlots
                (fun (_ : Fin 1) (_ : Fin 1) =>
                  DDF.FrontierDiscovery.SafeJustCorridorRobustRepairAndSabbathConservation.SlotRole.activeService) : ℝ))) := by
    rw [hA, hprops.2.2.2.1, Real.sqrt_one, div_one, div_one]
  exact thermo_credit_stochastic_ruin_floor
    (s := (Finset.univ : Finset (Fin 1))) (floor := fun _ => 3) (income := fun _ => 2)
    (loss := fun _ => 0) (v := fun _ _ => .activeService)
    (P := witnessPathLaw) (r := id) (σ := Equiv.boolNot) (rev := fun _ => rfl)
    (J := fun b => if b then 1 else -1) (odd := hprops.1)
    (d := 1 / 2) (m := 1)
    (H := DDF.FrontierDiscovery.QuantumThermodynamicUncertaintyRelation.binaryCost (1 / 2))
    (B := 10) (W := 5)
    (price := (DDF.FrontierDiscovery.QuantumThermodynamicUncertaintyRelation.binaryCost (1 / 2))⁻¹)
    (rate := 1) (D := 2)
    (actualEntropyCost :=
      (DDF.FrontierDiscovery.QuantumThermodynamicUncertaintyRelation.binaryCost (1 / 2))⁻¹ *
        ((DDF.UnifiedReality.MindBioAndFormation.ThermoBioEconCoupling.activeSlots
          (fun (_ : Fin 1) (_ : Fin 1) =>
            DDF.FrontierDiscovery.SafeJustCorridorRobustRepairAndSabbathConservation.SlotRole.activeService) : ℝ) *
          witnessPathLaw.entropy))
    (lam := 1) (β := 2) (ε := 1 / 20) (u := 0)
    (by norm_num) (by rw [hA, Function.comp_id, hprops.2.1]; norm_num)
    (by rw [Function.comp_id, hprops.2.2.1])
    (by rw [hA, hprops.2.2.2.1]; norm_num)
    (inv_nonneg.mpr hprops.2.2.2.2.le) zero_lt_one (by norm_num)
    hmirage.1
    (le_of_eq hEqCost.symm)
    (by rw [hA, hprops.2.2.2.1, one_mul])
    zero_lt_one (by norm_num)
    (by rw [hEqCost, hmirage.2.2.1]; norm_num) (by norm_num)
    (by unfold expClaimLoad; rw [hmirage.2.2.1]; norm_num) le_rfl

#ddf_witness infinite_rotation_beats_immediate_iff :
    infiniteImmediateValue < infiniteRotationValue (6 / 25) ↔ Real.sqrt 5 - 2 < (6 / 25 : ℝ) :=
  infinite_rotation_beats_immediate_iff (β := 6 / 25) (by norm_num) (by norm_num)

open DDF.Reality.TypedBridgeConstitution

/-- Six typed cross-layer constraint transfers connecting contingent k-implementation (scoped to
the selected equilibrium with second-equilibrium collateral caveat), Pollaczek-Khinchine
compound-geometric Volterra ruin series and canonical product-space weak ruin, sharp
infinite-horizon forestry value-ordering cutoffs, and constrained-MDP deterministic breakdown. -/
def wave7ContingentKImplRuinTransfers : List ConstraintTransfer :=
  [ { bridgeId := "XFER.W7KPR.KIMPL_FLOOR"
      sourceNode := .r6_organismicGoal
      targetNode := .r8_moralObligation
      sourceLawName := (``isLeast_realizedPayment_singletonKImplementation).toString
      targetConsequenceName := (``isLeast_realizedPayment_zero_iff_nash).toString
      kind := .prices
      eliminates := ["The need for positive realized implementation spend on a profile already in pure Nash equilibrium"]
      pricesOrShapes := "Minimum realized k-implementation spend equals Nikaido-Isoda regret and vanishes at every pure Nash equilibrium."
      leavesOpen := "Off-equilibrium indemnity margins strictly above unilateral deviation regret."
      regime := "Finite normal-form games with at least two players and nontrivial action sets." }
  , { bridgeId := "XFER.W7KPR.HOST_RESCUE"
      sourceNode := .r8_moralObligation
      targetNode := .r4_regulatoryTarget
      sourceLawName := (``contingent_indemnity_implements_allDisclose).toString
      targetConsequenceName := (``coherenceHost_n6_contingent_kimpl_rescue).toString
      kind := .leavesOpen
      eliminates := ["Inferring from unconditional exit failure at n = 6 that contingent governance rescue at the selected allDisclose equilibrium is impossible"]
      pricesOrShapes := "At the selected allDisclose equilibrium, contingent off-equilibrium whistleblower indemnity weakly implements disclosure at zero realized spend, retaining 100% of v = 1/72 for host restoration; however, an alternative mixed pure Nash equilibrium (one complier, five disclosers) triggers contingent payment 3601/720 > 1/72."
      leavesOpen := "Equilibrium selection toward allDisclose, strict-dominance collateral sizing, or external escrow backing alternative-equilibrium and off-equilibrium indemnity exposure."
      regime := "Six-officer institutional capture game coupled to coherenceHost at budget v = 1/72, scoped to the selected allDisclose equilibrium." }
  , { bridgeId := "XFER.W7KPR.RUIN_FLOOR"
      sourceNode := .r1_disposition
      targetNode := .r8_moralObligation
      sourceLawName := (``pkStrictRuin_eq_closed_form).toString
      targetConsequenceName := (``thermo_credit_stochastic_ruin_floor).toString
      kind := .prices
      eliminates := ["Zero-buffer safety claims under positive exponential claim load in the Pollaczek-Khinchine compound-geometric Volterra ruin series"]
      pricesOrShapes := "After actual incurred entropy cost (bounded below by the TUR floor), debt service, and poverty floors, bounding the Pollaczek-Khinchine compound-geometric Volterra ruin series at most epsilon (for 0 < epsilon < rho) requires initial reserve at least ((1 - rho) * beta)^(-1) * log(rho / epsilon); substituting the TUR lower bound alone yields an optimistic upper bound on available premium and a necessary lower bound on required reserves."
      leavesOpen := "Process-level proof connecting the Volterra renewal equation to the continuous-time strict ruin event {omega | exists t >= 0, R(t, omega) < 0}, and initial capital buffers strictly above the floor."
      regime := "Pollaczek-Khinchine compound-geometric Volterra series on 0 < rho < 1, 0 < beta, 0 < epsilon < rho coupled to 4-domain deterministic loads and incurred entropy expenditure." }
  , { bridgeId := "XFER.W7KPR.ZERO_MIRAGE"
      sourceNode := .r4_regulatoryTarget
      targetNode := .r7_consciousWelfare
      sourceLawName := (``tur_load_pushes_ruin_buffer_to_top).toString
      targetConsequenceName := (``zero_buffer_deterministic_mirage_witness).toString
      kind := .forbids
      eliminates := ["Equating deterministic ProtectedPayoff with positive cash margin to stochastic solvency at zero reserve"]
      pricesOrShapes := "At zero reserve with positive net margin c = 1, the Pollaczek-Khinchine Volterra ruin series evaluates to 1/2 (bounding it at most 1/20 requires u >= log 10), measure-theoretic zero-reserve ultimate weak ruin on the canonical exponential product space is 1, and the reserve floor diverges to infinity under scalar load sensitivity as residual premium approaches lam / beta."
      leavesOpen := "Process-level strict-ruin identification, feasible families of physical TUR loads approaching critical load, and capital reserve injections or claim-reinsurance ceilings."
      regime := "Canonical zero-reserve exponential product space weak-ruin event paired with the Pollaczek-Khinchine Volterra ruin series and protected household/debt cash flows." }
  , { bridgeId := "XFER.W7KPR.FOREST_CUTOFF"
      sourceNode := .r4_regulatoryTarget
      targetNode := .r6_organismicGoal
      sourceLawName := (``infinite_rotation_beats_immediate_iff).toString
      targetConsequenceName := (``stochastic_maturation_reversal_at_quarter).toString
      kind := .shapes
      eliminates := ["Treating the single-cycle quarter cutoff as sharp on infinite horizons or assuming deterministic two-step rotation remains above immediate harvest under {2, 3} random maturation"]
      pricesOrShapes := "Infinite-horizon deterministic two-step rotation sharpens the immediate-harvest cutoff to sqrt(5) - 2, while at beta = 1/4 the value ordering reverses from deterministic two-step rotation (16/15 > 1) to below immediate harvest (1) under both i.i.d. independent-cycle {2, 3} renewal (80/123 < 1) and persistent {2, 3} renewal (208/315 < 1)."
      leavesOpen := "Policy optimization over all admissible state-adaptive harvesting strategies conditioned on observed stand maturation."
      regime := "Discounted infinite-horizon stand renewal value comparisons across deterministic two-step, immediate harvest, i.i.d. {2, 3}, and persistent {2, 3} maturation schedules." }
  , { bridgeId := "XFER.W7KPR.CMDP_MIXING"
      sourceNode := .r6_organismicGoal
      targetNode := .r8_moralObligation
      sourceLawName := (``cmdp_randomized_optimum_value).toString
      targetConsequenceName := (``cmdp_deterministic_optimality_breakdown).toString
      kind := .forbids
      eliminates := ["Assuming a deterministic policy attains the optimum in safety-constrained Markov decision processes"]
      pricesOrShapes := "A single terminal hazard cap restricts every safe deterministic policy to value 1 while randomized mixing achieves the global optimum 5/2."
      leavesOpen := "Cohort-level or lottery implementations of optimal randomized safety compliance."
      regime := "Two-action finite Markov decision process under a single expected terminal hazard constraint." } ]

/-- Structural catalog validation for `wave7ContingentKImplRuinTransfers`: verifies bridge-ID
uniqueness, transfer count (`6`), ID prefix (`"XFER.W7KPR."`), and coverage of all four
`TransferKind` constructors. Note that this is a registry-schema check on metadata fields rather
than a semantic proof of the prose strings. -/
theorem wave7ContingentKImplRuinTransfers_verified :
    (wave7ContingentKImplRuinTransfers.map ConstraintTransfer.bridgeId).Nodup ∧
    wave7ContingentKImplRuinTransfers.length = 6 ∧
    (∀ x ∈ wave7ContingentKImplRuinTransfers,
      x.bridgeId.toList.take 11 = "XFER.W7KPR.".toList) ∧
    ∀ kind : TransferKind,
      (wave7ContingentKImplRuinTransfers.map ConstraintTransfer.kind).contains kind := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  intro kind
  cases kind <;> decide

/-- Universe-monomorphic master theorem aggregating all three contingent k-implementation and
stochastic ruin collisions, companion caveat and gap witnesses, almost-sure non-explosion, and
structural transfer catalog validation. -/
theorem wave7_contingent_kimpl_and_thermo_ruin_master :
    (type_of% @isLeast_realizedPayment_singletonKImplementation) ∧
    (type_of% @zero_realized_cost_kImplementation_of_nash) ∧
    (type_of% @capturePayoff_allDisclose_isNormalFormNash_and_zero_regret) ∧
    (type_of% @contingent_indemnity_implements_allDisclose) ∧
    (type_of% coherenceHost_n6_contingent_kimpl_rescue) ∧
    (type_of% coherenceHost_n6_second_equilibrium_collateral_risk) ∧
    (type_of% @volterra_contraction_unique) ∧
    (type_of% @iteratedExpCum_eq_one_sub_erlang) ∧
    (type_of% @pkStrictRuin_eq_closed_form) ∧
    (type_of% @volterra_unique_exponential_ruin) ∧
    (type_of% @clArrivalCount_isGreatest_of_nonExplosive) ∧
    (type_of% @clWeakRuinProb_mem_Icc) ∧
    (type_of% @canonicalExpProduct_ae_nonExplosive) ∧
    (type_of% @canonicalExpProduct_zero_weakRuin) ∧
    (type_of% @stochastic_ruin_buffer_floor_iff) ∧
    (type_of% @tur_load_pushes_ruin_buffer_to_top) ∧
    (type_of% @thermo_credit_stochastic_ruin_floor) ∧
    (type_of% tur_lower_bound_optimistic_net_profit_gap_witness) ∧
    (type_of% zero_buffer_deterministic_mirage_witness) ∧
    (type_of% @forest_rotation_tendsto_infiniteRotationValue) ∧
    (type_of% @infinite_rotation_beats_immediate_iff) ∧
    (type_of% subquarter_rotation_dominance_witness) ∧
    (type_of% @uniformRandomMaturationValue_closed_form) ∧
    (type_of% stochastic_maturation_reversal_at_quarter) ∧
    (type_of% cmdp_randomized_optimum_value) ∧
    (type_of% cmdp_deterministic_optimality_breakdown) ∧
    (type_of% wave7ContingentKImplRuinTransfers_verified) :=
  ⟨@isLeast_realizedPayment_singletonKImplementation,
   @zero_realized_cost_kImplementation_of_nash,
   @capturePayoff_allDisclose_isNormalFormNash_and_zero_regret,
   @contingent_indemnity_implements_allDisclose,
   coherenceHost_n6_contingent_kimpl_rescue,
   coherenceHost_n6_second_equilibrium_collateral_risk,
   @volterra_contraction_unique,
   @iteratedExpCum_eq_one_sub_erlang,
   @pkStrictRuin_eq_closed_form,
   @volterra_unique_exponential_ruin,
   @clArrivalCount_isGreatest_of_nonExplosive,
   @clWeakRuinProb_mem_Icc,
   @canonicalExpProduct_ae_nonExplosive,
   @canonicalExpProduct_zero_weakRuin,
   @stochastic_ruin_buffer_floor_iff,
   @tur_load_pushes_ruin_buffer_to_top,
   @thermo_credit_stochastic_ruin_floor,
   tur_lower_bound_optimistic_net_profit_gap_witness,
   zero_buffer_deterministic_mirage_witness,
   @forest_rotation_tendsto_infiniteRotationValue,
   @infinite_rotation_beats_immediate_iff,
   subquarter_rotation_dominance_witness,
   @uniformRandomMaturationValue_closed_form,
   stochastic_maturation_reversal_at_quarter,
   cmdp_randomized_optimum_value,
   cmdp_deterministic_optimality_breakdown,
   wave7ContingentKImplRuinTransfers_verified⟩

open DDF.Meta.KernelHygieneAndVacuityAudit in
#ddf_audit_frontier_module {
  label := "Contingent k-Implementation and Stochastic Ruin"
  master := some ``wave7_contingent_kimpl_and_thermo_ruin_master
  auditNonVacuous := true
  checkAllLocalStructures := true
  transfers := AuditTransfer.ofList wave7ContingentKImplRuinTransfers
  reachabilityMode := .transitiveDdfThmPruned
  bridgeIdPrefix := "XFER.W7KPR."
  -- Standalone pure-math targets (`isLeast_realizedPayment_zero_iff_nash`, `cmdp_deterministic_optimality_breakdown`) invoke zero imported DDF theorems.
  requireImportedSources := false
  requireLocalTargets := true
  requireAllFourKinds := true
  expectedTransferCount := some 6
}

end
end DDF.UnifiedReality.JusticeAndInstitutions.ContingentKImplementationAndStochasticRuin
