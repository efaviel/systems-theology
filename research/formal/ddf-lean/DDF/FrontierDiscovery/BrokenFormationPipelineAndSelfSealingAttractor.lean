import DDF.Foundations.CoalitionRigidity
import DDF.Foundations.DiscreteAffineDynamics
import DDF.MindAndLanguage.EmbodiedHabitAndWillFormation
import DDF.CorruptionAndFormation.PrivationAndCorruptionMechanics
import DDF.Reality.GoodPrivationAndSuffering
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-!
# 10-Stage Broken Formation Pipeline and 4-Timescale Self-Sealing Feedback-Closure Attractor

This module formalizes a coupled multi-timescale discrete-time formation dynamical system on
an 8-tuple state `F_t = (N, Theta_t, C_t, T_t, V_t, H_t, R_t, E_t)`:

- `N` (`nature`): invariant constitutive nature / baseline capacities (strictly constant across
  all trajectories, timescale rate `0`),
- `Theta_t` (`theta`): interpretive frame / charitable-vs-defensive belief orientation in `[0, 1]`,
- `C_t` (`cue`): active contextual input / perceived environmental safety cue in `[0, 1]`,
- `T_t` (`trust`): relational trust level in `[0, 1]`,
- `V_t` (`valuation`): choice-ratified open valuation orientation in `[0, 1]`,
- `H_t` (`habit`): embodied defensive habit solidification in `[0, 1]`
  (`0` = unentrenched/flexible, `1` = fully consolidated defensive habit),
- `R_t` (`openness`): relational openness / feedback-gate permeability in `[0, 1]`,
- `E_t` (`field`): corporate / social field quality in `[0, 1]` feeding back into `C_{t+1}`.

The system separates four timescales (`0 = constRate < alphaSlow < alphaMed < alphaFast < 1`)
and composes ten explicit causal stages per transition:

1. Baseline openness and gate reading (`stage1_effectiveOpenness`),
2. Acute betrayal / shock impact (`stage2_shockedContext`),
3. Defensive interpretive shift (`stage3_defensiveFrameShift`),
4. Relational trust drop (`stage4_trustDrop`),
5. Choice-ratified protective valuation drift (`stage5_valuationDrift`),
6. Shame / concealment gating (`stage6_shameDeficit`, `stage6_shameGateActive`),
7. Declining or recovering feedback openness (`stage7_opennessUpdate`),
8. Embodied defensive habit consolidation (`stage8_habitConsolidation`),
9. Corporate / social field degradation (`stage9_corporateFieldDegradation`),
10. Reinforced contextual cue combining gated external input `R_{t+1} * C_ext` with `E_{t+1}`
    (`stage10_reinforcedContextCue`).

## Core Results

1. **Constitutive Nature Invariance** (`nature_strictly_invariant_across_all_trajectories`):
   Across every trajectory (healthy, shocked, cascading, trapped, or recovering), `N_t = N_0`
   identically. Corruption acts solely through privational misorientation of
   `(Theta_t, C_t, T_t, V_t, H_t, R_t, E_t)`, never mutation of `N`.
2. **4-Timescale Separation** (`timescale_ordering_fast_medium_slow`,
   `early_reversal_strictly_cheaper_than_post_habit`):
   Proves the strict four-timescale rate hierarchy, multi-step historical inertia separation
   `(1 - alphaFast) ^ k < (1 - alphaMed) ^ k < (1 - alphaSlow) ^ k` for every `k ≥ 1`,
   one-step acute-shock displacement ordering
   `0 < E_0 - E_1 < H_1 - H_0 < V_0 - V_1 < T_0 - T_1` (and
   `Theta_0 - Theta_1 < T_0 - T_1` when `wTheta ≤ wHabit`), and strict growth of embodied
   reversal energy along any valuation-declining trajectory so early reversal at `t = 1` is
   strictly cheaper than post-habit reversal at every `t ≥ 2`.
3. **10-Stage Broken Formation Cascade and Shame-Driven Gate Closure**
   (`supercritical_shock_triggers_gate_closure`, `sharp_shock_threshold_iff`,
   `subcritical_shock_keeps_gate_open`):
   Establishes the exact closed-form critical shock threshold
   `criticalShockThreshold p = (1 - p.tauCrit) / shockGain p`. Subcritical shocks preserve
   openness `R_1 = 1`, whereas any supercritical shock (`criticalShockThreshold p < σ ≤ 1`,
   under `p.gammaShame ≤ 1 - p.alphaFast`) triggers an autonomous downward cascade in which
   `(T_t, V_t, R_t)` is antitone, `R_{k+1}` is bounded above by the geometric decay
   `p.gammaShame ^ k * R_1`, `R_t → 0`, and `R_t` hits the exact `0` absorbing floor in
   finite steps while defensive habit `H_t` rises strictly. Closure alone cannot
   distinguish acute betrayal from prolonged deprivation of trustworthy input.
   Even with no shocks, a constant cue below threshold seals the gate. At the
   exact threshold every finite step remains open, but the limit is not fixed.
4. **Absorbing Self-Sealing Corrupt Basin and Bounded-Perturbation Invariance**
   (`self_sealing_corrupt_basin_invariant_under_bounded_signals`,
   `corruptEquilibrium_absorbing_for_all_benign_signals`):
   Inside the closed-gate, high-defensive-habit region (`R_t ≤ R_crit`, `H_t ≥ H_crit`,
   remaining healthy coordinates `≤ m_crit` with `m_crit ≤ p.tauCrit`, `1 - H_crit = m_crit`,
   `R_crit * B ≤ m_crit`), every bounded benign external contextual signal `0 ≤ C_ext ≤ B`
   is filtered through `R_t * C_ext`, trapping the trajectory inside `CorruptBasin` for all
   `t : ℕ` while `R_t → 0` (and hitting `0` in finite steps whenever `m_crit < p.tauCrit`).
   At `corruptEquilibrium N`, every benign broadcast `C_ext` leaves the state fixed forever.
5. **Restorable Non-Triviality** (`unconditional_gate_intervention_breaks_attractor`,
   `healthy_basin_invariant_after_intervention_withdrawal`):
   Symmetrically, an exogenous safe-standing / high-trust gate intervention breaks the
   trapping inequality immediately on step 1 (`R_t = 1 > R_crit`), strictly contracts the
   full 7-coordinate Lyapunov deficit `lyapunovDeficit` by an explicit factor
   `recoveryContractionRate p ∈ (0, 1)`, drives all seven dynamic coordinates exponentially
   to the healthy equilibrium `(1, 1, 1, 1, 0, 1, 1)` without altering `N`, crosses strictly
   above `p.tauCrit` in finite time, and enters a positively invariant `HealthyBasin` that
   persists autonomously after the intervention is withdrawn.
6. **Cross-Strata Bridges** (`bridge_crossingBarrier_eq_reversalBarrierEnergy`,
   `bridge_habit_consolidation_intertwines_habituation_update`,
   `bridge_corrupt_basin_captures_destructive_impulse`,
   `bridge_cascade_early_vs_post_habit_crossing_barrier`,
   `bridge_privation_invariant_reference_across_all_trajectories`,
   `bridge_corrupt_basin_is_privation_with_intact_nature`,
   `bridge_intervention_drives_privation_damage_to_zero`):
   Connects the slow habit coordinate `H_t` to `DDF.MindAndLanguage.EmbodiedHabitAndWillFormation`
   via `b = 1 - 2 * H_t` (yielding exact virtuous crossing barrier `4 * H_t ^ 2`, destructive
   impulse capture in the corrupt basin, and exact intertwining with `habituation_update`)
   and connects the constitutive nature and five relational coordinates to
   `DDF.CorruptionAndFormation.PrivationAndCorruptionMechanics` (yielding invariant baseline
   capacity, a unique persistent coherent reference `intact N`, strict privation inside the
   corrupt basin, and vanishing damage under safe-standing recovery).

## Modeling Scope and Boundary Notes

- Dynamics are formalized in discrete time `ℕ` over `ℝ` with deterministic convex relaxations,
  piecewise-linear shame gating at threshold `p.tauCrit`, and multiplicative gate filtering
  `R * C_ext`.
- Supercritical self-sustaining closure from healthy equilibrium uses the explicit parameter
  condition `p.gammaShame ≤ 1 - p.alphaFast`; the concrete witness `canonicalParams` certifies
  that all parameter constraints, sharp subcritical/supercritical separation, corrupt-basin
  trapping, and full recovery are simultaneously inhabited.
-/

namespace DDF.FrontierDiscovery.BrokenFormationPipelineAndSelfSealingAttractor

open Set Filter
open scoped Topology NNReal

noncomputable section

/-! ## Section 1: Unit-Interval Clamping and Convexity Primitives -/

/-- Projection onto the unit interval `[0, 1]`, wired onto
`DDF.Foundations.DiscreteAffineDynamics.clamp01`. -/
def clamp01 (x : ℝ) : ℝ := DDF.Foundations.DiscreteAffineDynamics.clamp01 x

theorem clamp01_nonneg (x : ℝ) : 0 ≤ clamp01 x :=
  DDF.Foundations.DiscreteAffineDynamics.clamp01_nonneg x

theorem clamp01_le_one (x : ℝ) : clamp01 x ≤ 1 :=
  DDF.Foundations.DiscreteAffineDynamics.clamp01_le_one x

theorem clamp01_mem (x : ℝ) : clamp01 x ∈ Icc (0 : ℝ) 1 :=
  DDF.Foundations.DiscreteAffineDynamics.clamp01_mem x

theorem clamp01_eq_self {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : clamp01 x = x :=
  DDF.Foundations.DiscreteAffineDynamics.clamp01_eq_self hx

theorem clamp01_eq_zero {x : ℝ} (hx : x ≤ 0) : clamp01 x = 0 :=
  DDF.Foundations.DiscreteAffineDynamics.clamp01_eq_zero hx

theorem clamp01_eq_one {x : ℝ} (hx : 1 ≤ x) : clamp01 x = 1 :=
  DDF.Foundations.DiscreteAffineDynamics.clamp01_eq_one hx

theorem clamp01_le_of_le {x y : ℝ} (hy : 0 ≤ y) (hxy : x ≤ y) : clamp01 x ≤ y :=
  DDF.Foundations.DiscreteAffineDynamics.clamp01_le_of_le hy hxy

theorem le_clamp01_of_le {x y : ℝ} (hy : y ≤ 1) (hyx : y ≤ x) : y ≤ clamp01 x :=
  DDF.Foundations.DiscreteAffineDynamics.le_clamp01_of_le hy hyx

theorem clamp01_mono : Monotone clamp01 :=
  fun _ _ hab => DDF.Foundations.DiscreteAffineDynamics.clamp01_mono hab

private lemma convex_mem_Icc {w a b : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1)
    (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) :
    (1 - w) * a + w * b ∈ Icc (0 : ℝ) 1 :=
  DDF.Foundations.DiscreteAffineDynamics.convexComb_mem_Icc hw0 hw1 ha hb

private lemma convex_le {w a b m : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1)
    (ha : a ≤ m) (hb : b ≤ m) : (1 - w) * a + w * b ≤ m :=
  DDF.Foundations.DiscreteAffineDynamics.convexComb_le hw0 hw1 ha hb

private lemma le_convex {w a b m : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1)
    (ha : m ≤ a) (hb : m ≤ b) : m ≤ (1 - w) * a + w * b :=
  DDF.Foundations.DiscreteAffineDynamics.le_convexComb hw0 hw1 ha hb

private lemma convex_lt_right {w a b : ℝ} (hw1 : w < 1) (hab : a < b) :
    (1 - w) * a + w * b < b :=
  DDF.Foundations.DiscreteAffineDynamics.convexComb_lt_right hw1 hab

private lemma left_lt_convex {w a b : ℝ} (hw0 : 0 < w) (hab : a < b) :
    a < (1 - w) * a + w * b :=
  DDF.Foundations.DiscreteAffineDynamics.left_lt_convexComb hw0 hab

private lemma finite_hitting_zero_of_step_drop {r : ℕ → ℝ} {step : ℝ}
    (hstep : 0 < step) (hnonneg : ∀ k, 0 ≤ r k)
    (hdrop : ∀ k, r (k + 1) ≤ max 0 (r k - step)) :
    ∃ K : ℕ, ∀ k ≥ K, r k = 0 :=
  DDF.Foundations.DiscreteAffineDynamics.clampedSub_hits_zero_eq hstep hnonneg hdrop

private lemma tendsto_zero_of_eventually_zero {f : ℕ → ℝ}
    (h : ∃ K : ℕ, ∀ t ≥ K, f t = 0) : Tendsto f atTop (𝓝 0) :=
  DDF.Foundations.DiscreteAffineDynamics.tendsto_zero_of_eventually_zero h

private lemma tendsto_zero_of_geom_bound {f : ℕ → ℝ} {c r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1) (hnonneg : ∀ t, 0 ≤ f t)
    (hupper : ∀ t, f t ≤ c * r ^ t) : Tendsto f atTop (𝓝 0) :=
  DDF.Foundations.DiscreteAffineDynamics.tendsto_zero_of_geom_bound hr0 hr1 hnonneg hupper

private lemma tendsto_one_of_geom_deficit {f : ℕ → ℝ} {c r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1) (hle1 : ∀ t, f t ≤ 1)
    (hdef : ∀ t, 1 - f t ≤ c * r ^ t) : Tendsto f atTop (𝓝 1) :=
  DDF.Foundations.DiscreteAffineDynamics.tendsto_one_of_geom_deficit hr0 hr1 hle1 hdef

/-! ## Section 2: 8-Tuple State, 4-Timescale Parameters, and Explicit 10-Stage Pipeline -/

/-- 8-tuple formation state `F_t = (N, Theta_t, C_t, T_t, V_t, H_t, R_t, E_t)`.
The constitutive nature `nature` (`N`) is polymorphic and strictly invariant across
transitions; the remaining seven real coordinates live on `[0, 1]`. -/
@[ext] structure FormationTuple (ν : Type*) where
  /-- `N`: invariant constitutive nature / baseline capacities. -/
  nature : ν
  /-- `Theta_t`: interpretive frame / charitable-vs-defensive orientation in `[0, 1]`. -/
  theta : ℝ
  /-- `C_t`: active contextual input / environmental safety cue in `[0, 1]`. -/
  cue : ℝ
  /-- `T_t`: relational trust level in `[0, 1]`. -/
  trust : ℝ
  /-- `V_t`: choice-ratified valuation orientation in `[0, 1]`. -/
  valuation : ℝ
  /-- `H_t`: embodied defensive habit solidification in `[0, 1]`
  (`0` = flexible/unentrenched, `1` = fully consolidated defensive habit). -/
  habit : ℝ
  /-- `R_t`: relational openness / feedback-gate permeability in `[0, 1]`. -/
  openness : ℝ
  /-- `E_t`: corporate / social field quality in `[0, 1]` feeding back into `C_{t+1}`. -/
  field : ℝ

/-- Unit-hypercube admissibility for the seven dynamic coordinates of a formation state. -/
structure Admissible {ν : Type*} (s : FormationTuple ν) : Prop where
  theta_mem : s.theta ∈ Icc (0 : ℝ) 1
  cue_mem : s.cue ∈ Icc (0 : ℝ) 1
  trust_mem : s.trust ∈ Icc (0 : ℝ) 1
  valuation_mem : s.valuation ∈ Icc (0 : ℝ) 1
  habit_mem : s.habit ∈ Icc (0 : ℝ) 1
  openness_mem : s.openness ∈ Icc (0 : ℝ) 1
  field_mem : s.field ∈ Icc (0 : ℝ) 1

/-- Open, trusting, unentrenched healthy equilibrium with constitutive nature `N`. -/
def healthyEquilibrium {ν : Type*} (N : ν) : FormationTuple ν where
  nature := N
  theta := 1
  cue := 1
  trust := 1
  valuation := 1
  habit := 0
  openness := 1
  field := 1

/-- Fully closed, defensively habituated, self-sealing corrupt equilibrium with the same
constitutive nature `N`. -/
def corruptEquilibrium {ν : Type*} (N : ν) : FormationTuple ν where
  nature := N
  theta := 0
  cue := 0
  trust := 0
  valuation := 0
  habit := 1
  openness := 0
  field := 0

theorem healthyEquilibrium_admissible {ν : Type*} (N : ν) :
    Admissible (healthyEquilibrium N) where
  theta_mem := by dsimp only [healthyEquilibrium]; exact ⟨zero_le_one, le_rfl⟩
  cue_mem := by dsimp only [healthyEquilibrium]; exact ⟨zero_le_one, le_rfl⟩
  trust_mem := by dsimp only [healthyEquilibrium]; exact ⟨zero_le_one, le_rfl⟩
  valuation_mem := by dsimp only [healthyEquilibrium]; exact ⟨zero_le_one, le_rfl⟩
  habit_mem := by dsimp only [healthyEquilibrium]; exact ⟨le_rfl, zero_le_one⟩
  openness_mem := by dsimp only [healthyEquilibrium]; exact ⟨zero_le_one, le_rfl⟩
  field_mem := by dsimp only [healthyEquilibrium]; exact ⟨zero_le_one, le_rfl⟩

theorem corruptEquilibrium_admissible {ν : Type*} (N : ν) :
    Admissible (corruptEquilibrium N) where
  theta_mem := by dsimp only [corruptEquilibrium]; exact ⟨le_rfl, zero_le_one⟩
  cue_mem := by dsimp only [corruptEquilibrium]; exact ⟨le_rfl, zero_le_one⟩
  trust_mem := by dsimp only [corruptEquilibrium]; exact ⟨le_rfl, zero_le_one⟩
  valuation_mem := by dsimp only [corruptEquilibrium]; exact ⟨le_rfl, zero_le_one⟩
  habit_mem := by dsimp only [corruptEquilibrium]; exact ⟨zero_le_one, le_rfl⟩
  openness_mem := by dsimp only [corruptEquilibrium]; exact ⟨le_rfl, zero_le_one⟩
  field_mem := by dsimp only [corruptEquilibrium]; exact ⟨le_rfl, zero_le_one⟩

/-- Parameter bundle specifying the four separated timescales
(`0 = constRate < alphaSlow < alphaMed < alphaFast < 1`), coupling weights, and
shame-driven gate-closure thresholds. -/
structure FormationParams where
  /-- Fast timescale update rate governing contextual cue `C_t` and relational trust `T_t`. -/
  alphaFast : ℝ
  /-- Medium timescale update rate governing interpretive frame `Theta_t` and valuation `V_t`. -/
  alphaMed : ℝ
  /-- Slow timescale update rate governing defensive habit `H_t` and corporate field `E_t`. -/
  alphaSlow : ℝ
  /-- Weight of embodied flexibility `1 - H_t` in interpretive frame updates. -/
  wHabit : ℝ
  /-- Weight of updated interpretive frame `Theta_{t+1}` in trust updates. -/
  wTheta : ℝ
  /-- Weight of gated external signal `R_{t+1} * C_ext` vs corporate field `E_{t+1}` in `C_{t+1}`. -/
  wExt : ℝ
  /-- Critical threshold on `(T + V) / 2` triggering shame / concealment gating. -/
  tauCrit : ℝ
  /-- Geometric shame-closure factor on openness `R` when `(T + V) / 2 ≤ tauCrit`. -/
  gammaShame : ℝ
  /-- Additive shame-closure penalty gain on `tauCrit - (T + V) / 2`. -/
  kappaShame : ℝ
  /-- Openness recovery rate when `(T + V) / 2 > tauCrit`. -/
  etaOpen : ℝ
  hSlow_pos : 0 < alphaSlow
  hSlow_lt_med : alphaSlow < alphaMed
  hMed_lt_fast : alphaMed < alphaFast
  hFast_lt_one : alphaFast < 1
  hwHabit : wHabit ∈ Ioo (0 : ℝ) 1
  hwTheta : wTheta ∈ Ioo (0 : ℝ) 1
  hwExt : wExt ∈ Ioo (0 : ℝ) 1
  htauCrit : tauCrit ∈ Ioo (0 : ℝ) 1
  hgammaShame : gammaShame ∈ Ioo (0 : ℝ) 1
  hkappaShame_pos : 0 < kappaShame
  hetaOpen : etaOpen ∈ Ioo (0 : ℝ) 1

namespace FormationParams

/-- The zeroth (constitutive) timescale rate for invariant nature `N`. -/
def constRate (_ : FormationParams) : ℝ := 0

theorem alphaMed_pos (p : FormationParams) : 0 < p.alphaMed :=
  p.hSlow_pos.trans p.hSlow_lt_med

theorem alphaFast_pos (p : FormationParams) : 0 < p.alphaFast :=
  p.alphaMed_pos.trans p.hMed_lt_fast

theorem alphaSlow_lt_one (p : FormationParams) : p.alphaSlow < 1 :=
  (p.hSlow_lt_med.trans p.hMed_lt_fast).trans p.hFast_lt_one

theorem alphaMed_lt_one (p : FormationParams) : p.alphaMed < 1 :=
  p.hMed_lt_fast.trans p.hFast_lt_one

end FormationParams

/-- Per-step exogenous input combining benign external context broadcast `extCue`,
acute betrayal / shock `shock`, exogenous safe-standing gate opening `gateBoost`,
and decoupled safe-standing relational cue `safeSignal`. -/
structure StepInput where
  extCue : ℝ
  shock : ℝ
  gateBoost : ℝ
  safeSignal : ℝ

/-- Pure external contextual broadcast with zero shock and zero gate intervention. -/
def StepInput.benign (c_ext : ℝ) : StepInput := ⟨c_ext, 0, 0, 0⟩

/-- Acute betrayal shock `σ` alongside external broadcast `c_ext`. -/
def StepInput.acuteShock (c_ext σ : ℝ) : StepInput := ⟨c_ext, σ, 0, 0⟩

/-- Exogenous safe-standing / high-trust intervention lifting openness by `ι` and supplying
a decoupled safety signal `δ` alongside external context `c_ext`. -/
def StepInput.safeIntervention (c_ext ι δ : ℝ) : StepInput := ⟨c_ext, 0, ι, δ⟩

/-- Stage 1 (Baseline openness and effective gate): reads current openness `R_t`, lifted by
any exogenous gate-opening intervention `u.gateBoost`. -/
def stage1_effectiveOpenness {ν : Type*} (s : FormationTuple ν) (u : StepInput) : ℝ :=
  clamp01 (s.openness + u.gateBoost)

/-- Stage 2 (Acute betrayal / shock impact): applies acute betrayal shock `u.shock` and any
decoupled safe-standing cue `u.safeSignal` to active contextual input `C_t`. -/
def stage2_shockedContext {ν : Type*} (s : FormationTuple ν) (u : StepInput) : ℝ :=
  clamp01 (s.cue - u.shock + u.safeSignal)

/-- Stage 3 (Defensive interpretive shift): medium-timescale update of `Theta_t` toward the
shocked context and residual habit flexibility `1 - H_t`. -/
def stage3_defensiveFrameShift {ν : Type*} (p : FormationParams)
    (s : FormationTuple ν) (u : StepInput) : ℝ :=
  let cEff := stage2_shockedContext s u
  (1 - p.alphaMed) * s.theta + p.alphaMed * ((1 - p.wHabit) * cEff + p.wHabit * (1 - s.habit))

/-- Stage 4 (Relational trust drop): fast-timescale update of `T_t` driven by openness-gated
reception of the shocked context and shifted interpretive frame. -/
def stage4_trustDrop {ν : Type*} (p : FormationParams)
    (s : FormationTuple ν) (u : StepInput) : ℝ :=
  let rEff := stage1_effectiveOpenness s u
  let cEff := stage2_shockedContext s u
  let theta' := stage3_defensiveFrameShift p s u
  let trustTarget := rEff * ((1 - p.wTheta) * cEff + p.wTheta * theta')
  (1 - p.alphaFast) * s.trust + p.alphaFast * trustTarget

/-- Stage 5 (Choice-ratified protective valuation drift): medium-timescale update of `V_t`
ratifying updated relational trust `T_{t+1}`. -/
def stage5_valuationDrift {ν : Type*} (p : FormationParams)
    (s : FormationTuple ν) (u : StepInput) : ℝ :=
  let trust' := stage4_trustDrop p s u
  (1 - p.alphaMed) * s.valuation + p.alphaMed * trust'

/-- Combined relational safety alignment index `(T + V) / 2`. -/
def alignmentIndex {ν : Type*} (s : FormationTuple ν) : ℝ :=
  (s.trust + s.valuation) / 2

/-- Stage 6 (Shame / concealment gating deficit): excess of `p.tauCrit` over the post-drift
relational safety alignment `(T_{t+1} + V_{t+1}) / 2`. -/
def stage6_shameDeficit {ν : Type*} (p : FormationParams)
    (s : FormationTuple ν) (u : StepInput) : ℝ :=
  max 0 (p.tauCrit - (stage4_trustDrop p s u + stage5_valuationDrift p s u) / 2)

/-- Stage 6 (Shame / concealment gate trigger): active whenever `(T_{t+1} + V_{t+1}) / 2 ≤ p.tauCrit`. -/
def stage6_shameGateActive {ν : Type*} (p : FormationParams)
    (s : FormationTuple ν) (u : StepInput) : Prop :=
  (stage4_trustDrop p s u + stage5_valuationDrift p s u) / 2 ≤ p.tauCrit

/-- Stage 7 (Declining or recovering feedback openness `R_{t+1}`): under active shame gating,
contracts geometrically by `p.gammaShame` and additively by `p.kappaShame * shameDeficit`;
above threshold, relaxes toward `1`; finally incorporates exogenous `u.gateBoost`. -/
def stage7_opennessUpdate {ν : Type*} (p : FormationParams)
    (s : FormationTuple ν) (u : StepInput) : ℝ :=
  let align' := (stage4_trustDrop p s u + stage5_valuationDrift p s u) / 2
  let rBase :=
    if align' ≤ p.tauCrit then
      clamp01 (p.gammaShame * s.openness - p.kappaShame * (p.tauCrit - align'))
    else
      (1 - p.etaOpen) * s.openness + p.etaOpen * 1
  clamp01 (rBase + u.gateBoost)

/-- Stage 8 (Embodied defensive habit consolidation `H_{t+1}`): slow-timescale consolidation
of defensive habit toward `1 - V_{t+1}`. -/
def stage8_habitConsolidation {ν : Type*} (p : FormationParams)
    (s : FormationTuple ν) (u : StepInput) : ℝ :=
  let val' := stage5_valuationDrift p s u
  (1 - p.alphaSlow) * s.habit + p.alphaSlow * (1 - val')

/-- Stage 9 (Corporate / social field degradation `E_{t+1}`): slow-timescale drift of social
field quality toward the average of valuation `V_{t+1}` and habit flexibility `1 - H_{t+1}`. -/
def stage9_corporateFieldDegradation {ν : Type*} (p : FormationParams)
    (s : FormationTuple ν) (u : StepInput) : ℝ :=
  let val' := stage5_valuationDrift p s u
  let habit' := stage8_habitConsolidation p s u
  (1 - p.alphaSlow) * s.field + p.alphaSlow * ((val' + (1 - habit')) / 2)

/-- Stage 10 (Reinforced contextual cue `C_{t+1}`): fast-timescale update combining
gate-filtered external signal `R_{t+1} * u.extCue` with corporate field `E_{t+1}`. -/
def stage10_reinforcedContextCue {ν : Type*} (p : FormationParams)
    (s : FormationTuple ν) (u : StepInput) : ℝ :=
  let open' := stage7_opennessUpdate p s u
  let field' := stage9_corporateFieldDegradation p s u
  let extFiltered := clamp01 (open' * u.extCue)
  (1 - p.alphaFast) * s.cue + p.alphaFast * (p.wExt * extFiltered + (1 - p.wExt) * field')

/-- Complete coupled 10-stage transition `F_t ↦ F_{t+1}`. Constitutive nature `N` is
carried identically unchanged. -/
def pipelineStep {ν : Type*} (p : FormationParams) (u : StepInput)
    (s : FormationTuple ν) : FormationTuple ν where
  nature := s.nature
  theta := stage3_defensiveFrameShift p s u
  cue := stage10_reinforcedContextCue p s u
  trust := stage4_trustDrop p s u
  valuation := stage5_valuationDrift p s u
  habit := stage8_habitConsolidation p s u
  openness := stage7_opennessUpdate p s u
  field := stage9_corporateFieldDegradation p s u

/-- Discrete-time trajectory generated by an arbitrary schedule `sched : ℕ → StepInput`. -/
def trajectory {ν : Type*} (p : FormationParams) (sched : ℕ → StepInput)
    (s₀ : FormationTuple ν) : ℕ → FormationTuple ν
  | 0 => s₀
  | t + 1 => pipelineStep p (sched t) (trajectory p sched s₀ t)

theorem stage7_opennessUpdate_of_le {ν : Type*} (p : FormationParams)
    (s : FormationTuple ν) (u : StepInput)
    (h : (stage4_trustDrop p s u + stage5_valuationDrift p s u) / 2 ≤ p.tauCrit) :
    stage7_opennessUpdate p s u =
      clamp01 (clamp01 (p.gammaShame * s.openness -
        p.kappaShame * (p.tauCrit - (stage4_trustDrop p s u + stage5_valuationDrift p s u) / 2)) +
        u.gateBoost) := by
  dsimp only [stage7_opennessUpdate]
  rw [ite_eq_left h]

theorem stage7_opennessUpdate_of_gt {ν : Type*} (p : FormationParams)
    (s : FormationTuple ν) (u : StepInput)
    (h : p.tauCrit < (stage4_trustDrop p s u + stage5_valuationDrift p s u) / 2) :
    stage7_opennessUpdate p s u =
      clamp01 (((1 - p.etaOpen) * s.openness + p.etaOpen * 1) + u.gateBoost) := by
  dsimp only [stage7_opennessUpdate]
  rw [ite_eq_right (not_le.mpr h)]

/-- Every 10-stage transition preserves unit-hypercube admissibility for arbitrary inputs. -/
theorem pipelineStep_admissible {ν : Type*} (p : FormationParams) (u : StepInput)
    {s : FormationTuple ν} (hs : Admissible s) :
    Admissible (pipelineStep p u s) := by
  have htheta : stage3_defensiveFrameShift p s u ∈ Icc (0 : ℝ) 1 := by
    dsimp only [stage3_defensiveFrameShift]
    have hflex : 1 - s.habit ∈ Icc (0 : ℝ) 1 :=
      ⟨by linarith [hs.habit_mem.2], by linarith [hs.habit_mem.1]⟩
    have htarget : (1 - p.wHabit) * stage2_shockedContext s u + p.wHabit * (1 - s.habit) ∈
        Icc (0 : ℝ) 1 :=
      convex_mem_Icc p.hwHabit.1.le p.hwHabit.2.le (clamp01_mem _) hflex
    exact convex_mem_Icc p.alphaMed_pos.le p.alphaMed_lt_one.le hs.theta_mem htarget
  have htrust : stage4_trustDrop p s u ∈ Icc (0 : ℝ) 1 := by
    dsimp only [stage4_trustDrop]
    have hmix : (1 - p.wTheta) * stage2_shockedContext s u +
        p.wTheta * stage3_defensiveFrameShift p s u ∈ Icc (0 : ℝ) 1 :=
      convex_mem_Icc p.hwTheta.1.le p.hwTheta.2.le (clamp01_mem _) htheta
    have hrEff : stage1_effectiveOpenness s u ∈ Icc (0 : ℝ) 1 := clamp01_mem _
    have hprod : stage1_effectiveOpenness s u *
        ((1 - p.wTheta) * stage2_shockedContext s u +
          p.wTheta * stage3_defensiveFrameShift p s u) ∈ Icc (0 : ℝ) 1 := by
      refine ⟨mul_nonneg hrEff.1 hmix.1, ?_⟩
      calc
        stage1_effectiveOpenness s u *
            ((1 - p.wTheta) * stage2_shockedContext s u +
              p.wTheta * stage3_defensiveFrameShift p s u)
            ≤ 1 * ((1 - p.wTheta) * stage2_shockedContext s u +
              p.wTheta * stage3_defensiveFrameShift p s u) :=
          mul_le_mul_of_nonneg_right hrEff.2 hmix.1
        _ = (1 - p.wTheta) * stage2_shockedContext s u +
            p.wTheta * stage3_defensiveFrameShift p s u := one_mul _
        _ ≤ 1 := hmix.2
    exact convex_mem_Icc p.alphaFast_pos.le p.hFast_lt_one.le hs.trust_mem hprod
  have hval : stage5_valuationDrift p s u ∈ Icc (0 : ℝ) 1 := by
    dsimp only [stage5_valuationDrift]
    exact convex_mem_Icc p.alphaMed_pos.le p.alphaMed_lt_one.le hs.valuation_mem htrust
  have hopen : stage7_opennessUpdate p s u ∈ Icc (0 : ℝ) 1 :=
    clamp01_mem _
  have hhabit : stage8_habitConsolidation p s u ∈ Icc (0 : ℝ) 1 := by
    dsimp only [stage8_habitConsolidation]
    have hinv : 1 - stage5_valuationDrift p s u ∈ Icc (0 : ℝ) 1 :=
      ⟨by linarith [hval.2], by linarith [hval.1]⟩
    exact convex_mem_Icc p.hSlow_pos.le p.alphaSlow_lt_one.le hs.habit_mem hinv
  have hfield : stage9_corporateFieldDegradation p s u ∈ Icc (0 : ℝ) 1 := by
    dsimp only [stage9_corporateFieldDegradation]
    have havg : (stage5_valuationDrift p s u + (1 - stage8_habitConsolidation p s u)) / 2 ∈
        Icc (0 : ℝ) 1 :=
      ⟨by linarith [hval.1, hhabit.2], by linarith [hval.2, hhabit.1]⟩
    exact convex_mem_Icc p.hSlow_pos.le p.alphaSlow_lt_one.le hs.field_mem havg
  have hcue : stage10_reinforcedContextCue p s u ∈ Icc (0 : ℝ) 1 := by
    dsimp only [stage10_reinforcedContextCue]
    have hmix : p.wExt * clamp01 (stage7_opennessUpdate p s u * u.extCue) +
        (1 - p.wExt) * stage9_corporateFieldDegradation p s u ∈ Icc (0 : ℝ) 1 := by
      rw [add_comm]
      exact convex_mem_Icc p.hwExt.1.le p.hwExt.2.le hfield
        (clamp01_mem (stage7_opennessUpdate p s u * u.extCue))
    exact convex_mem_Icc p.alphaFast_pos.le p.hFast_lt_one.le hs.cue_mem hmix
  exact ⟨htheta, hcue, htrust, hval, hhabit, hopen, hfield⟩

theorem trajectory_admissible {ν : Type*} (p : FormationParams) (sched : ℕ → StepInput)
    {s₀ : FormationTuple ν} (hs₀ : Admissible s₀) (t : ℕ) :
    Admissible (trajectory p sched s₀ t) := by
  induction t with
  | zero => exact hs₀
  | succ t ih => exact pipelineStep_admissible p (sched t) ih

/-- `healthyEquilibrium N` is an exact fixed point under benign unit external context. -/
theorem healthyEquilibrium_fixed {ν : Type*} (p : FormationParams) (N : ν) :
    pipelineStep p (StepInput.benign 1) (healthyEquilibrium N) = healthyEquilibrium N := by
  have h1 : stage1_effectiveOpenness (healthyEquilibrium N) (StepInput.benign 1) = 1 := by
    dsimp only [stage1_effectiveOpenness, healthyEquilibrium, StepInput.benign]
    exact clamp01_eq_one (by norm_num)
  have h2 : stage2_shockedContext (healthyEquilibrium N) (StepInput.benign 1) = 1 := by
    dsimp only [stage2_shockedContext, healthyEquilibrium, StepInput.benign]
    exact clamp01_eq_one (by norm_num)
  have h3 : stage3_defensiveFrameShift p (healthyEquilibrium N) (StepInput.benign 1) = 1 := by
    dsimp only [stage3_defensiveFrameShift]
    rw [h2]
    dsimp only [healthyEquilibrium]
    ring
  have h4 : stage4_trustDrop p (healthyEquilibrium N) (StepInput.benign 1) = 1 := by
    dsimp only [stage4_trustDrop]
    rw [h1, h2, h3]
    dsimp only [healthyEquilibrium]
    ring
  have h5 : stage5_valuationDrift p (healthyEquilibrium N) (StepInput.benign 1) = 1 := by
    dsimp only [stage5_valuationDrift]
    rw [h4]
    dsimp only [healthyEquilibrium]
    ring
  have h7 : stage7_opennessUpdate p (healthyEquilibrium N) (StepInput.benign 1) = 1 := by
    have hgt : p.tauCrit <
        (stage4_trustDrop p (healthyEquilibrium N) (StepInput.benign 1) +
          stage5_valuationDrift p (healthyEquilibrium N) (StepInput.benign 1)) / 2 := by
      rw [h4, h5]
      linarith [p.htauCrit.2]
    rw [stage7_opennessUpdate_of_gt p _ _ hgt]
    dsimp only [healthyEquilibrium, StepInput.benign]
    apply clamp01_eq_one
    have hsum : (1 - p.etaOpen) * 1 + p.etaOpen * 1 + 0 = 1 := by ring
    linarith
  have h8 : stage8_habitConsolidation p (healthyEquilibrium N) (StepInput.benign 1) = 0 := by
    dsimp only [stage8_habitConsolidation]
    rw [h5]
    dsimp only [healthyEquilibrium]
    ring
  have h9 : stage9_corporateFieldDegradation p (healthyEquilibrium N) (StepInput.benign 1) = 1 := by
    dsimp only [stage9_corporateFieldDegradation]
    rw [h5, h8]
    dsimp only [healthyEquilibrium]
    ring
  have h10 : stage10_reinforcedContextCue p (healthyEquilibrium N) (StepInput.benign 1) = 1 := by
    dsimp only [stage10_reinforcedContextCue]
    rw [h7, h9]
    dsimp only [healthyEquilibrium, StepInput.benign]
    rw [one_mul, clamp01_eq_one le_rfl]
    ring
  exact FormationTuple.ext rfl h3 h10 h4 h5 h8 h7 h9

/-! ## Section 3: Theorem 1 (Constitutive Nature Invariance) -/

/-- One-step constitutive nature invariance: `pipelineStep` never alters `N`. -/
theorem pipelineStep_nature {ν : Type*} (p : FormationParams) (u : StepInput)
    (s : FormationTuple ν) :
    (pipelineStep p u s).nature = s.nature :=
  rfl

/-- **Theorem 1 (Constitutive Nature Invariance)**: across every trajectory (healthy,
shocked, cascading, trapped in the corrupt basin, or recovering under intervention),
constitutive nature satisfies `N_t = N_0` identically. Corruption is purely privational
misorientation of the seven relational and formational coordinates, never mutation of `N`. -/
theorem nature_strictly_invariant_across_all_trajectories {ν : Type*}
    (p : FormationParams) (sched : ℕ → StepInput) (s₀ : FormationTuple ν) (t : ℕ) :
    (trajectory p sched s₀ t).nature = s₀.nature := by
  induction t with
  | zero => rfl
  | succ t ih => exact ih

/-- Comparing any two schedules (for example healthy maintenance versus catastrophic shock
or corrupt-basin trapping) from the same initial state preserves identical constitutive nature
at all times. -/
theorem distinct_trajectories_share_constitutive_nature {ν : Type*}
    (p : FormationParams) (sched₁ sched₂ : ℕ → StepInput) (s₀ : FormationTuple ν)
    (t₁ t₂ : ℕ) :
    (trajectory p sched₁ s₀ t₁).nature = (trajectory p sched₂ s₀ t₂).nature := by
  rw [nature_strictly_invariant_across_all_trajectories,
    nature_strictly_invariant_across_all_trajectories]

/-! ## Section 4: Theorem 2 (4-Timescale Separation and Early-Reversal Advantage) -/

/-- Exact closed-form evaluation of Stages 1 through 5 and Stages 8 through 9 after an acute
shock `σ ∈ [0, 1]` applied to `healthyEquilibrium N`. -/
theorem healthy_acute_shock_exact_step {ν : Type*} (p : FormationParams) (N : ν)
    {c_ext σ : ℝ} (hσ : σ ∈ Icc (0 : ℝ) 1) :
    let s₁ := pipelineStep p (StepInput.acuteShock c_ext σ) (healthyEquilibrium N)
    s₁.nature = N ∧
    s₁.theta = 1 - p.alphaMed * (1 - p.wHabit) * σ ∧
    s₁.trust = 1 - p.alphaFast * ((1 - p.wTheta) + p.wTheta * p.alphaMed * (1 - p.wHabit)) * σ ∧
    s₁.valuation = 1 - p.alphaMed * (1 - s₁.trust) ∧
    s₁.habit = p.alphaSlow * (1 - s₁.valuation) ∧
    s₁.field = 1 - p.alphaSlow * ((1 - s₁.valuation) + s₁.habit) / 2 := by
  dsimp only
  have h1 : stage1_effectiveOpenness (healthyEquilibrium N) (StepInput.acuteShock c_ext σ) = 1 := by
    dsimp only [stage1_effectiveOpenness, healthyEquilibrium, StepInput.acuteShock]
    exact clamp01_eq_one (by norm_num)
  have h2 : stage2_shockedContext (healthyEquilibrium N) (StepInput.acuteShock c_ext σ) = 1 - σ := by
    dsimp only [stage2_shockedContext, healthyEquilibrium, StepInput.acuteShock]
    rw [add_zero]
    exact clamp01_eq_self ⟨by linarith [hσ.2], by linarith [hσ.1]⟩
  have h3 : stage3_defensiveFrameShift p (healthyEquilibrium N) (StepInput.acuteShock c_ext σ) =
      1 - p.alphaMed * (1 - p.wHabit) * σ := by
    dsimp only [stage3_defensiveFrameShift]
    rw [h2]
    dsimp only [healthyEquilibrium]
    ring
  have h4 : stage4_trustDrop p (healthyEquilibrium N) (StepInput.acuteShock c_ext σ) =
      1 - p.alphaFast * ((1 - p.wTheta) + p.wTheta * p.alphaMed * (1 - p.wHabit)) * σ := by
    dsimp only [stage4_trustDrop]
    rw [h1, h2, h3]
    dsimp only [healthyEquilibrium]
    ring
  have h5 : stage5_valuationDrift p (healthyEquilibrium N) (StepInput.acuteShock c_ext σ) =
      1 - p.alphaMed * (1 - stage4_trustDrop p (healthyEquilibrium N) (StepInput.acuteShock c_ext σ)) := by
    dsimp only [stage5_valuationDrift]
    have hV0 : (healthyEquilibrium N).valuation = 1 := rfl
    rw [hV0]
    ring
  have h8 : stage8_habitConsolidation p (healthyEquilibrium N) (StepInput.acuteShock c_ext σ) =
      p.alphaSlow * (1 - stage5_valuationDrift p (healthyEquilibrium N) (StepInput.acuteShock c_ext σ)) := by
    dsimp only [stage8_habitConsolidation]
    have hH0 : (healthyEquilibrium N).habit = 0 := rfl
    rw [hH0]
    ring
  have h9 : stage9_corporateFieldDegradation p (healthyEquilibrium N) (StepInput.acuteShock c_ext σ) =
      1 - p.alphaSlow *
        ((1 - stage5_valuationDrift p (healthyEquilibrium N) (StepInput.acuteShock c_ext σ)) +
          stage8_habitConsolidation p (healthyEquilibrium N) (StepInput.acuteShock c_ext σ)) / 2 := by
    dsimp only [stage9_corporateFieldDegradation]
    have hE0 : (healthyEquilibrium N).field = 1 := rfl
    rw [hE0]
    ring
  exact ⟨rfl, h3, h4, h5, h8, h9⟩

/-- Embodied quadratic reversal energy `4 * H_t ^ 2`, later proved equal to the exact virtuous
crossing barrier in `DDF.MindAndLanguage.EmbodiedHabitAndWillFormation`. -/
def reversalBarrierEnergy {ν : Type*} (s : FormationTuple ν) : ℝ :=
  4 * s.habit ^ 2

/-- **Theorem 2 (4-Timescale Separation)**:
1. Exact 4-timescale rate hierarchy `0 = constRate < alphaSlow < alphaMed < alphaFast < 1`.
2. Multi-step historical inertia separation: for every horizon `k ≥ 1`, fast coordinates
   retain strictly less baseline weight than medium coordinates, which retain strictly less
   than slow coordinates: `(1 - alphaFast)^k < (1 - alphaMed)^k < (1 - alphaSlow)^k`.
3. One-step acute-shock displacement hierarchy: a single acute betrayal shock `σ ∈ (0, 1]`
   on `healthyEquilibrium N` leaves `N` unchanged while moving relational trust `T_t` strictly
   more than valuation `V_t`, which moves strictly more than embodied habit `H_t`, which
   moves strictly more than corporate field `E_t`:
   `0 < E_0 - E_1 < H_1 - H_0 < V_0 - V_1 < T_0 - T_1` (and additionally
   `Theta_0 - Theta_1 < T_0 - T_1` whenever `p.wTheta ≤ p.wHabit`). -/
theorem timescale_ordering_fast_medium_slow {ν : Type*} (p : FormationParams) (N : ν)
    {c_ext σ : ℝ} (hσ_pos : 0 < σ) (hσ_le : σ ≤ 1) :
    let s₀ := healthyEquilibrium N
    let s₁ := pipelineStep p (StepInput.acuteShock c_ext σ) s₀
    (p.constRate < p.alphaSlow ∧ p.alphaSlow < p.alphaMed ∧
      p.alphaMed < p.alphaFast ∧ p.alphaFast < 1) ∧
    (∀ k : ℕ, 1 ≤ k →
      (1 - p.alphaFast) ^ k < (1 - p.alphaMed) ^ k ∧
      (1 - p.alphaMed) ^ k < (1 - p.alphaSlow) ^ k) ∧
    s₁.nature = s₀.nature ∧
    0 < s₀.field - s₁.field ∧
    s₀.field - s₁.field < s₁.habit - s₀.habit ∧
    s₁.habit - s₀.habit < s₀.valuation - s₁.valuation ∧
    s₀.valuation - s₁.valuation < s₀.trust - s₁.trust ∧
    (p.wTheta ≤ p.wHabit → s₀.theta - s₁.theta < s₀.trust - s₁.trust) := by
  dsimp only
  set s₀ := healthyEquilibrium N
  set s₁ := pipelineStep p (StepInput.acuteShock c_ext σ) s₀
  obtain ⟨hN, htheta, htrust, hval, hhabit, hfield⟩ :=
    healthy_acute_shock_exact_step p N (c_ext := c_ext) ⟨hσ_pos.le, hσ_le⟩
  have hN' : s₁.nature = s₀.nature := hN
  have htheta' : s₁.theta = 1 - p.alphaMed * (1 - p.wHabit) * σ := htheta
  have htrust' : s₁.trust =
      1 - p.alphaFast * ((1 - p.wTheta) + p.wTheta * p.alphaMed * (1 - p.wHabit)) * σ := htrust
  have hval' : s₁.valuation = 1 - p.alphaMed * (1 - s₁.trust) := hval
  have hhabit' : s₁.habit = p.alphaSlow * (1 - s₁.valuation) := hhabit
  have hfield' : s₁.field = 1 - p.alphaSlow * ((1 - s₁.valuation) + s₁.habit) / 2 := hfield
  have h1_wT : 0 < 1 - p.wTheta := sub_pos.mpr p.hwTheta.2
  have h1_wH : 0 < 1 - p.wHabit := sub_pos.mpr p.hwHabit.2
  have hterm_pos : 0 < p.wTheta * p.alphaMed * (1 - p.wHabit) :=
    mul_pos (mul_pos p.hwTheta.1 p.alphaMed_pos) h1_wH
  have hcomb_pos : 0 < (1 - p.wTheta) + p.wTheta * p.alphaMed * (1 - p.wHabit) :=
    add_pos h1_wT hterm_pos
  have hdT_eq : s₀.trust - s₁.trust =
      p.alphaFast * ((1 - p.wTheta) + p.wTheta * p.alphaMed * (1 - p.wHabit)) * σ := by
    have hs0 : s₀.trust = 1 := rfl
    linarith [hs0, htrust']
  have hdT_pos : 0 < s₀.trust - s₁.trust := by
    rw [hdT_eq]
    exact mul_pos (mul_pos p.alphaFast_pos hcomb_pos) hσ_pos
  have hdV_eq : s₀.valuation - s₁.valuation = p.alphaMed * (s₀.trust - s₁.trust) := by
    have hs0V : s₀.valuation = 1 := rfl
    have hs0T : s₀.trust = 1 := rfl
    rw [hs0V, hs0T]
    linarith [hval']
  have hdV_pos : 0 < s₀.valuation - s₁.valuation := by
    rw [hdV_eq]
    exact mul_pos p.alphaMed_pos hdT_pos
  have hdH_eq : s₁.habit - s₀.habit = p.alphaSlow * (s₀.valuation - s₁.valuation) := by
    have hs0H : s₀.habit = 0 := rfl
    have hs0V : s₀.valuation = 1 := rfl
    rw [hs0H, hs0V]
    linarith [hhabit']
  have hdE_eq : s₀.field - s₁.field =
      p.alphaSlow * ((1 + p.alphaSlow) / 2) * (s₀.valuation - s₁.valuation) := by
    have hs0E : s₀.field = 1 := rfl
    have hs0V : s₀.valuation = 1 := rfl
    have hsub : s₀.field - s₁.field =
        p.alphaSlow * ((1 - s₁.valuation) + s₁.habit) / 2 := by
      rw [hs0E]
      linarith [hfield']
    rw [hsub, hhabit', hs0V]
    ring
  refine ⟨⟨p.hSlow_pos, p.hSlow_lt_med, p.hMed_lt_fast, p.hFast_lt_one⟩, ?_, hN', ?_, ?_, ?_, ?_, ?_⟩
  · intro k hk
    have hkne : k ≠ 0 := by omega
    refine ⟨?_, ?_⟩
    · exact pow_lt_pow_left₀ (by linarith [p.hMed_lt_fast]) (by linarith [p.hFast_lt_one]) hkne
    · exact pow_lt_pow_left₀ (by linarith [p.hSlow_lt_med]) (by linarith [p.alphaMed_lt_one]) hkne
  · rw [hdE_eq]
    have hhalf_pos : 0 < (1 + p.alphaSlow) / 2 := by linarith [p.hSlow_pos]
    exact mul_pos (mul_pos p.hSlow_pos hhalf_pos) hdV_pos
  · rw [hdE_eq, hdH_eq]
    have hhalf_lt : (1 + p.alphaSlow) / 2 < 1 := by linarith [p.alphaSlow_lt_one]
    have hcoeff : p.alphaSlow * ((1 + p.alphaSlow) / 2) < p.alphaSlow := by
      have hm := mul_lt_mul_of_pos_left hhalf_lt p.hSlow_pos
      rwa [mul_one] at hm
    exact mul_lt_mul_of_pos_right hcoeff hdV_pos
  · rw [hdH_eq]
    have hm := mul_lt_mul_of_pos_right p.alphaSlow_lt_one hdV_pos
    rwa [one_mul] at hm
  · rw [hdV_eq]
    have hm := mul_lt_mul_of_pos_right p.alphaMed_lt_one hdT_pos
    rwa [one_mul] at hm
  · intro hw
    have hdTh_eq : s₀.theta - s₁.theta = p.alphaMed * (1 - p.wHabit) * σ := by
      have hs0Th : s₀.theta = 1 := rfl
      linarith [hs0Th, htheta']
    rw [hdTh_eq, hdT_eq]
    have hlt_w : 1 - p.wHabit < (1 - p.wTheta) + p.wTheta * p.alphaMed * (1 - p.wHabit) := by
      linarith [hw, hterm_pos]
    have h1 : p.alphaMed * (1 - p.wHabit) <
        p.alphaFast * ((1 - p.wTheta) + p.wTheta * p.alphaMed * (1 - p.wHabit)) := by
      calc
        p.alphaMed * (1 - p.wHabit) < p.alphaFast * (1 - p.wHabit) :=
          mul_lt_mul_of_pos_right p.hMed_lt_fast h1_wH
        _ < p.alphaFast * ((1 - p.wTheta) + p.wTheta * p.alphaMed * (1 - p.wHabit)) :=
          mul_lt_mul_of_pos_left hlt_w p.alphaFast_pos
    exact mul_lt_mul_of_pos_right h1 hσ_pos

/-- Under any trajectory whose valuation is antitone and falls strictly below `1` on step 1
starting from `healthyEquilibrium N`, defensive habit `H_t` and embodied reversal energy
`reversalBarrierEnergy` increase strictly at every step. Consequently, early reversal at
`t = 1` (while `H_1` retains historical inertia) is strictly cheaper than post-habit reversal
at every later time `t ≥ 2`. -/
theorem early_reversal_strictly_cheaper_than_post_habit {ν : Type*} (p : FormationParams)
    (sched : ℕ → StepInput) (N : ν)
    (hantiV : Antitone (fun t => (trajectory p sched (healthyEquilibrium N) t).valuation))
    (hdrop1 : (trajectory p sched (healthyEquilibrium N) 1).valuation < 1) :
    StrictMono (fun t => (trajectory p sched (healthyEquilibrium N) t).habit) ∧
    StrictMono (fun t => reversalBarrierEnergy (trajectory p sched (healthyEquilibrium N) t)) ∧
    ∀ t ≥ 2,
      reversalBarrierEnergy (trajectory p sched (healthyEquilibrium N) 1) <
        reversalBarrierEnergy (trajectory p sched (healthyEquilibrium N) t) := by
  set traj := trajectory p sched (healthyEquilibrium N)
  have hlt_target : ∀ t : ℕ, (traj t).habit < 1 - (traj (t + 1)).valuation := by
    intro t
    induction t with
    | zero =>
      have hH0 : (traj 0).habit = 0 := rfl
      have hV1 : (traj (0 + 1)).valuation < 1 := hdrop1
      linarith
    | succ t ih =>
      have hstep : (traj (t + 1)).habit =
          (1 - p.alphaSlow) * (traj t).habit + p.alphaSlow * (1 - (traj (t + 1)).valuation) := rfl
      have h1 : (traj (t + 1)).habit < 1 - (traj (t + 1)).valuation := by
        rw [hstep]
        exact convex_lt_right p.alphaSlow_lt_one ih
      have hVle : (traj (t + 1 + 1)).valuation ≤ (traj (t + 1)).valuation :=
        hantiV (Nat.le_succ (t + 1))
      linarith
  have hH_succ : ∀ t : ℕ, (traj t).habit < (traj (t + 1)).habit := by
    intro t
    have hstep : (traj (t + 1)).habit =
        (1 - p.alphaSlow) * (traj t).habit + p.alphaSlow * (1 - (traj (t + 1)).valuation) := rfl
    rw [hstep]
    exact left_lt_convex p.hSlow_pos (hlt_target t)
  have hH_strict : StrictMono (fun t => (traj t).habit) :=
    strictMono_nat_of_lt_succ hH_succ
  have hE_strict : StrictMono (fun t => reversalBarrierEnergy (traj t)) := by
    intro t₁ t₂ hlt
    have hH_lt : (traj t₁).habit < (traj t₂).habit := hH_strict hlt
    have hH_nn : 0 ≤ (traj t₁).habit :=
      (trajectory_admissible p sched (healthyEquilibrium_admissible N) t₁).habit_mem.1
    dsimp only [reversalBarrierEnergy]
    have hsq : (traj t₁).habit ^ 2 < (traj t₂).habit ^ 2 :=
      pow_lt_pow_left₀ hH_lt hH_nn two_ne_zero
    linarith
  exact ⟨hH_strict, hE_strict, fun t ht => hE_strict (by omega)⟩

/-! ## Section 5: Theorem 3 (10-Stage Broken Formation Cascade and Shame-Driven Gate Closure) -/

/-- Exact linear sensitivity of post-shock relational safety `(T_1 + V_1) / 2` to acute shock
`σ ∈ [0, 1]` applied at `healthyEquilibrium N`. -/
def shockGain (p : FormationParams) : ℝ :=
  ((1 + p.alphaMed) / 2) * p.alphaFast *
    ((1 - p.wTheta) + p.wTheta * p.alphaMed * (1 - p.wHabit))

/-- Exact critical shock threshold above which a single acute betrayal drives `(T_1 + V_1) / 2`
strictly below `p.tauCrit` and activates shame-driven gate closure. -/
def criticalShockThreshold (p : FormationParams) : ℝ :=
  (1 - p.tauCrit) / shockGain p

theorem shockGain_pos (p : FormationParams) : 0 < shockGain p := by
  unfold shockGain
  have h1 : 0 < (1 + p.alphaMed) / 2 := by linarith [p.alphaMed_pos]
  have h2 : 0 < 1 - p.wTheta := sub_pos.mpr p.hwTheta.2
  have h3 : 0 < p.wTheta * p.alphaMed * (1 - p.wHabit) :=
    mul_pos (mul_pos p.hwTheta.1 p.alphaMed_pos) (sub_pos.mpr p.hwHabit.2)
  exact mul_pos (mul_pos h1 p.alphaFast_pos) (add_pos h2 h3)

theorem criticalShockThreshold_pos (p : FormationParams) : 0 < criticalShockThreshold p :=
  div_pos (sub_pos.mpr p.htauCrit.2) (shockGain_pos p)

/-- Closed-form relational safety alignment after an acute shock `σ ∈ [0, 1]` at
`healthyEquilibrium N`. -/
theorem healthy_shock_alignment_exact {ν : Type*} (p : FormationParams) (N : ν)
    {c_ext σ : ℝ} (hσ : σ ∈ Icc (0 : ℝ) 1) :
    alignmentIndex (pipelineStep p (StepInput.acuteShock c_ext σ) (healthyEquilibrium N)) =
      1 - shockGain p * σ := by
  obtain ⟨_, _, htrust, hval, _, _⟩ := healthy_acute_shock_exact_step p N (c_ext := c_ext) hσ
  dsimp only [alignmentIndex, shockGain]
  rw [hval, htrust]
  ring

/-- Sharp phase boundary for shame-gate activation from `healthyEquilibrium N`. -/
theorem sharp_shock_threshold_iff {ν : Type*} (p : FormationParams) (N : ν)
    {c_ext σ : ℝ} (hσ : σ ∈ Icc (0 : ℝ) 1) :
    alignmentIndex (pipelineStep p (StepInput.acuteShock c_ext σ) (healthyEquilibrium N)) <
        p.tauCrit ↔
      criticalShockThreshold p < σ := by
  rw [healthy_shock_alignment_exact p N hσ]
  unfold criticalShockThreshold
  have hg : 0 < shockGain p := shockGain_pos p
  have hcomm : shockGain p * σ = σ * shockGain p := mul_comm _ _
  rw [hcomm]
  constructor
  · intro h
    have h1 : 1 - p.tauCrit < σ * shockGain p := by linarith
    have h2 := mul_lt_mul_of_pos_right h1 (inv_pos.mpr hg)
    rw [mul_assoc, mul_inv_cancel₀ hg.ne', mul_one, ← div_eq_mul_inv] at h2
    exact h2
  · intro h
    have h1 := mul_lt_mul_of_pos_right h hg
    rw [div_mul_cancel₀ _ hg.ne'] at h1
    linarith

/-- Subcritical shocks (`σ < criticalShockThreshold p`) leave relational safety strictly
above `p.tauCrit`, keeping the feedback gate fully open (`R_1 = 1`). -/
theorem subcritical_shock_keeps_gate_open {ν : Type*} (p : FormationParams) (N : ν)
    {c_ext σ : ℝ} (hσ : σ ∈ Icc (0 : ℝ) 1) (hsub : σ < criticalShockThreshold p) :
    p.tauCrit <
        alignmentIndex (pipelineStep p (StepInput.acuteShock c_ext σ) (healthyEquilibrium N)) ∧
      (pipelineStep p (StepInput.acuteShock c_ext σ) (healthyEquilibrium N)).openness = 1 := by
  have hgt : p.tauCrit <
      alignmentIndex (pipelineStep p (StepInput.acuteShock c_ext σ) (healthyEquilibrium N)) := by
    rw [healthy_shock_alignment_exact p N hσ]
    unfold criticalShockThreshold at hsub
    have hg : 0 < shockGain p := shockGain_pos p
    have hcomm : shockGain p * σ = σ * shockGain p := mul_comm _ _
    have h1 := mul_lt_mul_of_pos_right hsub hg
    rw [div_mul_cancel₀ _ hg.ne'] at h1
    linarith
  refine ⟨hgt, ?_⟩
  change stage7_opennessUpdate p (healthyEquilibrium N) (StepInput.acuteShock c_ext σ) = 1
  rw [stage7_opennessUpdate_of_gt p _ _ hgt]
  dsimp only [healthyEquilibrium, StepInput.acuteShock]
  apply clamp01_eq_one
  have hsum : (1 - p.etaOpen) * 1 + p.etaOpen * 1 + 0 = 1 := by ring
  linarith

/-- Self-sustaining post-shock cascade invariant: once `(T + V) / 2 ≤ p.tauCrit`,
`R ≤ T`, and `T ≤ V`, shame-driven gate closure perpetuates itself autonomously. -/
structure CascadeInvariant {ν : Type*} (p : FormationParams) (s : FormationTuple ν) : Prop where
  admissible : Admissible s
  align_le : alignmentIndex s ≤ p.tauCrit
  openness_le_trust : s.openness ≤ s.trust
  trust_le_valuation : s.trust ≤ s.valuation

/-- One-step autonomous cascade preservation and monotone contraction under any benign
external contextual signal `c_ext`. -/
theorem cascadeInvariant_step {ν : Type*} (p : FormationParams)
    (h_shame : p.gammaShame ≤ 1 - p.alphaFast) (c_ext : ℝ)
    {s : FormationTuple ν} (hs : CascadeInvariant p s) :
    let s' := pipelineStep p (StepInput.benign c_ext) s
    CascadeInvariant p s' ∧
    s'.trust ≤ s.trust ∧
    s'.valuation ≤ s.valuation ∧
    s'.openness ≤ p.gammaShame * s.openness ∧
    s'.openness ≤ s.openness ∧
    s'.openness ≤ max 0 (s.openness - p.kappaShame * (p.tauCrit - alignmentIndex s)) := by
  dsimp only
  set u := StepInput.benign c_ext
  set s' := pipelineStep p u s
  have hadm' : Admissible s' := pipelineStep_admissible p u hs.admissible
  have hrEff : stage1_effectiveOpenness s u = s.openness := by
    dsimp only [stage1_effectiveOpenness, u, StepInput.benign]
    rw [add_zero]
    exact clamp01_eq_self hs.admissible.openness_mem
  have hmix_le : (1 - p.wTheta) * stage2_shockedContext s u +
      p.wTheta * stage3_defensiveFrameShift p s u ≤ 1 :=
    convex_le p.hwTheta.1.le p.hwTheta.2.le (clamp01_le_one _) hadm'.theta_mem.2
  have hmix_nn : 0 ≤ (1 - p.wTheta) * stage2_shockedContext s u +
      p.wTheta * stage3_defensiveFrameShift p s u := by
    have h1 : 0 ≤ (1 - p.wTheta) * stage2_shockedContext s u :=
      mul_nonneg (sub_nonneg.mpr p.hwTheta.2.le) (clamp01_nonneg _)
    have h2 : 0 ≤ p.wTheta * stage3_defensiveFrameShift p s u :=
      mul_nonneg p.hwTheta.1.le hadm'.theta_mem.1
    linarith
  have htarget_le_R : stage1_effectiveOpenness s u *
      ((1 - p.wTheta) * stage2_shockedContext s u +
        p.wTheta * stage3_defensiveFrameShift p s u) ≤ s.openness := by
    rw [hrEff]
    calc
      s.openness * ((1 - p.wTheta) * stage2_shockedContext s u +
          p.wTheta * stage3_defensiveFrameShift p s u)
          ≤ s.openness * 1 := mul_le_mul_of_nonneg_left hmix_le hs.admissible.openness_mem.1
      _ = s.openness := mul_one _
  have htarget_nn : 0 ≤ stage1_effectiveOpenness s u *
      ((1 - p.wTheta) * stage2_shockedContext s u +
        p.wTheta * stage3_defensiveFrameShift p s u) :=
    mul_nonneg (clamp01_nonneg _) hmix_nn
  have hT_le : s'.trust ≤ s.trust := by
    change stage4_trustDrop p s u ≤ s.trust
    dsimp only [stage4_trustDrop]
    exact convex_le p.alphaFast_pos.le p.hFast_lt_one.le le_rfl
      (htarget_le_R.trans hs.openness_le_trust)
  have hT_ge : (1 - p.alphaFast) * s.trust ≤ s'.trust := by
    change (1 - p.alphaFast) * s.trust ≤ stage4_trustDrop p s u
    dsimp only [stage4_trustDrop]
    have h2 : 0 ≤ p.alphaFast * (stage1_effectiveOpenness s u *
        ((1 - p.wTheta) * stage2_shockedContext s u +
          p.wTheta * stage3_defensiveFrameShift p s u)) :=
      mul_nonneg p.alphaFast_pos.le htarget_nn
    linarith
  have hV_le : s'.valuation ≤ s.valuation := by
    change stage5_valuationDrift p s u ≤ s.valuation
    dsimp only [stage5_valuationDrift]
    exact convex_le p.alphaMed_pos.le p.alphaMed_lt_one.le le_rfl
      (hT_le.trans hs.trust_le_valuation)
  have hT_le_V : s'.trust ≤ s'.valuation := by
    change stage4_trustDrop p s u ≤ stage5_valuationDrift p s u
    dsimp only [stage5_valuationDrift]
    exact le_convex p.alphaMed_pos.le p.alphaMed_lt_one.le
      (hT_le.trans hs.trust_le_valuation) le_rfl
  have halign_le_old : alignmentIndex s' ≤ alignmentIndex s := by
    dsimp only [alignmentIndex]
    linarith [hT_le, hV_le]
  have halign_le_tau : alignmentIndex s' ≤ p.tauCrit :=
    halign_le_old.trans hs.align_le
  have hR_eq : s'.openness = clamp01 (p.gammaShame * s.openness -
      p.kappaShame * (p.tauCrit - alignmentIndex s')) := by
    change stage7_opennessUpdate p s u = _
    rw [stage7_opennessUpdate_of_le p s u halign_le_tau]
    have hgb : u.gateBoost = 0 := rfl
    rw [hgb, add_zero]
    exact clamp01_eq_self (clamp01_mem _)
  have hR_geom : s'.openness ≤ p.gammaShame * s.openness := by
    rw [hR_eq]
    have hpen_nn : 0 ≤ p.kappaShame * (p.tauCrit - alignmentIndex s') :=
      mul_nonneg p.hkappaShame_pos.le (sub_nonneg.mpr halign_le_tau)
    have hgam_nn : 0 ≤ p.gammaShame * s.openness :=
      mul_nonneg p.hgammaShame.1.le hs.admissible.openness_mem.1
    exact clamp01_le_of_le hgam_nn (by linarith)
  have hR_le_old : s'.openness ≤ s.openness := by
    calc
      s'.openness ≤ p.gammaShame * s.openness := hR_geom
      _ ≤ 1 * s.openness :=
        mul_le_mul_of_nonneg_right p.hgammaShame.2.le hs.admissible.openness_mem.1
      _ = s.openness := one_mul _
  have hR_le_T : s'.openness ≤ s'.trust := by
    calc
      s'.openness ≤ p.gammaShame * s.openness := hR_geom
      _ ≤ (1 - p.alphaFast) * s.openness :=
        mul_le_mul_of_nonneg_right h_shame hs.admissible.openness_mem.1
      _ ≤ (1 - p.alphaFast) * s.trust :=
        mul_le_mul_of_nonneg_left hs.openness_le_trust (sub_nonneg.mpr p.hFast_lt_one.le)
      _ ≤ s'.trust := hT_ge
  have hR_drop : s'.openness ≤ max 0 (s.openness - p.kappaShame * (p.tauCrit - alignmentIndex s)) := by
    rw [hR_eq]
    have hgam_le : p.gammaShame * s.openness ≤ s.openness := by
      calc
        p.gammaShame * s.openness ≤ 1 * s.openness :=
          mul_le_mul_of_nonneg_right p.hgammaShame.2.le hs.admissible.openness_mem.1
        _ = s.openness := one_mul _
    have hpen_ge : p.kappaShame * (p.tauCrit - alignmentIndex s) ≤
        p.kappaShame * (p.tauCrit - alignmentIndex s') :=
      mul_le_mul_of_nonneg_left (by linarith [halign_le_old]) p.hkappaShame_pos.le
    exact clamp01_le_of_le (le_max_left 0 _) ((by linarith :
      p.gammaShame * s.openness - p.kappaShame * (p.tauCrit - alignmentIndex s') ≤
        s.openness - p.kappaShame * (p.tauCrit - alignmentIndex s)).trans (le_max_right 0 _))
  exact ⟨⟨hadm', halign_le_tau, hR_le_T, hT_le_V⟩, hT_le, hV_le, hR_geom, hR_le_old, hR_drop⟩

/-- Input schedule applying a single acute shock `(c₀, σ)` at step `0`, followed by an
arbitrary sequence of benign external signals `c_ext` for all subsequent steps. -/
def shockThenBenign (c₀ σ : ℝ) (c_ext : ℕ → ℝ) : ℕ → StepInput
  | 0 => StepInput.acuteShock c₀ σ
  | t + 1 => StepInput.benign (c_ext t)

/-- **Theorem 3 (10-Stage Broken Formation Cascade and Shame-Driven Gate Closure)**:
When a single supercritical acute betrayal shock (`criticalShockThreshold p < σ ≤ 1`)
strikes `healthyEquilibrium N` under `p.gammaShame ≤ 1 - p.alphaFast`, it drives trust and
valuation strictly below `p.tauCrit` on step 1, activating shame/concealment gating. Even if
no further shocks occur and arbitrary benign external signals `c_ext` are broadcast
thereafter:
1. Constitutive nature `N` remains strictly invariant for all `t`.
2. `(T_t, V_t, R_t)` decreases monotonically (`Antitone`) for all `t : ℕ`.
3. Feedback openness `R_{k+1}` contracts geometrically (`≤ p.gammaShame ^ k * R_1`),
   converges to `0`, and hits the exact `0` absorbing floor in finite steps.
4. Defensive habit `H_t` and embodied reversal energy `reversalBarrierEnergy` increase
   strictly at every step, confirming that early reversal is strictly cheaper than post-habit
   reversal. -/
theorem supercritical_shock_triggers_gate_closure {ν : Type*} (p : FormationParams)
    (h_shame : p.gammaShame ≤ 1 - p.alphaFast) (N : ν)
    (c₀ : ℝ) {σ : ℝ} (hσ_super : criticalShockThreshold p < σ) (hσ_le : σ ≤ 1)
    (c_ext : ℕ → ℝ) :
    let traj := trajectory p (shockThenBenign c₀ σ c_ext) (healthyEquilibrium N)
    alignmentIndex (traj 1) < p.tauCrit ∧
    (∀ t, (traj t).nature = N) ∧
    Antitone (fun t => (traj t).trust) ∧
    Antitone (fun t => (traj t).valuation) ∧
    Antitone (fun t => (traj t).openness) ∧
    (∀ k : ℕ, (traj (k + 1)).openness ≤ p.gammaShame ^ k * (traj 1).openness) ∧
    Tendsto (fun t => (traj t).openness) atTop (𝓝 0) ∧
    (∃ K : ℕ, ∀ t ≥ K, (traj t).openness = 0) ∧
    StrictMono (fun t => (traj t).habit) ∧
    StrictMono (fun t => reversalBarrierEnergy (traj t)) := by
  dsimp only
  set sched := shockThenBenign c₀ σ c_ext
  set traj := trajectory p sched (healthyEquilibrium N)
  have hσ_pos : 0 < σ := (criticalShockThreshold_pos p).trans hσ_super
  have hσ_mem : σ ∈ Icc (0 : ℝ) 1 := ⟨hσ_pos.le, hσ_le⟩
  have halign1_lt : alignmentIndex (traj 1) < p.tauCrit :=
    (sharp_shock_threshold_iff p N (c_ext := c₀) hσ_mem).mpr hσ_super
  have hadm1 : Admissible (traj 1) :=
    trajectory_admissible p sched (healthyEquilibrium_admissible N) 1
  obtain ⟨_, _, _, hV1_eq, _, _⟩ :=
    healthy_acute_shock_exact_step p N (c_ext := c₀) hσ_mem
  have hT1_le_V1 : (traj 1).trust ≤ (traj 1).valuation := by
    change (pipelineStep p (StepInput.acuteShock c₀ σ) (healthyEquilibrium N)).trust ≤
      (pipelineStep p (StepInput.acuteShock c₀ σ) (healthyEquilibrium N)).valuation
    rw [hV1_eq]
    have h1 : 1 - (pipelineStep p (StepInput.acuteShock c₀ σ) (healthyEquilibrium N)).trust ≥ 0 :=
      sub_nonneg.mpr hadm1.trust_mem.2
    have h2 : p.alphaMed *
        (1 - (pipelineStep p (StepInput.acuteShock c₀ σ) (healthyEquilibrium N)).trust) ≤
        1 * (1 - (pipelineStep p (StepInput.acuteShock c₀ σ) (healthyEquilibrium N)).trust) :=
      mul_le_mul_of_nonneg_right p.alphaMed_lt_one.le h1
    rw [one_mul] at h2
    linarith
  have hR1_le_gam : (traj 1).openness ≤ p.gammaShame := by
    change stage7_opennessUpdate p (healthyEquilibrium N) (StepInput.acuteShock c₀ σ) ≤ p.gammaShame
    have halign1_concrete :
        (stage4_trustDrop p (healthyEquilibrium N) (StepInput.acuteShock c₀ σ) +
          stage5_valuationDrift p (healthyEquilibrium N) (StepInput.acuteShock c₀ σ)) / 2 ≤
        p.tauCrit := halign1_lt.le
    rw [stage7_opennessUpdate_of_le p (healthyEquilibrium N) (StepInput.acuteShock c₀ σ)
      halign1_concrete]
    have halign_eq :
        (stage4_trustDrop p (healthyEquilibrium N) (StepInput.acuteShock c₀ σ) +
          stage5_valuationDrift p (healthyEquilibrium N) (StepInput.acuteShock c₀ σ)) / 2 =
        alignmentIndex (traj 1) := rfl
    rw [halign_eq]
    have hR0 : (healthyEquilibrium N).openness = 1 := rfl
    have hgb : (StepInput.acuteShock c₀ σ).gateBoost = 0 := rfl
    rw [hR0, hgb, add_zero, clamp01_eq_self (clamp01_mem _), mul_one]
    have hpen_nn : 0 ≤ p.kappaShame * (p.tauCrit - alignmentIndex (traj 1)) :=
      mul_nonneg p.hkappaShame_pos.le (sub_nonneg.mpr halign1_lt.le)
    exact clamp01_le_of_le p.hgammaShame.1.le (by linarith)
  have hT1_ge_ret : 1 - p.alphaFast ≤ (traj 1).trust := by
    change 1 - p.alphaFast ≤
      stage4_trustDrop p (healthyEquilibrium N) (StepInput.acuteShock c₀ σ)
    dsimp only [stage4_trustDrop]
    have hT0 : (healthyEquilibrium N).trust = 1 := rfl
    rw [hT0, mul_one]
    have hmix_nn : 0 ≤ (1 - p.wTheta) *
        stage2_shockedContext (healthyEquilibrium N) (StepInput.acuteShock c₀ σ) +
        p.wTheta *
          stage3_defensiveFrameShift p (healthyEquilibrium N) (StepInput.acuteShock c₀ σ) := by
      have ha : 0 ≤ (1 - p.wTheta) *
          stage2_shockedContext (healthyEquilibrium N) (StepInput.acuteShock c₀ σ) :=
        mul_nonneg (sub_nonneg.mpr p.hwTheta.2.le) (clamp01_nonneg _)
      have hb : 0 ≤ p.wTheta *
          stage3_defensiveFrameShift p (healthyEquilibrium N) (StepInput.acuteShock c₀ σ) :=
        mul_nonneg p.hwTheta.1.le hadm1.theta_mem.1
      linarith
    have hprod_nn : 0 ≤ p.alphaFast *
        (stage1_effectiveOpenness (healthyEquilibrium N) (StepInput.acuteShock c₀ σ) *
          ((1 - p.wTheta) *
            stage2_shockedContext (healthyEquilibrium N) (StepInput.acuteShock c₀ σ) +
            p.wTheta *
              stage3_defensiveFrameShift p (healthyEquilibrium N) (StepInput.acuteShock c₀ σ))) :=
      mul_nonneg p.alphaFast_pos.le (mul_nonneg (clamp01_nonneg _) hmix_nn)
    linarith
  have hcasc1 : CascadeInvariant p (traj 1) :=
    ⟨hadm1, halign1_lt.le, hR1_le_gam.trans (h_shame.trans hT1_ge_ret), hT1_le_V1⟩
  have hcasc_all : ∀ k : ℕ, CascadeInvariant p (traj (k + 1)) := by
    intro k
    induction k with
    | zero => exact hcasc1
    | succ k ih => exact (cascadeInvariant_step p h_shame (c_ext k) ih).1
  have hT_succ : ∀ t : ℕ, (traj (t + 1)).trust ≤ (traj t).trust := by
    intro t
    cases t with
    | zero => exact hadm1.trust_mem.2
    | succ k => exact (cascadeInvariant_step p h_shame (c_ext k) (hcasc_all k)).2.1
  have hV_succ : ∀ t : ℕ, (traj (t + 1)).valuation ≤ (traj t).valuation := by
    intro t
    cases t with
    | zero => exact hadm1.valuation_mem.2
    | succ k => exact (cascadeInvariant_step p h_shame (c_ext k) (hcasc_all k)).2.2.1
  have hR_succ : ∀ t : ℕ, (traj (t + 1)).openness ≤ (traj t).openness := by
    intro t
    cases t with
    | zero => exact hadm1.openness_mem.2
    | succ k => exact (cascadeInvariant_step p h_shame (c_ext k) (hcasc_all k)).2.2.2.2.1
  have hantiT : Antitone (fun t => (traj t).trust) := antitone_nat_of_succ_le hT_succ
  have hantiV : Antitone (fun t => (traj t).valuation) := antitone_nat_of_succ_le hV_succ
  have hantiR : Antitone (fun t => (traj t).openness) := antitone_nat_of_succ_le hR_succ
  have hgeom : ∀ k : ℕ, (traj (k + 1)).openness ≤ p.gammaShame ^ k * (traj 1).openness := by
    intro k
    induction k with
    | zero =>
      rw [zero_add, pow_zero, one_mul]
    | succ k ih =>
      have hstep := (cascadeInvariant_step p h_shame (c_ext k) (hcasc_all k)).2.2.2.1
      calc
        (traj (k + 2)).openness ≤ p.gammaShame * (traj (k + 1)).openness := hstep
        _ ≤ p.gammaShame * (p.gammaShame ^ k * (traj 1).openness) :=
          mul_le_mul_of_nonneg_left ih p.hgammaShame.1.le
        _ = p.gammaShame ^ (k + 1) * (traj 1).openness := by rw [pow_succ]; ring
  set δ := p.tauCrit - alignmentIndex (traj 1)
  have hδ_pos : 0 < δ := sub_pos.mpr halign1_lt
  have hstep_pos : 0 < p.kappaShame * δ := mul_pos p.hkappaShame_pos hδ_pos
  have hfinite_shift : ∃ M : ℕ, ∀ k ≥ M, (traj (k + 1)).openness = 0 := by
    apply finite_hitting_zero_of_step_drop hstep_pos
    · intro k
      exact (hcasc_all k).admissible.openness_mem.1
    · intro k
      have hdrop := (cascadeInvariant_step p h_shame (c_ext k) (hcasc_all k)).2.2.2.2.2
      have halign_le1 : alignmentIndex (traj (k + 1)) ≤ alignmentIndex (traj 1) := by
        dsimp only [alignmentIndex]
        have hTk : (traj (k + 1)).trust ≤ (traj 1).trust := hantiT (Nat.le_add_left 1 k)
        have hVk : (traj (k + 1)).valuation ≤ (traj 1).valuation := hantiV (Nat.le_add_left 1 k)
        linarith
      have hpen : p.kappaShame * δ ≤ p.kappaShame * (p.tauCrit - alignmentIndex (traj (k + 1))) :=
        mul_le_mul_of_nonneg_left (by dsimp only [δ]; linarith [halign_le1]) p.hkappaShame_pos.le
      exact hdrop.trans (max_le (le_max_left 0 _) ((by linarith :
        (traj (k + 1)).openness - p.kappaShame * (p.tauCrit - alignmentIndex (traj (k + 1))) ≤
          (traj (k + 1)).openness - p.kappaShame * δ).trans (le_max_right 0 _)))
  have hfinite : ∃ K : ℕ, ∀ t ≥ K, (traj t).openness = 0 := by
    obtain ⟨M, hM⟩ := hfinite_shift
    refine ⟨M + 1, fun t ht => ?_⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht
    have hEq : M + 1 + k = (M + k) + 1 := by omega
    rw [hEq]
    exact hM (M + k) (Nat.le_add_right M k)
  have hlimR : Tendsto (fun t => (traj t).openness) atTop (𝓝 0) :=
    tendsto_zero_of_eventually_zero hfinite
  have hV1_lt_one : (traj 1).valuation < 1 := by
    obtain ⟨_, _, _, hE_drop, hH_drop, hV_drop, _, _⟩ :=
      timescale_ordering_fast_medium_slow p N (c_ext := c₀) hσ_pos hσ_le
    have hV_pos : 0 < (healthyEquilibrium N).valuation - (traj 1).valuation :=
      hE_drop.trans (hH_drop.trans hV_drop)
    have hV0 : (healthyEquilibrium N).valuation = 1 := rfl
    rw [hV0] at hV_pos
    linarith
  obtain ⟨hH_strict, hE_strict, _⟩ :=
    early_reversal_strictly_cheaper_than_post_habit p sched N hantiV hV1_lt_one
  exact ⟨halign1_lt, nature_strictly_invariant_across_all_trajectories p sched _,
    hantiT, hantiV, hantiR, hgeom, hlimR, hfinite, hH_strict, hE_strict⟩

/-! ## Section 6: Theorem 4 (Absorbing Self-Sealing Corrupt Basin and Bounded-Signal Invariance) -/

/-- Closed-gate, defensively habituated corrupt basin: openness is gated at or below `R_crit`,
defensive habit is consolidated at or above `H_crit`, and all five relational/contextual
coordinates lie at or below `m_crit`. -/
structure CorruptBasin {ν : Type*} (R_crit H_crit m_crit : ℝ) (s : FormationTuple ν) : Prop where
  admissible : Admissible s
  openness_le : s.openness ≤ R_crit
  habit_ge : H_crit ≤ s.habit
  trust_le : s.trust ≤ m_crit
  valuation_le : s.valuation ≤ m_crit
  theta_le : s.theta ≤ m_crit
  field_le : s.field ≤ m_crit
  cue_le : s.cue ≤ m_crit

/-- One-step invariance and gate contraction of `CorruptBasin` under any benign external
signal `c_ext ∈ [0, B]` filtered through `R_t * c_ext`. -/
theorem corruptBasin_step_invariant {ν : Type*} (p : FormationParams)
    {R_crit H_crit m_crit B c_ext : ℝ}
    (hm_le_tau : m_crit ≤ p.tauCrit)
    (hH_high : 1 - H_crit = m_crit) (h_filter : R_crit * B ≤ m_crit)
    (hc0 : 0 ≤ c_ext) (hcB : c_ext ≤ B)
    {s : FormationTuple ν} (hs : CorruptBasin R_crit H_crit m_crit s) :
    let s' := pipelineStep p (StepInput.benign c_ext) s
    CorruptBasin R_crit H_crit m_crit s' ∧
    s'.openness ≤ p.gammaShame * s.openness ∧
    s'.openness ≤ max 0 (s.openness - p.kappaShame * (p.tauCrit - m_crit)) := by
  dsimp only
  set u := StepInput.benign c_ext
  set s' := pipelineStep p u s
  have hm_nn : 0 ≤ m_crit := hs.admissible.trust_mem.1.trans hs.trust_le
  have hadm' : Admissible s' := pipelineStep_admissible p u hs.admissible
  have hcEff : stage2_shockedContext s u = s.cue := by
    dsimp only [stage2_shockedContext, u, StepInput.benign]
    rw [sub_zero, add_zero]
    exact clamp01_eq_self hs.admissible.cue_mem
  have htheta' : s'.theta ≤ m_crit := by
    change stage3_defensiveFrameShift p s u ≤ m_crit
    dsimp only [stage3_defensiveFrameShift]
    rw [hcEff]
    have hflex : 1 - s.habit ≤ m_crit := by linarith [hs.habit_ge, hH_high]
    have htarg : (1 - p.wHabit) * s.cue + p.wHabit * (1 - s.habit) ≤ m_crit :=
      convex_le p.hwHabit.1.le p.hwHabit.2.le hs.cue_le hflex
    exact convex_le p.alphaMed_pos.le p.alphaMed_lt_one.le hs.theta_le htarg
  have htrust' : s'.trust ≤ m_crit := by
    change stage4_trustDrop p s u ≤ m_crit
    dsimp only [stage4_trustDrop]
    rw [hcEff]
    have hmix_le : (1 - p.wTheta) * s.cue + p.wTheta * stage3_defensiveFrameShift p s u ≤ m_crit :=
      convex_le p.hwTheta.1.le p.hwTheta.2.le hs.cue_le htheta'
    have hmix_nn : 0 ≤ (1 - p.wTheta) * s.cue + p.wTheta * stage3_defensiveFrameShift p s u := by
      have h1 : 0 ≤ (1 - p.wTheta) * s.cue :=
        mul_nonneg (sub_nonneg.mpr p.hwTheta.2.le) hs.admissible.cue_mem.1
      have h2 : 0 ≤ p.wTheta * stage3_defensiveFrameShift p s u :=
        mul_nonneg p.hwTheta.1.le hadm'.theta_mem.1
      linarith
    have hprod_le : stage1_effectiveOpenness s u *
        ((1 - p.wTheta) * s.cue + p.wTheta * stage3_defensiveFrameShift p s u) ≤ m_crit := by
      calc
        stage1_effectiveOpenness s u *
            ((1 - p.wTheta) * s.cue + p.wTheta * stage3_defensiveFrameShift p s u)
            ≤ 1 * ((1 - p.wTheta) * s.cue + p.wTheta * stage3_defensiveFrameShift p s u) :=
          mul_le_mul_of_nonneg_right (clamp01_le_one _) hmix_nn
        _ = (1 - p.wTheta) * s.cue + p.wTheta * stage3_defensiveFrameShift p s u := one_mul _
        _ ≤ m_crit := hmix_le
    exact convex_le p.alphaFast_pos.le p.hFast_lt_one.le hs.trust_le hprod_le
  have hval' : s'.valuation ≤ m_crit := by
    change stage5_valuationDrift p s u ≤ m_crit
    dsimp only [stage5_valuationDrift]
    exact convex_le p.alphaMed_pos.le p.alphaMed_lt_one.le hs.valuation_le htrust'
  have halign_le_m : (stage4_trustDrop p s u + stage5_valuationDrift p s u) / 2 ≤ m_crit := by
    change (s'.trust + s'.valuation) / 2 ≤ m_crit
    linarith [htrust', hval']
  have halign_le_tau : (stage4_trustDrop p s u + stage5_valuationDrift p s u) / 2 ≤ p.tauCrit :=
    halign_le_m.trans hm_le_tau
  have hR_eq : s'.openness = clamp01 (p.gammaShame * s.openness -
      p.kappaShame * (p.tauCrit - (stage4_trustDrop p s u + stage5_valuationDrift p s u) / 2)) := by
    change stage7_opennessUpdate p s u = _
    rw [stage7_opennessUpdate_of_le p s u halign_le_tau]
    have hgb : u.gateBoost = 0 := rfl
    rw [hgb, add_zero]
    exact clamp01_eq_self (clamp01_mem _)
  have hR_geom : s'.openness ≤ p.gammaShame * s.openness := by
    rw [hR_eq]
    have hpen_nn : 0 ≤ p.kappaShame *
        (p.tauCrit - (stage4_trustDrop p s u + stage5_valuationDrift p s u) / 2) :=
      mul_nonneg p.hkappaShame_pos.le (sub_nonneg.mpr halign_le_tau)
    have hgam_nn : 0 ≤ p.gammaShame * s.openness :=
      mul_nonneg p.hgammaShame.1.le hs.admissible.openness_mem.1
    exact clamp01_le_of_le hgam_nn (by linarith)
  have hR' : s'.openness ≤ R_crit := by
    calc
      s'.openness ≤ p.gammaShame * s.openness := hR_geom
      _ ≤ 1 * s.openness :=
        mul_le_mul_of_nonneg_right p.hgammaShame.2.le hs.admissible.openness_mem.1
      _ = s.openness := one_mul _
      _ ≤ R_crit := hs.openness_le
  have hR_drop : s'.openness ≤ max 0 (s.openness - p.kappaShame * (p.tauCrit - m_crit)) := by
    rw [hR_eq]
    have hgam_le : p.gammaShame * s.openness ≤ s.openness := by
      calc
        p.gammaShame * s.openness ≤ 1 * s.openness :=
          mul_le_mul_of_nonneg_right p.hgammaShame.2.le hs.admissible.openness_mem.1
        _ = s.openness := one_mul _
    have hpen_ge : p.kappaShame * (p.tauCrit - m_crit) ≤
        p.kappaShame * (p.tauCrit - (stage4_trustDrop p s u + stage5_valuationDrift p s u) / 2) :=
      mul_le_mul_of_nonneg_left (by linarith [halign_le_m]) p.hkappaShame_pos.le
    exact clamp01_le_of_le (le_max_left 0 _) ((by linarith :
      p.gammaShame * s.openness -
        p.kappaShame * (p.tauCrit - (stage4_trustDrop p s u + stage5_valuationDrift p s u) / 2) ≤
        s.openness - p.kappaShame * (p.tauCrit - m_crit)).trans (le_max_right 0 _))
  have hhabit' : H_crit ≤ s'.habit := by
    change H_crit ≤ stage8_habitConsolidation p s u
    dsimp only [stage8_habitConsolidation]
    have hinv_ge : H_crit ≤ 1 - stage5_valuationDrift p s u := by
      change H_crit ≤ 1 - s'.valuation
      linarith [hval', hH_high]
    exact le_convex p.hSlow_pos.le p.alphaSlow_lt_one.le hs.habit_ge hinv_ge
  have hfield' : s'.field ≤ m_crit := by
    change stage9_corporateFieldDegradation p s u ≤ m_crit
    dsimp only [stage9_corporateFieldDegradation]
    have havg : (stage5_valuationDrift p s u + (1 - stage8_habitConsolidation p s u)) / 2 ≤ m_crit := by
      change (s'.valuation + (1 - s'.habit)) / 2 ≤ m_crit
      linarith [hval', hhabit', hH_high]
    exact convex_le p.hSlow_pos.le p.alphaSlow_lt_one.le hs.field_le havg
  have hcue' : s'.cue ≤ m_crit := by
    change stage10_reinforcedContextCue p s u ≤ m_crit
    dsimp only [stage10_reinforcedContextCue]
    have hRcrit_nn : 0 ≤ R_crit := hadm'.openness_mem.1.trans hR'
    have hfilt_le : clamp01 (stage7_opennessUpdate p s u * c_ext) ≤ m_crit := by
      apply clamp01_le_of_le hm_nn
      calc
        stage7_opennessUpdate p s u * c_ext ≤ R_crit * c_ext :=
          mul_le_mul_of_nonneg_right hR' hc0
        _ ≤ R_crit * B := mul_le_mul_of_nonneg_left hcB hRcrit_nn
        _ ≤ m_crit := h_filter
    have hmix_le : p.wExt * clamp01 (stage7_opennessUpdate p s u * c_ext) +
        (1 - p.wExt) * stage9_corporateFieldDegradation p s u ≤ m_crit := by
      change p.wExt * clamp01 (stage7_opennessUpdate p s u * c_ext) +
        (1 - p.wExt) * s'.field ≤ m_crit
      rw [add_comm]
      exact convex_le p.hwExt.1.le p.hwExt.2.le hfield' hfilt_le
    exact convex_le p.alphaFast_pos.le p.hFast_lt_one.le hs.cue_le hmix_le
  exact ⟨⟨hadm', hR', hhabit', htrust', hval', htheta', hfield', hcue'⟩, hR_geom, hR_drop⟩

/-- Package `CorruptBasin R_crit H_crit m_crit` under bounded benign external signals
`0 ≤ c_ext ≤ B` as a canonical `DDF.Foundations.CoalitionRigidity.TrapBasin`. -/
def corruptTrapBasin {ν : Type*} (p : FormationParams)
    {R_crit H_crit m_crit B : ℝ}
    (hm_le_tau : m_crit ≤ p.tauCrit)
    (hH_high : 1 - H_crit = m_crit) (h_filter : R_crit * B ≤ m_crit) :
    DDF.Foundations.CoalitionRigidity.TrapBasin (FormationTuple ν) StepInput where
  step := pipelineStep p
  inBasin := {s | CorruptBasin R_crit H_crit m_crit s}
  internal := {u | ∃ c_ext, 0 ≤ c_ext ∧ c_ext ≤ B ∧ u = StepInput.benign c_ext}
  closed := by
    rintro s hs u ⟨c_ext, hc0, hcB, hu⟩
    rw [hu]
    exact (corruptBasin_step_invariant p hm_le_tau hH_high h_filter hc0 hcB hs).1

private theorem corruptTrapBasin_traj_eq {ν : Type*} (p : FormationParams)
    {R_crit H_crit m_crit B : ℝ}
    (hm_le_tau : m_crit ≤ p.tauCrit)
    (hH_high : 1 - H_crit = m_crit) (h_filter : R_crit * B ≤ m_crit)
    (sched : ℕ → StepInput) (s₀ : FormationTuple ν) (t : ℕ) :
    (corruptTrapBasin p hm_le_tau hH_high h_filter).traj sched s₀ t =
      trajectory p sched s₀ t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [DDF.Foundations.CoalitionRigidity.TrapBasin.traj_succ, ih]
    rfl

/-- **Theorem 4 (Absorbing Self-Sealing Corrupt Basin and Bounded-Perturbation Invariance)**:
Inside the closed-gate, high-defensive-habit basin `CorruptBasin R_crit H_crit m_crit`
(`m_crit ≤ p.tauCrit`, `1 - H_crit = m_crit`, `R_crit * B ≤ m_crit`), any sequence of
bounded benign external contextual signals `0 ≤ c_ext t ≤ B` is filtered through
`R_t * c_ext t`, so:
1. The trajectory remains trapped inside `CorruptBasin R_crit H_crit m_crit` for all `t : ℕ`.
2. Constitutive nature `N` remains strictly invariant.
3. Openness `R_t` contracts geometrically (`R_t ≤ p.gammaShame ^ t * R_0`) and tends to `0`.
4. Whenever `m_crit < p.tauCrit`, openness hits the exact absorbing floor `R_t = 0` in
   finite time, completely sealing out external broadcasts without an exogenous gate-opening
   or decoupling intervention. -/
theorem self_sealing_corrupt_basin_invariant_under_bounded_signals {ν : Type*}
    (p : FormationParams) {R_crit H_crit m_crit B : ℝ}
    (hm_le_tau : m_crit ≤ p.tauCrit)
    (hH_high : 1 - H_crit = m_crit) (h_filter : R_crit * B ≤ m_crit)
    {s₀ : FormationTuple ν} (hs₀ : CorruptBasin R_crit H_crit m_crit s₀)
    (c_ext : ℕ → ℝ) (hc_bound : ∀ t, 0 ≤ c_ext t ∧ c_ext t ≤ B) :
    let traj := trajectory p (fun t => StepInput.benign (c_ext t)) s₀
    (∀ t, CorruptBasin R_crit H_crit m_crit (traj t)) ∧
    (∀ t, (traj t).nature = s₀.nature) ∧
    (∀ t, (traj t).openness ≤ p.gammaShame ^ t * s₀.openness) ∧
    Tendsto (fun t => (traj t).openness) atTop (𝓝 0) ∧
    (m_crit < p.tauCrit → ∃ K : ℕ, ∀ t ≥ K, (traj t).openness = 0) := by
  dsimp only
  set sched := fun t => StepInput.benign (c_ext t)
  set traj := trajectory p sched s₀
  let trap := corruptTrapBasin (ν := ν) p hm_le_tau hH_high h_filter
  have htrap : ∀ t, CorruptBasin R_crit H_crit m_crit (traj t) := by
    intro t
    have hmem := trap.trapped_forever (u := sched) (s₀ := s₀) hs₀
      (fun k => ⟨c_ext k, (hc_bound k).1, (hc_bound k).2, rfl⟩) t
    dsimp only [trap] at hmem
    rwa [corruptTrapBasin_traj_eq] at hmem
  have hgeom : ∀ t, (traj t).openness ≤ p.gammaShame ^ t * s₀.openness := by
    intro t
    induction t with
    | zero =>
      rw [pow_zero, one_mul]
      exact le_rfl
    | succ t ih =>
      have hstep := (corruptBasin_step_invariant p hm_le_tau hH_high h_filter
        (hc_bound t).1 (hc_bound t).2 (htrap t)).2.1
      calc
        (traj (t + 1)).openness ≤ p.gammaShame * (traj t).openness := hstep
        _ ≤ p.gammaShame * (p.gammaShame ^ t * s₀.openness) :=
          mul_le_mul_of_nonneg_left ih p.hgammaShame.1.le
        _ = p.gammaShame ^ (t + 1) * s₀.openness := by rw [pow_succ]; ring
  have hlim : Tendsto (fun t => (traj t).openness) atTop (𝓝 0) :=
    tendsto_zero_of_geom_bound p.hgammaShame.1.le p.hgammaShame.2
      (fun t => (htrap t).admissible.openness_mem.1)
      (fun t => by rw [mul_comm]; exact hgeom t)
  refine ⟨htrap, nature_strictly_invariant_across_all_trajectories p sched s₀, hgeom, hlim, ?_⟩
  intro hm_lt
  have hstep_pos : 0 < p.kappaShame * (p.tauCrit - m_crit) :=
    mul_pos p.hkappaShame_pos (sub_pos.mpr hm_lt)
  apply finite_hitting_zero_of_step_drop hstep_pos
  · intro t
    exact (htrap t).admissible.openness_mem.1
  · intro t
    exact (corruptBasin_step_invariant p hm_le_tau hH_high h_filter
      (hc_bound t).1 (hc_bound t).2 (htrap t)).2.2

/-- Exact self-sealing absorbing equilibrium: at `corruptEquilibrium N`, every benign
external signal `c_ext` (even unboundedly large) is annihilated by `0 * c_ext = 0`, leaving
the state strictly fixed for all `t : ℕ`. -/
theorem corruptEquilibrium_fixed_step {ν : Type*} (p : FormationParams) (N : ν) (c_ext : ℝ) :
    pipelineStep p (StepInput.benign c_ext) (corruptEquilibrium N) = corruptEquilibrium N := by
  have h1 : stage1_effectiveOpenness (corruptEquilibrium N) (StepInput.benign c_ext) = 0 := by
    dsimp only [stage1_effectiveOpenness, corruptEquilibrium, StepInput.benign]
    exact clamp01_eq_zero (by norm_num)
  have h2 : stage2_shockedContext (corruptEquilibrium N) (StepInput.benign c_ext) = 0 := by
    dsimp only [stage2_shockedContext, corruptEquilibrium, StepInput.benign]
    exact clamp01_eq_zero (by norm_num)
  have h3 : stage3_defensiveFrameShift p (corruptEquilibrium N) (StepInput.benign c_ext) = 0 := by
    dsimp only [stage3_defensiveFrameShift]
    rw [h2]
    dsimp only [corruptEquilibrium]
    ring
  have h4 : stage4_trustDrop p (corruptEquilibrium N) (StepInput.benign c_ext) = 0 := by
    dsimp only [stage4_trustDrop]
    rw [h1]
    have hT0 : (corruptEquilibrium N).trust = 0 := rfl
    rw [hT0]
    ring
  have h5 : stage5_valuationDrift p (corruptEquilibrium N) (StepInput.benign c_ext) = 0 := by
    dsimp only [stage5_valuationDrift]
    rw [h4]
    dsimp only [corruptEquilibrium]
    ring
  have h7 : stage7_opennessUpdate p (corruptEquilibrium N) (StepInput.benign c_ext) = 0 := by
    have hle : (stage4_trustDrop p (corruptEquilibrium N) (StepInput.benign c_ext) +
        stage5_valuationDrift p (corruptEquilibrium N) (StepInput.benign c_ext)) / 2 ≤
        p.tauCrit := by
      rw [h4, h5]
      linarith [p.htauCrit.1]
    rw [stage7_opennessUpdate_of_le p _ _ hle, h4, h5]
    dsimp only [corruptEquilibrium, StepInput.benign]
    have hneg : p.gammaShame * 0 - p.kappaShame * (p.tauCrit - (0 + 0) / 2) ≤ 0 := by
      have hpos : 0 < p.kappaShame * p.tauCrit := mul_pos p.hkappaShame_pos p.htauCrit.1
      have hident : p.gammaShame * 0 - p.kappaShame * (p.tauCrit - (0 + 0) / 2) =
          -(p.kappaShame * p.tauCrit) := by ring
      linarith
    rw [clamp01_eq_zero hneg, zero_add, clamp01_eq_zero le_rfl]
  have h8 : stage8_habitConsolidation p (corruptEquilibrium N) (StepInput.benign c_ext) = 1 := by
    dsimp only [stage8_habitConsolidation]
    rw [h5]
    dsimp only [corruptEquilibrium]
    ring
  have h9 : stage9_corporateFieldDegradation p (corruptEquilibrium N) (StepInput.benign c_ext) = 0 := by
    dsimp only [stage9_corporateFieldDegradation]
    rw [h5, h8]
    dsimp only [corruptEquilibrium]
    ring
  have h10 : stage10_reinforcedContextCue p (corruptEquilibrium N) (StepInput.benign c_ext) = 0 := by
    dsimp only [stage10_reinforcedContextCue]
    rw [h7, h9]
    dsimp only [corruptEquilibrium, StepInput.benign]
    rw [zero_mul, clamp01_eq_zero le_rfl]
    ring
  exact FormationTuple.ext rfl h3 h10 h4 h5 h8 h7 h9

theorem corruptEquilibrium_absorbing_for_all_benign_signals {ν : Type*}
    (p : FormationParams) (N : ν) (c_ext : ℕ → ℝ) (t : ℕ) :
    trajectory p (fun k => StepInput.benign (c_ext k)) (corruptEquilibrium N) t =
      corruptEquilibrium N := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change pipelineStep p (StepInput.benign (c_ext t)) _ = _
    rw [ih]
    exact corruptEquilibrium_fixed_step p N (c_ext t)

/-! ## Section 7: Theorem 5 (Restorable Non-Triviality and Strict Lyapunov Recovery) -/

/-- Full 7-coordinate sup-norm Lyapunov deficit relative to `healthyEquilibrium`. -/
def lyapunovDeficit {ν : Type*} (s : FormationTuple ν) : ℝ :=
  max
    (max (max (1 - s.theta) (1 - s.trust)) (max (1 - s.valuation) s.habit))
    (max (1 - s.openness) (max (1 - s.field) (1 - s.cue)))

theorem lyapunovDeficit_nonneg {ν : Type*} {s : FormationTuple ν} (hs : Admissible s) :
    0 ≤ lyapunovDeficit s := by
  unfold lyapunovDeficit
  exact le_trans (sub_nonneg.mpr hs.theta_mem.2)
    (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _)))

theorem lyapunovDeficit_le_one {ν : Type*} {s : FormationTuple ν} (hs : Admissible s) :
    lyapunovDeficit s ≤ 1 := by
  unfold lyapunovDeficit
  refine max_le (max_le (max_le ?_ ?_) (max_le ?_ ?_)) (max_le ?_ (max_le ?_ ?_))
  · linarith [hs.theta_mem.1]
  · linarith [hs.trust_mem.1]
  · linarith [hs.valuation_mem.1]
  · exact hs.habit_mem.2
  · linarith [hs.openness_mem.1]
  · linarith [hs.field_mem.1]
  · linarith [hs.cue_mem.1]

theorem one_sub_theta_le_lyapunovDeficit {ν : Type*} (s : FormationTuple ν) :
    1 - s.theta ≤ lyapunovDeficit s :=
  le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))

theorem one_sub_trust_le_lyapunovDeficit {ν : Type*} (s : FormationTuple ν) :
    1 - s.trust ≤ lyapunovDeficit s :=
  le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _))

theorem one_sub_valuation_le_lyapunovDeficit {ν : Type*} (s : FormationTuple ν) :
    1 - s.valuation ≤ lyapunovDeficit s :=
  le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))

theorem habit_le_lyapunovDeficit {ν : Type*} (s : FormationTuple ν) :
    s.habit ≤ lyapunovDeficit s :=
  le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))

theorem one_sub_openness_le_lyapunovDeficit {ν : Type*} (s : FormationTuple ν) :
    1 - s.openness ≤ lyapunovDeficit s :=
  le_trans (le_max_left _ _) (le_max_right _ _)

theorem one_sub_field_le_lyapunovDeficit {ν : Type*} (s : FormationTuple ν) :
    1 - s.field ≤ lyapunovDeficit s :=
  le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))

theorem one_sub_cue_le_lyapunovDeficit {ν : Type*} (s : FormationTuple ν) :
    1 - s.cue ≤ lyapunovDeficit s :=
  le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))

/-- Coordinate contraction rates under unconditional safe-standing intervention. -/
def rhoTheta (p : FormationParams) : ℝ := 1 - p.alphaMed * (1 - p.wHabit)
def rhoTrust (p : FormationParams) : ℝ := 1 - p.alphaFast * (1 - p.wTheta)
def rhoVal (p : FormationParams) : ℝ := 1 - p.alphaMed * p.alphaFast * (1 - p.wTheta)
def rhoHabit (p : FormationParams) : ℝ := 1 - p.alphaSlow * p.alphaMed * p.alphaFast * (1 - p.wTheta)
def rhoField (p : FormationParams) : ℝ :=
  1 - p.alphaSlow * p.alphaSlow * p.alphaMed * p.alphaFast * (1 - p.wTheta)
def rhoCue (p : FormationParams) : ℝ := 1 - p.alphaFast * p.wExt

/-- Uniform 7-coordinate Lyapunov contraction factor under exogenous safe-standing
intervention `StepInput.safeIntervention 1 1 1`. -/
def recoveryContractionRate (p : FormationParams) : ℝ :=
  max (max (rhoTheta p) (rhoField p)) (rhoCue p)

theorem recoveryContractionRate_mem (p : FormationParams) :
    recoveryContractionRate p ∈ Ioo (0 : ℝ) 1 := by
  have h1_wH : 0 < 1 - p.wHabit := sub_pos.mpr p.hwHabit.2
  have h1_wT : 0 < 1 - p.wTheta := sub_pos.mpr p.hwTheta.2
  have hTheta_lt : rhoTheta p < 1 := by
    unfold rhoTheta
    linarith [mul_pos p.alphaMed_pos h1_wH]
  have hTheta_pos : 0 < rhoTheta p := by
    unfold rhoTheta
    have hmul : p.alphaMed * (1 - p.wHabit) < 1 := by
      calc
        p.alphaMed * (1 - p.wHabit) < 1 * (1 - p.wHabit) :=
          mul_lt_mul_of_pos_right p.alphaMed_lt_one h1_wH
        _ = 1 - p.wHabit := one_mul _
        _ < 1 := by linarith [p.hwHabit.1]
    linarith
  have hField_lt : rhoField p < 1 := by
    unfold rhoField
    have hpos : 0 < p.alphaSlow * p.alphaSlow * p.alphaMed * p.alphaFast * (1 - p.wTheta) :=
      mul_pos (mul_pos (mul_pos (mul_pos p.hSlow_pos p.hSlow_pos) p.alphaMed_pos) p.alphaFast_pos) h1_wT
    linarith
  have hCue_lt : rhoCue p < 1 := by
    unfold rhoCue
    linarith [mul_pos p.alphaFast_pos p.hwExt.1]
  refine ⟨lt_of_lt_of_le hTheta_pos (le_trans (le_max_left _ _) (le_max_left _ _)),
    max_lt (max_lt hTheta_lt hField_lt) hCue_lt⟩

/-- One-step strict Lyapunov contraction under exogenous safe-standing / high-trust
intervention `StepInput.safeIntervention 1 1 1` from any admissible state `s`. -/
theorem safeIntervention_lyapunov_contraction {ν : Type*} (p : FormationParams)
    {s : FormationTuple ν} (hs : Admissible s) :
    let s' := pipelineStep p (StepInput.safeIntervention 1 1 1) s
    s'.openness = 1 ∧
    lyapunovDeficit s' ≤ recoveryContractionRate p * lyapunovDeficit s := by
  dsimp only
  set u := StepInput.safeIntervention 1 1 1
  set s' := pipelineStep p u s
  set L := lyapunovDeficit s
  set ρ := recoveryContractionRate p
  have hL_nn : 0 ≤ L := lyapunovDeficit_nonneg hs
  have hρ_mem := recoveryContractionRate_mem p
  have hrEff : stage1_effectiveOpenness s u = 1 := by
    dsimp only [stage1_effectiveOpenness, u, StepInput.safeIntervention]
    exact clamp01_eq_one (by linarith [hs.openness_mem.1])
  have hcEff : stage2_shockedContext s u = 1 := by
    dsimp only [stage2_shockedContext, u, StepInput.safeIntervention]
    exact clamp01_eq_one (by linarith [hs.cue_mem.1])
  have hR' : s'.openness = 1 := by
    change stage7_opennessUpdate p s u = 1
    rcases le_or_gt ((stage4_trustDrop p s u + stage5_valuationDrift p s u) / 2) p.tauCrit with h | h
    · rw [stage7_opennessUpdate_of_le p s u h]
      apply clamp01_eq_one
      have hgb : u.gateBoost = 1 := rfl
      rw [hgb]
      linarith [clamp01_nonneg (p.gammaShame * s.openness -
        p.kappaShame * (p.tauCrit - (stage4_trustDrop p s u + stage5_valuationDrift p s u) / 2))]
    · rw [stage7_opennessUpdate_of_gt p s u h]
      apply clamp01_eq_one
      have hgb : u.gateBoost = 1 := rfl
      rw [hgb]
      have h1 : 0 ≤ (1 - p.etaOpen) * s.openness :=
        mul_nonneg (sub_nonneg.mpr p.hetaOpen.2.le) hs.openness_mem.1
      have h2 : 0 ≤ p.etaOpen * 1 := mul_nonneg p.hetaOpen.1.le zero_le_one
      linarith
  have hdTheta_eq : 1 - s'.theta =
      (1 - p.alphaMed) * (1 - s.theta) + p.alphaMed * p.wHabit * s.habit := by
    change 1 - stage3_defensiveFrameShift p s u = _
    dsimp only [stage3_defensiveFrameShift]
    rw [hcEff]
    ring
  have hdTheta_le_rho : 1 - s'.theta ≤ rhoTheta p * L := by
    rw [hdTheta_eq]
    have h1 : (1 - p.alphaMed) * (1 - s.theta) ≤ (1 - p.alphaMed) * L :=
      mul_le_mul_of_nonneg_left (one_sub_theta_le_lyapunovDeficit s)
        (sub_nonneg.mpr p.alphaMed_lt_one.le)
    have h2 : p.alphaMed * p.wHabit * s.habit ≤ p.alphaMed * p.wHabit * L :=
      mul_le_mul_of_nonneg_left (habit_le_lyapunovDeficit s)
        (mul_nonneg p.alphaMed_pos.le p.hwHabit.1.le)
    have hident : (1 - p.alphaMed) * L + p.alphaMed * p.wHabit * L = rhoTheta p * L := by
      dsimp only [rhoTheta]
      ring
    linarith
  have hdTheta_le_L : 1 - s'.theta ≤ L := by
    have hrho_le1 : rhoTheta p ≤ 1 := by
      dsimp only [rhoTheta]
      linarith [mul_pos p.alphaMed_pos (sub_pos.mpr p.hwHabit.2)]
    calc
      1 - s'.theta ≤ rhoTheta p * L := hdTheta_le_rho
      _ ≤ 1 * L := mul_le_mul_of_nonneg_right hrho_le1 hL_nn
      _ = L := one_mul L
  have hdTrust_eq : 1 - s'.trust =
      (1 - p.alphaFast) * (1 - s.trust) + p.alphaFast * p.wTheta * (1 - s'.theta) := by
    change 1 - stage4_trustDrop p s u = _
    dsimp only [stage4_trustDrop]
    rw [hrEff, hcEff]
    change 1 - ((1 - p.alphaFast) * s.trust +
        p.alphaFast * (1 * ((1 - p.wTheta) * 1 + p.wTheta * s'.theta))) = _
    ring
  have hdTrust_le : 1 - s'.trust ≤ rhoTrust p * L := by
    rw [hdTrust_eq]
    have h1 : (1 - p.alphaFast) * (1 - s.trust) ≤ (1 - p.alphaFast) * L :=
      mul_le_mul_of_nonneg_left (one_sub_trust_le_lyapunovDeficit s)
        (sub_nonneg.mpr p.hFast_lt_one.le)
    have h2 : p.alphaFast * p.wTheta * (1 - s'.theta) ≤ p.alphaFast * p.wTheta * L :=
      mul_le_mul_of_nonneg_left hdTheta_le_L (mul_nonneg p.alphaFast_pos.le p.hwTheta.1.le)
    have hident : (1 - p.alphaFast) * L + p.alphaFast * p.wTheta * L = rhoTrust p * L := by
      dsimp only [rhoTrust]
      ring
    linarith
  have hdVal_eq : 1 - s'.valuation =
      (1 - p.alphaMed) * (1 - s.valuation) + p.alphaMed * (1 - s'.trust) := by
    change 1 - stage5_valuationDrift p s u = _
    dsimp only [stage5_valuationDrift]
    change 1 - ((1 - p.alphaMed) * s.valuation + p.alphaMed * s'.trust) = _
    ring
  have hdVal_le : 1 - s'.valuation ≤ rhoVal p * L := by
    rw [hdVal_eq]
    have h1 : (1 - p.alphaMed) * (1 - s.valuation) ≤ (1 - p.alphaMed) * L :=
      mul_le_mul_of_nonneg_left (one_sub_valuation_le_lyapunovDeficit s)
        (sub_nonneg.mpr p.alphaMed_lt_one.le)
    have h2 : p.alphaMed * (1 - s'.trust) ≤ p.alphaMed * (rhoTrust p * L) :=
      mul_le_mul_of_nonneg_left hdTrust_le p.alphaMed_pos.le
    have hident : (1 - p.alphaMed) * L + p.alphaMed * (rhoTrust p * L) = rhoVal p * L := by
      dsimp only [rhoVal, rhoTrust]
      ring
    linarith
  have hdHabit_eq : s'.habit =
      (1 - p.alphaSlow) * s.habit + p.alphaSlow * (1 - s'.valuation) := rfl
  have hdHabit_le : s'.habit ≤ rhoHabit p * L := by
    rw [hdHabit_eq]
    have h1 : (1 - p.alphaSlow) * s.habit ≤ (1 - p.alphaSlow) * L :=
      mul_le_mul_of_nonneg_left (habit_le_lyapunovDeficit s)
        (sub_nonneg.mpr p.alphaSlow_lt_one.le)
    have h2 : p.alphaSlow * (1 - s'.valuation) ≤ p.alphaSlow * (rhoVal p * L) :=
      mul_le_mul_of_nonneg_left hdVal_le p.hSlow_pos.le
    have hident : (1 - p.alphaSlow) * L + p.alphaSlow * (rhoVal p * L) = rhoHabit p * L := by
      dsimp only [rhoHabit, rhoVal]
      ring
    linarith
  have hu_pos : 0 < p.alphaFast * (1 - p.wTheta) :=
    mul_pos p.alphaFast_pos (sub_pos.mpr p.hwTheta.2)
  have hrhoTV : rhoTrust p ≤ rhoVal p := by
    dsimp only [rhoTrust, rhoVal]
    have h1 : p.alphaMed * (p.alphaFast * (1 - p.wTheta)) ≤ 1 * (p.alphaFast * (1 - p.wTheta)) :=
      mul_le_mul_of_nonneg_right p.alphaMed_lt_one.le hu_pos.le
    have hident : p.alphaMed * (p.alphaFast * (1 - p.wTheta)) =
        p.alphaMed * p.alphaFast * (1 - p.wTheta) := by ring
    linarith
  have hrhoVH : rhoVal p ≤ rhoHabit p := by
    dsimp only [rhoVal, rhoHabit]
    have h1 : p.alphaSlow * (p.alphaMed * p.alphaFast * (1 - p.wTheta)) ≤
        1 * (p.alphaMed * p.alphaFast * (1 - p.wTheta)) :=
      mul_le_mul_of_nonneg_right p.alphaSlow_lt_one.le
        (mul_nonneg (mul_nonneg p.alphaMed_pos.le p.alphaFast_pos.le) (sub_nonneg.mpr p.hwTheta.2.le))
    have hident : p.alphaSlow * (p.alphaMed * p.alphaFast * (1 - p.wTheta)) =
        p.alphaSlow * p.alphaMed * p.alphaFast * (1 - p.wTheta) := by ring
    linarith
  have hrhoHF : rhoHabit p ≤ rhoField p := by
    dsimp only [rhoHabit, rhoField]
    have h1 : p.alphaSlow * (p.alphaSlow * p.alphaMed * p.alphaFast * (1 - p.wTheta)) ≤
        1 * (p.alphaSlow * p.alphaMed * p.alphaFast * (1 - p.wTheta)) :=
      mul_le_mul_of_nonneg_right p.alphaSlow_lt_one.le
        (mul_nonneg (mul_nonneg (mul_nonneg p.hSlow_pos.le p.alphaMed_pos.le) p.alphaFast_pos.le)
          (sub_nonneg.mpr p.hwTheta.2.le))
    have hident : p.alphaSlow * (p.alphaSlow * p.alphaMed * p.alphaFast * (1 - p.wTheta)) =
        p.alphaSlow * p.alphaSlow * p.alphaMed * p.alphaFast * (1 - p.wTheta) := by ring
    linarith
  have hdField_eq : 1 - s'.field =
      (1 - p.alphaSlow) * (1 - s.field) + p.alphaSlow * ((1 - s'.valuation) + s'.habit) / 2 := by
    change 1 - stage9_corporateFieldDegradation p s u = _
    dsimp only [stage9_corporateFieldDegradation]
    change 1 - ((1 - p.alphaSlow) * s.field + p.alphaSlow * ((s'.valuation + (1 - s'.habit)) / 2)) = _
    ring
  have hdField_le : 1 - s'.field ≤ rhoField p * L := by
    rw [hdField_eq]
    have h1 : (1 - p.alphaSlow) * (1 - s.field) ≤ (1 - p.alphaSlow) * L :=
      mul_le_mul_of_nonneg_left (one_sub_field_le_lyapunovDeficit s)
        (sub_nonneg.mpr p.alphaSlow_lt_one.le)
    have hval_le_H : 1 - s'.valuation ≤ rhoHabit p * L :=
      hdVal_le.trans (mul_le_mul_of_nonneg_right hrhoVH hL_nn)
    have havg : ((1 - s'.valuation) + s'.habit) / 2 ≤ rhoHabit p * L := by linarith [hval_le_H, hdHabit_le]
    have h2 : p.alphaSlow * ((1 - s'.valuation) + s'.habit) / 2 ≤ p.alphaSlow * (rhoHabit p * L) := by
      have hm := mul_le_mul_of_nonneg_left havg p.hSlow_pos.le
      have hdiv : p.alphaSlow * ((1 - s'.valuation) + s'.habit) / 2 =
          p.alphaSlow * (((1 - s'.valuation) + s'.habit) / 2) := by ring
      linarith
    have hident : (1 - p.alphaSlow) * L + p.alphaSlow * (rhoHabit p * L) = rhoField p * L := by
      dsimp only [rhoField, rhoHabit]
      ring
    linarith
  have hdField_le_L : 1 - s'.field ≤ L := by
    have hF_le1 : rhoField p ≤ 1 := by
      dsimp only [rhoField]
      have hpos : 0 ≤ p.alphaSlow * p.alphaSlow * p.alphaMed * p.alphaFast * (1 - p.wTheta) :=
        mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg p.hSlow_pos.le p.hSlow_pos.le)
          p.alphaMed_pos.le) p.alphaFast_pos.le) (sub_nonneg.mpr p.hwTheta.2.le)
      linarith
    calc
      1 - s'.field ≤ rhoField p * L := hdField_le
      _ ≤ 1 * L := mul_le_mul_of_nonneg_right hF_le1 hL_nn
      _ = L := one_mul L
  have hdCue_eq : 1 - s'.cue =
      (1 - p.alphaFast) * (1 - s.cue) + p.alphaFast * (1 - p.wExt) * (1 - s'.field) := by
    change 1 - stage10_reinforcedContextCue p s u = _
    dsimp only [stage10_reinforcedContextCue]
    change 1 - ((1 - p.alphaFast) * s.cue +
        p.alphaFast * (p.wExt * clamp01 (s'.openness * 1) + (1 - p.wExt) * s'.field)) = _
    rw [hR', one_mul, clamp01_eq_one le_rfl]
    ring
  have hdCue_le : 1 - s'.cue ≤ rhoCue p * L := by
    rw [hdCue_eq]
    have h1 : (1 - p.alphaFast) * (1 - s.cue) ≤ (1 - p.alphaFast) * L :=
      mul_le_mul_of_nonneg_left (one_sub_cue_le_lyapunovDeficit s)
        (sub_nonneg.mpr p.hFast_lt_one.le)
    have h2 : p.alphaFast * (1 - p.wExt) * (1 - s'.field) ≤ p.alphaFast * (1 - p.wExt) * L :=
      mul_le_mul_of_nonneg_left hdField_le_L
        (mul_nonneg p.alphaFast_pos.le (sub_nonneg.mpr p.hwExt.2.le))
    have hident : (1 - p.alphaFast) * L + p.alphaFast * (1 - p.wExt) * L = rhoCue p * L := by
      dsimp only [rhoCue]
      ring
    linarith
  have hρ_theta : rhoTheta p ≤ ρ := le_trans (le_max_left _ _) (le_max_left _ _)
  have hρ_field : rhoField p ≤ ρ := le_trans (le_max_right _ _) (le_max_left _ _)
  have hρ_cue : rhoCue p ≤ ρ := le_max_right _ _
  refine ⟨hR', ?_⟩
  dsimp only [lyapunovDeficit]
  refine max_le (max_le (max_le ?_ ?_) (max_le ?_ ?_)) (max_le ?_ (max_le ?_ ?_))
  · exact hdTheta_le_rho.trans (mul_le_mul_of_nonneg_right hρ_theta hL_nn)
  · exact hdTrust_le.trans
      (mul_le_mul_of_nonneg_right ((hrhoTV.trans hrhoVH).trans (hrhoHF.trans hρ_field)) hL_nn)
  · exact hdVal_le.trans (mul_le_mul_of_nonneg_right (hrhoVH.trans (hrhoHF.trans hρ_field)) hL_nn)
  · exact hdHabit_le.trans (mul_le_mul_of_nonneg_right (hrhoHF.trans hρ_field) hL_nn)
  · rw [hR', sub_self]
    exact mul_nonneg hρ_mem.1.le hL_nn
  · exact hdField_le.trans (mul_le_mul_of_nonneg_right hρ_field hL_nn)
  · exact hdCue_le.trans (mul_le_mul_of_nonneg_right hρ_cue hL_nn)

/-- **Theorem 5 (Restorable Non-Triviality)**:
Starting from any admissible state `s₀` (including inside any closed-gate `CorruptBasin`
with `R_crit < 1`, or even at the completely sealed `corruptEquilibrium N`), exogenous
safe-standing / high-trust gate intervention `StepInput.safeIntervention 1 1 1`:
1. Leaves constitutive nature `N` strictly unchanged for all `t`.
2. Immediately breaks the closed-gate trapping inequality on step 1 (`R_t = 1 > R_crit` and
   `¬ CorruptBasin R_crit H_crit m_crit (traj t)` for all `t ≥ 1`).
3. Strictly contracts the 7-coordinate Lyapunov deficit at every step with explicit factor
   `recoveryContractionRate p ∈ (0, 1)` (strict descent whenever `lyapunovDeficit > 0`).
4. Drives all seven dynamic coordinates exponentially to the healthy equilibrium
   `(T_t → 1, V_t → 1, R_t → 1, H_t → 0, E_t → 1, C_t → 1, Theta_t → 1)`.
5. Crosses strictly above `p.tauCrit` in finite time `K`. -/
theorem unconditional_gate_intervention_breaks_attractor {ν : Type*}
    (p : FormationParams) {R_crit H_crit m_crit : ℝ} (hR_lt : R_crit < 1)
    {s₀ : FormationTuple ν} (hs₀ : Admissible s₀) :
    let traj := trajectory p (fun _ => StepInput.safeIntervention 1 1 1) s₀
    (∀ t, (traj t).nature = s₀.nature) ∧
    (∀ t ≥ 1, (traj t).openness = 1 ∧ R_crit < (traj t).openness ∧
      ¬ CorruptBasin R_crit H_crit m_crit (traj t)) ∧
    (∀ t, lyapunovDeficit (traj (t + 1)) ≤ recoveryContractionRate p * lyapunovDeficit (traj t)) ∧
    (∀ t, 0 < lyapunovDeficit (traj t) →
      lyapunovDeficit (traj (t + 1)) < lyapunovDeficit (traj t)) ∧
    (∀ t, lyapunovDeficit (traj t) ≤ recoveryContractionRate p ^ t * lyapunovDeficit s₀) ∧
    Tendsto (fun t => lyapunovDeficit (traj t)) atTop (𝓝 0) ∧
    Tendsto (fun t => (traj t).trust) atTop (𝓝 1) ∧
    Tendsto (fun t => (traj t).valuation) atTop (𝓝 1) ∧
    Tendsto (fun t => (traj t).openness) atTop (𝓝 1) ∧
    Tendsto (fun t => (traj t).habit) atTop (𝓝 0) ∧
    Tendsto (fun t => (traj t).field) atTop (𝓝 1) ∧
    Tendsto (fun t => (traj t).cue) atTop (𝓝 1) ∧
    Tendsto (fun t => (traj t).theta) atTop (𝓝 1) ∧
    (∃ K : ℕ, ∀ t ≥ K, p.tauCrit < alignmentIndex (traj t)) := by
  dsimp only
  set sched := fun _ : ℕ => StepInput.safeIntervention 1 1 1
  set traj := trajectory p sched s₀
  set ρ := recoveryContractionRate p
  have hρ := recoveryContractionRate_mem p
  have hadm : ∀ t, Admissible (traj t) := trajectory_admissible p sched hs₀
  have hstep : ∀ t, (traj (t + 1)).openness = 1 ∧
      lyapunovDeficit (traj (t + 1)) ≤ ρ * lyapunovDeficit (traj t) :=
    fun t => safeIntervention_lyapunov_contraction p (hadm t)
  have hbreak : ∀ t ≥ 1, (traj t).openness = 1 ∧ R_crit < (traj t).openness ∧
      ¬ CorruptBasin R_crit H_crit m_crit (traj t) := by
    intro t ht
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht
    have hEq : 1 + k = k + 1 := Nat.add_comm 1 k
    rw [hEq]
    have hR1 : (traj (k + 1)).openness = 1 := (hstep k).1
    refine ⟨hR1, by linarith [hR_lt], fun htrap => ?_⟩
    linarith [htrap.openness_le, hR_lt, hR1]
  have hstrict : ∀ t, 0 < lyapunovDeficit (traj t) →
      lyapunovDeficit (traj (t + 1)) < lyapunovDeficit (traj t) := by
    intro t hpos
    have hmul : ρ * lyapunovDeficit (traj t) < 1 * lyapunovDeficit (traj t) :=
      mul_lt_mul_of_pos_right hρ.2 hpos
    linarith [(hstep t).2, one_mul (lyapunovDeficit (traj t))]
  have hgeom : ∀ t, lyapunovDeficit (traj t) ≤ ρ ^ t * lyapunovDeficit s₀ := by
    intro t
    induction t with
    | zero =>
      rw [pow_zero, one_mul]
      exact le_rfl
    | succ t ih =>
      calc
        lyapunovDeficit (traj (t + 1)) ≤ ρ * lyapunovDeficit (traj t) := (hstep t).2
        _ ≤ ρ * (ρ ^ t * lyapunovDeficit s₀) := mul_le_mul_of_nonneg_left ih hρ.1.le
        _ = ρ ^ (t + 1) * lyapunovDeficit s₀ := by rw [pow_succ]; ring
  have hgeom_comm : ∀ t, lyapunovDeficit (traj t) ≤ lyapunovDeficit s₀ * ρ ^ t :=
    fun t => by rw [mul_comm]; exact hgeom t
  have hlimL : Tendsto (fun t => lyapunovDeficit (traj t)) atTop (𝓝 0) :=
    tendsto_zero_of_geom_bound hρ.1.le hρ.2 (fun t => lyapunovDeficit_nonneg (hadm t)) hgeom_comm
  have hlimT : Tendsto (fun t => (traj t).trust) atTop (𝓝 1) :=
    tendsto_one_of_geom_deficit hρ.1.le hρ.2 (fun t => (hadm t).trust_mem.2)
      (fun t => (one_sub_trust_le_lyapunovDeficit (traj t)).trans (hgeom_comm t))
  have hlimV : Tendsto (fun t => (traj t).valuation) atTop (𝓝 1) :=
    tendsto_one_of_geom_deficit hρ.1.le hρ.2 (fun t => (hadm t).valuation_mem.2)
      (fun t => (one_sub_valuation_le_lyapunovDeficit (traj t)).trans (hgeom_comm t))
  have hlimR : Tendsto (fun t => (traj t).openness) atTop (𝓝 1) :=
    tendsto_one_of_geom_deficit hρ.1.le hρ.2 (fun t => (hadm t).openness_mem.2)
      (fun t => (one_sub_openness_le_lyapunovDeficit (traj t)).trans (hgeom_comm t))
  have hlimH : Tendsto (fun t => (traj t).habit) atTop (𝓝 0) :=
    tendsto_zero_of_geom_bound hρ.1.le hρ.2 (fun t => (hadm t).habit_mem.1)
      (fun t => (habit_le_lyapunovDeficit (traj t)).trans (hgeom_comm t))
  have hlimE : Tendsto (fun t => (traj t).field) atTop (𝓝 1) :=
    tendsto_one_of_geom_deficit hρ.1.le hρ.2 (fun t => (hadm t).field_mem.2)
      (fun t => (one_sub_field_le_lyapunovDeficit (traj t)).trans (hgeom_comm t))
  have hlimC : Tendsto (fun t => (traj t).cue) atTop (𝓝 1) :=
    tendsto_one_of_geom_deficit hρ.1.le hρ.2 (fun t => (hadm t).cue_mem.2)
      (fun t => (one_sub_cue_le_lyapunovDeficit (traj t)).trans (hgeom_comm t))
  have hlimTh : Tendsto (fun t => (traj t).theta) atTop (𝓝 1) :=
    tendsto_one_of_geom_deficit hρ.1.le hρ.2 (fun t => (hadm t).theta_mem.2)
      (fun t => (one_sub_theta_le_lyapunovDeficit (traj t)).trans (hgeom_comm t))
  have hcross : ∃ K : ℕ, ∀ t ≥ K, p.tauCrit < alignmentIndex (traj t) := by
    have hgap : 0 < 1 - p.tauCrit := sub_pos.mpr p.htauCrit.2
    obtain ⟨K, hK⟩ := DDF.Foundations.DiscreteAffineDynamics.pow_eventually_lt hρ.1.le hρ.2 hgap
    refine ⟨K, fun t ht => ?_⟩
    have hL_lt : lyapunovDeficit (traj t) < 1 - p.tauCrit := by
      calc
        lyapunovDeficit (traj t) ≤ ρ ^ t * lyapunovDeficit s₀ := hgeom t
        _ ≤ ρ ^ t * 1 := mul_le_mul_of_nonneg_left (lyapunovDeficit_le_one hs₀) (pow_nonneg hρ.1.le t)
        _ = ρ ^ t := mul_one _
        _ < 1 - p.tauCrit := hK t ht
    have hT : 1 - (traj t).trust ≤ lyapunovDeficit (traj t) :=
      one_sub_trust_le_lyapunovDeficit (traj t)
    have hV : 1 - (traj t).valuation ≤ lyapunovDeficit (traj t) :=
      one_sub_valuation_le_lyapunovDeficit (traj t)
    unfold alignmentIndex
    linarith
  exact ⟨nature_strictly_invariant_across_all_trajectories p sched s₀, hbreak,
    fun t => (hstep t).2, hstrict, hgeom, hlimL, hlimT, hlimV, hlimR, hlimH, hlimE, hlimC, hlimTh,
    hcross⟩

/-- Open healthy basin above threshold `r_hi`: full openness `R = 1`, all healthy coordinates
at least `r_hi`, and defensive habit at most `1 - r_hi`. -/
structure HealthyBasin {ν : Type*} (r_hi : ℝ) (s : FormationTuple ν) : Prop where
  admissible : Admissible s
  openness_eq_one : s.openness = 1
  theta_ge : r_hi ≤ s.theta
  cue_ge : r_hi ≤ s.cue
  trust_ge : r_hi ≤ s.trust
  valuation_ge : r_hi ≤ s.valuation
  habit_le : s.habit ≤ 1 - r_hi
  field_ge : r_hi ≤ s.field

/-- Post-intervention autonomous persistence: once safe-standing intervention restores any
state into `HealthyBasin r_hi` (`p.tauCrit < r_hi < 1`), withdrawing the intervention
completely (`StepInput.benign 1`) preserves `HealthyBasin r_hi`, full openness `R_t = 1`,
and `p.tauCrit < alignmentIndex` forever. -/
theorem healthy_basin_invariant_after_intervention_withdrawal {ν : Type*}
    (p : FormationParams) {r_hi : ℝ} (hr_gt : p.tauCrit < r_hi) (hr_le : r_hi ≤ 1)
    {s₀ : FormationTuple ν} (hs₀ : HealthyBasin r_hi s₀) :
    let traj := trajectory p (fun _ => StepInput.benign 1) s₀
    (∀ t, HealthyBasin r_hi (traj t)) ∧
    (∀ t, (traj t).openness = 1 ∧ p.tauCrit < alignmentIndex (traj t)) := by
  dsimp only
  set u := StepInput.benign 1
  have hstep : ∀ {s : FormationTuple ν}, HealthyBasin r_hi s →
      HealthyBasin r_hi (pipelineStep p u s) := by
    intro s hs
    have hadm' := pipelineStep_admissible p u hs.admissible
    have h1 : stage1_effectiveOpenness s u = 1 := by
      dsimp only [stage1_effectiveOpenness, u, StepInput.benign]
      rw [hs.openness_eq_one, add_zero]
      exact clamp01_eq_one le_rfl
    have h2 : stage2_shockedContext s u = s.cue := by
      dsimp only [stage2_shockedContext, u, StepInput.benign]
      rw [sub_zero, add_zero]
      exact clamp01_eq_self hs.admissible.cue_mem
    have htheta' : r_hi ≤ (pipelineStep p u s).theta := by
      change r_hi ≤ stage3_defensiveFrameShift p s u
      dsimp only [stage3_defensiveFrameShift]
      rw [h2]
      have hflex : r_hi ≤ 1 - s.habit := by linarith [hs.habit_le]
      have htarg : r_hi ≤ (1 - p.wHabit) * s.cue + p.wHabit * (1 - s.habit) :=
        le_convex p.hwHabit.1.le p.hwHabit.2.le hs.cue_ge hflex
      exact le_convex p.alphaMed_pos.le p.alphaMed_lt_one.le hs.theta_ge htarg
    have htrust' : r_hi ≤ (pipelineStep p u s).trust := by
      change r_hi ≤ stage4_trustDrop p s u
      dsimp only [stage4_trustDrop]
      rw [h1, h2, one_mul]
      have htarg : r_hi ≤ (1 - p.wTheta) * s.cue + p.wTheta * stage3_defensiveFrameShift p s u :=
        le_convex p.hwTheta.1.le p.hwTheta.2.le hs.cue_ge htheta'
      exact le_convex p.alphaFast_pos.le p.hFast_lt_one.le hs.trust_ge htarg
    have hval' : r_hi ≤ (pipelineStep p u s).valuation := by
      change r_hi ≤ stage5_valuationDrift p s u
      dsimp only [stage5_valuationDrift]
      exact le_convex p.alphaMed_pos.le p.alphaMed_lt_one.le hs.valuation_ge htrust'
    have halign_gt : p.tauCrit < (stage4_trustDrop p s u + stage5_valuationDrift p s u) / 2 := by
      change p.tauCrit < ((pipelineStep p u s).trust + (pipelineStep p u s).valuation) / 2
      linarith [htrust', hval', hr_gt]
    have hopen' : (pipelineStep p u s).openness = 1 := by
      change stage7_opennessUpdate p s u = 1
      rw [stage7_opennessUpdate_of_gt p s u halign_gt]
      dsimp only [u, StepInput.benign]
      rw [hs.openness_eq_one, add_zero]
      apply clamp01_eq_one
      have hsum : (1 - p.etaOpen) * 1 + p.etaOpen * 1 = 1 := by ring
      linarith
    have hhabit' : (pipelineStep p u s).habit ≤ 1 - r_hi := by
      change stage8_habitConsolidation p s u ≤ 1 - r_hi
      dsimp only [stage8_habitConsolidation]
      exact convex_le p.hSlow_pos.le p.alphaSlow_lt_one.le hs.habit_le
        (by change 1 - (pipelineStep p u s).valuation ≤ 1 - r_hi; linarith [hval'])
    have hfield' : r_hi ≤ (pipelineStep p u s).field := by
      change r_hi ≤ stage9_corporateFieldDegradation p s u
      dsimp only [stage9_corporateFieldDegradation]
      have havg : r_hi ≤ (stage5_valuationDrift p s u + (1 - stage8_habitConsolidation p s u)) / 2 := by
        change r_hi ≤ ((pipelineStep p u s).valuation + (1 - (pipelineStep p u s).habit)) / 2
        linarith [hval', hhabit']
      exact le_convex p.hSlow_pos.le p.alphaSlow_lt_one.le hs.field_ge havg
    have hcue' : r_hi ≤ (pipelineStep p u s).cue := by
      change r_hi ≤ stage10_reinforcedContextCue p s u
      dsimp only [stage10_reinforcedContextCue]
      change r_hi ≤ (1 - p.alphaFast) * s.cue +
        p.alphaFast * (p.wExt * clamp01 ((pipelineStep p u s).openness * 1) +
          (1 - p.wExt) * (pipelineStep p u s).field)
      rw [hopen', one_mul, clamp01_eq_one le_rfl]
      have hmix : r_hi ≤ p.wExt * 1 + (1 - p.wExt) * (pipelineStep p u s).field := by
        rw [add_comm]
        exact le_convex p.hwExt.1.le p.hwExt.2.le hfield' hr_le
      exact le_convex p.alphaFast_pos.le p.hFast_lt_one.le hs.cue_ge hmix
    exact ⟨hadm', hopen', htheta', hcue', htrust', hval', hhabit', hfield'⟩
  let hTrap : DDF.Foundations.CoalitionRigidity.TrapBasin (FormationTuple ν) StepInput :=
    { step := pipelineStep p
      inBasin := {s | HealthyBasin r_hi s}
      internal := {v | v = u}
      closed := by
        intro s hs v hv
        change v = u at hv
        rw [hv]
        exact hstep hs }
  have htraj_eq : ∀ t, hTrap.traj (fun _ => u) s₀ t = trajectory p (fun _ => u) s₀ t := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [DDF.Foundations.CoalitionRigidity.TrapBasin.traj_succ, ih]
      rfl
  have hall : ∀ t, HealthyBasin r_hi (trajectory p (fun _ => u) s₀ t) := by
    intro t
    have hmem := hTrap.trapped_forever (u := fun _ => u) (s₀ := s₀) hs₀ (fun _ => rfl) t
    rwa [htraj_eq] at hmem
  refine ⟨hall, fun t => ⟨(hall t).openness_eq_one, ?_⟩⟩
  dsimp only [alignmentIndex]
  linarith [(hall t).trust_ge, (hall t).valuation_ge, hr_gt]

/-- **Exogenous-Escape Necessity and Healthy-Basin Unreachability From `CorruptBasin`.**
Wired directly onto `DDF.Foundations.CoalitionRigidity.TrapBasin.exists_exogenous_step_of_escape`
and `TrapBasin.cannot_reach_disjoint`:
1. Any trajectory starting in `CorruptBasin R_crit H_crit m_crit` that escapes by time `T`
   must apply at least one exogenous (non-bounded-benign) step `t < T`.
2. Whenever `R_crit < 1`, no all-bounded-benign schedule starting in `CorruptBasin` can ever
   enter `HealthyBasin r_hi`. -/
theorem corruptBasin_escape_requires_exogenous_step {ν : Type*}
    (p : FormationParams) {R_crit H_crit m_crit B : ℝ}
    (hm_le_tau : m_crit ≤ p.tauCrit)
    (hH_high : 1 - H_crit = m_crit) (h_filter : R_crit * B ≤ m_crit)
    {s₀ : FormationTuple ν} (hs₀ : CorruptBasin R_crit H_crit m_crit s₀) :
    (∀ (sched : ℕ → StepInput) (T : ℕ),
      ¬ CorruptBasin R_crit H_crit m_crit (trajectory p sched s₀ T) →
      ∃ t < T, ¬ ∃ c_ext, 0 ≤ c_ext ∧ c_ext ≤ B ∧ sched t = StepInput.benign c_ext) ∧
    (R_crit < 1 → ∀ (r_hi : ℝ) (c_ext : ℕ → ℝ),
      (∀ t, 0 ≤ c_ext t ∧ c_ext t ≤ B) →
      ∀ t, ¬ HealthyBasin r_hi (trajectory p (fun k => StepInput.benign (c_ext k)) s₀ t)) := by
  let trap := corruptTrapBasin (ν := ν) p hm_le_tau hH_high h_filter
  refine ⟨?_, ?_⟩
  · intro sched T hesc
    have hesc' : trap.traj sched s₀ T ∉ trap.inBasin := by
      change ¬ CorruptBasin R_crit H_crit m_crit (trap.traj sched s₀ T)
      dsimp only [trap]
      rw [corruptTrapBasin_traj_eq]
      exact hesc
    exact trap.exists_exogenous_step_of_escape (u := sched) (s₀ := s₀) (T := T) hs₀ hesc'
  · intro hR_lt r_hi c_ext hc t
    have hdisj : Disjoint trap.inBasin {s : FormationTuple ν | HealthyBasin r_hi s} := by
      rw [Set.disjoint_left]
      intro s hcor hhlth
      change CorruptBasin R_crit H_crit m_crit s at hcor
      change HealthyBasin r_hi s at hhlth
      linarith [hcor.openness_le, hhlth.openness_eq_one, hR_lt]
    have hnot := trap.cannot_reach_disjoint
      (u := fun k => StepInput.benign (c_ext k)) (s₀ := s₀) hdisj hs₀
      (fun k => ⟨c_ext k, (hc k).1, (hc k).2, rfl⟩) t
    change ¬ HealthyBasin r_hi (trap.traj (fun k => StepInput.benign (c_ext k)) s₀ t) at hnot
    dsimp only [trap] at hnot
    rwa [corruptTrapBasin_traj_eq] at hnot

/-- Finite-time capture into `HealthyBasin r_hi`: for any `r_hi < 1`, safe-standing
intervention drives any admissible initial state into `HealthyBasin r_hi` in finite time
`K ≥ 1`. Combined with `healthy_basin_invariant_after_intervention_withdrawal` when
`p.tauCrit < r_hi`, autonomous benign dynamics `StepInput.benign 1` then preserves
`HealthyBasin r_hi` indefinitely. -/
theorem safeIntervention_enters_healthyBasin_in_finite_time {ν : Type*}
    (p : FormationParams) {r_hi : ℝ} (hr_lt : r_hi < 1)
    {s₀ : FormationTuple ν} (hs₀ : Admissible s₀) :
    let traj := trajectory p (fun _ => StepInput.safeIntervention 1 1 1) s₀
    ∃ K : ℕ, 1 ≤ K ∧ ∀ t ≥ K, HealthyBasin r_hi (traj t) := by
  dsimp only
  set sched := fun _ : ℕ => StepInput.safeIntervention 1 1 1
  set traj := trajectory p sched s₀
  set ρ := recoveryContractionRate p
  have hρ := recoveryContractionRate_mem p
  obtain ⟨_, hbreak, _, _, hgeom_all, _⟩ :=
    unconditional_gate_intervention_breaks_attractor p (R_crit := 0) (H_crit := 1)
      (m_crit := 0) zero_lt_one hs₀
  obtain ⟨M, hM⟩ := DDF.Foundations.DiscreteAffineDynamics.pow_eventually_lt
    hρ.1.le hρ.2 (sub_pos.mpr hr_lt)
  refine ⟨max 1 M, le_max_left 1 M, fun t ht => ?_⟩
  have ht1 : 1 ≤ t := (le_max_left 1 M).trans ht
  have htM : M ≤ t := (le_max_right 1 M).trans ht
  have hL_le : lyapunovDeficit (traj t) ≤ 1 - r_hi := by
    calc
      lyapunovDeficit (traj t) ≤ ρ ^ t * lyapunovDeficit s₀ := hgeom_all t
      _ ≤ ρ ^ t * 1 := mul_le_mul_of_nonneg_left (lyapunovDeficit_le_one hs₀) (pow_nonneg hρ.1.le t)
      _ = ρ ^ t := mul_one _
      _ ≤ 1 - r_hi := (hM t htM).le
  refine ⟨trajectory_admissible p sched hs₀ t, (hbreak t ht1).1, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · linarith [one_sub_theta_le_lyapunovDeficit (traj t), hL_le]
  · linarith [one_sub_cue_le_lyapunovDeficit (traj t), hL_le]
  · linarith [one_sub_trust_le_lyapunovDeficit (traj t), hL_le]
  · linarith [one_sub_valuation_le_lyapunovDeficit (traj t), hL_le]
  · exact (habit_le_lyapunovDeficit (traj t)).trans hL_le
  · linarith [one_sub_field_le_lyapunovDeficit (traj t), hL_le]

/-! ## Section 8: Cross-Strata Bridges -/

/-! ### Bridge A: Connection to `DDF.MindAndLanguage.EmbodiedHabitAndWillFormation` -/

/-- Coordinate map from defensive habit solidification `H_t ∈ [0, 1]` to the signed habit
bias `b ∈ [-1, 1]` of `EmbodiedHabitAndWillFormation` (`H = 0 ↦ b = 1` virtuous well,
`H = 1 ↦ b = -1` destructive well). -/
def habitToSignedBias {ν : Type*} (s : FormationTuple ν) : ℝ :=
  1 - 2 * s.habit

theorem habitToSignedBias_mem {ν : Type*} {s : FormationTuple ν} (hs : Admissible s) :
    habitToSignedBias s ∈ Icc (-1 : ℝ) 1 := by
  unfold habitToSignedBias
  exact ⟨by linarith [hs.habit_mem.2], by linarith [hs.habit_mem.1]⟩

/-- Exact bridge identity: our quadratic `reversalBarrierEnergy s = 4 * s.habit ^ 2` agrees
identically with the virtuous crossing barrier `crossingBarrier (habitToSignedBias s) .virtuous`
in `DDF.MindAndLanguage.EmbodiedHabitAndWillFormation`. -/
theorem bridge_crossingBarrier_eq_reversalBarrierEnergy {ν : Type*}
    {s : FormationTuple ν} (hs : Admissible s) :
    DDF.MindAndLanguage.EmbodiedHabitAndWillFormation.crossingBarrier
        (habitToSignedBias s) .virtuous =
      reversalBarrierEnergy s := by
  rw [DDF.MindAndLanguage.EmbodiedHabitAndWillFormation.crossingBarrier_eq_of_mem
    (habitToSignedBias_mem hs)]
  dsimp only [DDF.MindAndLanguage.EmbodiedHabitAndWillFormation.barrier, habitToSignedBias,
    reversalBarrierEnergy]
  ring

/-- Exact intertwining of Stage 8 slow habit consolidation with `habituation_update` in
`DDF.MindAndLanguage.EmbodiedHabitAndWillFormation`: at collapsed valuation `V' = 0`, Stage 8
is exactly a destructive habituation step with retention `1 - alphaSlow`; at restored
valuation `V' = 1`, Stage 8 is exactly a virtuous habituation step with retention
`1 - alphaSlow`. -/
theorem bridge_habit_consolidation_intertwines_habituation_update {ν : Type*}
    (p : FormationParams) (s : FormationTuple ν) (u : StepInput) :
    (stage5_valuationDrift p s u = 0 →
      habitToSignedBias (pipelineStep p u s) =
        DDF.MindAndLanguage.EmbodiedHabitAndWillFormation.habituation_update
          (1 - p.alphaSlow) (habitToSignedBias s) .destructive) ∧
    (stage5_valuationDrift p s u = 1 →
      habitToSignedBias (pipelineStep p u s) =
        DDF.MindAndLanguage.EmbodiedHabitAndWillFormation.habituation_update
          (1 - p.alphaSlow) (habitToSignedBias s) .virtuous) := by
  constructor
  · intro hV0
    change 1 - 2 * stage8_habitConsolidation p s u = _
    dsimp only [stage8_habitConsolidation]
    rw [hV0]
    dsimp only [DDF.MindAndLanguage.EmbodiedHabitAndWillFormation.habituation_update,
      DDF.MindAndLanguage.EmbodiedHabitAndWillFormation.Choice.site, habitToSignedBias]
    ring
  · intro hV1
    change 1 - 2 * stage8_habitConsolidation p s u = _
    dsimp only [stage8_habitConsolidation]
    rw [hV1]
    dsimp only [DDF.MindAndLanguage.EmbodiedHabitAndWillFormation.habituation_update,
      DDF.MindAndLanguage.EmbodiedHabitAndWillFormation.Choice.site, habitToSignedBias]
    ring

/-- Inside any corrupt basin with strong defensive habit (`1 / 2 < H_crit`), every trapped
state induces strict destructive `ImpulsePull`, destructive neutral-cue capture
`CapturesCue`, and a virtuous crossing barrier bounded below by `4 * H_crit ^ 2`. -/
theorem bridge_corrupt_basin_captures_destructive_impulse {ν : Type*}
    {R_crit H_crit m_crit : ℝ} (hH : (1 : ℝ) / 2 < H_crit)
    {s : FormationTuple ν} (hs : CorruptBasin R_crit H_crit m_crit s) :
    DDF.MindAndLanguage.EmbodiedHabitAndWillFormation.ImpulsePull
        (habitToSignedBias s) .destructive ∧
    DDF.MindAndLanguage.EmbodiedHabitAndWillFormation.CapturesCue
        (habitToSignedBias s) .destructive ∧
    4 * H_crit ^ 2 ≤
      DDF.MindAndLanguage.EmbodiedHabitAndWillFormation.crossingBarrier
        (habitToSignedBias s) .virtuous := by
  have hneg : habitToSignedBias s < 0 := by
    dsimp only [habitToSignedBias]
    linarith [hs.habit_ge, hH]
  refine ⟨(DDF.MindAndLanguage.EmbodiedHabitAndWillFormation.impulse_iff_bias _).1.mpr hneg,
    DDF.MindAndLanguage.EmbodiedHabitAndWillFormation.capture_of_signed_bias.1 hneg, ?_⟩
  rw [bridge_crossingBarrier_eq_reversalBarrierEnergy hs.admissible]
  dsimp only [reversalBarrierEnergy]
  have hH_nn : 0 ≤ H_crit := by linarith
  have hdiff : 0 ≤ (s.habit - H_crit) * (s.habit + H_crit) :=
    mul_nonneg (by linarith [hs.habit_ge]) (by linarith [hs.habit_ge, hH_nn])
  have hident : 4 * s.habit ^ 2 - 4 * H_crit ^ 2 = 4 * ((s.habit - H_crit) * (s.habit + H_crit)) := by
    ring
  linarith

/-- Along any supercritical broken-formation cascade from `healthyEquilibrium N`, the exact
virtuous crossing barrier of `EmbodiedHabitAndWillFormation` grows strictly at every step:
early intervention at `t = 1` faces strictly lower crossing cost than reversal at every
later post-habit step `t ≥ 2`. -/
theorem bridge_cascade_early_vs_post_habit_crossing_barrier {ν : Type*}
    (p : FormationParams) (h_shame : p.gammaShame ≤ 1 - p.alphaFast) (N : ν)
    (c₀ : ℝ) {σ : ℝ} (hσ_super : criticalShockThreshold p < σ) (hσ_le : σ ≤ 1)
    (c_ext : ℕ → ℝ) :
    let traj := trajectory p (shockThenBenign c₀ σ c_ext) (healthyEquilibrium N)
    StrictMono (fun t =>
      DDF.MindAndLanguage.EmbodiedHabitAndWillFormation.crossingBarrier
        (habitToSignedBias (traj t)) .virtuous) ∧
    ∀ t ≥ 2,
      DDF.MindAndLanguage.EmbodiedHabitAndWillFormation.crossingBarrier
          (habitToSignedBias (traj 1)) .virtuous <
        DDF.MindAndLanguage.EmbodiedHabitAndWillFormation.crossingBarrier
          (habitToSignedBias (traj t)) .virtuous := by
  dsimp only
  set sched := shockThenBenign c₀ σ c_ext
  set traj := trajectory p sched (healthyEquilibrium N)
  obtain ⟨_, _, _, _, _, _, _, _, _, hE_strict⟩ :=
    supercritical_shock_triggers_gate_closure p h_shame N c₀ hσ_super hσ_le c_ext
  have hsm : StrictMono (fun t =>
      DDF.MindAndLanguage.EmbodiedHabitAndWillFormation.crossingBarrier
        (habitToSignedBias (traj t)) .virtuous) := by
    have hEq : (fun t =>
        DDF.MindAndLanguage.EmbodiedHabitAndWillFormation.crossingBarrier
          (habitToSignedBias (traj t)) .virtuous) =
        fun t => reversalBarrierEnergy (traj t) := by
      funext t
      exact bridge_crossingBarrier_eq_reversalBarrierEnergy
        (trajectory_admissible p sched (healthyEquilibrium_admissible N) t)
    rw [hEq]
    exact hE_strict
  exact ⟨hsm, fun t ht => hsm (by omega)⟩

/-! ### Bridge B: Connection to `DDF.CorruptionAndFormation.PrivationAndCorruptionMechanics` -/

/-- The five dynamic relational and formational faculties whose realized service scales
constitutive capacity `N`. -/
inductive FormationFaculty
  | trust | valuation | habitFreedom | openness | communalField
  deriving DecidableEq

/-- Constitutive nature instantiated as nonnegative baseline capacities on the five faculties. -/
abbrev NatureProfile := FormationFaculty → ℝ≥0

/-- Normalized realization fraction in `[0, 1]` of each faculty in state `s`. -/
def facultyRealization {ν : Type*} (s : FormationTuple ν) : FormationFaculty → ℝ
  | .trust => s.trust
  | .valuation => s.valuation
  | .habitFreedom => 1 - s.habit
  | .openness => s.openness
  | .communalField => s.field

theorem facultyRealization_mem {ν : Type*} {s : FormationTuple ν} (hs : Admissible s)
    (f : FormationFaculty) : facultyRealization s f ∈ Icc (0 : ℝ) 1 := by
  cases f with
  | trust => exact hs.trust_mem
  | valuation => exact hs.valuation_mem
  | habitFreedom =>
    dsimp only [facultyRealization]
    exact ⟨by linarith [hs.habit_mem.2], by linarith [hs.habit_mem.1]⟩
  | openness => exact hs.openness_mem
  | communalField => exact hs.field_mem

/-- Projection of an admissible 8-tuple formation state into a
`DDF.CorruptionAndFormation.PrivationAndCorruptionMechanics.System`: constitutive capacities
equal `s.nature`, and realized service scales each capacity by `facultyRealization s f`. -/
def toPrivationSystem (s : FormationTuple NatureProfile) (hs : Admissible s) :
    DDF.CorruptionAndFormation.PrivationAndCorruptionMechanics.System FormationFaculty where
  capacity := s.nature
  service f := s.nature f * NNReal.mk (facultyRealization s f) (facultyRealization_mem hs f).1
  bounded f := by
    rw [← NNReal.coe_le_coe, NNReal.coe_mul, NNReal.coe_mk]
    calc
      (s.nature f : ℝ) * facultyRealization s f ≤ (s.nature f : ℝ) * 1 :=
        mul_le_mul_of_nonneg_left (facultyRealization_mem hs f).2 (s.nature f).coe_nonneg
      _ = (s.nature f : ℝ) := mul_one _

/-- Exact privational damage formula on every faculty:
`damage = capacity * (1 - facultyRealization)`. -/
theorem toPrivationSystem_damage_exact (s : FormationTuple NatureProfile) (hs : Admissible s)
    (f : FormationFaculty) :
    DDF.Reality.GoodPrivationAndSuffering.damage (toPrivationSystem s hs).profile () f =
      (s.nature f : ℝ) * (1 - facultyRealization s f) := by
  rw [DDF.CorruptionAndFormation.PrivationAndCorruptionMechanics.damage_at]
  change (s.nature f : ℝ) -
      ((s.nature f * NNReal.mk (facultyRealization s f) (facultyRealization_mem hs f).1 : ℝ≥0) : ℝ) =
    (s.nature f : ℝ) * (1 - facultyRealization s f)
  rw [NNReal.coe_mul, NNReal.coe_mk]
  ring

/-- Across every trajectory (healthy, damaged, trapped, or recovering), the induced
privation-mechanics `System` retains identically the original constitutive capacity
`s₀.nature`, admits the exact same unique coherent reference `intact s₀.nature`, and
preserves `PrimaryGood` on every positive-capacity faculty. -/
theorem bridge_privation_invariant_reference_across_all_trajectories
    (p : FormationParams) (sched : ℕ → StepInput)
    {s₀ : FormationTuple NatureProfile} (hs₀ : Admissible s₀) (t : ℕ) :
    let st := trajectory p sched s₀ t
    let hst := trajectory_admissible p sched hs₀ t
    let sys := toPrivationSystem st hst
    sys.capacity = s₀.nature ∧
    (∃! w : DDF.CorruptionAndFormation.PrivationAndCorruptionMechanics.System FormationFaculty,
      DDF.CorruptionAndFormation.PrivationAndCorruptionMechanics.GoodDesign w ∧
        w.capacity = sys.capacity) ∧
    (DDF.CorruptionAndFormation.PrivationAndCorruptionMechanics.GoodDesign
        (DDF.CorruptionAndFormation.PrivationAndCorruptionMechanics.intact s₀.nature) ∧
      (DDF.CorruptionAndFormation.PrivationAndCorruptionMechanics.intact s₀.nature).capacity =
        sys.capacity) ∧
    (∀ f, 0 < s₀.nature f →
      DDF.Reality.GoodPrivationAndSuffering.PrimaryGood sys.profile () f) := by
  dsimp only
  have hcap : (toPrivationSystem (trajectory p sched s₀ t)
      (trajectory_admissible p sched hs₀ t)).capacity = s₀.nature :=
    nature_strictly_invariant_across_all_trajectories p sched s₀ t
  refine ⟨hcap,
    DDF.CorruptionAndFormation.PrivationAndCorruptionMechanics.coherent_reference _,
    ⟨fun _ => rfl, hcap.symm⟩, ?_⟩
  intro f hf
  change 0 < (toPrivationSystem (trajectory p sched s₀ t)
      (trajectory_admissible p sched hs₀ t)).capacity f
  rw [hcap]
  exact hf

/-- Every state in `CorruptBasin R_crit H_crit m_crit` (with `R_crit < 1`, `m_crit < 1`,
`1 - H_crit ≤ m_crit`) exhibits strict grounded `Privation` and positive `damage` alongside
intact `PrimaryGood` on every positive-capacity faculty. -/
theorem bridge_corrupt_basin_is_privation_with_intact_nature
    {R_crit H_crit m_crit : ℝ} (hR_lt : R_crit < 1) (hm_lt : m_crit < 1)
    (hH_high : 1 - H_crit ≤ m_crit)
    {s : FormationTuple NatureProfile} (hs : CorruptBasin R_crit H_crit m_crit s)
    (f : FormationFaculty) (hf : 0 < s.nature f) :
    DDF.Reality.GoodPrivationAndSuffering.PrimaryGood
        (toPrivationSystem s hs.admissible).profile () f ∧
    DDF.Reality.GoodPrivationAndSuffering.Privation
        (toPrivationSystem s hs.admissible).profile () f ∧
    0 < DDF.Reality.GoodPrivationAndSuffering.damage
        (toPrivationSystem s hs.admissible).profile () f := by
  have hreal_lt : facultyRealization s f < 1 := by
    cases f with
    | trust => exact lt_of_le_of_lt hs.trust_le hm_lt
    | valuation => exact lt_of_le_of_lt hs.valuation_le hm_lt
    | habitFreedom =>
      dsimp only [facultyRealization]
      linarith [hs.habit_ge, hH_high, hm_lt]
    | openness => exact lt_of_le_of_lt hs.openness_le hR_lt
    | communalField => exact lt_of_le_of_lt hs.field_le hm_lt
  have hdam_pos : 0 < DDF.Reality.GoodPrivationAndSuffering.damage
      (toPrivationSystem s hs.admissible).profile () f := by
    rw [toPrivationSystem_damage_exact]
    exact mul_pos (NNReal.coe_pos.mpr hf) (sub_pos.mpr hreal_lt)
  exact ⟨hf, (DDF.Reality.GoodPrivationAndSuffering.damage_pos_iff_privation _ _ _).1 hdam_pos,
    hdam_pos⟩

/-- Under exogenous safe-standing intervention, privational damage vanishes exponentially to `0`
on every faculty while constitutive capacities remain unchanged. -/
theorem bridge_intervention_drives_privation_damage_to_zero
    (p : FormationParams) {s₀ : FormationTuple NatureProfile} (hs₀ : Admissible s₀)
    (f : FormationFaculty) :
    let sched := fun _ : ℕ => StepInput.safeIntervention 1 1 1
    let traj := trajectory p sched s₀
    Tendsto (fun t => DDF.Reality.GoodPrivationAndSuffering.damage
      (toPrivationSystem (traj t) (trajectory_admissible p sched hs₀ t)).profile () f)
      atTop (𝓝 0) := by
  dsimp only
  set sched := fun _ : ℕ => StepInput.safeIntervention 1 1 1
  set traj := trajectory p sched s₀
  have hρ := recoveryContractionRate_mem p
  obtain ⟨hnat_all, _, _, _, hgeom_all, _⟩ :=
    unconditional_gate_intervention_breaks_attractor p (R_crit := 0) (H_crit := 1)
      (m_crit := 0) zero_lt_one hs₀
  apply tendsto_zero_of_geom_bound hρ.1.le hρ.2 (c := (s₀.nature f : ℝ) * lyapunovDeficit s₀)
  · intro t
    rw [toPrivationSystem_damage_exact]
    exact mul_nonneg ((traj t).nature f).coe_nonneg
      (sub_nonneg.mpr (facultyRealization_mem (trajectory_admissible p sched hs₀ t) f).2)
  · intro t
    rw [toPrivationSystem_damage_exact]
    have hnat : (traj t).nature = s₀.nature := hnat_all t
    rw [hnat]
    have hdef_f : 1 - facultyRealization (traj t) f ≤ lyapunovDeficit (traj t) := by
      cases f with
      | trust => exact one_sub_trust_le_lyapunovDeficit (traj t)
      | valuation => exact one_sub_valuation_le_lyapunovDeficit (traj t)
      | habitFreedom =>
        dsimp only [facultyRealization]
        linarith [habit_le_lyapunovDeficit (traj t)]
      | openness => exact one_sub_openness_le_lyapunovDeficit (traj t)
      | communalField => exact one_sub_field_le_lyapunovDeficit (traj t)
    have hgeom := hgeom_all t
    calc
      (s₀.nature f : ℝ) * (1 - facultyRealization (traj t) f)
          ≤ (s₀.nature f : ℝ) * (recoveryContractionRate p ^ t * lyapunovDeficit s₀) :=
        mul_le_mul_of_nonneg_left (hdef_f.trans hgeom) (s₀.nature f).coe_nonneg
      _ = (s₀.nature f : ℝ) * lyapunovDeficit s₀ * recoveryContractionRate p ^ t := by ring

/-! ## Section 9: Concrete Non-Vacuity Witnesses -/

/-- Canonical parameter witness inhabiting all timescale, threshold, shame-closure, and
corrupt-basin hypotheses simultaneously. -/
def canonicalParams : FormationParams where
  alphaFast := 4 / 5
  alphaMed := 1 / 2
  alphaSlow := 1 / 10
  wHabit := 1 / 4
  wTheta := 1 / 4
  wExt := 1 / 2
  tauCrit := 1 / 2
  gammaShame := 1 / 5
  kappaShame := 1 / 2
  etaOpen := 1 / 2
  hSlow_pos := by norm_num
  hSlow_lt_med := by norm_num
  hMed_lt_fast := by norm_num
  hFast_lt_one := by norm_num
  hwHabit := ⟨by norm_num, by norm_num⟩
  hwTheta := ⟨by norm_num, by norm_num⟩
  hwExt := ⟨by norm_num, by norm_num⟩
  htauCrit := ⟨by norm_num, by norm_num⟩
  hgammaShame := ⟨by norm_num, by norm_num⟩
  hkappaShame_pos := by norm_num
  hetaOpen := ⟨by norm_num, by norm_num⟩

/-- Non-vacuity and sharp phase-boundary witness on `canonicalParams`:
- `shockGain canonicalParams = 81 / 160` and `criticalShockThreshold canonicalParams = 80 / 81 < 1`;
- a subcritical shock `σ = 1 / 2` leaves openness at `1`;
- a supercritical shock `σ = 1` triggers antitone openness decay, strictly rising defensive habit,
  and finite-time sealing to `R_t = 0`. -/
theorem canonical_subcritical_vs_supercritical_witness (c_ext : ℕ → ℝ) :
    let superTraj := trajectory canonicalParams (shockThenBenign 1 1 c_ext) (healthyEquilibrium ())
    shockGain canonicalParams = 81 / 160 ∧
    criticalShockThreshold canonicalParams = 80 / 81 ∧
    (pipelineStep canonicalParams (StepInput.acuteShock 1 (1 / 2))
      (healthyEquilibrium ())).openness = 1 ∧
    Antitone (fun t => (superTraj t).openness) ∧
    StrictMono (fun t => (superTraj t).habit) ∧
    (∃ K : ℕ, ∀ t ≥ K, (superTraj t).openness = 0) := by
  dsimp only
  have hgain : shockGain canonicalParams = 81 / 160 := by
    norm_num [shockGain, canonicalParams]
  have hcrit : criticalShockThreshold canonicalParams = 80 / 81 := by
    norm_num [criticalShockThreshold, shockGain, canonicalParams]
  have hsub := subcritical_shock_keeps_gate_open canonicalParams () (c_ext := 1)
    (σ := 1 / 2) ⟨by norm_num, by norm_num⟩ (by rw [hcrit]; norm_num)
  obtain ⟨_, _, _, _, hantiR, _, _, hfinite, hH_strict, _⟩ :=
    supercritical_shock_triggers_gate_closure canonicalParams
      (by norm_num [canonicalParams]) () 1 (σ := 1) (by rw [hcrit]; norm_num) le_rfl c_ext
  exact ⟨hgain, hcrit, hsub.2, hantiR, hH_strict, hfinite⟩

/-- Non-vacuity witness for corrupt-basin trapping and restoration on `canonicalParams`:
for `R_crit = 1 / 5`, `H_crit = 4 / 5`, `m_crit = 1 / 5`, `B = 1`, `corruptEquilibrium`
lies inside `CorruptBasin`, remains permanently trapped with `R_t = 0` under any benign
broadcast `c_ext t ∈ [0, 1]`, exhibits destructive impulse pull and neutral-cue capture, and
yet escapes on step 1 and converges to `(1, 1, 1, 1, 0, 1, 1)` (`lyapunovDeficit → 0` and
`trust → 1`) under safe-standing intervention without altering constitutive capacities. -/
theorem canonical_corrupt_basin_and_recovery_witness (c_ext : ℕ → ℝ)
    (hc : ∀ t, 0 ≤ c_ext t ∧ c_ext t ≤ 1) :
    let N : NatureProfile := fun _ => 1
    let s₀ := corruptEquilibrium N
    let benignTraj := trajectory canonicalParams (fun k => StepInput.benign (c_ext k)) s₀
    let recTraj := trajectory canonicalParams (fun _ => StepInput.safeIntervention 1 1 1) s₀
    CorruptBasin (1 / 5) (4 / 5) (1 / 5) s₀ ∧
    (∀ t, CorruptBasin (1 / 5) (4 / 5) (1 / 5) (benignTraj t) ∧ (benignTraj t).openness = 0) ∧
    DDF.MindAndLanguage.EmbodiedHabitAndWillFormation.ImpulsePull
      (habitToSignedBias s₀) .destructive ∧
    DDF.MindAndLanguage.EmbodiedHabitAndWillFormation.CapturesCue
      (habitToSignedBias s₀) .destructive ∧
    (∀ t, (recTraj t).nature = N) ∧
    (∀ t ≥ 1, ¬ CorruptBasin (1 / 5) (4 / 5) (1 / 5) (recTraj t)) ∧
    Tendsto (fun t => lyapunovDeficit (recTraj t)) atTop (𝓝 0) ∧
    Tendsto (fun t => (recTraj t).trust) atTop (𝓝 1) := by
  dsimp only
  set N : NatureProfile := fun _ => 1
  set s₀ := corruptEquilibrium N
  have hs₀ : CorruptBasin (1 / 5) (4 / 5) (1 / 5) s₀ :=
    ⟨corruptEquilibrium_admissible N, by norm_num [s₀, corruptEquilibrium],
      by norm_num [s₀, corruptEquilibrium], by norm_num [s₀, corruptEquilibrium],
      by norm_num [s₀, corruptEquilibrium], by norm_num [s₀, corruptEquilibrium],
      by norm_num [s₀, corruptEquilibrium], by norm_num [s₀, corruptEquilibrium]⟩
  have htrap := self_sealing_corrupt_basin_invariant_under_bounded_signals canonicalParams
    (R_crit := 1 / 5) (H_crit := 4 / 5) (m_crit := 1 / 5) (B := 1)
    (by norm_num [canonicalParams]) (by norm_num) (by norm_num) hs₀ c_ext hc
  obtain ⟨himp, hcap, _⟩ := bridge_corrupt_basin_captures_destructive_impulse
    (by norm_num : (1 : ℝ) / 2 < 4 / 5) hs₀
  obtain ⟨hnat, hbreak, _, _, _, hlimL, hlimT, _⟩ :=
    unconditional_gate_intervention_breaks_attractor canonicalParams
      (R_crit := 1 / 5) (H_crit := 4 / 5) (m_crit := 1 / 5) (by norm_num) hs₀.admissible
  refine ⟨hs₀, fun t => ⟨htrap.1 t, ?_⟩, himp, hcap, hnat, fun t ht => (hbreak t ht).2.2,
    hlimL, hlimT⟩
  change (trajectory canonicalParams (fun k => StepInput.benign (c_ext k))
    (corruptEquilibrium N) t).openness = 0
  rw [corruptEquilibrium_absorbing_for_all_benign_signals canonicalParams N c_ext t]
  rfl

/-! ## Constant ordinary input

The upper estimate allows arbitrary closure. It uses less slack on the cue
coordinate because the broadcast enters there first. A positive fraction of
that gain reaches every other coordinate in one pass. -/

def constantRun {ν : Type*} (p : FormationParams) (N : ν) (d : ℝ) :=
  trajectory p (fun _ => StepInput.benign d) (healthyEquilibrium N)

private def cueMargin (p : FormationParams) := p.alphaFast * p.wExt / 2

private structure Ceiling {ν : Type*} (p : FormationParams) (d e : ℝ)
    (s : FormationTuple ν) : Prop where
  theta : s.theta ≤ d + e
  cue : s.cue ≤ d + e - cueMargin p * e
  trust : s.trust ≤ d + e
  val : s.valuation ≤ d + e
  habit : 1 - s.habit ≤ d + e
  field : s.field ≤ d + e

private lemma propagate_margin {w a b m k e : ℝ} (hw : w ∈ Ioo (0 : ℝ) 1)
    (ha : a ≤ m) (hb : b ≤ m - k * e) :
    (1 - w) * a + w * b ≤ m - w * k * e := by
  have h₁ := mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hw.2.le)
  have h₂ := mul_le_mul_of_nonneg_left hb hw.1.le
  linarith

private lemma margin_bounds (p : FormationParams) : cueMargin p ∈ Ioo (0 : ℝ) (1/2) := by
  unfold cueMargin
  constructor
  · exact div_pos (mul_pos p.alphaFast_pos p.hwExt.1) (by norm_num)
  · linarith [(mul_le_of_le_one_right p.alphaFast_pos.le p.hwExt.2.le).trans_lt p.hFast_lt_one]

set_option maxHeartbeats 1600000 in
private theorem ceiling_contraction {ν : Type*} (p : FormationParams) {d : ℝ} (hd : 0 ≤ d) :
    ∃ q ∈ Ioo (0 : ℝ) 1, ∀ e : ℝ, 0 ≤ e → ∀ s : FormationTuple ν, Admissible s →
      Ceiling p d e s → Ceiling p d (q * e) (pipelineStep p (StepInput.benign d) s) := by
  let g := cueMargin p
  let b := (1 - p.wHabit) * g
  let θ := p.alphaMed * b
  let t := p.alphaFast * θ
  let v := p.alphaMed * t
  let h := p.alphaSlow * v
  let f := p.alphaSlow * h
  have small (x y : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) (hy : 0 < y) :
      0 < x * y ∧ x * y ≤ y := ⟨mul_pos hx.1 hy, mul_le_of_le_one_left hy.le hx.2.le⟩
  have wm : p.alphaMed ∈ Ioo (0 : ℝ) 1 := ⟨p.alphaMed_pos, p.alphaMed_lt_one⟩
  have ws : p.alphaSlow ∈ Ioo (0 : ℝ) 1 := ⟨p.hSlow_pos, p.alphaSlow_lt_one⟩
  have wf : p.alphaFast ∈ Ioo (0 : ℝ) 1 := ⟨p.alphaFast_pos, p.hFast_lt_one⟩
  have wh : 1 - p.wHabit ∈ Ioo (0 : ℝ) 1 :=
    ⟨sub_pos.mpr p.hwHabit.2, sub_lt_self _ p.hwHabit.1⟩
  have hg : g ∈ Ioo (0 : ℝ) (1/2) := margin_bounds p
  have hb : 0 < b ∧ b ≤ g := small _ _ wh hg.1
  have hθ : 0 < θ ∧ θ ≤ b := small _ _ wm hb.1
  have ht : 0 < t ∧ t ≤ θ := small _ _ wf hθ.1
  have hv : 0 < v ∧ v ≤ t := small _ _ wm ht.1
  have hh : 0 < h ∧ h ≤ v := small _ _ ws hv.1
  have hf : 0 < f ∧ f ≤ h := small _ _ ws hh.1
  have hfg := hf.2.trans (hh.2.trans (hv.2.trans (ht.2.trans (hθ.2.trans hb.2))))
  refine ⟨1 - f, ⟨by linarith only [hfg, hg.2], sub_lt_self _ hf.1⟩, ?_⟩
  intro e he s hs hbox
  let m := d + e
  let u := StepInput.benign d
  let z := pipelineStep p u s
  have hz : Admissible z := pipelineStep_admissible p u hs
  have weaken {x i j : ℝ} (hx : x ≤ m - i * e) (hij : j ≤ i) : x ≤ m - j * e :=
    hx.trans (sub_le_sub_left (mul_le_mul_of_nonneg_right hij he) _)
  have plain {x i : ℝ} (hx : x ≤ m - i * e) (hi : 0 < i) : x ≤ m :=
    hx.trans (sub_le_self _ (mul_nonneg hi.le he))
  have hc : stage2_shockedContext s u ≤ m - g * e := by
    simpa only [stage2_shockedContext, u, StepInput.benign, sub_zero, add_zero,
      clamp01_eq_self hs.cue_mem] using hbox.cue
  have hθ' : z.theta ≤ m - θ * e := by
    have hmix := propagate_margin wh hbox.habit hc
    rw [sub_sub_cancel, add_comm] at hmix
    exact propagate_margin wm hbox.theta hmix
  have ht' : z.trust ≤ m - t * e := by
    have mix := convex_le p.hwTheta.1.le p.hwTheta.2.le (weaken hc (hθ.2.trans hb.2)) hθ'
    have nn := le_convex p.hwTheta.1.le p.hwTheta.2.le
      (show 0 ≤ stage2_shockedContext s u from clamp01_nonneg _) hz.theta_mem.1
    exact propagate_margin wf hbox.trust
      ((mul_le_of_le_one_left nn (show stage1_effectiveOpenness s u ≤ 1 from clamp01_le_one _)).trans mix)
  have hv' : z.valuation ≤ m - v * e := propagate_margin wm hbox.val ht'
  have hh' : 1 - z.habit ≤ m - h * e := by
    have hrelax := propagate_margin ws hbox.habit hv'
    change 1 - ((1 - p.alphaSlow) * s.habit + p.alphaSlow * (1 - z.valuation)) ≤ _
    change _ ≤ m - p.alphaSlow * v * e
    linarith only [hrelax]
  have hf' : z.field ≤ m - f * e := by
    have havg : (z.valuation + (1 - z.habit)) / 2 ≤ m - h * e := by
      linarith only [weaken hv' hh.2, hh']
    exact propagate_margin ws hbox.field havg
  have hcue : z.cue ≤ m - 2 * g * e := by
    have hext : clamp01 (z.openness * d) ≤ d :=
      clamp01_le_of_le hd (mul_le_of_le_one_left hd hz.openness_mem.2)
    have hmix : p.wExt * clamp01 (z.openness * d) + (1 - p.wExt) * z.field ≤
        m - p.wExt * e := by
      have h₁ := mul_le_mul_of_nonneg_left hext p.hwExt.1.le
      have h₂ := mul_le_mul_of_nonneg_left (plain hf' hf.1) (sub_nonneg.mpr p.hwExt.2.le)
      dsimp only [m] at *
      linarith only [h₁, h₂]
    have hrelax := propagate_margin wf
      (show s.cue ≤ m from plain hbox.cue hg.1) hmix
    rw [show 2 * g = p.alphaFast * p.wExt by unfold g cueMargin; ring]
    exact hrelax
  have hbnd : d + (1 - f) * e = m - f * e := by unfold m; ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [hbnd]
  · exact weaken hθ' (hf.2.trans (hh.2.trans (hv.2.trans ht.2)))
  · change z.cue ≤ m - f * e - g * ((1 - f) * e)
    linarith only [hcue, mul_le_mul_of_nonneg_right hfg he, mul_nonneg (mul_nonneg hg.1.le hf.1.le) he]
  · exact weaken ht' (hf.2.trans (hh.2.trans hv.2))
  · exact weaken hv' (hf.2.trans hh.2)
  · exact weaken hh' hf.2
  · exact hf'

private theorem constant_upper {ν : Type*} (p : FormationParams) (N : ν)
    {d : ℝ} (hd : 0 ≤ d) :
    ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧ ∀ n, Ceiling p d (e n) (constantRun p N d n) := by
  obtain ⟨q, hq, hstep⟩ := ceiling_contraction (ν := ν) p hd
  refine ⟨fun n => q ^ n * 2, ?_, ?_⟩
  · simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq.1.le hq.2).mul_const 2
  intro n
  induction n with
  | zero =>
    constructor <;> simp only [constantRun, trajectory, healthyEquilibrium, pow_zero, one_mul] <;>
      linarith [(margin_bounds p).2]
  | succ n ih =>
    dsimp only
    rw [pow_succ', mul_assoc]
    exact hstep _ (mul_nonneg (pow_nonneg hq.1.le _) (by norm_num)) _
      (trajectory_admissible _ _ (healthyEquilibrium_admissible N) n) ih

private structure OpenFloor {ν : Type*} (p : FormationParams) (d : ℝ) (s : FormationTuple ν) :
    Prop where
  theta : d ≤ s.theta
  cue : d ≤ s.cue
  trust : d ≤ s.trust
  val : d ≤ s.valuation
  habit : d ≤ 1 - s.habit
  field : d ≤ s.field
  gate : s.openness = 1
  strict : p.tauCrit < alignmentIndex s
  strictTrust : p.tauCrit < s.trust

private theorem held_open {ν : Type*} (p : FormationParams) (N : ν)
    {d : ℝ} (hd : d ∈ Icc (0 : ℝ) 1) (h : p.tauCrit ≤ d) (n : ℕ) :
    OpenFloor p d (constantRun p N d n) := by
  induction n with
  | zero =>
    constructor <;> simp only [constantRun, trajectory, healthyEquilibrium, alignmentIndex] <;>
      linarith [hd.2, p.htauCrit.2]
  | succ n ih =>
    let s := constantRun p N d n
    let u := StepInput.benign d
    let z := pipelineStep p u s
    change OpenFloor p d z
    have hs : Admissible s := trajectory_admissible _ _ (healthyEquilibrium_admissible N) n
    have he : stage1_effectiveOpenness s u = 1 := by
      have hgate : s.openness = 1 := ih.gate
      simp only [stage1_effectiveOpenness, u, StepInput.benign, add_zero,
        hgate, clamp01_eq_one le_rfl]
    have hc : d ≤ stage2_shockedContext s u := by
      simp only [stage2_shockedContext, u, StepInput.benign, sub_zero, add_zero,
        clamp01_eq_self hs.cue_mem]
      exact ih.cue
    have hθ : d ≤ z.theta := le_convex p.alphaMed_pos.le p.alphaMed_lt_one.le ih.theta
      (le_convex p.hwHabit.1.le p.hwHabit.2.le hc ih.habit)
    let y := (1 - p.wTheta) * stage2_shockedContext s u + p.wTheta * z.theta
    have hy : d ≤ y := le_convex p.hwTheta.1.le p.hwTheta.2.le hc hθ
    have ht : z.trust = (1 - p.alphaFast) * s.trust + p.alphaFast * y := by
      change (1 - p.alphaFast) * s.trust + p.alphaFast * (stage1_effectiveOpenness s u * y) = _
      rw [he, one_mul]
    have htd : d ≤ z.trust := by
      rw [ht]
      exact le_convex p.alphaFast_pos.le p.hFast_lt_one.le ih.trust hy
    have hts : p.tauCrit < z.trust := by
      have hst : p.tauCrit < s.trust := ih.strictTrust
      rw [ht]
      linarith only [mul_pos (sub_pos.mpr p.hFast_lt_one) (sub_pos.mpr hst),
        mul_le_mul_of_nonneg_left (h.trans hy) p.alphaFast_pos.le]
    have hv : d ≤ z.valuation := le_convex p.alphaMed_pos.le p.alphaMed_lt_one.le ih.val htd
    have ha : p.tauCrit < alignmentIndex z := by
      unfold alignmentIndex
      linarith
    have hr : z.openness = 1 := by
      change stage7_opennessUpdate p s u = 1
      rw [stage7_opennessUpdate_of_gt p s u ha, show s.openness = 1 from ih.gate]
      exact clamp01_eq_one (by simp [u, StepInput.benign])
    have hh : d ≤ 1 - z.habit := by
      change d ≤ 1 - ((1 - p.alphaSlow) * s.habit + p.alphaSlow * (1 - z.valuation))
      have hh₀ : d ≤ 1 - s.habit := ih.habit
      calc
        d ≤ (1 - p.alphaSlow) * (1 - s.habit) + p.alphaSlow * z.valuation :=
          le_convex p.hSlow_pos.le p.alphaSlow_lt_one.le hh₀ hv
        _ = _ := by ring
    have hf : d ≤ z.field :=
      le_convex p.hSlow_pos.le p.alphaSlow_lt_one.le ih.field
        (show d ≤ (z.valuation + (1 - z.habit)) / 2 by linarith)
    have hmix := le_convex p.hwExt.1.le p.hwExt.2.le hf (le_refl d)
    refine ⟨hθ, ?_, htd, hv, hh, hf, hr, ha, hts⟩
    change d ≤ (1 - p.alphaFast) * s.cue +
      p.alphaFast * (p.wExt * clamp01 (z.openness * d) + (1 - p.wExt) * z.field)
    rw [hr, one_mul, clamp01_eq_self hd, add_comm (p.wExt * d)]
    exact le_convex p.alphaFast_pos.le p.hFast_lt_one.le ih.cue hmix

/-- The constant cue dichotomy is valid for every admissible set of rates.
Below threshold, even a maximally open gate cannot sustain alignment. -/
theorem constant_cue_phase_classification {ν : Type*} (p : FormationParams) (N : ν)
    {d : ℝ} (hd : d ∈ Icc (0 : ℝ) 1) :
    (p.tauCrit ≤ d → ∀ n, (constantRun p N d n).openness = 1) ∧
    (d < p.tauCrit → ∃ K : ℕ, ∀ n ≥ K, (constantRun p N d n).openness = 0) := by
  refine ⟨fun h n => (held_open p N hd h n).gate, ?_⟩
  intro hlo
  let s := constantRun p N d
  let ε := (p.tauCrit - d) / 2
  have hε : 0 < ε := by unfold ε; linarith
  obtain ⟨e, he, hu⟩ := constant_upper p N hd.1
  obtain ⟨T, hT⟩ := eventually_atTop.1 (he.eventually (gt_mem_nhds hε))
  have hadm (n : ℕ) : Admissible (s n) :=
    trajectory_admissible p _ (healthyEquilibrium_admissible N) n
  have hdrop (k : ℕ) : (s (T + (k + 1))).openness ≤
      max 0 ((s (T + k)).openness - p.kappaShame * ε) := by
    let n := T + k
    have hδ : e (n + 1) < ε := hT _ (by unfold n; omega)
    have hA : alignmentIndex (s (n + 1)) ≤ p.tauCrit - ε := by
      change ((constantRun p N d (n + 1)).trust + (constantRun p N d (n + 1)).valuation) / 2 ≤ _
      unfold ε at *
      linarith only [hδ, (hu (n + 1)).trust, (hu (n + 1)).val]
    change stage7_opennessUpdate p (s n) (StepInput.benign d) ≤ _
    rw [stage7_opennessUpdate_of_le p (s n) (StepInput.benign d) (hA.trans (sub_le_self _ hε.le))]
    change clamp01 (clamp01 (p.gammaShame * (s n).openness -
      p.kappaShame * (p.tauCrit - alignmentIndex (s (n + 1)))) + 0) ≤ _
    rw [add_zero, clamp01_eq_self (clamp01_mem _)]
    apply clamp01_le_of_le (le_max_left _ _)
    refine le_trans ?_ (le_max_right _ _)
    exact sub_le_sub (mul_le_of_le_one_left (hadm n).openness_mem.1 p.hgammaShame.2.le)
      (mul_le_mul_of_nonneg_left (by linarith only [hA]) p.hkappaShame_pos.le)
  obtain ⟨K, hK⟩ := finite_hitting_zero_of_step_drop
    (r := fun k => (s (T + k)).openness) (mul_pos p.hkappaShame_pos hε)
    (fun k => (hadm _).openness_mem.1) hdrop
  refine ⟨T + K, fun n hn => ?_⟩
  have h := hK (n - T) (by omega)
  rwa [Nat.add_sub_of_le (by omega : T ≤ n)] at h

def thresholdState {ν : Type*} (p : FormationParams) (N : ν) : FormationTuple ν :=
  ⟨N, p.tauCrit, p.tauCrit, p.tauCrit, p.tauCrit, 1 - p.tauCrit, 1, p.tauCrit⟩

/-- Each finite state lies strictly above the switching surface. At its
coordinatewise limit the weak inequality switches on contraction. -/
theorem threshold_limit_need_not_be_fixed_point {ν : Type*} (p : FormationParams) (N : ν) :
    let s := constantRun p N p.tauCrit
    let z := thresholdState p N
    (∀ n, (s n).openness = 1 ∧ p.tauCrit < alignmentIndex (s n)) ∧
    Tendsto (fun n => alignmentIndex (s n)) atTop (𝓝 p.tauCrit) ∧
    Tendsto (fun n => (s n).theta) atTop (𝓝 z.theta) ∧
    Tendsto (fun n => (s n).cue) atTop (𝓝 z.cue) ∧
    Tendsto (fun n => (s n).trust) atTop (𝓝 z.trust) ∧
    Tendsto (fun n => (s n).valuation) atTop (𝓝 z.valuation) ∧
    Tendsto (fun n => (s n).habit) atTop (𝓝 z.habit) ∧
    Tendsto (fun n => (s n).field) atTop (𝓝 z.field) ∧
    alignmentIndex z = p.tauCrit ∧
    (pipelineStep p (StepInput.benign p.tauCrit) z).openness = p.gammaShame ∧
    pipelineStep p (StepInput.benign p.tauCrit) z ≠ z := by
  intro s z
  let u := StepInput.benign p.tauCrit
  have hd : p.tauCrit ∈ Icc (0 : ℝ) 1 := ⟨p.htauCrit.1.le, p.htauCrit.2.le⟩
  have hl (n : ℕ) : OpenFloor p p.tauCrit (s n) := held_open p N hd le_rfl n
  obtain ⟨e, he, hu⟩ := constant_upper p N hd.1
  have squeeze (x : ℕ → ℝ) (h₁ : ∀ n, p.tauCrit ≤ x n)
      (h₂ : ∀ n, x n ≤ p.tauCrit + e n) : Tendsto x atTop (𝓝 p.tauCrit) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using he.const_add p.tauCrit) h₁ h₂
  have hθ : stage3_defensiveFrameShift p z u = p.tauCrit := by
    simp only [stage3_defensiveFrameShift, stage2_shockedContext, z, thresholdState, u,
      StepInput.benign, sub_zero, add_zero, clamp01_eq_self hd]
    ring
  have ht : stage4_trustDrop p z u = p.tauCrit := by
    unfold stage4_trustDrop
    rw [hθ]
    simp only [stage1_effectiveOpenness, stage2_shockedContext, z, thresholdState, u,
      StepInput.benign, sub_zero, add_zero, clamp01_eq_self hd, clamp01_eq_one le_rfl]
    ring
  have hv : stage5_valuationDrift p z u = p.tauCrit := by
    unfold stage5_valuationDrift
    rw [ht]
    change (1 - p.alphaMed) * p.tauCrit + p.alphaMed * p.tauCrit = _
    ring
  have hr : (pipelineStep p u z).openness = p.gammaShame := by
    have hg : p.gammaShame ∈ Icc (0 : ℝ) 1 := ⟨p.hgammaShame.1.le, p.hgammaShame.2.le⟩
    change stage7_opennessUpdate p z u = _
    rw [stage7_opennessUpdate_of_le _ _ _ (by rw [ht, hv]; linarith), ht, hv]
    rw [show (p.tauCrit + p.tauCrit) / 2 = p.tauCrit by ring]
    simp [z, thresholdState, u, StepInput.benign, clamp01_eq_self hg]
  refine ⟨fun n => ⟨(hl n).gate, (hl n).strict⟩, ?_,
    squeeze _ (fun n => (hl n).theta) (fun n => (hu n).theta), ?_,
    squeeze _ (fun n => (hl n).trust) (fun n => (hu n).trust),
    squeeze _ (fun n => (hl n).val) (fun n => (hu n).val), ?_,
    squeeze _ (fun n => (hl n).field) (fun n => (hu n).field),
    by simp only [alignmentIndex, z, thresholdState]; ring, hr, ?_⟩
  · apply squeeze _ (fun n => (hl n).strict.le)
    intro n
    unfold alignmentIndex
    dsimp only [s]
    linarith only [(hu n).trust, (hu n).val]
  · apply squeeze _ (fun n => (hl n).cue)
    intro n
    have hnn : 0 ≤ e n := by
      have hlo : p.tauCrit ≤ (constantRun p N p.tauCrit n).theta := (hl n).theta
      linarith only [hlo, (hu n).theta]
    exact (hu n).cue.trans (sub_le_self _ (mul_nonneg (margin_bounds p).1.le hnn))
  · have hflex := squeeze (fun n => 1 - (s n).habit) (fun n => (hl n).habit)
      (fun n => (hu n).habit)
    simpa only [sub_sub_cancel, z, thresholdState] using hflex.const_sub 1
  · intro hfix
    have heq := congrArg FormationTuple.openness hfix
    exact p.hgammaShame.2.ne (hr.symm.trans heq)

/-! ## Canonical finite-time witnesses

A rational evaluation of the actual ten-stage transition lets the kernel
check the 30 steps without expanding a tree of real expressions. -/

private structure TraceState where
  θ : ℚ
  c : ℚ
  t : ℚ
  v : ℚ
  h : ℚ
  r : ℚ
  e : ℚ

private def TraceState.realize {ν : Type*} (s : TraceState) (N : ν) : FormationTuple ν :=
  ⟨N, s.θ, s.c, s.t, s.v, s.h, s.r, s.e⟩

private def zeroStep (s : TraceState) : TraceState :=
  let c := min 1 (max 0 s.c)
  let θ := (1 - 1/2) * s.θ + 1/2 * ((1 - 1/4) * c + 1/4 * (1 - s.h))
  let t := (1 - 4/5) * s.t + 4/5 * (min 1 (max 0 s.r) * ((1 - 1/4) * c + 1/4 * θ))
  let v := (1 - 1/2) * s.v + 1/2 * t
  let a := (t + v) / 2
  let r := min 1 (max 0 (if a ≤ 1/2 then min 1 (max 0 (1/5 * s.r - 1/2 * (1/2 - a)))
    else (1 - 1/2) * s.r + 1/2 * 1))
  let h := (1 - 1/10) * s.h + 1/10 * (1 - v)
  let e := (1 - 1/10) * s.e + 1/10 * ((v + (1 - h)) / 2)
  ⟨θ, (1 - 4/5) * s.c + 4/5 * ((1 - 1/2) * e), t, v, h, r, e⟩

private def zeroTrace : ℕ → TraceState
  | 0 => ⟨1, 1, 1, 1, 0, 1, 1⟩
  | n + 1 => zeroStep (zeroTrace n)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem trace_certificate :
    (zeroTrace 7).r = 1 ∧ (zeroTrace 8).r < 1 ∧ (zeroTrace 9).r = 0 ∧
    (zeroTrace 30).r ≤ 1/5 ∧ 4/5 ≤ (zeroTrace 30).h ∧ (zeroTrace 30).t ≤ 1/5 ∧
    (zeroTrace 30).v ≤ 1/5 ∧ (zeroTrace 30).θ ≤ 1/5 ∧ (zeroTrace 30).e ≤ 1/5 ∧
    (zeroTrace 30).c ≤ 1/5 := by decide +kernel

set_option maxHeartbeats 1000000 in
private theorem zeroStep_realize {ν : Type*} (s : TraceState) (N : ν) :
    (zeroStep s).realize N = pipelineStep canonicalParams (StepInput.benign 0) (s.realize N) := by
  have gate (a x y : ℚ) :
      ((↑(if a ≤ 1/2 then x else y)) : ℝ) = if (a : ℝ) ≤ 1/2 then (x : ℝ) else y := by
    have h : a ≤ 1/2 ↔ (a : ℝ) ≤ 1/2 := by
      simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using (Rat.cast_le (K := ℝ) (p := a) (q := 1/2)).symm
    by_cases hq : a ≤ 1/2
    · rw [ite_eq_left hq, ite_eq_left (h.mp hq)]
    · rw [ite_eq_right hq, ite_eq_right (mt h.mpr hq)]
  simp [zeroStep, TraceState.realize, pipelineStep, canonicalParams, StepInput.benign,
    stage10_reinforcedContextCue, stage9_corporateFieldDegradation, stage8_habitConsolidation,
    stage7_opennessUpdate, stage5_valuationDrift, stage4_trustDrop, stage3_defensiveFrameShift,
    stage2_shockedContext, stage1_effectiveOpenness, clamp01,
    DDF.Foundations.DiscreteAffineDynamics.clamp01, gate, -one_div]

private theorem zeroTrace_realize {ν : Type*} (N : ν) (n : ℕ) :
    trajectory canonicalParams (fun _ => StepInput.benign 0) (healthyEquilibrium N) n =
      (zeroTrace n).realize N := by
  induction n with
  | zero => simp [trajectory, zeroTrace, TraceState.realize, healthyEquilibrium]
  | succ n ih => rw [trajectory, ih, zeroTrace, zeroStep_realize]

theorem canonical_zero_cue_without_shock_enters_corrupt_basin {ν : Type*} (N : ν) :
    let s := trajectory canonicalParams (fun _ => StepInput.benign 0) (healthyEquilibrium N)
    (s 7).openness = 1 ∧ (s 8).openness < 1 ∧ (s 9).openness = 0 ∧
      CorruptBasin (1/5) (4/5) (1/5) (s 30) := by
  dsimp only
  obtain ⟨h7, h8, h9, hr, hh, ht, hv, hθ, he, hc⟩ := trace_certificate
  refine ⟨?_, ?_, ?_, ⟨trajectory_admissible _ _ (healthyEquilibrium_admissible N) 30,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  all_goals rw [zeroTrace_realize]; simp only [TraceState.realize]
  · exact_mod_cast h7
  · exact_mod_cast h8
  · exact_mod_cast h9
  · simpa using (Rat.cast_le (K := ℝ)).mpr hr
  · simpa using (Rat.cast_le (K := ℝ)).mpr hh
  · simpa using (Rat.cast_le (K := ℝ)).mpr ht
  · simpa using (Rat.cast_le (K := ℝ)).mpr hv
  · simpa using (Rat.cast_le (K := ℝ)).mpr hθ
  · simpa using (Rat.cast_le (K := ℝ)).mpr he
  · simpa using (Rat.cast_le (K := ℝ)).mpr hc

/-- At equality the closed branch already fires. The second gate reads only
the previous state, so even an arbitrary continuation cue cannot avert closure. -/
theorem canonical_critical_shock_seals_by_second_step {ν : Type*} (N : ν)
    (c₀ : ℝ) (c : ℕ → ℝ) :
    let s := trajectory canonicalParams (shockThenBenign c₀ (80/81) c) (healthyEquilibrium N)
    criticalShockThreshold canonicalParams = 80/81 ∧
    (s 1).openness = 1/5 ∧ (s 2).openness = 0 := by
  let u := StepInput.acuteShock c₀ (80/81)
  let a := pipelineStep canonicalParams u (healthyEquilibrium N)
  let v := StepInput.benign (c 0)
  have ha : Admissible a := pipelineStep_admissible _ _ (healthyEquilibrium_admissible N)
  have hb := pipelineStep_admissible canonicalParams v ha
  have h1 : a.openness = 1/5 := by
    change stage7_opennessUpdate canonicalParams (healthyEquilibrium N) u = _
    norm_num [u, stage7_opennessUpdate, stage5_valuationDrift, stage4_trustDrop,
      stage3_defensiveFrameShift, stage2_shockedContext, stage1_effectiveOpenness,
      StepInput.acuteShock, healthyEquilibrium, canonicalParams, clamp01,
      DDF.Foundations.DiscreteAffineDynamics.clamp01, min_def, max_def]
  obtain ⟨_, _, ht, hv, _, _⟩ := healthy_acute_shock_exact_step canonicalParams N
    (c_ext := c₀) (σ := 80/81) ⟨by norm_num, by norm_num⟩
  change a.trust = _ at ht
  change a.valuation = 1 - canonicalParams.alphaMed * (1 - a.trust) at hv
  norm_num [canonicalParams, ht] at hv
  norm_num [canonicalParams] at ht
  have hθ : stage3_defensiveFrameShift canonicalParams a v ≤ 1 := hb.theta_mem.2
  have hR : stage1_effectiveOpenness a v = 1/5 := by
    simpa [stage1_effectiveOpenness, v, StepInput.benign, h1] using
      (clamp01_eq_self (x := 1/5) ⟨by norm_num, by norm_num⟩)
  have hC : stage2_shockedContext a v ≤ 1 := clamp01_le_one _
  let t := stage4_trustDrop canonicalParams a v
  have ht' : t ≤ 17/75 := by
    change (1 - (4:ℝ)/5) * a.trust + 4/5 * (stage1_effectiveOpenness a v *
      ((1 - 1/4) * stage2_shockedContext a v + 1/4 * stage3_defensiveFrameShift canonicalParams a v)) ≤ _
    rw [ht, hR]
    linarith
  have halign : (t + stage5_valuationDrift canonicalParams a v) / 2 ≤ 21/50 := by
    change (t + ((1 - 1/2) * a.valuation + 1/2 * t)) / 2 ≤ _
    linarith
  refine ⟨by norm_num [criticalShockThreshold, shockGain, canonicalParams], h1, ?_⟩
  change stage7_opennessUpdate canonicalParams a v = 0
  rw [stage7_opennessUpdate_of_le _ _ _ (halign.trans (by norm_num [canonicalParams]))]
  change clamp01 (clamp01 (1/5 * a.openness - 1/2 * (1/2 -
    (t + stage5_valuationDrift canonicalParams a v) / 2)) + 0) = 0
  rw [h1, clamp01_eq_zero ((by linarith only [halign]) :
    1/5 * (1/5) - 1/2 * (1/2 - (t + stage5_valuationDrift canonicalParams a v) / 2) ≤ 0)]
  exact clamp01_eq_zero (by norm_num)

end

end DDF.FrontierDiscovery.BrokenFormationPipelineAndSelfSealingAttractor
