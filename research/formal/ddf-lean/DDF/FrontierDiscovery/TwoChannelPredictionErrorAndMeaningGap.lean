import Mathlib.Tactic

/-!
# Two-Channel Deliberative Updating: Prediction Error vs. Meaning-Frame Gap

This module formalizes a two-channel rational updating model for an agent holding
a factual belief `b : ℚ` and an anchor meaning/identity frame `m : ℚ` while
confronting an observation `y : ℚ` inside a bounded cognitive processing capacity
envelope `C > 0`.

## Model Structure

The agent experiences two distinct quadratic pressures:
1. Factual prediction error: `predErr b y := (b - y) ^ 2`, weighted by evidence
   precision `w_e > 0`.
2. Meaning-frame gap: `meaningGap b m := (b - m) ^ 2`, weighted by
   identity-protection weight `w_m ≥ 0`.

Total load is `totalLoad w_e w_m b y m := w_e * predErr b y + w_m * meaningGap b m`,
constrained by the capacity envelope `WithinCapacity w_e w_m C b y m` (`totalLoad ≤ C`).

## Main Results

1. `two_channel_minimizer_exact_bias`:
   By exact completion of the square (`totalLoad_eq_quadratic_plus_minStress`),
   `optimalBelief w_e w_m y m = (w_e * y + w_m * m) / (w_e + w_m)` is the unique
   global minimizer of `totalLoad`. Its exact factual bias is
   `|b* - y| = (w_m / (w_e + w_m)) * |y - m|`. Factual updating recovers `y`
   exactly if and only if `w_m = 0 ∨ y = m`; whenever `w_m > 0` and `y ≠ m`,
   identity defense strictly pulls belief away from `y` toward `m`.
2. `capacity_envelope_forces_frame_revision_or_denial` and
   `escape_routes_sufficiency_and_epistemic_asymmetry`:
   A capacity-feasible belief exists at fixed `(w_e, w_m, C, y, m)` if and only if
   the minimum irreducible stress `minStress w_e w_m y m = (w_e * w_m / (w_e + w_m)) * (y - m) ^ 2`
   satisfies `minStress ≤ C`, equivalently `(y - m) ^ 2 ≤ capacityThreshold w_e w_m C`
   when `w_m > 0`. Above threshold, no belief stays within capacity, so restoring
   feasibility forces at least one of:
   (i) evidence suppression (`w_e' < w_e`) or factual distortion (`y' ≠ y`),
   (ii) meaning-frame revision (`|y - m'| < |y - m|` or `w_m' < w_m`), or
   (iii) capacity expansion (`C < C'`).
   Moreover, evidence suppression (`w_e' < w_e`) and frame-aligned factual
   distortion (`y' = m`, `b' = m`) achieve capacity relief only by strictly
   worsening true factual prediction error, whereas honest frame revision
   drives both true prediction error and meaning-frame gap to zero.
3. `coupled_truth_revision_converges_monotonically` and
   `one_step_co_revision_strict_decrease`:
   Under coupled co-revision where belief equilibrates to `b_n = optimalBelief w_e w_m y m_n`
   (moving toward `y` at each step) and the meaning frame updates partially toward
   belief via `m_{n+1} = (1 - α) * m_n + α * b_n` with `0 < α ≤ 1`, the discrepancy
   contracts linearly at exact rate `ρ = 1 - α * w_e / (w_e + w_m) ∈ (0, 1)`.
   Whenever `w_m > 0` and `y ≠ m`, `predErr`, `meaningGap`, and `totalLoad` all
   decrease strictly at every step, converge geometrically to `0`, and eventually
   enter and stay inside any positive capacity envelope `C > 0`.
4. `orthogonal_breach_box_rejects_linear_offset` and
   `all_four_breach_quadrants_inhabited`:
   Defining the orthogonal rectangular tolerance box
   `WithinOrthogonalBox τ_pe τ_mg b y m := predErr b y ≤ τ_pe ∧ meaningGap b m ≤ τ_mg`
   and its four-quadrant classifier `classifyBreach`, we prove strict separation
   from linear-tradeoff budgets `predErr + meaningGap ≤ τ_pe + τ_mg`. Any state
   breaching `τ_pe` is rejected even at `meaningGap = 0` (and vice versa), while
   rational square density (`exists_rat_sq_between`) constructs explicit
   zero-gap states with error arbitrarily close to `τ_pe + τ_mg` that pass the
   linear sum yet fail the orthogonal box on both axes.
5. `qualifiers_govern_routing_without_altering_truth`:
   On a five-tuple breach profile `(pe, mg, sourceTrust, capacity, agency)` and
   truth predicate `FactHolds y trueVal := y = trueVal`, varying `capacity`,
   `sourceTrust`, and `agency` under any orthogonal breach strictly switches the
   deterministic handling route across `.stabilizeFirst`, `.verifyChannel`,
   `.deferExternal`, and `.reviseModel`, while `FactHolds` and `(pe, mg)` remain
   strictly invariant under all qualifier transformations.
6. `scalar_short_run_relief_prefers_false_resonance_over_truth`:
   Comparing two false-resonance regimes (suppressing evidence precision `w_e' = 0`
   or distorting the internal observation to `y' = m`) against truthful partial
   co-revision (`w_e > 0`, `0 < α < 1`), every strictly increasing scalar cost on
   step-0 subjective pressure strictly prefers false resonance over truthful
   resonance (and no step-0 pressure minimizer can be truthful), whereas long-run
   reality-contact (`predErr → 0`) uniquely selects truthful resonance.

## Explicit Boundary Notes

- Scope of formalization: all quantities live in the ordered field `ℚ` with
  separable quadratic penalties in one scalar coordinate. The proofs establish
  exact algebraic and dynamic consequences of this model; they do not claim
  empirical parameter identification, non-convex multi-modal meaning landscapes,
  stochastic observation noise, or strategic multi-agent signaling.
- Zero identity defense (`w_m = 0`): `optimalBelief` immediately equals `y`, so
  `predErr = 0` and `totalLoad = 0` from step `0` onward (`zero_identity_weight_immediate_truth`).
  Strict step-by-step decrease of `predErr` therefore requires `w_m > 0`.
- Zero discrepancy (`y = m`): both channels vanish identically at `b = y = m` for
  all `w_e > 0`, `w_m ≥ 0`.
- Frozen meaning frame (`α = 0`): no co-revision occurs; belief and frame remain
  permanently locked at positive `predErr` and positive `meaningGap` whenever
  `w_m > 0` and `y ≠ m` (`frozen_frame_stagnates`), demonstrating that `0 < α`
  is necessary for asymptotic convergence.
- Sub-threshold regime (`(y - m) ^ 2 ≤ capacityThreshold w_e w_m C`): a
  capacity-feasible belief exists without altering weights, observation, frame,
  or capacity.
- Qualifier routing and strategy comparison: `selectHandlingRoute` models a
  deterministic priority hierarchy (`capacity`, then `sourceTrust`, then `agency`)
  conditioned on orthogonal breach detection; `ResonanceStrategy` compares two
  stationary false-resonance policies against coupled co-revision on a fixed true
  observation `y`. -/

namespace DDF.FrontierDiscovery.TwoChannelPredictionErrorAndMeaningGap

/-! ## Section 1: Core Definitions -/

/-- Squared factual prediction error between belief `b` and observation `y`. -/
def predErr (b y : ℚ) : ℚ :=
  (b - y) ^ 2

/-- Squared meaning-frame gap between belief `b` and anchor meaning/identity frame `m`. -/
def meaningGap (b m : ℚ) : ℚ :=
  (b - m) ^ 2

/-- Total two-channel cognitive load combining evidence precision `w_e` and
identity-protection weight `w_m`. -/
def totalLoad (w_e w_m b y m : ℚ) : ℚ :=
  w_e * predErr b y + w_m * meaningGap b m

/-- Capacity-envelope feasibility predicate: total load remains within capacity `C`. -/
def WithinCapacity (w_e w_m C b y m : ℚ) : Prop :=
  totalLoad w_e w_m b y m ≤ C

/-- Exact closed-form two-channel equilibrium belief minimizing `totalLoad`. -/
def optimalBelief (w_e w_m y m : ℚ) : ℚ :=
  (w_e * y + w_m * m) / (w_e + w_m)

/-- Minimum irreducible two-channel stress at fixed observation `y` and fixed frame `m`. -/
def minStress (w_e w_m y m : ℚ) : ℚ :=
  (w_e * w_m / (w_e + w_m)) * (y - m) ^ 2

/-- Capacity threshold on `(y - m) ^ 2` above which no belief fits inside capacity `C`. -/
def capacityThreshold (w_e w_m C : ℚ) : ℚ :=
  C * (w_e + w_m) / (w_e * w_m)

/-- Exact per-step linear contraction rate under coupled belief-frame co-revision. -/
def contractionRate (w_e w_m α : ℚ) : ℚ :=
  1 - α * w_e / (w_e + w_m)

/-- One-step partial meaning-frame revision `m' = (1 - α) * m + α * b*` toward
the current two-channel optimal belief `b*`. -/
def revisedFrame (w_e w_m α y m : ℚ) : ℚ :=
  (1 - α) * m + α * optimalBelief w_e w_m y m

/-- Iterated meaning-frame trajectory under coupled truth-seeking co-revision. -/
def coReviseFrame (w_e w_m α y m : ℚ) : ℕ → ℚ
  | 0 => m
  | n + 1 => revisedFrame w_e w_m α y (coReviseFrame w_e w_m α y m n)

/-- Iterated two-channel equilibrium belief trajectory under coupled co-revision. -/
def coReviseBelief (w_e w_m α y m : ℚ) (n : ℕ) : ℚ :=
  optimalBelief w_e w_m y (coReviseFrame w_e w_m α y m n)

/-! ## Section 2: Completing the Square, Exact Minimizer, and Motivated-Denial Bias -/

/-- Exact completion of the square decomposing `totalLoad` into a nonnegative
quadratic deviation from `optimalBelief` plus the irreducible `minStress`. -/
theorem totalLoad_eq_quadratic_plus_minStress
    {w_e w_m : ℚ} (hw_e : 0 < w_e) (hw_m : 0 ≤ w_m) (b y m : ℚ) :
    totalLoad w_e w_m b y m =
      (w_e + w_m) * (b - optimalBelief w_e w_m y m) ^ 2 + minStress w_e w_m y m := by
  have hsum_ne : w_e + w_m ≠ 0 := by linarith
  unfold totalLoad predErr meaningGap optimalBelief minStress
  field_simp [hsum_ne] <;> ring

/-- Evaluating `totalLoad` at `optimalBelief` attains exactly `minStress`. -/
theorem totalLoad_at_optimalBelief
    {w_e w_m : ℚ} (hw_e : 0 < w_e) (hw_m : 0 ≤ w_m) (y m : ℚ) :
    totalLoad w_e w_m (optimalBelief w_e w_m y m) y m = minStress w_e w_m y m := by
  rw [totalLoad_eq_quadratic_plus_minStress hw_e hw_m]
  ring

/-- Signed factual deviation of `optimalBelief` from observed evidence `y`. -/
theorem optimalBelief_sub_evidence
    {w_e w_m : ℚ} (hw_e : 0 < w_e) (hw_m : 0 ≤ w_m) (y m : ℚ) :
    optimalBelief w_e w_m y m - y = -((w_m / (w_e + w_m)) * (y - m)) := by
  have hsum_ne : w_e + w_m ≠ 0 := by linarith
  unfold optimalBelief
  field_simp [hsum_ne] <;> ring

/-- Signed displacement of `optimalBelief` from anchor meaning frame `m`. -/
theorem optimalBelief_sub_frame
    {w_e w_m : ℚ} (hw_e : 0 < w_e) (hw_m : 0 ≤ w_m) (y m : ℚ) :
    optimalBelief w_e w_m y m - m = (w_e / (w_e + w_m)) * (y - m) := by
  have hsum_ne : w_e + w_m ≠ 0 := by linarith
  unfold optimalBelief
  field_simp [hsum_ne] <;> ring

/-- Closed-form equilibrium factual prediction error at `optimalBelief`. -/
theorem predErr_at_optimalBelief
    {w_e w_m : ℚ} (hw_e : 0 < w_e) (hw_m : 0 ≤ w_m) (y m : ℚ) :
    predErr (optimalBelief w_e w_m y m) y = (w_m / (w_e + w_m)) ^ 2 * (y - m) ^ 2 := by
  unfold predErr
  rw [optimalBelief_sub_evidence hw_e hw_m]
  ring

/-- Closed-form equilibrium meaning-frame gap at `optimalBelief`. -/
theorem meaningGap_at_optimalBelief
    {w_e w_m : ℚ} (hw_e : 0 < w_e) (hw_m : 0 ≤ w_m) (y m : ℚ) :
    meaningGap (optimalBelief w_e w_m y m) m = (w_e / (w_e + w_m)) ^ 2 * (y - m) ^ 2 := by
  unfold meaningGap
  rw [optimalBelief_sub_frame hw_e hw_m]
  ring

/-- Exact closed-form two-channel minimizer and motivated-denial bias theorem:
1. `optimalBelief` globally minimizes `totalLoad`.
2. Any belief distinct from `optimalBelief` incurs strictly higher load.
3. Exact factual bias satisfies `|b* - y| = (w_m / (w_e + w_m)) * |y - m|`.
4. Exact factual recovery (`b* = y`) holds if and only if `w_m = 0 ∨ y = m`.
5. Whenever `w_m > 0` and `y ≠ m`, identity defense strictly pulls belief away
   from observed evidence `y` toward anchor frame `m`. -/
theorem two_channel_minimizer_exact_bias
    {w_e w_m : ℚ} (hw_e : 0 < w_e) (hw_m : 0 ≤ w_m) (y m : ℚ) :
    (∀ b : ℚ, totalLoad w_e w_m (optimalBelief w_e w_m y m) y m ≤ totalLoad w_e w_m b y m) ∧
    (∀ b : ℚ, b ≠ optimalBelief w_e w_m y m →
      totalLoad w_e w_m (optimalBelief w_e w_m y m) y m < totalLoad w_e w_m b y m) ∧
    |optimalBelief w_e w_m y m - y| = (w_m / (w_e + w_m)) * |y - m| ∧
    (optimalBelief w_e w_m y m = y ↔ w_m = 0 ∨ y = m) ∧
    (0 < w_m → y ≠ m →
      0 < |optimalBelief w_e w_m y m - y| ∧
      |optimalBelief w_e w_m y m - m| < |y - m|) := by
  have hsum_pos : 0 < w_e + w_m := by linarith
  have hbias : |optimalBelief w_e w_m y m - y| = (w_m / (w_e + w_m)) * |y - m| := by
    rw [optimalBelief_sub_evidence hw_e hw_m, abs_neg, abs_mul,
      abs_of_nonneg (div_nonneg hw_m hsum_pos.le)]
  refine ⟨?_, ?_, hbias, ?_, ?_⟩
  · intro b
    rw [totalLoad_at_optimalBelief hw_e hw_m, totalLoad_eq_quadratic_plus_minStress hw_e hw_m]
    have hquad : 0 ≤ (w_e + w_m) * (b - optimalBelief w_e w_m y m) ^ 2 :=
      mul_nonneg hsum_pos.le (sq_nonneg _)
    linarith
  · intro b hb
    rw [totalLoad_at_optimalBelief hw_e hw_m, totalLoad_eq_quadratic_plus_minStress hw_e hw_m]
    have hdiff : b - optimalBelief w_e w_m y m ≠ 0 := sub_ne_zero.mpr hb
    have hsq : 0 < (b - optimalBelief w_e w_m y m) ^ 2 := sq_pos_iff.mpr hdiff
    have hquad : 0 < (w_e + w_m) * (b - optimalBelief w_e w_m y m) ^ 2 :=
      mul_pos hsum_pos hsq
    linarith
  · constructor
    · intro hEq
      have hzero : (w_m / (w_e + w_m)) * |y - m| = 0 := by
        rw [← hbias, hEq, sub_self, abs_zero]
      rcases mul_eq_zero.mp hzero with hw | hym
      · rcases div_eq_zero_iff.mp hw with hwm | hden
        · exact Or.inl hwm
        · exact False.elim (hsum_pos.ne' hden)
      · exact Or.inr (sub_eq_zero.mp (abs_eq_zero.mp hym))
    · intro h
      have hzero : |optimalBelief w_e w_m y m - y| = 0 := by
        rw [hbias]
        rcases h with hw0 | hym
        · simp [hw0]
        · simp [hym]
      exact sub_eq_zero.mp (abs_eq_zero.mp hzero)
  · intro hwm_pos hne
    have hgap_pos : 0 < |y - m| := abs_pos.mpr (sub_ne_zero.mpr hne)
    have hpull : 0 < |optimalBelief w_e w_m y m - y| := by
      rw [hbias]
      exact mul_pos (div_pos hwm_pos hsum_pos) hgap_pos
    have hframe : |optimalBelief w_e w_m y m - m| = (w_e / (w_e + w_m)) * |y - m| := by
      rw [optimalBelief_sub_frame hw_e hw_m, abs_mul, abs_of_pos (div_pos hw_e hsum_pos)]
    have hfrac_lt : w_e / (w_e + w_m) < 1 := by
      rw [div_lt_one hsum_pos]
      linarith
    have hcloser : |optimalBelief w_e w_m y m - m| < |y - m| := by
      rw [hframe]
      have hmul := mul_lt_mul_of_pos_right hfrac_lt hgap_pos
      linarith
    exact ⟨hpull, hcloser⟩

/-- Directional pull: under positive weights on both channels, `optimalBelief`
lies strictly inside the open interval between `m` and `y`. -/
theorem optimalBelief_strictly_between
    {w_e w_m : ℚ} (hw_e : 0 < w_e) (hw_m : 0 < w_m) (y m : ℚ) :
    (m < y → m < optimalBelief w_e w_m y m ∧ optimalBelief w_e w_m y m < y) ∧
    (y < m → y < optimalBelief w_e w_m y m ∧ optimalBelief w_e w_m y m < m) := by
  have hsum_pos : 0 < w_e + w_m := by linarith
  have hfe : 0 < w_e / (w_e + w_m) := div_pos hw_e hsum_pos
  have hfm : 0 < w_m / (w_e + w_m) := div_pos hw_m hsum_pos
  have he := optimalBelief_sub_evidence hw_e hw_m.le y m
  have hm := optimalBelief_sub_frame hw_e hw_m.le y m
  constructor
  · intro hlt
    have hd : 0 < y - m := sub_pos.mpr hlt
    have h1 : 0 < (w_e / (w_e + w_m)) * (y - m) := mul_pos hfe hd
    have h2 : 0 < (w_m / (w_e + w_m)) * (y - m) := mul_pos hfm hd
    constructor <;> linarith
  · intro hlt
    have hd : 0 < m - y := sub_pos.mpr hlt
    have h1 : 0 < (w_e / (w_e + w_m)) * (m - y) := mul_pos hfe hd
    have h2 : 0 < (w_m / (w_e + w_m)) * (m - y) := mul_pos hfm hd
    have h1' : (w_e / (w_e + w_m)) * (y - m) = -((w_e / (w_e + w_m)) * (m - y)) := by ring
    have h2' : (w_m / (w_e + w_m)) * (y - m) = -((w_m / (w_e + w_m)) * (m - y)) := by ring
    constructor <;> linarith

/-- Strictly stronger identity-protection weight produces strictly larger
motivated-denial bias whenever evidence conflicts with the meaning frame. -/
theorem motivated_denial_bias_monotone_in_identity_weight
    {w_e w_m₁ w_m₂ : ℚ} (hw_e : 0 < w_e) (hw_m₁ : 0 ≤ w_m₁) (hlt : w_m₁ < w_m₂)
    {y m : ℚ} (hne : y ≠ m) :
    |optimalBelief w_e w_m₁ y m - y| < |optimalBelief w_e w_m₂ y m - y| := by
  have hw_m₂ : 0 ≤ w_m₂ := by linarith
  have hb₁ := (two_channel_minimizer_exact_bias hw_e hw_m₁ y m).2.2.1
  have hb₂ := (two_channel_minimizer_exact_bias hw_e hw_m₂ y m).2.2.1
  rw [hb₁, hb₂]
  have hden₁ : 0 < w_e + w_m₁ := by linarith
  have hden₂ : 0 < w_e + w_m₂ := by linarith
  have hfrac : w_m₁ / (w_e + w_m₁) < w_m₂ / (w_e + w_m₂) := by
    rw [div_lt_div_iff₀ hden₁ hden₂]
    have hdiff : w_m₂ * (w_e + w_m₁) - w_m₁ * (w_e + w_m₂) = w_e * (w_m₂ - w_m₁) := by ring
    have hpos : 0 < w_e * (w_m₂ - w_m₁) := mul_pos hw_e (sub_pos.mpr hlt)
    linarith
  have hgap : 0 < |y - m| := abs_pos.mpr (sub_ne_zero.mpr hne)
  exact mul_lt_mul_of_pos_right hfrac hgap

/-- Suppressing evidence weight (`w_e' < w_e`) while keeping positive identity
defense fixed strictly increases equilibrium factual prediction error. -/
theorem evidence_suppression_worsens_factual_error
    {w_e w_e' w_m : ℚ} (hw_e' : 0 < w_e') (hdrop : w_e' < w_e)
    (hw_m : 0 < w_m) {y m : ℚ} (hne : y ≠ m) :
    predErr (optimalBelief w_e w_m y m) y < predErr (optimalBelief w_e' w_m y m) y := by
  have hw_e : 0 < w_e := lt_trans hw_e' hdrop
  rw [predErr_at_optimalBelief hw_e hw_m.le, predErr_at_optimalBelief hw_e' hw_m.le]
  have hsq_pos : 0 < (y - m) ^ 2 := sq_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hden1 : 0 < w_e' + w_m := by linarith
  have hden2 : 0 < w_e + w_m := by linarith
  have hfrac : w_m / (w_e + w_m) < w_m / (w_e' + w_m) :=
    div_lt_div_of_pos_left hw_m hden1 (by linarith)
  have hfrac_nonneg : 0 ≤ w_m / (w_e + w_m) := div_nonneg hw_m.le hden2.le
  have hfrac_pos' : 0 < w_m / (w_e' + w_m) := div_pos hw_m hden1
  have hfrac_sq : (w_m / (w_e + w_m)) ^ 2 < (w_m / (w_e' + w_m)) ^ 2 := by
    rw [sq_lt_sq, abs_of_nonneg hfrac_nonneg, abs_of_pos hfrac_pos']
    exact hfrac
  exact mul_lt_mul_of_pos_right hfrac_sq hsq_pos

/-! ## Section 3: Capacity-Envelope Collapse and Denial-vs-Revision Bifurcation -/

/-- A capacity-feasible belief exists if and only if minimum irreducible stress
does not exceed `C`. -/
theorem exists_withinCapacity_iff_minStress_le
    {w_e w_m : ℚ} (hw_e : 0 < w_e) (hw_m : 0 ≤ w_m) (C y m : ℚ) :
    (∃ b : ℚ, WithinCapacity w_e w_m C b y m) ↔ minStress w_e w_m y m ≤ C := by
  constructor
  · rintro ⟨b, hb⟩
    have hmin := (two_channel_minimizer_exact_bias hw_e hw_m y m).1 b
    rw [totalLoad_at_optimalBelief hw_e hw_m] at hmin
    exact le_trans hmin hb
  · intro hC
    refine ⟨optimalBelief w_e w_m y m, ?_⟩
    unfold WithinCapacity
    rw [totalLoad_at_optimalBelief hw_e hw_m]
    exact hC

/-- For positive channel weights, `minStress ≤ C` is equivalent to the exact
squared-discrepancy threshold `(y - m) ^ 2 ≤ C * (w_e + w_m) / (w_e * w_m)`. -/
theorem minStress_le_iff_sq_le_capacityThreshold
    {w_e w_m : ℚ} (hw_e : 0 < w_e) (hw_m : 0 < w_m) (C y m : ℚ) :
    minStress w_e w_m y m ≤ C ↔ (y - m) ^ 2 ≤ capacityThreshold w_e w_m C := by
  have hsum_pos : 0 < w_e + w_m := by linarith
  have hprod_pos : 0 < w_e * w_m := mul_pos hw_e hw_m
  unfold minStress capacityThreshold
  rw [div_mul_eq_mul_div₀, div_le_iff₀ hsum_pos, le_div_iff₀ hprod_pos, mul_comm ((y - m) ^ 2)]

/-- The effective harmonic channel coupling `w_e * w_m / (w_e + w_m)` is
monotonically nondecreasing in both positive weights. -/
theorem harmonicWeight_mono
    {w_e w_e' w_m w_m' : ℚ}
    (hw_e : 0 < w_e) (hw_m : 0 < w_m)
    (he : w_e ≤ w_e') (hm : w_m ≤ w_m') :
    w_e * w_m / (w_e + w_m) ≤ w_e' * w_m' / (w_e' + w_m') := by
  have h1 : 0 < w_e + w_m := by linarith
  have h2 : 0 < w_e' + w_m' := by linarith
  rw [div_le_div_iff₀ h1 h2]
  have hdiff :
      w_e' * w_m' * (w_e + w_m) - w_e * w_m * (w_e' + w_m') =
        w_e * w_e' * (w_m' - w_m) + w_m * w_m' * (w_e' - w_e) := by ring
  have hw_e' : 0 < w_e' := lt_of_lt_of_le hw_e he
  have hw_m' : 0 < w_m' := lt_of_lt_of_le hw_m hm
  have ht1 : 0 ≤ w_e * w_e' * (w_m' - w_m) :=
    mul_nonneg (mul_nonneg hw_e.le hw_e'.le) (sub_nonneg.mpr hm)
  have ht2 : 0 ≤ w_m * w_m' * (w_e' - w_e) :=
    mul_nonneg (mul_nonneg hw_m.le hw_m'.le) (sub_nonneg.mpr he)
  linarith

/-- Capacity-envelope collapse and denial-vs-revision bifurcation theorem:
1. The capacity threshold is strictly positive whenever `w_e, w_m, C > 0`.
2. Capacity feasibility holds iff `minStress ≤ C`, iff `(y - m) ^ 2 ≤ capacityThreshold`.
3. Whenever `(y - m) ^ 2 > capacityThreshold`, no belief `b` can remain inside `C`.
4. Restoring capacity feasibility from an overloaded configuration forces at least
   one of three structural escapes:
   (i) evidence suppression (`w_e' < w_e`) or factual distortion (`y' ≠ y`),
   (ii) meaning-frame revision (`|y - m'| < |y - m|` or `w_m' < w_m`), or
   (iii) capacity expansion (`C < C'`). -/
theorem capacity_envelope_forces_frame_revision_or_denial
    {w_e w_m C y m : ℚ}
    (hw_e : 0 < w_e) (hw_m : 0 < w_m) (hC : 0 < C) :
    0 < capacityThreshold w_e w_m C ∧
    ((∃ b : ℚ, WithinCapacity w_e w_m C b y m) ↔ minStress w_e w_m y m ≤ C) ∧
    (minStress w_e w_m y m ≤ C ↔ (y - m) ^ 2 ≤ capacityThreshold w_e w_m C) ∧
    (capacityThreshold w_e w_m C < (y - m) ^ 2 →
      ∀ b : ℚ, C < totalLoad w_e w_m b y m) ∧
    (capacityThreshold w_e w_m C < (y - m) ^ 2 →
      ∀ {w_e' w_m' C' y' m' : ℚ}, 0 < w_e' → 0 ≤ w_m' → 0 < C' →
        (∃ b' : ℚ, WithinCapacity w_e' w_m' C' b' y' m') →
        (w_e' < w_e ∨ y' ≠ y) ∨
        (|y - m'| < |y - m| ∨ w_m' < w_m) ∨
        C < C') := by
  have hsum_pos : 0 < w_e + w_m := by linarith
  have hprod_pos : 0 < w_e * w_m := mul_pos hw_e hw_m
  refine ⟨div_pos (mul_pos hC hsum_pos) hprod_pos,
    exists_withinCapacity_iff_minStress_le hw_e hw_m.le C y m,
    minStress_le_iff_sq_le_capacityThreshold hw_e hw_m C y m, ?_, ?_⟩
  · intro hover b
    have hnot : ¬ minStress w_e w_m y m ≤ C := by
      rw [minStress_le_iff_sq_le_capacityThreshold hw_e hw_m C y m]
      exact not_le.mpr hover
    have hlt : C < minStress w_e w_m y m := lt_of_not_ge hnot
    have hmin := (two_channel_minimizer_exact_bias hw_e hw_m.le y m).1 b
    rw [totalLoad_at_optimalBelief hw_e hw_m.le] at hmin
    exact lt_of_lt_of_le hlt hmin
  · intro hover w_e' w_m' C' y' m' hw_e' hw_m' _hC' hfeas
    by_contra hnone
    have hwe_ge : w_e ≤ w_e' := not_lt.mp fun h => hnone (Or.inl (Or.inl h))
    have hy_eq : y' = y := by
      by_contra h
      exact hnone (Or.inl (Or.inr h))
    have hdist_ge : |y - m| ≤ |y - m'| :=
      not_lt.mp fun h => hnone (Or.inr (Or.inl (Or.inl h)))
    have hwm_ge : w_m ≤ w_m' :=
      not_lt.mp fun h => hnone (Or.inr (Or.inl (Or.inr h)))
    have hC_le : C' ≤ C := not_lt.mp fun h => hnone (Or.inr (Or.inr h))
    have hmin_le : minStress w_e' w_m' y' m' ≤ C' :=
      (exists_withinCapacity_iff_minStress_le hw_e' hw_m' C' y' m').mp hfeas
    have hlt : C < minStress w_e w_m y m := by
      have hnot : ¬ minStress w_e w_m y m ≤ C := by
        rw [minStress_le_iff_sq_le_capacityThreshold hw_e hw_m C y m]
        exact not_le.mpr hover
      exact lt_of_not_ge hnot
    have hharm : w_e * w_m / (w_e + w_m) ≤ w_e' * w_m' / (w_e' + w_m') :=
      harmonicWeight_mono hw_e hw_m hwe_ge hwm_ge
    have hsq_le : (y - m) ^ 2 ≤ (y' - m') ^ 2 := by
      rw [hy_eq]
      exact sq_le_sq.mpr hdist_ge
    have hharm_nonneg : 0 ≤ w_e' * w_m' / (w_e' + w_m') :=
      div_nonneg (mul_nonneg hw_e'.le hw_m') (by linarith)
    have hstress_le : minStress w_e w_m y m ≤ minStress w_e' w_m' y' m' := by
      unfold minStress
      exact le_trans
        (mul_le_mul_of_nonneg_right hharm (sq_nonneg _))
        (mul_le_mul_of_nonneg_left hsq_le hharm_nonneg)
    linarith

/-- Sufficiency and epistemic asymmetry of the three capacity-restoring escapes:
from any overloaded configuration, each escape route is individually sufficient
to restore feasibility, but evidence suppression (`w_e' < w_e`) and frame-aligned
factual distortion (`y' = m`, `b' = m`) strictly worsen true factual prediction
error whereas honest frame revision (`m' = y`, `b' = y`) eliminates both
prediction error and meaning-frame gap simultaneously. -/
theorem escape_routes_sufficiency_and_epistemic_asymmetry
    {w_e w_m C y m : ℚ}
    (hw_e : 0 < w_e) (hw_m : 0 < w_m) (hC : 0 < C)
    (hover : capacityThreshold w_e w_m C < (y - m) ^ 2) :
    (∃ w_e' : ℚ, 0 < w_e' ∧ w_e' < w_e ∧
      (∃ b' : ℚ, WithinCapacity w_e' w_m C b' y m) ∧
      predErr (optimalBelief w_e w_m y m) y < predErr (optimalBelief w_e' w_m y m) y) ∧
    (WithinCapacity w_e w_m C m m m ∧
      predErr (optimalBelief w_e w_m y m) y < predErr m y) ∧
    (WithinCapacity w_e w_m C y y y ∧
      predErr y y = 0 ∧ meaningGap y y = 0) ∧
    (C < minStress w_e w_m y m ∧
      WithinCapacity w_e w_m (minStress w_e w_m y m) (optimalBelief w_e w_m y m) y m) := by
  have hsum_pos : 0 < w_e + w_m := by linarith
  have hprod_pos : 0 < w_e * w_m := mul_pos hw_e hw_m
  have hthr_pos : 0 < capacityThreshold w_e w_m C := div_pos (mul_pos hC hsum_pos) hprod_pos
  have hsq_pos : 0 < (y - m) ^ 2 := lt_trans hthr_pos hover
  have hne : y ≠ m := sub_ne_zero.mp (sq_pos_iff.mp hsq_pos)
  refine ⟨?_, ?_, ?_, ?_⟩
  · let w_e' : ℚ := C / (y - m) ^ 2
    have hw_e'_pos : 0 < w_e' := div_pos hC hsq_pos
    have hw_e'_lt : w_e' < w_e := by
      have hmul_hover : C * (w_e + w_m) < (y - m) ^ 2 * (w_e * w_m) := by
        unfold capacityThreshold at hover
        exact (div_lt_iff₀ hprod_pos).mp hover
      have hL : C * (w_e + w_m) = C * w_e + C * w_m := by ring
      have hR : (y - m) ^ 2 * (w_e * w_m) = (w_e * (y - m) ^ 2) * w_m := by ring
      have hCe : 0 < C * w_e := mul_pos hC hw_e
      have hCw_lt : C * w_m < (w_e * (y - m) ^ 2) * w_m := by linarith
      have hC_lt : C < w_e * (y - m) ^ 2 := by
        by_contra hge
        have hle : w_e * (y - m) ^ 2 ≤ C := not_lt.mp hge
        have hmul := mul_le_mul_of_nonneg_right hle hw_m.le
        linarith
      exact (div_lt_iff₀ hsq_pos).mpr hC_lt
    have hfeas' : ∃ b' : ℚ, WithinCapacity w_e' w_m C b' y m := by
      refine (exists_withinCapacity_iff_minStress_le hw_e'_pos hw_m.le C y m).mpr ?_
      unfold minStress
      have hsum' : 0 < w_e' + w_m := by linarith
      rw [div_mul_eq_mul_div₀ (w_e' * w_m) ((y - m) ^ 2) (w_e' + w_m), div_le_iff₀ hsum']
      have hcancel : w_e' * (y - m) ^ 2 = C := div_mul_cancel₀ C hsq_pos.ne'
      have hL' : w_e' * w_m * (y - m) ^ 2 = C * w_m := by
        calc
          w_e' * w_m * (y - m) ^ 2 = (w_e' * (y - m) ^ 2) * w_m := by ring
          _ = C * w_m := by rw [hcancel]
      have hR' : C * (w_e' + w_m) = C * w_e' + C * w_m := by ring
      have hpos : 0 ≤ C * w_e' := mul_nonneg hC.le hw_e'_pos.le
      linarith
    exact ⟨w_e', hw_e'_pos, hw_e'_lt, hfeas',
      evidence_suppression_worsens_factual_error hw_e'_pos hw_e'_lt hw_m hne⟩
  · constructor
    · have hzero : totalLoad w_e w_m m m m = 0 := by
        unfold totalLoad predErr meaningGap
        ring
      unfold WithinCapacity
      linarith
    · rw [predErr_at_optimalBelief hw_e hw_m.le]
      have hpm : predErr m y = (y - m) ^ 2 := by
        unfold predErr
        ring
      rw [hpm]
      have hfrac_lt : w_m / (w_e + w_m) < 1 := (div_lt_one hsum_pos).mpr (by linarith)
      have hfrac_nonneg : 0 ≤ w_m / (w_e + w_m) := div_nonneg hw_m.le hsum_pos.le
      have hfrac_sq_lt : (w_m / (w_e + w_m)) ^ 2 < 1 := by
        rw [sq]
        exact lt_of_le_of_lt
          (mul_le_mul_of_nonneg_right hfrac_lt.le hfrac_nonneg)
          (by linarith)
      have hmul := mul_lt_mul_of_pos_right hfrac_sq_lt hsq_pos
      linarith
  · refine ⟨?_, ?_, ?_⟩
    · have hzero : totalLoad w_e w_m y y y = 0 := by
        unfold totalLoad predErr meaningGap
        ring
      unfold WithinCapacity
      linarith
    · unfold predErr
      ring
    · unfold meaningGap
      ring
  · constructor
    · have hnot : ¬ minStress w_e w_m y m ≤ C := by
        rw [minStress_le_iff_sq_le_capacityThreshold hw_e hw_m C y m]
        exact not_le.mpr hover
      exact lt_of_not_ge hnot
    · unfold WithinCapacity
      rw [totalLoad_at_optimalBelief hw_e hw_m.le]

/-! ## Section 4: Truth-Seeking Convergence Under Iterative Co-Revision -/

/-- Exact ratio representation of the coupled contraction rate. -/
theorem contractionRate_eq_ratio
    {w_e w_m : ℚ} (hw_e : 0 < w_e) (hw_m : 0 ≤ w_m) (α : ℚ) :
    contractionRate w_e w_m α = ((1 - α) * w_e + w_m) / (w_e + w_m) := by
  have hsum_ne : w_e + w_m ≠ 0 := by linarith
  unfold contractionRate
  field_simp [hsum_ne] <;> ring

/-- Nonnegativity of `contractionRate` for `α ≤ 1` and `w_m ≥ 0`. -/
theorem contractionRate_nonneg
    {w_e w_m α : ℚ} (hw_e : 0 < w_e) (hw_m : 0 ≤ w_m) (hα_le : α ≤ 1) :
    0 ≤ contractionRate w_e w_m α := by
  rw [contractionRate_eq_ratio hw_e hw_m]
  have hsum : 0 < w_e + w_m := by linarith
  have hnum : 0 ≤ (1 - α) * w_e + w_m := by
    have h1 : 0 ≤ (1 - α) * w_e := mul_nonneg (sub_nonneg.mpr hα_le) hw_e.le
    linarith
  exact div_nonneg hnum hsum.le

/-- Strict positivity of `contractionRate` whenever `w_m > 0` and `α ≤ 1`. -/
theorem contractionRate_pos
    {w_e w_m α : ℚ} (hw_e : 0 < w_e) (hw_m : 0 < w_m) (hα_le : α ≤ 1) :
    0 < contractionRate w_e w_m α := by
  rw [contractionRate_eq_ratio hw_e hw_m.le]
  have hsum : 0 < w_e + w_m := by linarith
  have hnum : 0 < (1 - α) * w_e + w_m := by
    have h1 : 0 ≤ (1 - α) * w_e := mul_nonneg (sub_nonneg.mpr hα_le) hw_e.le
    linarith
  exact div_pos hnum hsum

/-- Strict contraction `contractionRate < 1` whenever `w_e > 0`, `w_m ≥ 0`, `α > 0`. -/
theorem contractionRate_lt_one
    {w_e w_m α : ℚ} (hw_e : 0 < w_e) (hw_m : 0 ≤ w_m) (hα_pos : 0 < α) :
    contractionRate w_e w_m α < 1 := by
  have hsum : 0 < w_e + w_m := by linarith
  have hstep : 0 < α * w_e / (w_e + w_m) := div_pos (mul_pos hα_pos hw_e) hsum
  unfold contractionRate
  linarith

/-- One-step frame revision contracts the frame-to-evidence discrepancy by
exactly `contractionRate w_e w_m α`. -/
theorem revisedFrame_sub_evidence
    {w_e w_m : ℚ} (hw_e : 0 < w_e) (hw_m : 0 ≤ w_m) (α y m : ℚ) :
    y - revisedFrame w_e w_m α y m = contractionRate w_e w_m α * (y - m) := by
  have hsum_ne : w_e + w_m ≠ 0 := by linarith
  unfold revisedFrame optimalBelief contractionRate
  field_simp [hsum_ne] <;> ring

/-- Re-equilibrating belief after partial frame revision moves belief directly
toward `y` as an exact convex combination of current belief and `y`. -/
theorem revisedBelief_convex_toward_evidence
    {w_e w_m : ℚ} (hw_e : 0 < w_e) (hw_m : 0 ≤ w_m) (α y m : ℚ) :
    optimalBelief w_e w_m y (revisedFrame w_e w_m α y m) =
      contractionRate w_e w_m α * optimalBelief w_e w_m y m +
        (1 - contractionRate w_e w_m α) * y := by
  have h1 := optimalBelief_sub_evidence hw_e hw_m y (revisedFrame w_e w_m α y m)
  have h2 := optimalBelief_sub_evidence hw_e hw_m y m
  have h3 := revisedFrame_sub_evidence hw_e hw_m α y m
  rw [h3] at h1
  linear_combination h1 - contractionRate w_e w_m α * h2

/-- Moving the meaning frame partially toward any belief `b` scales `meaningGap`
by `(1 - α) ^ 2`. -/
theorem meaningGap_after_frame_update (α b m : ℚ) :
    meaningGap b ((1 - α) * m + α * b) = (1 - α) ^ 2 * meaningGap b m := by
  unfold meaningGap
  ring

/-- Exact closed-form `n`-step frame-to-evidence discrepancy. -/
theorem coReviseFrame_sub_evidence
    {w_e w_m : ℚ} (hw_e : 0 < w_e) (hw_m : 0 ≤ w_m) (α y m : ℚ) (n : ℕ) :
    y - coReviseFrame w_e w_m α y m n = contractionRate w_e w_m α ^ n * (y - m) := by
  induction n with
  | zero =>
    simp [coReviseFrame]
  | succ k ih =>
    simp only [coReviseFrame]
    rw [revisedFrame_sub_evidence hw_e hw_m, ih, pow_succ]
    ring

/-- Exact closed-form `n`-step factual prediction error under co-revision. -/
theorem coRevise_predErr_eq
    {w_e w_m : ℚ} (hw_e : 0 < w_e) (hw_m : 0 ≤ w_m) (α y m : ℚ) (n : ℕ) :
    predErr (coReviseBelief w_e w_m α y m n) y =
      (contractionRate w_e w_m α ^ 2) ^ n * predErr (optimalBelief w_e w_m y m) y := by
  have hpow : (contractionRate w_e w_m α ^ n) ^ 2 = (contractionRate w_e w_m α ^ 2) ^ n := by
    rw [← pow_mul, mul_comm n 2, pow_mul]
  unfold coReviseBelief
  rw [predErr_at_optimalBelief hw_e hw_m y (coReviseFrame w_e w_m α y m n),
    predErr_at_optimalBelief hw_e hw_m y m,
    coReviseFrame_sub_evidence hw_e hw_m α y m n,
    mul_pow (contractionRate w_e w_m α ^ n) (y - m) 2, hpow]
  ring

/-- Exact closed-form `n`-step meaning-frame gap under co-revision. -/
theorem coRevise_meaningGap_eq
    {w_e w_m : ℚ} (hw_e : 0 < w_e) (hw_m : 0 ≤ w_m) (α y m : ℚ) (n : ℕ) :
    meaningGap (coReviseBelief w_e w_m α y m n) (coReviseFrame w_e w_m α y m n) =
      (contractionRate w_e w_m α ^ 2) ^ n * meaningGap (optimalBelief w_e w_m y m) m := by
  have hpow : (contractionRate w_e w_m α ^ n) ^ 2 = (contractionRate w_e w_m α ^ 2) ^ n := by
    rw [← pow_mul, mul_comm n 2, pow_mul]
  unfold coReviseBelief
  rw [meaningGap_at_optimalBelief hw_e hw_m y (coReviseFrame w_e w_m α y m n),
    meaningGap_at_optimalBelief hw_e hw_m y m,
    coReviseFrame_sub_evidence hw_e hw_m α y m n,
    mul_pow (contractionRate w_e w_m α ^ n) (y - m) 2, hpow]
  ring

/-- Exact closed-form `n`-step total cognitive load under co-revision. -/
theorem coRevise_totalLoad_eq
    {w_e w_m : ℚ} (hw_e : 0 < w_e) (hw_m : 0 ≤ w_m) (α y m : ℚ) (n : ℕ) :
    totalLoad w_e w_m (coReviseBelief w_e w_m α y m n) y (coReviseFrame w_e w_m α y m n) =
      (contractionRate w_e w_m α ^ 2) ^ n * minStress w_e w_m y m := by
  have hpow : (contractionRate w_e w_m α ^ n) ^ 2 = (contractionRate w_e w_m α ^ 2) ^ n := by
    rw [← pow_mul, mul_comm n 2, pow_mul]
  unfold coReviseBelief
  rw [totalLoad_at_optimalBelief hw_e hw_m y (coReviseFrame w_e w_m α y m n)]
  unfold minStress
  rw [coReviseFrame_sub_evidence hw_e hw_m α y m n,
    mul_pow (contractionRate w_e w_m α ^ n) (y - m) 2, hpow]
  ring

/-- Step-to-step geometric recurrence for factual prediction error. -/
theorem coRevise_predErr_succ
    {w_e w_m : ℚ} (hw_e : 0 < w_e) (hw_m : 0 ≤ w_m) (α y m : ℚ) (n : ℕ) :
    predErr (coReviseBelief w_e w_m α y m (n + 1)) y =
      contractionRate w_e w_m α ^ 2 * predErr (coReviseBelief w_e w_m α y m n) y := by
  rw [coRevise_predErr_eq hw_e hw_m α y m (n + 1), coRevise_predErr_eq hw_e hw_m α y m n,
    pow_succ]
  ring

/-- Step-to-step geometric recurrence for meaning-frame gap. -/
theorem coRevise_meaningGap_succ
    {w_e w_m : ℚ} (hw_e : 0 < w_e) (hw_m : 0 ≤ w_m) (α y m : ℚ) (n : ℕ) :
    meaningGap (coReviseBelief w_e w_m α y m (n + 1)) (coReviseFrame w_e w_m α y m (n + 1)) =
      contractionRate w_e w_m α ^ 2 *
        meaningGap (coReviseBelief w_e w_m α y m n) (coReviseFrame w_e w_m α y m n) := by
  rw [coRevise_meaningGap_eq hw_e hw_m α y m (n + 1), coRevise_meaningGap_eq hw_e hw_m α y m n,
    pow_succ]
  ring

/-- Step-to-step geometric recurrence for total cognitive load. -/
theorem coRevise_totalLoad_succ
    {w_e w_m : ℚ} (hw_e : 0 < w_e) (hw_m : 0 ≤ w_m) (α y m : ℚ) (n : ℕ) :
    totalLoad w_e w_m (coReviseBelief w_e w_m α y m (n + 1)) y
        (coReviseFrame w_e w_m α y m (n + 1)) =
      contractionRate w_e w_m α ^ 2 *
        totalLoad w_e w_m (coReviseBelief w_e w_m α y m n) y
          (coReviseFrame w_e w_m α y m n) := by
  rw [coRevise_totalLoad_eq hw_e hw_m α y m (n + 1), coRevise_totalLoad_eq hw_e hw_m α y m n,
    pow_succ]
  ring

/-- Truth-seeking convergence under iterative co-revision:
whenever `w_e > 0`, `w_m > 0`, `0 < α ≤ 1`, and `y ≠ m`:
1. The linear contraction factor satisfies `0 < contractionRate < 1`.
2. `predErr` strictly decreases at every iteration `n → n + 1`.
3. `meaningGap` strictly decreases at every iteration `n → n + 1`.
4. `totalLoad` strictly decreases at every iteration `n → n + 1`.
5. All three quantities converge simultaneously to `0`.
6. For any positive capacity `C > 0`, the trajectory eventually enters and remains
   inside `WithinCapacity` without evidence suppression or factual distortion. -/
theorem coupled_truth_revision_converges_monotonically
    {w_e w_m α : ℚ}
    (hw_e : 0 < w_e) (hw_m : 0 < w_m) (hα_pos : 0 < α) (hα_le : α ≤ 1)
    {y m : ℚ} (hne : y ≠ m) :
    (0 < contractionRate w_e w_m α ∧ contractionRate w_e w_m α < 1) ∧
    (∀ n : ℕ,
      predErr (coReviseBelief w_e w_m α y m (n + 1)) y <
        predErr (coReviseBelief w_e w_m α y m n) y) ∧
    (∀ n : ℕ,
      meaningGap (coReviseBelief w_e w_m α y m (n + 1))
          (coReviseFrame w_e w_m α y m (n + 1)) <
        meaningGap (coReviseBelief w_e w_m α y m n)
          (coReviseFrame w_e w_m α y m n)) ∧
    (∀ n : ℕ,
      totalLoad w_e w_m (coReviseBelief w_e w_m α y m (n + 1)) y
          (coReviseFrame w_e w_m α y m (n + 1)) <
        totalLoad w_e w_m (coReviseBelief w_e w_m α y m n) y
          (coReviseFrame w_e w_m α y m n)) ∧
    (∀ ε : ℚ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      predErr (coReviseBelief w_e w_m α y m n) y < ε ∧
      meaningGap (coReviseBelief w_e w_m α y m n)
        (coReviseFrame w_e w_m α y m n) < ε ∧
      totalLoad w_e w_m (coReviseBelief w_e w_m α y m n) y
        (coReviseFrame w_e w_m α y m n) < ε) ∧
    (∀ C : ℚ, 0 < C → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      WithinCapacity w_e w_m C (coReviseBelief w_e w_m α y m n) y
        (coReviseFrame w_e w_m α y m n)) := by
  have hsum_pos : 0 < w_e + w_m := by linarith
  have hρ_pos : 0 < contractionRate w_e w_m α := contractionRate_pos hw_e hw_m hα_le
  have hρ_lt : contractionRate w_e w_m α < 1 := contractionRate_lt_one hw_e hw_m.le hα_pos
  have hρ2_pos : 0 < contractionRate w_e w_m α ^ 2 := sq_pos_iff.mpr hρ_pos.ne'
  have hρ2_lt : contractionRate w_e w_m α ^ 2 < 1 := by
    rw [sq]
    exact lt_trans (mul_lt_mul_of_pos_left hρ_lt hρ_pos) (by linarith)
  have hsq_pos : 0 < (y - m) ^ 2 := sq_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hpred0_pos : 0 < predErr (optimalBelief w_e w_m y m) y := by
    rw [predErr_at_optimalBelief hw_e hw_m.le]
    exact mul_pos (sq_pos_iff.mpr (div_pos hw_m hsum_pos).ne') hsq_pos
  have hgap0_pos : 0 < meaningGap (optimalBelief w_e w_m y m) m := by
    rw [meaningGap_at_optimalBelief hw_e hw_m.le]
    exact mul_pos (sq_pos_iff.mpr (div_pos hw_e hsum_pos).ne') hsq_pos
  have hstress0_pos : 0 < minStress w_e w_m y m := by
    unfold minStress
    exact mul_pos (div_pos (mul_pos hw_e hw_m) hsum_pos) hsq_pos
  have hconv : ∀ ε : ℚ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      predErr (coReviseBelief w_e w_m α y m n) y < ε ∧
      meaningGap (coReviseBelief w_e w_m α y m n)
        (coReviseFrame w_e w_m α y m n) < ε ∧
      totalLoad w_e w_m (coReviseBelief w_e w_m α y m n) y
        (coReviseFrame w_e w_m α y m n) < ε := by
    intro ε hε
    let B : ℚ :=
      predErr (optimalBelief w_e w_m y m) y +
        meaningGap (optimalBelief w_e w_m y m) m +
        minStress w_e w_m y m + 1
    have hB_pos : 0 < B := by
      dsimp [B]
      linarith
    have hpred_le_B : predErr (optimalBelief w_e w_m y m) y ≤ B := by
      dsimp [B]
      linarith
    have hgap_le_B : meaningGap (optimalBelief w_e w_m y m) m ≤ B := by
      dsimp [B]
      linarith
    have hstress_le_B : minStress w_e w_m y m ≤ B := by
      dsimp [B]
      linarith
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (div_pos hε hB_pos) hρ2_lt
    refine ⟨N, fun n hn => ?_⟩
    have hpow_le : (contractionRate w_e w_m α ^ 2) ^ n ≤
        (contractionRate w_e w_m α ^ 2) ^ N :=
      pow_le_pow_of_le_one hρ2_pos.le hρ2_lt.le hn
    have hpow_lt : (contractionRate w_e w_m α ^ 2) ^ n < ε / B :=
      lt_of_le_of_lt hpow_le hN
    have hpowB_lt : (contractionRate w_e w_m α ^ 2) ^ n * B < ε :=
      (lt_div_iff₀ hB_pos).mp hpow_lt
    have hpow_nonneg : 0 ≤ (contractionRate w_e w_m α ^ 2) ^ n :=
      pow_nonneg hρ2_pos.le n
    refine ⟨?_, ?_, ?_⟩
    · rw [coRevise_predErr_eq hw_e hw_m.le]
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hpred_le_B hpow_nonneg) hpowB_lt
    · rw [coRevise_meaningGap_eq hw_e hw_m.le]
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hgap_le_B hpow_nonneg) hpowB_lt
    · rw [coRevise_totalLoad_eq hw_e hw_m.le]
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hstress_le_B hpow_nonneg) hpowB_lt
  refine ⟨⟨hρ_pos, hρ_lt⟩, ?_, ?_, ?_, hconv, ?_⟩
  · intro n
    rw [coRevise_predErr_succ hw_e hw_m.le]
    have hpos : 0 < predErr (coReviseBelief w_e w_m α y m n) y := by
      rw [coRevise_predErr_eq hw_e hw_m.le]
      exact mul_pos (pow_pos hρ2_pos n) hpred0_pos
    have hmul := mul_lt_mul_of_pos_right hρ2_lt hpos
    linarith
  · intro n
    rw [coRevise_meaningGap_succ hw_e hw_m.le]
    have hpos : 0 < meaningGap (coReviseBelief w_e w_m α y m n)
        (coReviseFrame w_e w_m α y m n) := by
      rw [coRevise_meaningGap_eq hw_e hw_m.le]
      exact mul_pos (pow_pos hρ2_pos n) hgap0_pos
    have hmul := mul_lt_mul_of_pos_right hρ2_lt hpos
    linarith
  · intro n
    rw [coRevise_totalLoad_succ hw_e hw_m.le]
    have hpos : 0 < totalLoad w_e w_m (coReviseBelief w_e w_m α y m n) y
        (coReviseFrame w_e w_m α y m n) := by
      rw [coRevise_totalLoad_eq hw_e hw_m.le]
      exact mul_pos (pow_pos hρ2_pos n) hstress0_pos
    have hmul := mul_lt_mul_of_pos_right hρ2_lt hpos
    linarith
  · intro C hC
    obtain ⟨N, hN⟩ := hconv C hC
    exact ⟨N, fun n hn => (hN n hn).2.2.le⟩

/-- Explicit one-step form of coupled co-revision: setting `m' = (1 - α) * m + α * b`
and re-equilibrating `b' = optimalBelief w_e w_m y m'` strictly decreases both
`predErr` and `meaningGap` (including the intermediate half-step meaning gap) as
well as `totalLoad`. -/
theorem one_step_co_revision_strict_decrease
    {w_e w_m α : ℚ}
    (hw_e : 0 < w_e) (hw_m : 0 < w_m) (hα_pos : 0 < α) (hα_le : α ≤ 1)
    {y m : ℚ} (hne : y ≠ m) :
    let b := optimalBelief w_e w_m y m
    let m' := (1 - α) * m + α * b
    let b' := optimalBelief w_e w_m y m'
    predErr b' y < predErr b y ∧
    meaningGap b' m' < meaningGap b m ∧
    meaningGap b m' < meaningGap b m ∧
    totalLoad w_e w_m b' y m' < totalLoad w_e w_m b y m := by
  dsimp only
  have hmain := coupled_truth_revision_converges_monotonically hw_e hw_m hα_pos hα_le hne
  have hhalf : meaningGap (optimalBelief w_e w_m y m)
        ((1 - α) * m + α * optimalBelief w_e w_m y m) <
      meaningGap (optimalBelief w_e w_m y m) m := by
    rw [meaningGap_after_frame_update]
    have hsum_pos : 0 < w_e + w_m := by linarith
    have hsq_pos : 0 < (y - m) ^ 2 := sq_pos_iff.mpr (sub_ne_zero.mpr hne)
    have hgap0_pos : 0 < meaningGap (optimalBelief w_e w_m y m) m := by
      rw [meaningGap_at_optimalBelief hw_e hw_m.le]
      exact mul_pos (sq_pos_iff.mpr (div_pos hw_e hsum_pos).ne') hsq_pos
    have h1_nonneg : 0 ≤ 1 - α := sub_nonneg.mpr hα_le
    have h1_lt : 1 - α < 1 := by linarith
    have h1_sq_lt : (1 - α) ^ 2 < 1 := by
      rw [sq]
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right h1_lt.le h1_nonneg) (by linarith)
    have hmul := mul_lt_mul_of_pos_right h1_sq_lt hgap0_pos
    linarith
  exact ⟨hmain.2.1 0, hmain.2.2.1 0, hhalf, hmain.2.2.2.1 0⟩

/-! ## Section 5: Boundary Sharpness Theorems -/

/-- Boundary sharpness at `α = 0` (frozen meaning frame): when frame plasticity
vanishes, neither belief nor frame moves, and both `predErr` and `meaningGap`
remain permanently positive whenever `w_m > 0` and `y ≠ m`. -/
theorem frozen_frame_stagnates
    {w_e w_m : ℚ} (hw_e : 0 < w_e) (hw_m : 0 < w_m) {y m : ℚ} (hne : y ≠ m) :
    (∀ n : ℕ, coReviseFrame w_e w_m 0 y m n = m) ∧
    (∀ n : ℕ, coReviseBelief w_e w_m 0 y m n = optimalBelief w_e w_m y m) ∧
    (∀ n : ℕ, 0 < predErr (coReviseBelief w_e w_m 0 y m n) y) ∧
    (∀ n : ℕ, 0 < meaningGap (coReviseBelief w_e w_m 0 y m n)
      (coReviseFrame w_e w_m 0 y m n)) := by
  have hframe : ∀ n : ℕ, coReviseFrame w_e w_m 0 y m n = m := by
    intro n
    induction n with
    | zero => rfl
    | succ k ih =>
      simp only [coReviseFrame, ih, revisedFrame]
      ring
  have hbelief : ∀ n : ℕ, coReviseBelief w_e w_m 0 y m n = optimalBelief w_e w_m y m := by
    intro n
    unfold coReviseBelief
    rw [hframe n]
  have hsum_pos : 0 < w_e + w_m := by linarith
  have hsq_pos : 0 < (y - m) ^ 2 := sq_pos_iff.mpr (sub_ne_zero.mpr hne)
  refine ⟨hframe, hbelief, ?_, ?_⟩
  · intro n
    rw [hbelief n, predErr_at_optimalBelief hw_e hw_m.le]
    exact mul_pos (sq_pos_iff.mpr (div_pos hw_m hsum_pos).ne') hsq_pos
  · intro n
    rw [hbelief n, hframe n, meaningGap_at_optimalBelief hw_e hw_m.le]
    exact mul_pos (sq_pos_iff.mpr (div_pos hw_e hsum_pos).ne') hsq_pos

/-- Boundary sharpness at `w_m = 0` (zero identity defense): belief immediately
recovers `y` with zero prediction error and zero total load, while the first
frame update still strictly reduces `meaningGap` whenever `0 < α ≤ 1` and `y ≠ m`. -/
theorem zero_identity_weight_immediate_truth
    {w_e α : ℚ} (hw_e : 0 < w_e) (hα_pos : 0 < α) (hα_le : α ≤ 1)
    {y m : ℚ} (hne : y ≠ m) :
    (∀ n : ℕ, coReviseBelief w_e 0 α y m n = y) ∧
    (∀ n : ℕ, predErr (coReviseBelief w_e 0 α y m n) y = 0) ∧
    (∀ n : ℕ, totalLoad w_e 0 (coReviseBelief w_e 0 α y m n) y
      (coReviseFrame w_e 0 α y m n) = 0) ∧
    (meaningGap (coReviseBelief w_e 0 α y m 1) (coReviseFrame w_e 0 α y m 1) <
      meaningGap (coReviseBelief w_e 0 α y m 0) (coReviseFrame w_e 0 α y m 0)) := by
  have hopt : ∀ m' : ℚ, optimalBelief w_e 0 y m' = y :=
    fun m' => ((two_channel_minimizer_exact_bias hw_e le_rfl y m').2.2.2.1).mpr (Or.inl rfl)
  have hbelief : ∀ n : ℕ, coReviseBelief w_e 0 α y m n = y := fun n => hopt _
  refine ⟨hbelief, ?_, ?_, ?_⟩
  · intro n
    rw [hbelief n]
    unfold predErr
    ring
  · intro n
    rw [hbelief n]
    unfold totalLoad predErr meaningGap
    ring
  · have h1 : coReviseFrame w_e 0 α y m 1 = (1 - α) * m + α * y := by
      change revisedFrame w_e 0 α y m = (1 - α) * m + α * y
      unfold revisedFrame
      rw [hopt m]
    rw [hbelief 1, hbelief 0, h1]
    change meaningGap y ((1 - α) * m + α * y) < meaningGap y m
    rw [meaningGap_after_frame_update]
    have hsq_pos : 0 < meaningGap y m := by
      unfold meaningGap
      exact sq_pos_iff.mpr (sub_ne_zero.mpr hne)
    have h1_nonneg : 0 ≤ 1 - α := sub_nonneg.mpr hα_le
    have h1_lt : 1 - α < 1 := by linarith
    have h1_sq_lt : (1 - α) ^ 2 < 1 := by
      rw [sq]
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right h1_lt.le h1_nonneg) (by linarith)
    have hmul := mul_lt_mul_of_pos_right h1_sq_lt hsq_pos
    linarith

/-! ## Section 6: Orthogonal Four-Quadrant Tolerance Box vs. Linear-Tradeoff Offset -/

/-- Non-offsetting rectangular tolerance box requiring factual prediction error
and meaning-frame gap to satisfy their respective thresholds independently. -/
def WithinOrthogonalBox (τ_pe τ_mg b y m : ℚ) : Prop :=
  predErr b y ≤ τ_pe ∧ meaningGap b m ≤ τ_mg

/-- Linear-tradeoff budget summing prediction error and meaning-frame gap against
a single combined allowance `τ_pe + τ_mg`. -/
def WithinLinearBudget (τ_pe τ_mg b y m : ℚ) : Prop :=
  predErr b y + meaningGap b m ≤ τ_pe + τ_mg

/-- Four-quadrant breach classification across independent prediction-error and
meaning-frame gap axes. -/
inductive BreachQuadrant
  | aligned
  | factualOnlyBreach
  | meaningOnlyBreach
  | dualBreach
  deriving DecidableEq, Repr

/-- Exact four-quadrant classifier comparing `predErr` against `τ_pe` and
`meaningGap` against `τ_mg` independently without cross-channel cancellation. -/
def classifyBreach (τ_pe τ_mg b y m : ℚ) : BreachQuadrant :=
  if predErr b y ≤ τ_pe then
    if meaningGap b m ≤ τ_mg then .aligned else .meaningOnlyBreach
  else
    if meaningGap b m ≤ τ_mg then .factualOnlyBreach else .dualBreach

/-- Elementary rational square density: for any `0 ≤ a < b` in `ℚ`, there exists
a positive rational `q` satisfying `a < q ^ 2` and `q ^ 2 < b`. -/
theorem exists_rat_sq_between {a b : ℚ} (ha : 0 ≤ a) (hab : a < b) :
    ∃ q : ℚ, 0 < q ∧ a < q ^ 2 ∧ q ^ 2 < b :=
  exists_pow_btwn (n := 2) two_ne_zero hab (ha.trans_lt hab)

/-- Shared rational square witness strictly exceeding `max a δ` and strictly below `a + b`. -/
private theorem exists_sq_above_max {a b δ : ℚ} (ha : 0 ≤ a) (hb : 0 < b) (hδ : δ < a + b) :
    ∃ q : ℚ, δ < q ^ 2 ∧ a < q ^ 2 ∧ q ^ 2 < a + b := by
  obtain ⟨q, _, hgt, hlt⟩ := exists_rat_sq_between (le_max_of_le_left ha)
    (max_lt (lt_add_of_pos_right a hb) hδ)
  exact ⟨q, (le_max_right a δ).trans_lt hgt, (le_max_left a δ).trans_lt hgt, hlt⟩

/-- For any nonnegative orthogonal thresholds `τ_pe ≥ 0` and `τ_mg ≥ 0`, all four
breach quadrants are constructively realized by rational triples `(b, y, m)`. -/
theorem all_four_breach_quadrants_inhabited
    {τ_pe τ_mg : ℚ} (hpe : 0 ≤ τ_pe) (hmg : 0 ≤ τ_mg) :
    (∃ b y m : ℚ, classifyBreach τ_pe τ_mg b y m = .aligned) ∧
    (∃ b y m : ℚ, classifyBreach τ_pe τ_mg b y m = .factualOnlyBreach) ∧
    (∃ b y m : ℚ, classifyBreach τ_pe τ_mg b y m = .meaningOnlyBreach) ∧
    (∃ b y m : ℚ, classifyBreach τ_pe τ_mg b y m = .dualBreach) := by
  have hpe_gt : τ_pe < (0 - (τ_pe + 1)) ^ 2 := by
    have hident : (0 - (τ_pe + 1)) ^ 2 - τ_pe = τ_pe ^ 2 + τ_pe + 1 := by ring
    have hsq : 0 ≤ τ_pe ^ 2 := sq_nonneg τ_pe
    linarith
  have hmg_gt : τ_mg < (0 - (τ_mg + 1)) ^ 2 := by
    have hident : (0 - (τ_mg + 1)) ^ 2 - τ_mg = τ_mg ^ 2 + τ_mg + 1 := by ring
    have hsq : 0 ≤ τ_mg ^ 2 := sq_nonneg τ_mg
    linarith
  have hz0 : (0 - (0 : ℚ)) ^ 2 = 0 := by ring
  refine ⟨⟨0, 0, 0, ?_⟩, ⟨0, τ_pe + 1, 0, ?_⟩, ⟨0, 0, τ_mg + 1, ?_⟩,
    ⟨0, τ_pe + 1, τ_mg + 1, ?_⟩⟩
  · unfold classifyBreach predErr meaningGap
    rw [hz0, if_pos hpe, if_pos hmg]
  · unfold classifyBreach predErr meaningGap
    rw [hz0, if_neg (not_le.mpr hpe_gt), if_pos hmg]
  · unfold classifyBreach predErr meaningGap
    rw [hz0, if_pos hpe, if_neg (not_le.mpr hmg_gt)]
  · unfold classifyBreach predErr meaningGap
    rw [if_neg (not_le.mpr hpe_gt), if_neg (not_le.mpr hmg_gt)]

/-- Non-offsetting orthogonal breach box vs. linear-tradeoff budget:
1. Every state in `WithinOrthogonalBox` satisfies `WithinLinearBudget`.
2. `WithinOrthogonalBox` holds iff `classifyBreach = .aligned`.
3. Any state with `predErr b y > τ_pe` is strictly rejected by
   `WithinOrthogonalBox` even when `meaningGap b m = 0` (classifying as
   `.factualOnlyBreach` whenever `0 ≤ τ_mg`).
4. Symmetrically, any state with `meaningGap b m > τ_mg` is strictly rejected by
   `WithinOrthogonalBox` even when `predErr b y = 0` (classifying as
   `.meaningOnlyBreach` whenever `0 ≤ τ_pe`).
5. Strict linear-offset separation on the factual axis: whenever `0 ≤ τ_pe` and
   `0 < τ_mg`, for any level `δ < τ_pe + τ_mg` there exists a zero-meaning-gap
   state `(b, y, m)` with `δ < predErr b y` and `τ_pe < predErr b y` that passes
   `WithinLinearBudget` yet is rejected by `WithinOrthogonalBox`.
6. Symmetrically on the meaning-gap axis: whenever `0 < τ_pe` and `0 ≤ τ_mg`, for
   any level `δ < τ_pe + τ_mg` there exists a zero-prediction-error state
   `(b, y, m)` with `δ < meaningGap b m` and `τ_mg < meaningGap b m` that passes
   `WithinLinearBudget` yet is rejected by `WithinOrthogonalBox`. -/
theorem orthogonal_breach_box_rejects_linear_offset (τ_pe τ_mg : ℚ) :
    (∀ b y m : ℚ, WithinOrthogonalBox τ_pe τ_mg b y m → WithinLinearBudget τ_pe τ_mg b y m) ∧
    (∀ b y m : ℚ, WithinOrthogonalBox τ_pe τ_mg b y m ↔
      classifyBreach τ_pe τ_mg b y m = .aligned) ∧
    (∀ b y m : ℚ, τ_pe < predErr b y → meaningGap b m = 0 →
      ¬ WithinOrthogonalBox τ_pe τ_mg b y m ∧
      (0 ≤ τ_mg → classifyBreach τ_pe τ_mg b y m = .factualOnlyBreach)) ∧
    (∀ b y m : ℚ, τ_mg < meaningGap b m → predErr b y = 0 →
      ¬ WithinOrthogonalBox τ_pe τ_mg b y m ∧
      (0 ≤ τ_pe → classifyBreach τ_pe τ_mg b y m = .meaningOnlyBreach)) ∧
    (0 ≤ τ_pe → 0 < τ_mg → ∀ δ : ℚ, δ < τ_pe + τ_mg →
      ∃ b y m : ℚ,
        meaningGap b m = 0 ∧
        δ < predErr b y ∧
        τ_pe < predErr b y ∧
        WithinLinearBudget τ_pe τ_mg b y m ∧
        ¬ WithinOrthogonalBox τ_pe τ_mg b y m ∧
        classifyBreach τ_pe τ_mg b y m = .factualOnlyBreach) ∧
    (0 < τ_pe → 0 ≤ τ_mg → ∀ δ : ℚ, δ < τ_pe + τ_mg →
      ∃ b y m : ℚ,
        predErr b y = 0 ∧
        δ < meaningGap b m ∧
        τ_mg < meaningGap b m ∧
        WithinLinearBudget τ_pe τ_mg b y m ∧
        ¬ WithinOrthogonalBox τ_pe τ_mg b y m ∧
        classifyBreach τ_pe τ_mg b y m = .meaningOnlyBreach) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro b y m ⟨h1, h2⟩
    unfold WithinLinearBudget
    linarith
  · intro b y m
    unfold WithinOrthogonalBox classifyBreach
    by_cases h1 : predErr b y ≤ τ_pe
    · by_cases h2 : meaningGap b m ≤ τ_mg
      · simp [h1, h2]
      · simp [h1, h2]
    · by_cases h2 : meaningGap b m ≤ τ_mg
      · simp [h1, h2]
      · simp [h1, h2]
  · intro b y m hpe hmg0
    refine ⟨?_, ?_⟩
    · intro ⟨hle, _⟩
      linarith
    · intro hτmg
      unfold classifyBreach
      rw [if_neg (not_le.mpr hpe), hmg0, if_pos hτmg]
  · intro b y m hmg hpe0
    refine ⟨?_, ?_⟩
    · intro ⟨_, hle⟩
      linarith
    · intro hτpe
      unfold classifyBreach
      rw [hpe0, if_pos hτpe, if_neg (not_le.mpr hmg)]
  · intro hpe_nn hmg_pos δ hδ
    obtain ⟨q, hqδ, hqpe, hqsum⟩ := exists_sq_above_max hpe_nn hmg_pos hδ
    have hpe_eq : predErr 0 q = q ^ 2 := by unfold predErr; ring
    have hmg_eq : meaningGap 0 0 = 0 := by unfold meaningGap; ring
    refine ⟨0, q, 0, hmg_eq, hpe_eq.symm ▸ hqδ, hpe_eq.symm ▸ hqpe, ?_, fun ⟨hle, _⟩ => by linarith, ?_⟩
    · unfold WithinLinearBudget; linarith
    · unfold classifyBreach; rw [if_neg (not_le.mpr (hpe_eq.symm ▸ hqpe)), hmg_eq, if_pos hmg_pos.le]
  · intro hpe_pos hmg_nn δ hδ
    obtain ⟨q, hqδ, hqmg, hqsum⟩ := exists_sq_above_max hmg_nn hpe_pos (by linarith)
    have hpe_eq : predErr 0 0 = 0 := by unfold predErr; ring
    have hmg_eq : meaningGap 0 q = q ^ 2 := by unfold meaningGap; ring
    refine ⟨0, 0, q, hpe_eq, hmg_eq.symm ▸ hqδ, hmg_eq.symm ▸ hqmg, ?_, fun ⟨_, hle⟩ => by linarith, ?_⟩
    · unfold WithinLinearBudget; linarith
    · unfold classifyBreach; rw [hpe_eq, if_pos hpe_pos.le, if_neg (not_le.mpr (hmg_eq.symm ▸ hqmg))]

/-! ## Section 7: Five-Tuple Breach Profile, Qualifier Routing, and Truth Invariance -/

/-- Five-tuple breach profile pairing the two orthogonal discrepancy channels
(`pe`, `mg`) with three handling qualifiers: channel reliability (`sourceTrust`),
available processing headroom (`capacity`), and action latitude (`agency`). -/
structure BreachProfile where
  pe : ℚ
  mg : ℚ
  sourceTrust : ℚ
  capacity : ℚ
  agency : ℚ

/-- Construct a `BreachProfile` directly from belief `b`, observation `y`,
meaning frame `m`, and handling qualifiers `(sourceTrust, capacity, agency)`. -/
def mkBreachProfile (b y m sourceTrust capacity agency : ℚ) : BreachProfile :=
  { pe := predErr b y
    mg := meaningGap b m
    sourceTrust := sourceTrust
    capacity := capacity
    agency := agency }

/-- Pure qualifier transformation replacing `(sourceTrust, capacity, agency)` on a
`BreachProfile` while keeping `(pe, mg)` fixed. -/
def withQualifiers (p : BreachProfile) (sourceTrust' capacity' agency' : ℚ) : BreachProfile :=
  { p with sourceTrust := sourceTrust', capacity := capacity', agency := agency' }

/-- Truth predicate stating that observation `y` matches external ground truth
`trueVal`. It depends exclusively on `(y, trueVal)` and never on handling qualifiers. -/
def FactHolds (y trueVal : ℚ) : Prop :=
  y = trueVal

/-- Full situational state bundling an observation `y`, external ground truth
`trueVal`, and the five-tuple `BreachProfile`. -/
structure QualifiedSituation where
  y : ℚ
  trueVal : ℚ
  profile : BreachProfile

/-- Qualifier-only transformation on a `QualifiedSituation`, updating
`(sourceTrust, capacity, agency)` while leaving `y`, `trueVal`, `pe`, and `mg`
strictly untouched. -/
def remapQualifiers (s : QualifiedSituation) (sourceTrust' capacity' agency' : ℚ) :
    QualifiedSituation :=
  { s with profile := withQualifiers s.profile sourceTrust' capacity' agency' }

/-- Safe handling routes selected by orthogonal breach detection together with
handling qualifiers `(capacity, sourceTrust, agency)`. -/
inductive HandlingRoute
  | holdAligned
  | stabilizeFirst
  | verifyChannel
  | deferExternal
  | reviseModel
  deriving DecidableEq, Repr

/-- Deterministic safe-handling router on a 5-tuple `BreachProfile` relative to
orthogonal thresholds `(τ_pe, τ_mg)` and qualifier floors `(C_min, T_min, A_min)`:
- If `pe ≤ τ_pe ∧ mg ≤ τ_mg`, return `.holdAligned`.
- Otherwise (at least one orthogonal channel is breached):
  1. If `capacity < C_min`, return `.stabilizeFirst`.
  2. Else if `sourceTrust < T_min`, return `.verifyChannel`.
  3. Else if `agency < A_min`, return `.deferExternal`.
  4. Else return `.reviseModel`. -/
def selectHandlingRoute (τ_pe τ_mg C_min T_min A_min : ℚ) (p : BreachProfile) : HandlingRoute :=
  if p.pe ≤ τ_pe ∧ p.mg ≤ τ_mg then
    .holdAligned
  else if p.capacity < C_min then
    .stabilizeFirst
  else if p.sourceTrust < T_min then
    .verifyChannel
  else if p.agency < A_min then
    .deferExternal
  else
    .reviseModel

/-- Qualifiers govern safe handling routes without altering factual truth:
1. Under any `(sourceTrust', capacity', agency')` transformation of any
   `QualifiedSituation`, `FactHolds` and the channel discrepancies `(pe, mg)`
   are strictly invariant.
2. When no orthogonal breach is present (`WithinOrthogonalBox`), `selectHandlingRoute`
   returns `.holdAligned` regardless of `(sourceTrust, capacity, agency)`.
3. Whenever an orthogonal breach is present (`¬ WithinOrthogonalBox`), varying
   `capacity`, `sourceTrust`, and `agency` across their floors strictly switches
   the safe handling route across `.stabilizeFirst`, `.verifyChannel`,
   `.deferExternal`, and `.reviseModel` (with `.stabilizeFirst`, `.verifyChannel`,
   and `.reviseModel` pairwise distinct), while `FactHolds` remains invariant.
4. Unconditional non-conflation of routing and truth: for every threshold tuple
   `(τ_pe, τ_mg, C_min, T_min, A_min)`, there exists a true situation whose
   qualifier-only remappings traverse `.stabilizeFirst`, `.verifyChannel`, and
   `.reviseModel` while preserving `FactHolds`, AND a false situation
   (`¬ FactHolds`) that still routes to `.reviseModel` under high qualifiers. -/
theorem qualifiers_govern_routing_without_altering_truth
    (τ_pe τ_mg C_min T_min A_min : ℚ) :
    (∀ (s : QualifiedSituation) (t' c' a' : ℚ),
      let s' := remapQualifiers s t' c' a'
      (FactHolds s'.y s'.trueVal ↔ FactHolds s.y s.trueVal) ∧
      s'.profile.pe = s.profile.pe ∧
      s'.profile.mg = s.profile.mg) ∧
    (∀ (b y m t c a : ℚ), WithinOrthogonalBox τ_pe τ_mg b y m →
      selectHandlingRoute τ_pe τ_mg C_min T_min A_min (mkBreachProfile b y m t c a) =
        .holdAligned) ∧
    (∀ (b y m trueVal : ℚ), ¬ WithinOrthogonalBox τ_pe τ_mg b y m →
      ∀ (t_low t_ok c_low c_ok a_low a_ok : ℚ),
        c_low < C_min → C_min ≤ c_ok →
        t_low < T_min → T_min ≤ t_ok →
        a_low < A_min → A_min ≤ a_ok →
        let s₀ : QualifiedSituation := ⟨y, trueVal, mkBreachProfile b y m t_ok c_ok a_ok⟩
        let s_stab := remapQualifiers s₀ t_ok c_low a_ok
        let s_ver  := remapQualifiers s₀ t_low c_ok a_ok
        let s_def  := remapQualifiers s₀ t_ok c_ok a_low
        let s_rev  := remapQualifiers s₀ t_ok c_ok a_ok
        selectHandlingRoute τ_pe τ_mg C_min T_min A_min s_stab.profile = .stabilizeFirst ∧
        selectHandlingRoute τ_pe τ_mg C_min T_min A_min s_ver.profile = .verifyChannel ∧
        selectHandlingRoute τ_pe τ_mg C_min T_min A_min s_def.profile = .deferExternal ∧
        selectHandlingRoute τ_pe τ_mg C_min T_min A_min s_rev.profile = .reviseModel ∧
        selectHandlingRoute τ_pe τ_mg C_min T_min A_min s_stab.profile ≠
          selectHandlingRoute τ_pe τ_mg C_min T_min A_min s_ver.profile ∧
        selectHandlingRoute τ_pe τ_mg C_min T_min A_min s_ver.profile ≠
          selectHandlingRoute τ_pe τ_mg C_min T_min A_min s_rev.profile ∧
        selectHandlingRoute τ_pe τ_mg C_min T_min A_min s_stab.profile ≠
          selectHandlingRoute τ_pe τ_mg C_min T_min A_min s_rev.profile ∧
        (FactHolds s_stab.y s_stab.trueVal ↔ FactHolds y trueVal) ∧
        (FactHolds s_ver.y s_ver.trueVal ↔ FactHolds y trueVal) ∧
        (FactHolds s_rev.y s_rev.trueVal ↔ FactHolds y trueVal)) ∧
    ((∃ s : QualifiedSituation,
      FactHolds s.y s.trueVal ∧
      selectHandlingRoute τ_pe τ_mg C_min T_min A_min
        (remapQualifiers s T_min (C_min - 1) A_min).profile = .stabilizeFirst ∧
      FactHolds (remapQualifiers s T_min (C_min - 1) A_min).y
        (remapQualifiers s T_min (C_min - 1) A_min).trueVal ∧
      selectHandlingRoute τ_pe τ_mg C_min T_min A_min
        (remapQualifiers s (T_min - 1) C_min A_min).profile = .verifyChannel ∧
      FactHolds (remapQualifiers s (T_min - 1) C_min A_min).y
        (remapQualifiers s (T_min - 1) C_min A_min).trueVal ∧
      selectHandlingRoute τ_pe τ_mg C_min T_min A_min
        (remapQualifiers s T_min C_min A_min).profile = .reviseModel ∧
      FactHolds (remapQualifiers s T_min C_min A_min).y
        (remapQualifiers s T_min C_min A_min).trueVal) ∧
     (∃ s : QualifiedSituation,
      ¬ FactHolds s.y s.trueVal ∧
      selectHandlingRoute τ_pe τ_mg C_min T_min A_min s.profile = .reviseModel)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro s t' c' a'
    exact ⟨Iff.rfl, rfl, rfl⟩
  · intro b y m t c a hbox
    have hbox' : predErr b y ≤ τ_pe ∧ meaningGap b m ≤ τ_mg := hbox
    unfold selectHandlingRoute mkBreachProfile
    dsimp only
    exact if_pos hbox'
  · intro b y m trueVal hbreach t_low t_ok c_low c_ok a_low a_ok hc_low hc_ok
      ht_low ht_ok ha_low ha_ok
    dsimp only
    have hbreach' : ¬ (predErr b y ≤ τ_pe ∧ meaningGap b m ≤ τ_mg) := hbreach
    have hstab :
        selectHandlingRoute τ_pe τ_mg C_min T_min A_min
          (remapQualifiers ⟨y, trueVal, mkBreachProfile b y m t_ok c_ok a_ok⟩
            t_ok c_low a_ok).profile = .stabilizeFirst := by
      unfold selectHandlingRoute remapQualifiers withQualifiers mkBreachProfile
      dsimp only
      rw [if_neg hbreach', if_pos hc_low]
    have hver :
        selectHandlingRoute τ_pe τ_mg C_min T_min A_min
          (remapQualifiers ⟨y, trueVal, mkBreachProfile b y m t_ok c_ok a_ok⟩
            t_low c_ok a_ok).profile = .verifyChannel := by
      unfold selectHandlingRoute remapQualifiers withQualifiers mkBreachProfile
      dsimp only
      rw [if_neg hbreach', if_neg (not_lt.mpr hc_ok), if_pos ht_low]
    have hdef :
        selectHandlingRoute τ_pe τ_mg C_min T_min A_min
          (remapQualifiers ⟨y, trueVal, mkBreachProfile b y m t_ok c_ok a_ok⟩
            t_ok c_ok a_low).profile = .deferExternal := by
      unfold selectHandlingRoute remapQualifiers withQualifiers mkBreachProfile
      dsimp only
      rw [if_neg hbreach', if_neg (not_lt.mpr hc_ok), if_neg (not_lt.mpr ht_ok), if_pos ha_low]
    have hrev :
        selectHandlingRoute τ_pe τ_mg C_min T_min A_min
          (remapQualifiers ⟨y, trueVal, mkBreachProfile b y m t_ok c_ok a_ok⟩
            t_ok c_ok a_ok).profile = .reviseModel := by
      unfold selectHandlingRoute remapQualifiers withQualifiers mkBreachProfile
      dsimp only
      rw [if_neg hbreach', if_neg (not_lt.mpr hc_ok), if_neg (not_lt.mpr ht_ok),
        if_neg (not_lt.mpr ha_ok)]
    refine ⟨hstab, hver, hdef, hrev, ?_, ?_, ?_, Iff.rfl, Iff.rfl, Iff.rfl⟩
    · rw [hstab, hver]
      intro h
      cases h
    · rw [hver, hrev]
      intro h
      cases h
    · rw [hstab, hrev]
      intro h
      cases h
  · let y₀ : ℚ := τ_pe ^ 2 + 1
    have hpe_gt : τ_pe < predErr 0 y₀ := by
      unfold predErr
      dsimp only [y₀]
      have h1 : (0 - (τ_pe ^ 2 + 1)) ^ 2 - τ_pe =
          τ_pe ^ 4 + τ_pe ^ 2 + (τ_pe - 1 / 2) ^ 2 + 3 / 4 := by ring
      have h2 : 0 ≤ (τ_pe ^ 2) ^ 2 := sq_nonneg _
      have h2' : τ_pe ^ 4 = (τ_pe ^ 2) ^ 2 := by ring
      have h3 : 0 ≤ τ_pe ^ 2 := sq_nonneg _
      have h4 : 0 ≤ (τ_pe - 1 / 2) ^ 2 := sq_nonneg _
      linarith
    have hbreach₀ : ¬ (predErr 0 y₀ ≤ τ_pe ∧ meaningGap 0 0 ≤ τ_mg) := by
      intro ⟨hle, _⟩
      linarith
    have hc_low : C_min - 1 < C_min := by linarith
    have ht_low : T_min - 1 < T_min := by linarith
    have hc_not_lt : ¬ C_min < C_min := not_lt.mpr le_rfl
    have ht_not_lt : ¬ T_min < T_min := not_lt.mpr le_rfl
    have ha_not_lt : ¬ A_min < A_min := not_lt.mpr le_rfl
    constructor
    · refine ⟨⟨y₀, y₀, mkBreachProfile 0 y₀ 0 T_min C_min A_min⟩, rfl, ?_, rfl, ?_, rfl, ?_, rfl⟩
      · unfold selectHandlingRoute remapQualifiers withQualifiers mkBreachProfile
        dsimp only
        rw [if_neg hbreach₀, if_pos hc_low]
      · unfold selectHandlingRoute remapQualifiers withQualifiers mkBreachProfile
        dsimp only
        rw [if_neg hbreach₀, if_neg hc_not_lt, if_pos ht_low]
      · unfold selectHandlingRoute remapQualifiers withQualifiers mkBreachProfile
        dsimp only
        rw [if_neg hbreach₀, if_neg hc_not_lt, if_neg ht_not_lt, if_neg ha_not_lt]
    · refine ⟨⟨y₀, y₀ + 1, mkBreachProfile 0 y₀ 0 T_min C_min A_min⟩, ?_, ?_⟩
      · intro h
        unfold FactHolds at h
        linarith
      · unfold selectHandlingRoute mkBreachProfile
        dsimp only
        rw [if_neg hbreach₀, if_neg hc_not_lt, if_neg ht_not_lt, if_neg ha_not_lt]

/-! ## Section 8: Myopic Short-Run Relief vs. Long-Run Reality Contact -/

/-- Discrete-time updating regime comparing two forms of false resonance against
truthful partial co-revision:
- `falseResonanceSuppress`: suppresses evidence precision (`w_e' = 0`) and keeps
  belief and frame anchored at `m`.
- `falseResonanceDistort`: replaces discordant observation `y` with frame-aligned
  surrogate `y' = m` (keeping weights `(w_e, w_m)`) and anchors belief and frame at `m`.
- `truthfulResonance`: retains positive evidence precision `w_e > 0`, confronts
  true `y`, and applies coupled co-revision with partial honest step `0 < α < 1`. -/
inductive ResonanceStrategy
  | falseResonanceSuppress
  | falseResonanceDistort
  | truthfulResonance
  deriving DecidableEq, Repr

/-- Belief trajectory `b_n` under each resonance strategy. -/
def strategyBelief (w_e w_m α y m : ℚ) : ResonanceStrategy → ℕ → ℚ
  | .falseResonanceSuppress, _ => m
  | .falseResonanceDistort, _ => m
  | .truthfulResonance, n => coReviseBelief w_e w_m α y m n

/-- Meaning-frame trajectory `m_n` under each resonance strategy. -/
def strategyFrame (w_e w_m α y m : ℚ) : ResonanceStrategy → ℕ → ℚ
  | .falseResonanceSuppress, _ => m
  | .falseResonanceDistort, _ => m
  | .truthfulResonance, n => coReviseFrame w_e w_m α y m n

/-- Subjective cognitive pressure experienced at step `n` under each strategy's
internal weights and internal observation. -/
def subjectiveLoad (w_e w_m α y m : ℚ) (s : ResonanceStrategy) (n : ℕ) : ℚ :=
  match s with
  | .falseResonanceSuppress => totalLoad 0 w_m m y m
  | .falseResonanceDistort => totalLoad w_e w_m m m m
  | .truthfulResonance =>
      totalLoad w_e w_m (coReviseBelief w_e w_m α y m n) y (coReviseFrame w_e w_m α y m n)

/-- True factual prediction error at step `n` evaluated against external reality `y`. -/
def trueFactualErr (w_e w_m α y m : ℚ) (s : ResonanceStrategy) (n : ℕ) : ℚ :=
  predErr (strategyBelief w_e w_m α y m s n) y

/-- Asymptotic reality-contact predicate: true factual prediction error against
external reality `y` converges to `0`. -/
def AchievesRealityContact (w_e w_m α y m : ℚ) (s : ResonanceStrategy) : Prop :=
  ∀ ε : ℚ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → trueFactualErr w_e w_m α y m s n < ε

/-- Both false-resonance strategies maintain zero internal meaning-frame gap at
every step by freezing belief and frame at `m`, whereas truthful resonance closes
the meaning-frame gap asymptotically alongside factual error. -/
theorem false_resonance_masks_factual_error_with_zero_meaning_gap
    {w_e w_m α : ℚ}
    (hw_e : 0 < w_e) (hw_m : 0 < w_m) (hα_pos : 0 < α) (hα_lt : α < 1)
    {y m : ℚ} (hne : y ≠ m) :
    (∀ n : ℕ,
      meaningGap (strategyBelief w_e w_m α y m .falseResonanceSuppress n)
        (strategyFrame w_e w_m α y m .falseResonanceSuppress n) = 0) ∧
    (∀ n : ℕ,
      meaningGap (strategyBelief w_e w_m α y m .falseResonanceDistort n)
        (strategyFrame w_e w_m α y m .falseResonanceDistort n) = 0) ∧
    (∀ ε : ℚ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      meaningGap (strategyBelief w_e w_m α y m .truthfulResonance n)
        (strategyFrame w_e w_m α y m .truthfulResonance n) < ε) := by
  have hconv := coupled_truth_revision_converges_monotonically hw_e hw_m hα_pos hα_lt.le hne
  refine ⟨?_, ?_, ?_⟩
  · intro _
    unfold strategyBelief strategyFrame meaningGap
    ring
  · intro _
    unfold strategyBelief strategyFrame meaningGap
    ring
  · intro ε hε
    obtain ⟨N, hN⟩ := hconv.2.2.2.2.1 ε hε
    exact ⟨N, fun n hn => (hN n hn).2.1⟩

/-- Myopic scalar short-run pressure minimization vs. long-run reality contact:
whenever `w_e > 0`, `w_m > 0`, partial honest step `0 < α < 1`, and `y ≠ m`:
1. Both false-resonance strategies (suppressing `w_e' = 0` or distorting `y' = m`)
   immediately drop step-0 subjective pressure to `0` while keeping true factual
   error permanently locked at `(m - y) ^ 2 > 0` for all `n`.
2. Truthful resonance incurs strictly positive step-0 subjective pressure
   `minStress w_e w_m y m > 0` (while already achieving strictly lower step-0
   factual error than `(m - y) ^ 2`), strictly decreases true factual error at
   every step, and drives subjective pressure asymptotically to `0`.
3. Every strictly increasing scalar cost `J : ℚ → ℚ` applied to step-0 subjective
   pressure strictly prefers both false-resonance strategies over truthful
   resonance at `t = 0`.
4. Every step-0 subjective-pressure minimizer `s_opt` cannot be `.truthfulResonance`
   and must be one of the two false-resonance strategies.
5. Conversely, requiring long-run reality-contact (`AchievesRealityContact`)
   uniquely separates `.truthfulResonance` from both false-resonance strategies. -/
theorem scalar_short_run_relief_prefers_false_resonance_over_truth
    {w_e w_m α : ℚ}
    (hw_e : 0 < w_e) (hw_m : 0 < w_m) (hα_pos : 0 < α) (hα_lt : α < 1)
    {y m : ℚ} (hne : y ≠ m) :
    (subjectiveLoad w_e w_m α y m .falseResonanceSuppress 0 = 0 ∧
      subjectiveLoad w_e w_m α y m .falseResonanceDistort 0 = 0 ∧
      0 < (m - y) ^ 2 ∧
      (∀ n : ℕ, trueFactualErr w_e w_m α y m .falseResonanceSuppress n = (m - y) ^ 2) ∧
      (∀ n : ℕ, trueFactualErr w_e w_m α y m .falseResonanceDistort n = (m - y) ^ 2)) ∧
    (subjectiveLoad w_e w_m α y m .truthfulResonance 0 = minStress w_e w_m y m ∧
      0 < minStress w_e w_m y m ∧
      trueFactualErr w_e w_m α y m .truthfulResonance 0 < (m - y) ^ 2 ∧
      (∀ n : ℕ, trueFactualErr w_e w_m α y m .truthfulResonance (n + 1) <
        trueFactualErr w_e w_m α y m .truthfulResonance n) ∧
      (∀ ε : ℚ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
        subjectiveLoad w_e w_m α y m .truthfulResonance n < ε)) ∧
    (∀ J : ℚ → ℚ, StrictMono J →
      J (subjectiveLoad w_e w_m α y m .falseResonanceSuppress 0) <
        J (subjectiveLoad w_e w_m α y m .truthfulResonance 0) ∧
      J (subjectiveLoad w_e w_m α y m .falseResonanceDistort 0) <
        J (subjectiveLoad w_e w_m α y m .truthfulResonance 0)) ∧
    (∀ s_opt : ResonanceStrategy,
      (∀ s : ResonanceStrategy,
        subjectiveLoad w_e w_m α y m s_opt 0 ≤ subjectiveLoad w_e w_m α y m s 0) →
      s_opt ≠ .truthfulResonance ∧
      (s_opt = .falseResonanceSuppress ∨ s_opt = .falseResonanceDistort)) ∧
    (∀ s : ResonanceStrategy,
      AchievesRealityContact w_e w_m α y m s ↔ s = .truthfulResonance) := by
  have hsum_pos : 0 < w_e + w_m := by linarith
  have hsq_ym_pos : 0 < (y - m) ^ 2 := sq_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hsq_my_eq : (m - y) ^ 2 = (y - m) ^ 2 := by ring
  have hsq_my_pos : 0 < (m - y) ^ 2 := by linarith
  have hsup0 : subjectiveLoad w_e w_m α y m .falseResonanceSuppress 0 = 0 := by
    unfold subjectiveLoad totalLoad predErr meaningGap
    ring
  have hdis0 : subjectiveLoad w_e w_m α y m .falseResonanceDistort 0 = 0 := by
    unfold subjectiveLoad totalLoad predErr meaningGap
    ring
  have htru0 : subjectiveLoad w_e w_m α y m .truthfulResonance 0 = minStress w_e w_m y m := by
    unfold subjectiveLoad
    change totalLoad w_e w_m (optimalBelief w_e w_m y m) y m = minStress w_e w_m y m
    exact totalLoad_at_optimalBelief hw_e hw_m.le y m
  have hstress_pos : 0 < minStress w_e w_m y m := by
    unfold minStress
    exact mul_pos (div_pos (mul_pos hw_e hw_m) hsum_pos) hsq_ym_pos
  have hconv := coupled_truth_revision_converges_monotonically hw_e hw_m hα_pos hα_lt.le hne
  refine ⟨⟨hsup0, hdis0, hsq_my_pos, fun _ => rfl, fun _ => rfl⟩, ?_, ?_, ?_, ?_⟩
  · refine ⟨htru0, hstress_pos, ?_, hconv.2.1, ?_⟩
    · change predErr (optimalBelief w_e w_m y m) y < (m - y) ^ 2
      rw [predErr_at_optimalBelief hw_e hw_m.le, hsq_my_eq]
      have hfrac_lt : w_m / (w_e + w_m) < 1 := (div_lt_one hsum_pos).mpr (by linarith)
      have hfrac_nn : 0 ≤ w_m / (w_e + w_m) := div_nonneg hw_m.le hsum_pos.le
      have hfrac_sq_lt : (w_m / (w_e + w_m)) ^ 2 < 1 := by
        rw [sq]
        exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hfrac_lt.le hfrac_nn) (by linarith)
      have hmul := mul_lt_mul_of_pos_right hfrac_sq_lt hsq_ym_pos
      linarith
    · intro ε hε
      obtain ⟨N, hN⟩ := hconv.2.2.2.2.1 ε hε
      exact ⟨N, fun n hn => (hN n hn).2.2⟩
  · intro J hJ
    rw [hsup0, hdis0, htru0]
    exact ⟨hJ hstress_pos, hJ hstress_pos⟩
  · intro s_opt hmin
    cases s_opt with
    | falseResonanceSuppress =>
      refine ⟨?_, Or.inl rfl⟩
      intro h
      cases h
    | falseResonanceDistort =>
      refine ⟨?_, Or.inr rfl⟩
      intro h
      cases h
    | truthfulResonance =>
      have hle := hmin .falseResonanceSuppress
      rw [htru0, hsup0] at hle
      linarith
  · intro s
    constructor
    · intro hrc
      cases s with
      | falseResonanceSuppress =>
        obtain ⟨N, hN⟩ := hrc ((m - y) ^ 2) hsq_my_pos
        have hlt : trueFactualErr w_e w_m α y m .falseResonanceSuppress N < (m - y) ^ 2 :=
          hN N le_rfl
        have heq : trueFactualErr w_e w_m α y m .falseResonanceSuppress N = (m - y) ^ 2 := rfl
        linarith
      | falseResonanceDistort =>
        obtain ⟨N, hN⟩ := hrc ((m - y) ^ 2) hsq_my_pos
        have hlt : trueFactualErr w_e w_m α y m .falseResonanceDistort N < (m - y) ^ 2 :=
          hN N le_rfl
        have heq : trueFactualErr w_e w_m α y m .falseResonanceDistort N = (m - y) ^ 2 := rfl
        linarith
      | truthfulResonance =>
        rfl
    · intro hs
      rw [hs]
      intro ε hε
      obtain ⟨N, hN⟩ := hconv.2.2.2.2.1 ε hε
      exact ⟨N, fun n hn => (hN n hn).1⟩

end DDF.FrontierDiscovery.TwoChannelPredictionErrorAndMeaningGap
