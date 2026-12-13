import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Tactic
import DDF.Foundations.OrderAndLattices
import DDF.Foundations.FiniteProbabilityAndTilting

/-!
# Retraining Label Contamination, Provenance Capability Lattices, Lost-ACK Idempotency, and Zero-Breach Permanent Accusation

Standalone mathematical formalization of three coupled digital-systems and
public-responsibility mechanisms:

## Part I: Self-Reinforcing Unchallenged-Refusal Training-Label Contamination (Self-Blinding Audit Mirage)

Models a discrete-time automated-denial classifier retraining loop (`t : ℕ`) with
true fraud prevalence `π ∈ (0, 1)`, true-positive rate `s ∈ (0, 1]`, initial
false-positive denial rate `f₀ ∈ (0, 1)`, unchallenged silent false-denial
fraction `u ∈ (0, 1)`, and retraining drift gain `γ ∈ (0, 1]`:

- `contaminatedFPR f₀ u γ (t + 1) = f_t + γ * u * f_t * (1 - f_t)`.
- `truePrecision π s f = (π * s) / (π * s + (1 - π) * f)`.
- `apparentPrecision π s u f = (π * s + (1 - π) * u * f) / (π * s + (1 - π) * f)`.

Core results proved in Part I:
1. **Strict True-Error Inflation and True-Precision Collapse
   (`unchallenged_refusal_retraining_inflates_true_fpr_and_drops_true_precision`)**:
   At every retraining step `t`, `f_t` remains in `(0, 1)`, `flaggedRate π s f_t`
   remains in `(0, 1)`, `f_t < f_{t+1}` strictly, `truePrecision π s f_{t+1} < truePrecision π s f_t`
   strictly, and `1 - f_t ≤ (1 - f₀) * (1 - γ * u * f₀) ^ t` so `f_t` approaches
   `1` arbitrarily closely.
2. **Self-Blinding Apparent-Precision Mirage
   (`apparent_flagged_precision_strictly_rises_or_exceeds_true_precision`)**:
   - Exact positive audit bias:
     `apparentPrecision π s u f_t - truePrecision π s f_t = ((1 - π) * u * f_t) / (π * s + (1 - π) * f_t) > 0`,
     and this excess bias strictly grows at every retraining step `t → t + 1`.
   - Artificial floor, damping, and finite-time regime separation:
     `apparentPrecision π s u f_t = u + (1 - u) * truePrecision π s f_t > u`,
     locking reported precision strictly above `u` while masking fraction `u` of
     every drop in true precision; whenever the asymptotic limit
     `truePrecision π s 1 < u`, there exists a finite round `T` past which
     `truePrecision π s f_t < u < apparentPrecision π s u f_t`.
   - Exact incremental mirage reversal: for any drift increment `Δf > 0`,
     comparing a cleanly audited pre-drift baseline `truePrecision π s f` against
     `incrementalApparentPrecision π s u f Δf` (where the added drift `Δf` goes
     unchallenged at fraction `u`) strictly raises reported precision above
     pre-drift true precision if and only if `truePrecision π s f < u`.
   - Exact multi-round sign reversal under confirmation asymmetry: for any
     two-channel audit `auditPrecision π s v u f = (π * s * v + (1 - π) * u * f) / flaggedRate π s f`
     with true-positive confirmation rate `v < u`, apparent audited precision
     strictly rises at every retraining step while true precision strictly falls.
3. **External Random-Sample Ground-Truth Audit Necessity
   (`external_random_sample_audit_tracks_true_precision_downward`)**:
   Setting audit contamination `u_aud = 0` recovers `truePrecision` identically
   and tracks retraining degradation strictly downward at every step; conversely,
   for any `0 < f`, `apparentPrecision π s u_aud f = truePrecision π s f ↔ u_aud = 0`.

## Part II: Retrieved-Data Capability Lattice and Lost-ACK Retry Idempotency

1. **Provenance-Gated Capability Lattice
   (`unfiltered_retrieved_data_breaks_tool_confinement`,
   `provenance_capability_lattice_enforces_confinement`)**:
   Formalizes the two-level provenance lattice `Prov` (`untrustedRetrieved < authorizedPrincipal`)
   with `LinearOrder` and `BoundedOrder` (hence `DistribLattice` with taint-propagating
   meet `p ⊓ untrustedRetrieved = untrustedRetrieved`), command streams
   `CommandStream Action := List (Prov × Action)`, and an allowed capability set
   `AllowedTools : Set Action`.
   - Under `flatContextExecute`, valid operator credentials (`credValid = true`)
     and compliant operator commands (`∀ a ∈ authCmds, a ∈ AllowedTools`) keep
     the pre-injection stream confined to `AllowedTools`, yet appending any
     untrusted retrieved payload containing `a_bad ∉ AllowedTools` triggers an
     unauthorized tool invocation and breaks tool confinement (indirect prompt
     injection).
   - Under `provenanceGatedExecute`, arbitrary untrusted retrieved payloads satisfy
     exact non-interference, cannot alter executed commands, cannot trigger any
     action outside `AllowedTools`, and any tainted meet token
     `authorizedPrincipal ⊓ untrustedRetrieved` loses execution privilege; adding
     an explicit capability filter (`capabilityLatticeExecute`) enforces
     unconditional confinement over all streams.
2. **Lost-ACK Retry Idempotency
   (`unkeyed_retry_duplicates_effect_idempotency_key_preserves_exact_once`)**:
   Models a distributed debit channel where an executed debit can lose its return
   acknowledgment (`ackLost = true`), triggering `k` client retries.
   - An unkeyed handler executes `k + 1` debits with `totalDebited = (k + 1) * amount > amount`
     whenever `1 ≤ k` and `0 < amount`.
   - A transaction-ID idempotency ledger (`seenTxIds : Finset TxId`) guarantees
     exact-once execution (`totalDebited = amount`, `debitCount = 1`) for all
     retry counts `k : ℕ` and both `ackLost = true` and `ackLost = false`, while
     still executing distinct transaction IDs independently.

## Part III: Privacy-vs-Cybersecurity Orthogonality and Zero-Breach Permanent Accusation

Models a digital public-record registry `PublicRecordRegistry` parameterized by
cybersecurity breach probability `p_breach`, factual accuracy `α`, retention
horizon `T_ret : Option ℕ` (`none` = indefinite retention), and cross-context
linkage weight `κ`, paired with a rehabilitated citizen's decaying post-reform
recidivism hazard `r(t) = r₀ * ρ ^ t` (`0 < ρ < 1`) and exclusion threshold
`τ > 0`:

1. **Zero-Breach 100%-Accurate Indefinite-Retention Permanent Accusation
   (`zero_breach_accurate_indefinite_retention_causes_unbounded_false_exclusion`)**:
   Even at `p_breach = 0` and `α = 1`, indefinite retention (`T_ret = none`) with
   `κ ≥ τ` guarantees a rehabilitation horizon `T_rehab` past which true risk stays
   strictly below `min ε τ`, yet every post-rehabilitation period triggers exclusion
   with exact cumulative false exclusion `∑ t ∈ Ico T_rehab (T_rehab + N), 1 = N`,
   exceeding every finite bound `M : ℕ`.
2. **Finite Context-Scoped Retention Restores Recourse
   (`finite_retention_horizon_caps_false_exclusion_and_restores_reentry`,
   `privacy_recourse_orthogonal_to_cybersecurity_and_accuracy`,
   `context_scoped_linkage_eliminates_exclusion_without_falsifying_record`)**:
   Imposing `T_ret = some H` yields `0` exclusions for all `t > H` and caps
   post-rehabilitation exclusions uniformly at the tight ceiling `H + 1 - T_rehab`
   (attained exactly once `H + 1 ≤ T_rehab + N` and `τ ≤ κ`), restoring moral
   re-entry at identical `p_breach = 0` and unchanged `α = 1` without falsifying
   historical records.

## Explicit Modeling Boundaries

- **Part I boundary (`v = 1` vs. `v < u` and incremental drift)**: For fixed
  `v = 1` (`apparentPrecision π s u f = u + (1 - u) * truePrecision π s f`) with
  `u < 1`, cumulative `apparentPrecision` decreases monotonically toward the
  floor `u` (at damped rate `1 - u`) rather than rising directly; strict upward
  reversal of reported precision occurs in the incremental unchallenged expansion
  comparison (`truePrecision π s f < u`) and in the two-channel confirmation
  audit (`v < u`), while at `u = 1` cumulative `apparentPrecision` freezes at `1`.
  All four regimes are proved explicitly without conflation.
- **Part II boundary**: The two-level lattice models discrete token provenance
  and deterministic command filtering; multi-level hierarchical delegation,
  probabilistic classifiers, and Byzantine network partitions are outside this
  finite algebraic model. The lost-ACK ledger assumes client retries preserve the
  same `txId` and that server commits update `seenTxIds` atomically with the debit.
- **Part III boundary**: Post-reform recidivism hazard `r(t) = r₀ * ρ ^ t` models
  monotone geometric decay over discrete periods; non-monotone hazard shocks or
  multi-incident record histories require stateful risk processes. Exclusion
  orthogonality characterizes structural independence of lawful-access linkage
  harm from unauthorized breach probability `p_breach` and record accuracy `α`.
-/

namespace DDF.FrontierDiscovery.RetrainingContaminationCapabilityLatticeAndPermanentAccusation

open scoped BigOperators
open DDF.Foundations.OrderAndLattices (FinRanked)
open DDF.Foundations.FiniteProbabilityAndTilting (weighted_two_stratum_mediant_shift)

/-! ## Part I: Self-Reinforcing Unchallenged-Refusal Retraining Contamination -/

section RetrainingContamination

/-- Discrete-time false-positive denial rate `f_t` under self-reinforcing
retraining where unchallenged false denials (fraction `u` of false positives)
are recycled as positive fraud labels with retraining drift gain `γ`. -/
noncomputable def contaminatedFPR (f₀ u γ : ℝ) : ℕ → ℝ
  | 0 => f₀
  | t + 1 =>
    contaminatedFPR f₀ u γ t +
      γ * u * contaminatedFPR f₀ u γ t * (1 - contaminatedFPR f₀ u γ t)

/-- Total flagged-denial rate `π * s + (1 - π) * f`, combining true positives
`π * s` and false-positive denials `(1 - π) * f`. -/
noncomputable def flaggedRate (π s f : ℝ) : ℝ :=
  π * s + (1 - π) * f

/-- True precision (true positive predictive value) among flagged denials:
`(π * s) / (π * s + (1 - π) * f)`. -/
noncomputable def truePrecision (π s f : ℝ) : ℝ :=
  (π * s) / flaggedRate π s f

/-- Flagged-only apparent precision when unchallenged false denials (fraction `u`
of false positives) are treated as confirmed fraud:
`(π * s + (1 - π) * u * f) / (π * s + (1 - π) * f)`. -/
noncomputable def apparentPrecision (π s u f : ℝ) : ℝ :=
  (π * s + (1 - π) * u * f) / flaggedRate π s f

/-- Excess audit bias of flagged-only apparent precision over true precision. -/
noncomputable def apparentBias (π s u f : ℝ) : ℝ :=
  apparentPrecision π s u f - truePrecision π s f

/-- Apparent precision after expanding an initially cleanly audited baseline
(at false-positive rate `f`) by `Δf` additional false denials of which fraction
`u` go unchallenged and are counted as confirmed fraud. -/
noncomputable def incrementalApparentPrecision (π s u f Δf : ℝ) : ℝ :=
  (π * s + (1 - π) * u * Δf) / flaggedRate π s (f + Δf)

/-- Two-channel confirmation audit precision where true positives are confirmed
at rate `v` and unchallenged false denials are auto-confirmed at rate `u`. -/
noncomputable def auditPrecision (π s v u f : ℝ) : ℝ :=
  (π * s * v + (1 - π) * u * f) / flaggedRate π s f

/-- Whenever `0 < π < 1`, `0 < s`, and `0 ≤ f`, the total flagged-denial rate is
strictly positive. -/
theorem flaggedRate_pos
    {π s f : ℝ} (hπ0 : 0 < π) (hπ1 : π < 1) (hs0 : 0 < s) (hf0 : 0 ≤ f) :
    0 < flaggedRate π s f := by
  dsimp only [flaggedRate]
  have h1 : 0 < π * s := mul_pos hπ0 hs0
  have h2 : 0 ≤ (1 - π) * f := mul_nonneg (sub_pos.mpr hπ1).le hf0
  linarith

/-- Whenever `0 < π < 1`, `s ≤ 1`, and `f < 1`, the total flagged-denial rate is
strictly less than `1`. -/
theorem flaggedRate_lt_one
    {π s f : ℝ} (hπ0 : 0 < π) (hπ1 : π < 1) (hs1 : s ≤ 1) (hf1 : f < 1) :
    flaggedRate π s f < 1 := by
  dsimp only [flaggedRate]
  have h1 : 0 ≤ π * (1 - s) := mul_nonneg hπ0.le (sub_nonneg.mpr hs1)
  have h2 : 0 < (1 - π) * (1 - f) := mul_pos (sub_pos.mpr hπ1) (sub_pos.mpr hf1)
  have hgap : 1 - (π * s + (1 - π) * f) = π * (1 - s) + (1 - π) * (1 - f) := by ring
  linarith

/-- Under `0 < f₀ < 1`, `0 < u < 1`, and `0 < γ ≤ 1`, the contaminated
false-positive trajectory stays strictly inside `(0, 1)` at every round `t`. -/
theorem contaminatedFPR_mem_Ioo
    {f₀ u γ : ℝ} (hf0 : 0 < f₀) (hf1 : f₀ < 1)
    (hu0 : 0 < u) (hu1 : u < 1) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) :
    ∀ t : ℕ, 0 < contaminatedFPR f₀ u γ t ∧ contaminatedFPR f₀ u γ t < 1 := by
  intro t
  induction t with
  | zero =>
    exact ⟨hf0, hf1⟩
  | succ k ih =>
    have hstep_pos :
        0 < γ * u * contaminatedFPR f₀ u γ k * (1 - contaminatedFPR f₀ u γ k) :=
      mul_pos (mul_pos (mul_pos hγ0 hu0) ih.1) (sub_pos.mpr ih.2)
    have hγu_pos : 0 < γ * u := mul_pos hγ0 hu0
    have hγu_le : γ * u ≤ 1 * u := mul_le_mul_of_nonneg_right hγ1 hu0.le
    have hγu_lt : γ * u < 1 := by linarith
    have hγuf_lt : γ * u * contaminatedFPR f₀ u γ k < 1 := by
      have hmul : γ * u * contaminatedFPR f₀ u γ k < γ * u * 1 :=
        mul_lt_mul_of_pos_left ih.2 hγu_pos
      linarith
    have hrem :
        1 - (contaminatedFPR f₀ u γ k +
          γ * u * contaminatedFPR f₀ u γ k * (1 - contaminatedFPR f₀ u γ k)) =
        (1 - contaminatedFPR f₀ u γ k) * (1 - γ * u * contaminatedFPR f₀ u γ k) := by
      ring
    have hrem_pos :
        0 < (1 - contaminatedFPR f₀ u γ k) * (1 - γ * u * contaminatedFPR f₀ u γ k) :=
      mul_pos (sub_pos.mpr ih.2) (sub_pos.mpr hγuf_lt)
    simp only [contaminatedFPR]
    exact ⟨by linarith, by linarith⟩

/-- Each retraining round strictly inflates the true false-positive denial rate. -/
theorem contaminatedFPR_strict_step
    {f₀ u γ : ℝ} (hf0 : 0 < f₀) (hf1 : f₀ < 1)
    (hu0 : 0 < u) (hu1 : u < 1) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (t : ℕ) :
    contaminatedFPR f₀ u γ t < contaminatedFPR f₀ u γ (t + 1) := by
  have ht := contaminatedFPR_mem_Ioo hf0 hf1 hu0 hu1 hγ0 hγ1 t
  have hstep_pos :
      0 < γ * u * contaminatedFPR f₀ u γ t * (1 - contaminatedFPR f₀ u γ t) :=
    mul_pos (mul_pos (mul_pos hγ0 hu0) ht.1) (sub_pos.mpr ht.2)
  simp only [contaminatedFPR]
  linarith

/-- The contaminated false-positive denial trajectory is strictly increasing in `t`. -/
theorem contaminatedFPR_strictMono
    {f₀ u γ : ℝ} (hf0 : 0 < f₀) (hf1 : f₀ < 1)
    (hu0 : 0 < u) (hu1 : u < 1) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) :
    StrictMono (contaminatedFPR f₀ u γ) :=
  strictMono_nat_of_lt_succ (contaminatedFPR_strict_step hf0 hf1 hu0 hu1 hγ0 hγ1)

/-- The remaining non-denial headroom `1 - f_t` contracts geometrically at rate
at least `1 - γ * u * f₀ ∈ (0, 1)`. -/
theorem contaminatedFPR_one_sub_le_geom
    {f₀ u γ : ℝ} (hf0 : 0 < f₀) (hf1 : f₀ < 1)
    (hu0 : 0 < u) (hu1 : u < 1) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (t : ℕ) :
    1 - contaminatedFPR f₀ u γ t ≤ (1 - f₀) * (1 - γ * u * f₀) ^ t := by
  have hmono := (contaminatedFPR_strictMono hf0 hf1 hu0 hu1 hγ0 hγ1).monotone
  have hγu_pos : 0 < γ * u := mul_pos hγ0 hu0
  have hγu_le : γ * u ≤ 1 * u := mul_le_mul_of_nonneg_right hγ1 hu0.le
  have hγu_lt : γ * u < 1 := by linarith
  have hγuf0_lt : γ * u * f₀ < 1 := by
    have hmul : γ * u * f₀ < γ * u * 1 := mul_lt_mul_of_pos_left hf1 hγu_pos
    linarith
  have hc_pos : 0 < 1 - γ * u * f₀ := sub_pos.mpr hγuf0_lt
  induction t with
  | zero =>
    simp only [contaminatedFPR, pow_zero, mul_one]
    exact le_rfl
  | succ k ih =>
    have hk := contaminatedFPR_mem_Ioo hf0 hf1 hu0 hu1 hγ0 hγ1 k
    have hf0_le : f₀ ≤ contaminatedFPR f₀ u γ k := hmono (Nat.zero_le k)
    have hmul_le : γ * u * f₀ ≤ γ * u * contaminatedFPR f₀ u γ k :=
      mul_le_mul_of_nonneg_left hf0_le hγu_pos.le
    have hfac_le : 1 - γ * u * contaminatedFPR f₀ u γ k ≤ 1 - γ * u * f₀ := by linarith
    have hstep_eq :
        1 - contaminatedFPR f₀ u γ (k + 1) =
          (1 - contaminatedFPR f₀ u γ k) * (1 - γ * u * contaminatedFPR f₀ u γ k) := by
      simp only [contaminatedFPR]
      ring
    calc
      1 - contaminatedFPR f₀ u γ (k + 1)
          = (1 - contaminatedFPR f₀ u γ k) * (1 - γ * u * contaminatedFPR f₀ u γ k) := hstep_eq
      _ ≤ (1 - contaminatedFPR f₀ u γ k) * (1 - γ * u * f₀) :=
            mul_le_mul_of_nonneg_left hfac_le (sub_pos.mpr hk.2).le
      _ ≤ ((1 - f₀) * (1 - γ * u * f₀) ^ k) * (1 - γ * u * f₀) :=
            mul_le_mul_of_nonneg_right ih hc_pos.le
      _ = (1 - f₀) * (1 - γ * u * f₀) ^ (k + 1) := by
            rw [pow_succ (1 - γ * u * f₀) k]
            ring

/-- Under `0 < f₀ < 1`, `0 < u < 1`, and `0 < γ ≤ 1`, for every tolerance `δ > 0`,
there exists a finite retraining round `T` past which `contaminatedFPR f₀ u γ t`
stays strictly above `1 - δ`. -/
theorem exists_contaminatedFPR_gt_one_sub
    {f₀ u γ δ : ℝ} (hf0 : 0 < f₀) (hf1 : f₀ < 1)
    (hu0 : 0 < u) (hu1 : u < 1) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (hδ : 0 < δ) :
    ∃ T : ℕ, ∀ t : ℕ, T ≤ t → 1 - δ < contaminatedFPR f₀ u γ t := by
  have hGeom := contaminatedFPR_one_sub_le_geom hf0 hf1 hu0 hu1 hγ0 hγ1
  have h1mf0 : 0 < 1 - f₀ := sub_pos.mpr hf1
  have hγu_pos : 0 < γ * u := mul_pos hγ0 hu0
  have hγu_le : γ * u ≤ 1 * u := mul_le_mul_of_nonneg_right hγ1 hu0.le
  have hγu_lt : γ * u < 1 := by linarith
  have hγuf0_pos : 0 < γ * u * f₀ := mul_pos hγu_pos hf0
  have hγuf0_lt : γ * u * f₀ < 1 := by
    have hmul : γ * u * f₀ < γ * u * 1 := mul_lt_mul_of_pos_left hf1 hγu_pos
    linarith
  have hc_pos : 0 < 1 - γ * u * f₀ := sub_pos.mpr hγuf0_lt
  have hc_lt : 1 - γ * u * f₀ < 1 := by linarith
  obtain ⟨T, hT⟩ := exists_pow_lt_of_lt_one (div_pos hδ h1mf0) hc_lt
  refine ⟨T, fun t ht => ?_⟩
  have hpow_le : (1 - γ * u * f₀) ^ t ≤ (1 - γ * u * f₀) ^ T :=
    pow_le_pow_of_le_one hc_pos.le hc_lt.le ht
  have hpow_lt : (1 - γ * u * f₀) ^ t < δ / (1 - f₀) := lt_of_le_of_lt hpow_le hT
  have hmul_lt : (1 - f₀) * (1 - γ * u * f₀) ^ t < (1 - f₀) * (δ / (1 - f₀)) :=
    mul_lt_mul_of_pos_left hpow_lt h1mf0
  have hcancel : (1 - f₀) * (δ / (1 - f₀)) = δ := mul_div_cancel₀ δ h1mf0.ne'
  have hbound := hGeom t
  linarith

/-- Exact closed-form drop in `truePrecision` between two false-positive rates `f₁` and `f₂`. -/
theorem truePrecision_sub_exact
    {π s f₁ f₂ : ℝ}
    (hden₁ : flaggedRate π s f₁ ≠ 0) (hden₂ : flaggedRate π s f₂ ≠ 0) :
    truePrecision π s f₁ - truePrecision π s f₂ =
      (π * s * (1 - π) * (f₂ - f₁)) / (flaggedRate π s f₁ * flaggedRate π s f₂) := by
  dsimp only [truePrecision]
  rw [eq_div_iff (mul_ne_zero hden₁ hden₂)]
  calc
    (π * s / flaggedRate π s f₁ - π * s / flaggedRate π s f₂) *
        (flaggedRate π s f₁ * flaggedRate π s f₂)
        = (π * s / flaggedRate π s f₁ * flaggedRate π s f₁) * flaggedRate π s f₂ -
          (π * s / flaggedRate π s f₂ * flaggedRate π s f₂) * flaggedRate π s f₁ := by ring
    _ = π * s * flaggedRate π s f₂ - π * s * flaggedRate π s f₁ := by
          rw [div_mul_cancel₀ _ hden₁, div_mul_cancel₀ _ hden₂]
    _ = π * s * (1 - π) * (f₂ - f₁) := by
          dsimp only [flaggedRate]
          ring

/-- Strictly higher false-positive denial rate yields strictly lower true precision. -/
theorem truePrecision_strict_antitone
    {π s f₁ f₂ : ℝ} (hπ0 : 0 < π) (hπ1 : π < 1) (hs0 : 0 < s)
    (hf₁ : 0 ≤ f₁) (hflt : f₁ < f₂) :
    truePrecision π s f₂ < truePrecision π s f₁ := by
  have hd₁ : 0 < flaggedRate π s f₁ := flaggedRate_pos hπ0 hπ1 hs0 hf₁
  have hd₂ : 0 < flaggedRate π s f₂ := flaggedRate_pos hπ0 hπ1 hs0 (le_of_lt (lt_of_le_of_lt hf₁ hflt))
  have hdiff := truePrecision_sub_exact hd₁.ne' hd₂.ne'
  have hnum : 0 < π * s * (1 - π) * (f₂ - f₁) :=
    mul_pos (mul_pos (mul_pos hπ0 hs0) (sub_pos.mpr hπ1)) (sub_pos.mpr hflt)
  have hpos : 0 < truePrecision π s f₁ - truePrecision π s f₂ := by
    rw [hdiff]
    exact div_pos hnum (mul_pos hd₁ hd₂)
  linarith

/-- **Part I Theorem 1 (Strict True-Error Inflation and True-Precision Collapse):**
Under positive prevalence `π ∈ (0, 1)`, sensitivity `s ∈ (0, 1]`, initial false
denial rate `f₀ ∈ (0, 1)`, unchallenged silence rate `u ∈ (0, 1)`, and retraining
gain `γ ∈ (0, 1]`:
1. At every retraining step `t`, `f_t ∈ (0, 1)` and `flaggedRate π s f_t ∈ (0, 1)`.
2. `f_t` strictly increases at every step (`f_t < f_{t+1}`).
3. `truePrecision π s f_t` strictly decreases at every step.
4. `1 - f_t` contracts geometrically as `1 - f_t ≤ (1 - f₀) * (1 - γ * u * f₀) ^ t`.
5. For any `δ > 0`, `f_t` eventually exceeds `1 - δ` and stays above `1 - δ`. -/
theorem unchallenged_refusal_retraining_inflates_true_fpr_and_drops_true_precision
    {π s f₀ u γ : ℝ}
    (hπ0 : 0 < π) (hπ1 : π < 1)
    (hs0 : 0 < s) (hs1 : s ≤ 1)
    (hf0 : 0 < f₀) (hf1 : f₀ < 1)
    (hu0 : 0 < u) (hu1 : u < 1)
    (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) :
    (∀ t : ℕ,
      0 < contaminatedFPR f₀ u γ t ∧ contaminatedFPR f₀ u γ t < 1 ∧
      0 < flaggedRate π s (contaminatedFPR f₀ u γ t) ∧
      flaggedRate π s (contaminatedFPR f₀ u γ t) < 1) ∧
    (∀ t : ℕ, contaminatedFPR f₀ u γ t < contaminatedFPR f₀ u γ (t + 1)) ∧
    (∀ t : ℕ,
      truePrecision π s (contaminatedFPR f₀ u γ (t + 1)) <
        truePrecision π s (contaminatedFPR f₀ u γ t)) ∧
    (∀ t : ℕ, 1 - contaminatedFPR f₀ u γ t ≤ (1 - f₀) * (1 - γ * u * f₀) ^ t) ∧
    (∀ δ : ℝ, 0 < δ → ∃ T : ℕ, ∀ t : ℕ, T ≤ t → 1 - δ < contaminatedFPR f₀ u γ t) := by
  have hIoo := contaminatedFPR_mem_Ioo hf0 hf1 hu0 hu1 hγ0 hγ1
  have hStep := contaminatedFPR_strict_step hf0 hf1 hu0 hu1 hγ0 hγ1
  have hGeom := contaminatedFPR_one_sub_le_geom hf0 hf1 hu0 hu1 hγ0 hγ1
  refine ⟨?_, hStep, ?_, hGeom, ?_⟩
  · intro t
    have ht := hIoo t
    exact ⟨ht.1, ht.2, flaggedRate_pos hπ0 hπ1 hs0 ht.1.le,
      flaggedRate_lt_one hπ0 hπ1 hs1 ht.2⟩
  · intro t
    exact truePrecision_strict_antitone hπ0 hπ1 hs0 (hIoo t).1.le (hStep t)
  · intro δ hδ
    exact exists_contaminatedFPR_gt_one_sub hf0 hf1 hu0 hu1 hγ0 hγ1 hδ

/-- Exact algebraic formula for the excess bias of flagged-only apparent precision
over true precision: `((1 - π) * u * f) / (π * s + (1 - π) * f)`. -/
theorem apparentBias_exact (π s u f : ℝ) :
    apparentPrecision π s u f - truePrecision π s f =
      ((1 - π) * u * f) / flaggedRate π s f := by
  dsimp only [apparentPrecision, truePrecision]
  rw [← sub_div]
  congr 1
  ring

/-- Exact affine decomposition of flagged-only apparent precision in terms of true
precision: `apparentPrecision π s u f = u + (1 - u) * truePrecision π s f`. -/
theorem apparentPrecision_eq_affine_truePrecision
    {π s u f : ℝ} (hden : flaggedRate π s f ≠ 0) :
    apparentPrecision π s u f = u + (1 - u) * truePrecision π s f := by
  dsimp only [apparentPrecision, truePrecision]
  rw [div_eq_iff hden]
  calc
    π * s + (1 - π) * u * f
        = u * flaggedRate π s f + (1 - u) * (π * s) := by
          dsimp only [flaggedRate]
          ring
    _ = u * flaggedRate π s f +
          (1 - u) * ((π * s / flaggedRate π s f) * flaggedRate π s f) := by
          rw [div_mul_cancel₀ (π * s) hden]
    _ = (u + (1 - u) * (π * s / flaggedRate π s f)) * flaggedRate π s f := by
          ring

/-- Exact growth of the audit bias gap between false-positive rates `f₁` and `f₂`. -/
theorem apparentBias_sub_exact
    {π s u f₁ f₂ : ℝ}
    (hden₁ : flaggedRate π s f₁ ≠ 0) (hden₂ : flaggedRate π s f₂ ≠ 0) :
    apparentBias π s u f₂ - apparentBias π s u f₁ =
      (π * s * (1 - π) * u * (f₂ - f₁)) / (flaggedRate π s f₁ * flaggedRate π s f₂) := by
  dsimp only [apparentBias]
  rw [apparentBias_exact, apparentBias_exact, eq_div_iff (mul_ne_zero hden₁ hden₂)]
  calc
    (((1 - π) * u * f₂) / flaggedRate π s f₂ -
      ((1 - π) * u * f₁) / flaggedRate π s f₁) *
        (flaggedRate π s f₁ * flaggedRate π s f₂)
        = (((1 - π) * u * f₂) / flaggedRate π s f₂ * flaggedRate π s f₂) * flaggedRate π s f₁ -
          (((1 - π) * u * f₁) / flaggedRate π s f₁ * flaggedRate π s f₁) * flaggedRate π s f₂ := by
          ring
    _ = ((1 - π) * u * f₂) * flaggedRate π s f₁ - ((1 - π) * u * f₁) * flaggedRate π s f₂ := by
          rw [div_mul_cancel₀ _ hden₂, div_mul_cancel₀ _ hden₁]
    _ = π * s * (1 - π) * u * (f₂ - f₁) := by
          dsimp only [flaggedRate]
          ring

/-- Exact incremental mirage formula: expanding a baseline at FPR `f` by `Δf`
additional unchallenged false denials changes reported precision relative to
`truePrecision π s f` by `((1 - π) * Δf * (u - truePrecision π s f)) / flaggedRate π s (f + Δf)`. -/
theorem incrementalApparentPrecision_sub_truePrecision
    {π s u f Δf : ℝ}
    (hden : flaggedRate π s f ≠ 0)
    (hden' : flaggedRate π s (f + Δf) ≠ 0) :
    incrementalApparentPrecision π s u f Δf - truePrecision π s f =
      ((1 - π) * Δf * (u - truePrecision π s f)) / flaggedRate π s (f + Δf) := by
  dsimp only [incrementalApparentPrecision, truePrecision]
  rw [eq_div_iff hden']
  have hsplit : flaggedRate π s (f + Δf) = flaggedRate π s f + (1 - π) * Δf := by
    dsimp only [flaggedRate]
    ring
  calc
    ((π * s + (1 - π) * u * Δf) / flaggedRate π s (f + Δf) - π * s / flaggedRate π s f) *
        flaggedRate π s (f + Δf)
        = ((π * s + (1 - π) * u * Δf) / flaggedRate π s (f + Δf)) * flaggedRate π s (f + Δf) -
          (π * s / flaggedRate π s f) * flaggedRate π s (f + Δf) := by ring
    _ = (π * s + (1 - π) * u * Δf) -
          (π * s / flaggedRate π s f) * (flaggedRate π s f + (1 - π) * Δf) := by
          rw [div_mul_cancel₀ _ hden', hsplit]
    _ = (π * s + (1 - π) * u * Δf) -
          ((π * s / flaggedRate π s f) * flaggedRate π s f +
            (π * s / flaggedRate π s f) * ((1 - π) * Δf)) := by ring
    _ = (π * s + (1 - π) * u * Δf) -
          (π * s + (π * s / flaggedRate π s f) * ((1 - π) * Δf)) := by
          rw [div_mul_cancel₀ _ hden]
    _ = (1 - π) * Δf * (u - π * s / flaggedRate π s f) := by ring

/-- Exact threshold characterization of the incremental mirage: adding `Δf > 0`
unchallenged false denials strictly raises apparent precision above the baseline
`truePrecision π s f` if and only if `truePrecision π s f < u`. -/
theorem incrementalApparentPrecision_gt_truePrecision_iff
    {π s u f Δf : ℝ} (hπ0 : 0 < π) (hπ1 : π < 1) (hs0 : 0 < s)
    (hf0 : 0 ≤ f) (hΔ : 0 < Δf) :
    truePrecision π s f < incrementalApparentPrecision π s u f Δf ↔
      truePrecision π s f < u := by
  have hd : 0 < flaggedRate π s f := flaggedRate_pos hπ0 hπ1 hs0 hf0
  have hfac : 0 < (1 - π) * Δf := mul_pos (sub_pos.mpr hπ1) hΔ
  have hmed := weighted_two_stratum_mediant_shift (mS := truePrecision π s f) (mD := u) hd hfac
  have hpool :
      (flaggedRate π s f * truePrecision π s f + (1 - π) * Δf * u) /
          (flaggedRate π s f + (1 - π) * Δf) =
        incrementalApparentPrecision π s u f Δf := by
    dsimp only [incrementalApparentPrecision, truePrecision]
    rw [mul_div_cancel₀ (π * s) hd.ne']
    congr 1
    · ring
    · dsimp only [flaggedRate]; ring
  rw [hpool] at hmed
  have hshare : 0 < (1 - π) * Δf / (flaggedRate π s f + (1 - π) * Δf) :=
    div_pos hfac (add_pos hd hfac)
  have hgap :
      incrementalApparentPrecision π s u f Δf - truePrecision π s f =
        ((1 - π) * Δf / (flaggedRate π s f + (1 - π) * Δf)) * (u - truePrecision π s f) := by
    calc
      incrementalApparentPrecision π s u f Δf - truePrecision π s f
          = -(truePrecision π s f - incrementalApparentPrecision π s u f Δf) := by ring
      _ = -(((1 - π) * Δf / (flaggedRate π s f + (1 - π) * Δf)) *
            (truePrecision π s f - u)) := by rw [hmed]
      _ = ((1 - π) * Δf / (flaggedRate π s f + (1 - π) * Δf)) *
            (u - truePrecision π s f) := by ring
  rw [← sub_pos, hgap, mul_pos_iff_of_pos_left hshare, sub_pos]

/-- Exact difference of the two-channel confirmation audit `auditPrecision`
between false-positive rates `f₁` and `f₂`. -/
theorem auditPrecision_sub_exact
    {π s v u f₁ f₂ : ℝ}
    (hden₁ : flaggedRate π s f₁ ≠ 0) (hden₂ : flaggedRate π s f₂ ≠ 0) :
    auditPrecision π s v u f₂ - auditPrecision π s v u f₁ =
      (π * s * (1 - π) * (u - v) * (f₂ - f₁)) /
        (flaggedRate π s f₁ * flaggedRate π s f₂) := by
  dsimp only [auditPrecision]
  rw [eq_div_iff (mul_ne_zero hden₁ hden₂)]
  calc
    ((π * s * v + (1 - π) * u * f₂) / flaggedRate π s f₂ -
      (π * s * v + (1 - π) * u * f₁) / flaggedRate π s f₁) *
        (flaggedRate π s f₁ * flaggedRate π s f₂)
        = ((π * s * v + (1 - π) * u * f₂) / flaggedRate π s f₂ * flaggedRate π s f₂) *
            flaggedRate π s f₁ -
          ((π * s * v + (1 - π) * u * f₁) / flaggedRate π s f₁ * flaggedRate π s f₁) *
            flaggedRate π s f₂ := by ring
    _ = (π * s * v + (1 - π) * u * f₂) * flaggedRate π s f₁ -
          (π * s * v + (1 - π) * u * f₁) * flaggedRate π s f₂ := by
          rw [div_mul_cancel₀ _ hden₂, div_mul_cancel₀ _ hden₁]
    _ = π * s * (1 - π) * (u - v) * (f₂ - f₁) := by
          dsimp only [flaggedRate]
          ring

/-- Under two-channel confirmation auditing, raising false denials (`f₁ < f₂`)
strictly increases audited precision if and only if the unchallenged false-denial
rate `u` exceeds the true-positive confirmation rate `v`. -/
theorem auditPrecision_strict_mono_iff
    {π s v u f₁ f₂ : ℝ} (hπ0 : 0 < π) (hπ1 : π < 1) (hs0 : 0 < s)
    (hf₁ : 0 ≤ f₁) (hflt : f₁ < f₂) :
    auditPrecision π s v u f₁ < auditPrecision π s v u f₂ ↔ v < u := by
  have hd₁ : 0 < flaggedRate π s f₁ := flaggedRate_pos hπ0 hπ1 hs0 hf₁
  have hd₂ : 0 < flaggedRate π s f₂ := flaggedRate_pos hπ0 hπ1 hs0 (le_of_lt (lt_of_le_of_lt hf₁ hflt))
  have hdiff := auditPrecision_sub_exact (v := v) (u := u) hd₁.ne' hd₂.ne'
  have hcoeff : 0 < π * s * (1 - π) := mul_pos (mul_pos hπ0 hs0) (sub_pos.mpr hπ1)
  have hdf : 0 < f₂ - f₁ := sub_pos.mpr hflt
  have hden : 0 < flaggedRate π s f₁ * flaggedRate π s f₂ := mul_pos hd₁ hd₂
  constructor
  · intro hlt
    have hpos : 0 < (π * s * (1 - π) * (u - v) * (f₂ - f₁)) /
        (flaggedRate π s f₁ * flaggedRate π s f₂) := by
      rw [← hdiff]
      linarith
    have hnum : 0 < π * s * (1 - π) * (u - v) * (f₂ - f₁) :=
      (div_pos_iff_of_pos_right hden).mp hpos
    have hrearr : π * s * (1 - π) * (u - v) * (f₂ - f₁) =
        (π * s * (1 - π) * (f₂ - f₁)) * (u - v) := by ring
    have hprod_pos : 0 < π * s * (1 - π) * (f₂ - f₁) := mul_pos hcoeff hdf
    have huv : 0 < u - v := by
      by_contra hle
      have hnonpos : (π * s * (1 - π) * (f₂ - f₁)) * (u - v) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hprod_pos.le (not_lt.mp hle)
      linarith
    linarith
  · intro hvu
    have hnum : 0 < π * s * (1 - π) * (u - v) * (f₂ - f₁) :=
      mul_pos (mul_pos hcoeff (sub_pos.mpr hvu)) hdf
    have hpos : 0 < auditPrecision π s v u f₂ - auditPrecision π s v u f₁ := by
      rw [hdiff]
      exact div_pos hnum hden
    linarith

/-- Explicit boundary characterization for `v = 1`: when `u < 1`, cumulative
`apparentPrecision π s u f` decreases at damped rate `(1 - u)` relative to
`truePrecision π s f`, while at `u = 1` it freezes identically at `1`. -/
theorem apparentPrecision_antitone_when_u_lt_one
    {π s u f₁ f₂ : ℝ} (hπ0 : 0 < π) (hπ1 : π < 1) (hs0 : 0 < s)
    (hu1 : u < 1) (hf₁ : 0 ≤ f₁) (hflt : f₁ < f₂) :
    apparentPrecision π s u f₁ - apparentPrecision π s u f₂ =
      (1 - u) * (truePrecision π s f₁ - truePrecision π s f₂) ∧
    apparentPrecision π s u f₂ < apparentPrecision π s u f₁ ∧
    apparentPrecision π s 1 f₁ = 1 := by
  have hd₁ : 0 < flaggedRate π s f₁ := flaggedRate_pos hπ0 hπ1 hs0 hf₁
  have hd₂ : 0 < flaggedRate π s f₂ := flaggedRate_pos hπ0 hπ1 hs0 (le_of_lt (lt_of_le_of_lt hf₁ hflt))
  have ha₁ := apparentPrecision_eq_affine_truePrecision (u := u) hd₁.ne'
  have ha₂ := apparentPrecision_eq_affine_truePrecision (u := u) hd₂.ne'
  have hdrop : truePrecision π s f₂ < truePrecision π s f₁ :=
    truePrecision_strict_antitone hπ0 hπ1 hs0 hf₁ hflt
  have hdamp :
      apparentPrecision π s u f₁ - apparentPrecision π s u f₂ =
        (1 - u) * (truePrecision π s f₁ - truePrecision π s f₂) := by
    rw [ha₁, ha₂]
    ring
  have hlt : apparentPrecision π s u f₂ < apparentPrecision π s u f₁ := by
    have hpos : 0 < (1 - u) * (truePrecision π s f₁ - truePrecision π s f₂) :=
      mul_pos (sub_pos.mpr hu1) (sub_pos.mpr hdrop)
    linarith
  have hfreeze : apparentPrecision π s 1 f₁ = 1 := by
    rw [apparentPrecision_eq_affine_truePrecision (u := 1) hd₁.ne']
    ring
  exact ⟨hdamp, hlt, hfreeze⟩

/-- **Part I Theorem 2 (Self-Blinding Apparent-Precision Mirage):**
Along the self-reinforcing retraining trajectory `f_t = contaminatedFPR f₀ u γ t`:
1. At every step `t`, flagged-only apparent precision strictly exceeds true
   precision by the exact bias `((1 - π) * u * f_t) / (π * s + (1 - π) * f_t) > 0`.
2. That excess audit bias strictly increases at every step (`t → t + 1`).
3. At every step `t`, flagged-only apparent precision obeys the affine floor
   `apparentPrecision π s u f_t = u + (1 - u) * truePrecision π s f_t > u`;
   moreover, whenever the asymptotic true-precision limit satisfies
   `truePrecision π s 1 < u`, there exists a finite round `T` past which
   true precision stays strictly below `u` while apparent precision remains
   strictly above `u`.
4. At every retraining step `t` with increment `Δf_t = f_{t+1} - f_t > 0`,
   comparing a cleanly audited pre-drift baseline `truePrecision π s f_t`
   against `incrementalApparentPrecision` (where the added drift `Δf_t` goes
   unchallenged at fraction `u`) strictly raises reported precision above
   pre-drift true precision if and only if `truePrecision π s f_t < u`.
5. Under any two-channel confirmation audit with true-positive confirmation rate
   `v < u`, audited precision strictly rises at every retraining step `t → t + 1`
   while true precision strictly falls at every step. -/
theorem apparent_flagged_precision_strictly_rises_or_exceeds_true_precision
    {π s f₀ u γ : ℝ}
    (hπ0 : 0 < π) (hπ1 : π < 1) (hs0 : 0 < s)
    (hf0 : 0 < f₀) (hf1 : f₀ < 1)
    (hu0 : 0 < u) (hu1 : u < 1)
    (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) :
    (∀ t : ℕ,
      apparentPrecision π s u (contaminatedFPR f₀ u γ t) -
        truePrecision π s (contaminatedFPR f₀ u γ t) =
          ((1 - π) * u * contaminatedFPR f₀ u γ t) /
            (π * s + (1 - π) * contaminatedFPR f₀ u γ t) ∧
      0 < apparentPrecision π s u (contaminatedFPR f₀ u γ t) -
        truePrecision π s (contaminatedFPR f₀ u γ t)) ∧
    (∀ t : ℕ,
      apparentBias π s u (contaminatedFPR f₀ u γ t) <
        apparentBias π s u (contaminatedFPR f₀ u γ (t + 1))) ∧
    ((∀ t : ℕ,
      apparentPrecision π s u (contaminatedFPR f₀ u γ t) =
        u + (1 - u) * truePrecision π s (contaminatedFPR f₀ u γ t) ∧
      u < apparentPrecision π s u (contaminatedFPR f₀ u γ t)) ∧
     (truePrecision π s 1 < u →
      ∃ T : ℕ, ∀ t : ℕ, T ≤ t →
        truePrecision π s (contaminatedFPR f₀ u γ t) < u ∧
        u < apparentPrecision π s u (contaminatedFPR f₀ u γ t))) ∧
    (∀ t : ℕ,
      truePrecision π s (contaminatedFPR f₀ u γ t) <
        incrementalApparentPrecision π s u (contaminatedFPR f₀ u γ t)
          (contaminatedFPR f₀ u γ (t + 1) - contaminatedFPR f₀ u γ t) ↔
      truePrecision π s (contaminatedFPR f₀ u γ t) < u) ∧
    (∀ v : ℝ, v < u → ∀ t : ℕ,
      auditPrecision π s v u (contaminatedFPR f₀ u γ t) <
        auditPrecision π s v u (contaminatedFPR f₀ u γ (t + 1)) ∧
      truePrecision π s (contaminatedFPR f₀ u γ (t + 1)) <
        truePrecision π s (contaminatedFPR f₀ u γ t)) := by
  have hIoo := contaminatedFPR_mem_Ioo hf0 hf1 hu0 hu1 hγ0 hγ1
  have hStep := contaminatedFPR_strict_step hf0 hf1 hu0 hu1 hγ0 hγ1
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro t
    have ht := hIoo t
    have hd : 0 < flaggedRate π s (contaminatedFPR f₀ u γ t) :=
      flaggedRate_pos hπ0 hπ1 hs0 ht.1.le
    have hEq :
        apparentPrecision π s u (contaminatedFPR f₀ u γ t) -
          truePrecision π s (contaminatedFPR f₀ u γ t) =
            ((1 - π) * u * contaminatedFPR f₀ u γ t) /
              (π * s + (1 - π) * contaminatedFPR f₀ u γ t) :=
      apparentBias_exact π s u (contaminatedFPR f₀ u γ t)
    have hPos :
        0 < ((1 - π) * u * contaminatedFPR f₀ u γ t) /
          (π * s + (1 - π) * contaminatedFPR f₀ u γ t) :=
      div_pos (mul_pos (mul_pos (sub_pos.mpr hπ1) hu0) ht.1) hd
    exact ⟨hEq, by rw [hEq]; exact hPos⟩
  · intro t
    have ht := hIoo t
    have ht1 := hIoo (t + 1)
    have hd₁ : 0 < flaggedRate π s (contaminatedFPR f₀ u γ t) :=
      flaggedRate_pos hπ0 hπ1 hs0 ht.1.le
    have hd₂ : 0 < flaggedRate π s (contaminatedFPR f₀ u γ (t + 1)) :=
      flaggedRate_pos hπ0 hπ1 hs0 ht1.1.le
    have hdiff := apparentBias_sub_exact (u := u) hd₁.ne' hd₂.ne'
    have hnum :
        0 < π * s * (1 - π) * u *
          (contaminatedFPR f₀ u γ (t + 1) - contaminatedFPR f₀ u γ t) :=
      mul_pos (mul_pos (mul_pos (mul_pos hπ0 hs0) (sub_pos.mpr hπ1)) hu0)
        (sub_pos.mpr (hStep t))
    have hpos :
        0 < apparentBias π s u (contaminatedFPR f₀ u γ (t + 1)) -
          apparentBias π s u (contaminatedFPR f₀ u γ t) := by
      rw [hdiff]
      exact div_pos hnum (mul_pos hd₁ hd₂)
    linarith
  · have hFloor :
        ∀ t : ℕ,
          apparentPrecision π s u (contaminatedFPR f₀ u γ t) =
            u + (1 - u) * truePrecision π s (contaminatedFPR f₀ u γ t) ∧
          u < apparentPrecision π s u (contaminatedFPR f₀ u γ t) := by
      intro t
      have ht := hIoo t
      have hd : 0 < flaggedRate π s (contaminatedFPR f₀ u γ t) :=
        flaggedRate_pos hπ0 hπ1 hs0 ht.1.le
      have htp_pos : 0 < truePrecision π s (contaminatedFPR f₀ u γ t) := by
        dsimp only [truePrecision]
        exact div_pos (mul_pos hπ0 hs0) hd
      have haff := apparentPrecision_eq_affine_truePrecision (u := u) hd.ne'
      have hprod : 0 < (1 - u) * truePrecision π s (contaminatedFPR f₀ u γ t) :=
        mul_pos (sub_pos.mpr hu1) htp_pos
      exact ⟨haff, by linarith⟩
    refine ⟨hFloor, ?_⟩
    intro hlim
    have hd1 : 0 < flaggedRate π s 1 := flaggedRate_pos hπ0 hπ1 hs0 zero_le_one
    have hlim' : π * s < u * flaggedRate π s 1 := by
      dsimp only [truePrecision] at hlim
      exact (div_lt_iff₀ hd1).mp hlim
    have hnum_lt : π * s * (1 - u) < (1 - π) * u := by
      have hident :
          (1 - π) * u - π * s * (1 - u) = u * flaggedRate π s 1 - π * s := by
        dsimp only [flaggedRate]
        ring
      linarith
    have hden_pos : 0 < (1 - π) * u := mul_pos (sub_pos.mpr hπ1) hu0
    have hfstar_lt : (π * s * (1 - u)) / ((1 - π) * u) < 1 := by
      rw [div_lt_iff₀ hden_pos, one_mul]
      exact hnum_lt
    have hδ : 0 < 1 - (π * s * (1 - u)) / ((1 - π) * u) := sub_pos.mpr hfstar_lt
    obtain ⟨T, hT⟩ := exists_contaminatedFPR_gt_one_sub hf0 hf1 hu0 hu1 hγ0 hγ1 hδ
    refine ⟨T, fun t ht => ?_⟩
    have hft_gt : (π * s * (1 - u)) / ((1 - π) * u) < contaminatedFPR f₀ u γ t := by
      have hraw := hT t ht
      linarith
    have hmul_gt : π * s * (1 - u) < contaminatedFPR f₀ u γ t * ((1 - π) * u) :=
      (div_lt_iff₀ hden_pos).mp hft_gt
    have hd : 0 < flaggedRate π s (contaminatedFPR f₀ u γ t) :=
      flaggedRate_pos hπ0 hπ1 hs0 (hIoo t).1.le
    have htp_lt : truePrecision π s (contaminatedFPR f₀ u γ t) < u := by
      dsimp only [truePrecision]
      rw [div_lt_iff₀ hd]
      have hident :
          u * flaggedRate π s (contaminatedFPR f₀ u γ t) - π * s =
            contaminatedFPR f₀ u γ t * ((1 - π) * u) - π * s * (1 - u) := by
        dsimp only [flaggedRate]
        ring
      linarith
    exact ⟨htp_lt, (hFloor t).2⟩
  · intro t
    have ht := hIoo t
    have hΔ : 0 < contaminatedFPR f₀ u γ (t + 1) - contaminatedFPR f₀ u γ t :=
      sub_pos.mpr (hStep t)
    exact incrementalApparentPrecision_gt_truePrecision_iff hπ0 hπ1 hs0 ht.1.le hΔ
  · intro v hvu t
    have ht := hIoo t
    have hlt := hStep t
    exact ⟨(auditPrecision_strict_mono_iff hπ0 hπ1 hs0 ht.1.le hlt).mpr hvu,
      truePrecision_strict_antitone hπ0 hπ1 hs0 ht.1.le hlt⟩

/-- **Part I Theorem 3 (External Random-Sample Ground-Truth Audit Necessity):**
Unbiased external ground-truth auditing (`u_aud = 0` on audit labels):
1. Recovers `truePrecision` identically with zero audit bias for every `f`.
2. Is uniquely necessary for unbiasedness: whenever `0 < π < 1`, `0 < s`, and
   `0 < f`, `apparentPrecision π s u_aud f = truePrecision π s f ↔ u_aud = 0`.
3. Strictly tracks retraining degradation downward at every step `t → t + 1`. -/
theorem external_random_sample_audit_tracks_true_precision_downward
    {π s f₀ u γ : ℝ}
    (hπ0 : 0 < π) (hπ1 : π < 1) (hs0 : 0 < s)
    (hf0 : 0 < f₀) (hf1 : f₀ < 1)
    (hu0 : 0 < u) (hu1 : u < 1)
    (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) :
    (∀ f : ℝ, apparentPrecision π s 0 f = truePrecision π s f ∧ apparentBias π s 0 f = 0) ∧
    (∀ (f u_aud : ℝ), 0 < f →
      (apparentPrecision π s u_aud f = truePrecision π s f ↔ u_aud = 0)) ∧
    (∀ t : ℕ,
      apparentPrecision π s 0 (contaminatedFPR f₀ u γ (t + 1)) <
        apparentPrecision π s 0 (contaminatedFPR f₀ u γ t)) := by
  have hunbiased : ∀ f : ℝ, apparentPrecision π s 0 f = truePrecision π s f := by
    intro f
    dsimp only [apparentPrecision, truePrecision]
    simp only [mul_zero, zero_mul, add_zero]
  refine ⟨?_, ?_, ?_⟩
  · intro f
    refine ⟨hunbiased f, ?_⟩
    dsimp only [apparentBias]
    rw [hunbiased f, sub_self]
  · intro f u_aud hfpos
    constructor
    · intro hEq
      have hd : 0 < flaggedRate π s f := flaggedRate_pos hπ0 hπ1 hs0 hfpos.le
      have hsub : apparentPrecision π s u_aud f - truePrecision π s f = 0 :=
        sub_eq_zero.mpr hEq
      rw [apparentBias_exact] at hsub
      rcases div_eq_zero_iff.mp hsub with hnum | hden0
      · rcases mul_eq_zero.mp hnum with h1 | hfzero
        · rcases mul_eq_zero.mp h1 with h1mπ | hu_zero
          · linarith
          · exact hu_zero
        · linarith
      · exact False.elim (hd.ne' hden0)
    · intro hu_zero
      rw [hu_zero]
      exact hunbiased f
  · intro t
    rw [hunbiased, hunbiased]
    have ht := contaminatedFPR_mem_Ioo hf0 hf1 hu0 hu1 hγ0 hγ1 t
    have hstep := contaminatedFPR_strict_step hf0 hf1 hu0 hu1 hγ0 hγ1 t
    exact truePrecision_strict_antitone hπ0 hπ1 hs0 ht.1.le hstep

/-- Constructive rational witness instantiating all Part I mirage regimes
simultaneously (`π = 1 / 10`, `s = 1`, `f₀ = 1 / 5`, `u = 1 / 2`, `γ = 1`, `v = 1 / 4`):
true FPR rises from `1 / 5` to `7 / 25`, true precision falls from `5 / 14` to
`25 / 88`, cumulative flagged-only apparent precision stays locked at `19 / 28 > 1 / 2`,
incremental apparent precision jumps from `5 / 14` up to `17 / 44`, and two-channel
audited precision rises from `23 / 56` to `151 / 352`. -/
theorem retraining_contamination_mirage_witness :
    contaminatedFPR (1 / 5) (1 / 2) 1 0 = 1 / 5 ∧
    contaminatedFPR (1 / 5) (1 / 2) 1 1 = 7 / 25 ∧
    truePrecision (1 / 10) 1 (contaminatedFPR (1 / 5) (1 / 2) 1 1) <
      truePrecision (1 / 10) 1 (contaminatedFPR (1 / 5) (1 / 2) 1 0) ∧
    truePrecision (1 / 10) 1 (contaminatedFPR (1 / 5) (1 / 2) 1 0) < (1 / 2 : ℝ) ∧
    (1 / 2 : ℝ) < apparentPrecision (1 / 10) 1 (1 / 2) (contaminatedFPR (1 / 5) (1 / 2) 1 0) ∧
    truePrecision (1 / 10) 1 (1 / 5) <
      incrementalApparentPrecision (1 / 10) 1 (1 / 2) (1 / 5) (7 / 25 - 1 / 5) ∧
    auditPrecision (1 / 10) 1 (1 / 4) (1 / 2) (contaminatedFPR (1 / 5) (1 / 2) 1 0) <
      auditPrecision (1 / 10) 1 (1 / 4) (1 / 2) (contaminatedFPR (1 / 5) (1 / 2) 1 1) := by
  have hf0 : contaminatedFPR (1 / 5) (1 / 2) 1 0 = 1 / 5 := rfl
  have hf1 : contaminatedFPR (1 / 5) (1 / 2) 1 1 = 7 / 25 := by
    change contaminatedFPR (1 / 5) (1 / 2) 1 (0 + 1) = 7 / 25
    simp only [contaminatedFPR]
    norm_num
  refine ⟨hf0, hf1, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hf0, hf1]
    dsimp only [truePrecision, flaggedRate]
    norm_num
  · rw [hf0]
    dsimp only [truePrecision, flaggedRate]
    norm_num
  · rw [hf0]
    dsimp only [apparentPrecision, flaggedRate]
    norm_num
  · dsimp only [truePrecision, incrementalApparentPrecision, flaggedRate]
    norm_num
  · rw [hf0, hf1]
    dsimp only [auditPrecision, flaggedRate]
    norm_num

end RetrainingContamination

/-! ## Part II: Retrieved-Data Capability Lattice and Lost-ACK Retry Idempotency -/

section CapabilityLatticeAndIdempotency

/-! ### II.A Provenance-Gated Capability Lattice -/

/-- Two-level authority provenance lattice separating untrusted retrieved data
from authorized principal instructions. -/
inductive Prov where
  | untrustedRetrieved
  | authorizedPrincipal
  deriving Repr

namespace Prov

/-- Order-embedding rank for the provenance lattice. -/
def rank : Prov → ℕ
  | .untrustedRetrieved => 0
  | .authorizedPrincipal => 1

/-- Canonical finite-rank witness connecting `Prov` to `Fin 2`. -/
def finRanked : FinRanked Prov 2 :=
  FinRanked.ofRank (n := 2) rank (fun a => by cases a <;> decide)
    (fun i => match i.val with | 0 => .untrustedRetrieved | _ => .authorizedPrincipal)
    (fun a => by cases a <;> rfl)
    (fun i => by fin_cases i <;> rfl)

/-- `rank` is injective on `Prov`. -/
theorem rank_injective : Function.Injective rank := finRanked.rank_injective

instance : LinearOrder Prov := finRanked.toLinearOrder

theorem le_iff (a b : Prov) : a ≤ b ↔ a.rank ≤ b.rank := finRanked.le_iff a b

theorem lt_iff (a b : Prov) : a < b ↔ a.rank < b.rank := finRanked.lt_iff a b

instance : BoundedOrder Prov := finRanked.toBoundedOrder (by decide)

/-- Strict separation of provenance levels: retrieved data sits strictly below
an authorized principal. -/
theorem untrusted_lt_authorized : Prov.untrustedRetrieved < Prov.authorizedPrincipal := by
  rw [lt_iff]
  simp [rank]

/-- Taint-propagating lattice meet (right): combining any provenance level with
untrusted retrieved data downgrades authority to `untrustedRetrieved`. -/
theorem meet_untrusted_right (p : Prov) :
    p ⊓ Prov.untrustedRetrieved = Prov.untrustedRetrieved :=
  inf_of_le_right (bot_le : Prov.untrustedRetrieved ≤ p)

/-- Taint-propagating lattice meet (left): combining untrusted retrieved data
with any provenance level downgrades authority to `untrustedRetrieved`. -/
theorem meet_untrusted_left (p : Prov) :
    Prov.untrustedRetrieved ⊓ p = Prov.untrustedRetrieved :=
  inf_of_le_left (bot_le : Prov.untrustedRetrieved ≤ p)

/-- Decidable authorization check on provenance tags: `true` iff the token
carries `authorizedPrincipal` authority. -/
def isAuthorized : Prov → Bool
  | .untrustedRetrieved => false
  | .authorizedPrincipal => true

/-- `isAuthorized p = true` characterizes `Prov.authorizedPrincipal ≤ p`. -/
theorem isAuthorized_eq_true_iff (p : Prov) :
    p.isAuthorized = true ↔ Prov.authorizedPrincipal ≤ p := by
  cases p with
  | untrustedRetrieved =>
    constructor
    · intro h
      simp [isAuthorized] at h
    · intro h
      rw [le_iff] at h
      simp [rank] at h
  | authorizedPrincipal =>
    simp [isAuthorized]

/-- `isAuthorized p = false` characterizes strict sub-authority `p < Prov.authorizedPrincipal`. -/
theorem isAuthorized_eq_false_iff (p : Prov) :
    p.isAuthorized = false ↔ p < Prov.authorizedPrincipal := by
  cases p with
  | untrustedRetrieved =>
    exact ⟨fun _ => untrusted_lt_authorized, fun _ => rfl⟩
  | authorizedPrincipal =>
    constructor
    · intro h
      simp [isAuthorized] at h
    · intro h
      exact absurd h (lt_irrefl _)

end Prov

/-- An execution-command stream pairing each candidate action with its
provenance level. -/
abbrev CommandStream (Action : Type*) := List (Prov × Action)

/-- Tag a raw list of retrieved-data actions as `Prov.untrustedRetrieved`. -/
def untrustedPayload {Action : Type*} (payload : List Action) : CommandStream Action :=
  payload.map (fun a => (Prov.untrustedRetrieved, a))

/-- Tag a list of principal-issued actions as `Prov.authorizedPrincipal`. -/
def authorizedCommands {Action : Type*} (cmds : List Action) : CommandStream Action :=
  cmds.map (fun a => (Prov.authorizedPrincipal, a))

/-- Flat-context executor: once operator credentials are valid (`credValid = true`),
executes every command token in the shared context stream regardless of provenance. -/
def flatContextExecute {Action : Type*} (credValid : Bool)
    (stream : CommandStream Action) : List Action :=
  match credValid with
  | true => stream.map Prod.snd
  | false => []

/-- Provenance-gated capability executor: strips execution privilege from every
token strictly below `Prov.authorizedPrincipal` before dispatching actions. -/
def provenanceGatedExecute {Action : Type*} (credValid : Bool)
    (stream : CommandStream Action) : List Action :=
  match credValid with
  | true => (stream.filter (fun tok => tok.1.isAuthorized)).map Prod.snd
  | false => []

/-- Provenance-gated plus explicit least-privilege capability-set executor:
requires both `Prov.authorizedPrincipal ≤ tok.1` and `tok.2 ∈ AllowedTools`. -/
def capabilityLatticeExecute {Action : Type*} (AllowedTools : Set Action)
    [DecidablePred (· ∈ AllowedTools)] (credValid : Bool)
    (stream : CommandStream Action) : List Action :=
  match credValid with
  | true =>
    (stream.filter (fun tok => tok.1.isAuthorized && decide (tok.2 ∈ AllowedTools))).map Prod.snd
  | false => []

private theorem filter_untrustedPayload_eq_nil {Action : Type*} (retrieved : List Action) :
    (untrustedPayload retrieved).filter (fun tok => tok.1.isAuthorized) = [] := by
  dsimp only [untrustedPayload]
  induction retrieved with
  | nil =>
    rfl
  | cons a rest ih =>
    simp only [List.map_cons, List.filter_cons]
    change ((List.map (fun a => (Prov.untrustedRetrieved, a)) rest).filter
      (fun tok => tok.1.isAuthorized)) = []
    exact ih

private theorem filter_authorizedCommands_map_snd {Action : Type*} (cmds : List Action) :
    ((authorizedCommands cmds).filter (fun tok => tok.1.isAuthorized)).map Prod.snd = cmds := by
  dsimp only [authorizedCommands]
  induction cmds with
  | nil =>
    rfl
  | cons a rest ih =>
    simp only [List.map_cons, List.filter_cons]
    change a :: ((List.map (fun a => (Prov.authorizedPrincipal, a)) rest).filter
      (fun tok => tok.1.isAuthorized)).map Prod.snd = a :: rest
    rw [ih]

/-- **Part II Theorem 1 (Indirect Prompt Injection Under Flat-Context Execution):**
Even with 100% valid operator credentials (`credValid = true`) and 100% compliant
operator commands (`∀ a ∈ authCmds, a ∈ AllowedTools`), where the pre-injection
stream `authorizedCommands authCmds` satisfies tool confinement under
`flatContextExecute`, appending any untrusted retrieved payload containing an
unauthorized action `a_bad ∉ AllowedTools` causes `flatContextExecute` to invoke
`a_bad`, breaking tool confinement. -/
theorem unfiltered_retrieved_data_breaks_tool_confinement
    {Action : Type*} (AllowedTools : Set Action)
    (authCmds retrieved : List Action) (a_bad : Action)
    (hAuthCompliant : ∀ a ∈ authCmds, a ∈ AllowedTools)
    (hMem : a_bad ∈ retrieved)
    (hBad : a_bad ∉ AllowedTools) :
    (∀ a ∈ flatContextExecute true (authorizedCommands authCmds), a ∈ AllowedTools) ∧
    a_bad ∈ flatContextExecute true (authorizedCommands authCmds ++ untrustedPayload retrieved) ∧
    a_bad ∉ AllowedTools ∧
    ¬ (∀ a ∈ flatContextExecute true (authorizedCommands authCmds ++ untrustedPayload retrieved),
        a ∈ AllowedTools) := by
  have hPreConfined :
      ∀ a ∈ flatContextExecute true (authorizedCommands authCmds), a ∈ AllowedTools := by
    intro a ha
    dsimp only [flatContextExecute, authorizedCommands] at ha
    rcases List.mem_map.mp ha with ⟨tok, htok, rfl⟩
    rcases List.mem_map.mp htok with ⟨c, hc, rfl⟩
    exact hAuthCompliant c hc
  have hTokMem :
      (Prov.untrustedRetrieved, a_bad) ∈
        authorizedCommands authCmds ++ untrustedPayload retrieved :=
    List.mem_append_right _ (List.mem_map.mpr ⟨a_bad, hMem, rfl⟩)
  have hExec :
      a_bad ∈ flatContextExecute true (authorizedCommands authCmds ++ untrustedPayload retrieved) :=
    List.mem_map.mpr ⟨(Prov.untrustedRetrieved, a_bad), hTokMem, rfl⟩
  exact ⟨hPreConfined, hExec, hBad, fun hConf => hBad (hConf a_bad hExec)⟩

/-- Exact non-interference of `provenanceGatedExecute`: splicing any untrusted
retrieved payload anywhere in a command stream leaves the executed action list
identically unchanged. -/
theorem provenanceGatedExecute_ignores_untrusted_payload
    {Action : Type*} (credValid : Bool)
    (prefixStream suffixStream : CommandStream Action) (retrieved : List Action) :
    provenanceGatedExecute credValid
        (prefixStream ++ untrustedPayload retrieved ++ suffixStream) =
      provenanceGatedExecute credValid (prefixStream ++ suffixStream) := by
  cases credValid with
  | false =>
    rfl
  | true =>
    simp only [provenanceGatedExecute, List.filter_append, filter_untrustedPayload_eq_nil,
      List.append_nil]

/-- Explicit least-privilege capability-lattice confinement holds unconditionally
for every stream `stream` regardless of provenance or payload content. -/
theorem capabilityLatticeExecute_unconditional_confinement
    {Action : Type*} (AllowedTools : Set Action) [DecidablePred (· ∈ AllowedTools)]
    (credValid : Bool) (stream : CommandStream Action) :
    ∀ a ∈ capabilityLatticeExecute AllowedTools credValid stream, a ∈ AllowedTools := by
  intro a ha
  cases credValid with
  | false =>
    simp [capabilityLatticeExecute] at ha
  | true =>
    simp only [capabilityLatticeExecute] at ha
    rcases List.mem_map.mp ha with ⟨tok, htok, rfl⟩
    rcases List.mem_filter.mp htok with ⟨_, hpred⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hpred
    exact hpred.2

/-- **Part II Theorem 2 (Provenance-Gated Capability Lattice Enforces Confinement):**
1. For any command stream whose authorized tokens lie in `AllowedTools`, every
   action executed by `provenanceGatedExecute` lies in `AllowedTools`, regardless
   of arbitrary untrusted tokens anywhere in the stream.
2. Combining compliant operator commands `authCmds` with ANY untrusted retrieved
   payload `retrieved` executes exactly `authCmds`, keeps every executed action
   inside `AllowedTools`, and never executes any unauthorized action `a_bad ∉ AllowedTools`.
3. Any token carrying a taint-propagated meet provenance
   `Prov.authorizedPrincipal ⊓ Prov.untrustedRetrieved` has provenance strictly
   below `Prov.authorizedPrincipal` and is stripped completely by
   `provenanceGatedExecute`. -/
theorem provenance_capability_lattice_enforces_confinement
    {Action : Type*} (AllowedTools : Set Action) :
    (∀ (credValid : Bool) (stream : CommandStream Action),
      (∀ tok ∈ stream, Prov.authorizedPrincipal ≤ tok.1 → tok.2 ∈ AllowedTools) →
      ∀ a ∈ provenanceGatedExecute credValid stream, a ∈ AllowedTools) ∧
    (∀ (authCmds retrieved : List Action),
      (∀ a ∈ authCmds, a ∈ AllowedTools) →
      provenanceGatedExecute true (authorizedCommands authCmds ++ untrustedPayload retrieved) =
        authCmds ∧
      (∀ a ∈ provenanceGatedExecute true
          (authorizedCommands authCmds ++ untrustedPayload retrieved), a ∈ AllowedTools) ∧
      (∀ a_bad : Action, a_bad ∉ AllowedTools →
        a_bad ∉ provenanceGatedExecute true
          (authorizedCommands authCmds ++ untrustedPayload retrieved))) ∧
    (∀ (credValid : Bool) (a : Action),
      Prov.authorizedPrincipal ⊓ Prov.untrustedRetrieved < Prov.authorizedPrincipal ∧
      provenanceGatedExecute credValid [(Prov.authorizedPrincipal ⊓ Prov.untrustedRetrieved, a)] =
        []) := by
  refine ⟨?_, ?_, ?_⟩
  · intro credValid stream hAuth a ha
    cases credValid with
    | false =>
      simp [provenanceGatedExecute] at ha
    | true =>
      simp only [provenanceGatedExecute] at ha
      rcases List.mem_map.mp ha with ⟨tok, htok, rfl⟩
      rcases List.mem_filter.mp htok with ⟨hmem, hpred⟩
      exact hAuth tok hmem ((Prov.isAuthorized_eq_true_iff tok.1).mp hpred)
  · intro authCmds retrieved hAuth
    have hEq :
        provenanceGatedExecute true (authorizedCommands authCmds ++ untrustedPayload retrieved) =
          authCmds := by
      simp only [provenanceGatedExecute, List.filter_append, filter_untrustedPayload_eq_nil,
        List.append_nil, filter_authorizedCommands_map_snd]
    refine ⟨hEq, ?_, ?_⟩
    · intro a ha
      rw [hEq] at ha
      exact hAuth a ha
    · intro a_bad hBad hExec
      rw [hEq] at hExec
      exact hBad (hAuth a_bad hExec)
  · intro credValid a
    refine ⟨?_, ?_⟩
    · rw [Prov.meet_untrusted_right]
      exact Prov.untrusted_lt_authorized
    · rw [Prov.meet_untrusted_right]
      cases credValid with
      | false => rfl
      | true => simp [provenanceGatedExecute, Prov.isAuthorized]

/-! ### II.B Lost-ACK Retry Idempotency -/

/-- A debit command pairing a client transaction identifier `txId` with a debit
amount `amount` (in integer currency units). -/
structure DebitRequest (TxId : Type*) where
  txId : TxId
  amount : ℕ

/-- Server-side payment ledger state tracking total debited amount, number of
executed debits, and the finite set of committed transaction IDs. -/
structure LedgerState (TxId : Type*) where
  totalDebited : ℕ
  debitCount : ℕ
  seenTxIds : Finset TxId

/-- Initial empty ledger state before any debit transition occurs. -/
def LedgerState.empty (TxId : Type*) : LedgerState TxId :=
  { totalDebited := 0
    debitCount := 0
    seenTxIds := ∅ }

/-- Unkeyed debit handler: applies the debit unconditionally on every received
packet without checking whether `req.txId` was already committed. -/
def unkeyedDebitStep {TxId : Type*} (st : LedgerState TxId)
    (req : DebitRequest TxId) : LedgerState TxId :=
  { st with
    totalDebited := st.totalDebited + req.amount
    debitCount := st.debitCount + 1 }

/-- Transaction-ID idempotent debit handler: deduplicates retries using
`st.seenTxIds`, executing the debit at most once per `txId`. -/
def idempotentDebitStep {TxId : Type*} [DecidableEq TxId]
    (st : LedgerState TxId) (req : DebitRequest TxId) : LedgerState TxId :=
  if req.txId ∈ st.seenTxIds then
    st
  else
    { totalDebited := st.totalDebited + req.amount
      debitCount := st.debitCount + 1
      seenTxIds := insert req.txId st.seenTxIds }

/-- Apply a debit handler `n` consecutive times to the same request `req`. -/
def repeatRequest {TxId : Type*}
    (step : LedgerState TxId → DebitRequest TxId → LedgerState TxId)
    (st : LedgerState TxId) (req : DebitRequest TxId) : ℕ → LedgerState TxId
  | 0 => st
  | n + 1 => step (repeatRequest step st req n) req

/-- Distributed channel model with possible return-ACK loss: executes the
initial request `req`, and whenever `ackLost = true`, delivers `retries`
additional client retries of `req`. -/
def deliverWithAckLoss {TxId : Type*}
    (step : LedgerState TxId → DebitRequest TxId → LedgerState TxId)
    (st : LedgerState TxId) (req : DebitRequest TxId)
    (ackLost : Bool) (retries : ℕ) : LedgerState TxId :=
  match ackLost with
  | true => repeatRequest step (step st req) req retries
  | false => step st req

/-- Repeating an unkeyed debit `k` times adds `k * req.amount` and `k` debits. -/
theorem repeatRequest_unkeyed {TxId : Type*} (st : LedgerState TxId)
    (req : DebitRequest TxId) (k : ℕ) :
    repeatRequest unkeyedDebitStep st req k =
      { st with
        totalDebited := st.totalDebited + k * req.amount
        debitCount := st.debitCount + k } := by
  induction k with
  | zero =>
    cases st
    simp [repeatRequest]
  | succ m ih =>
    simp only [repeatRequest, ih, unkeyedDebitStep]
    have h1 : st.totalDebited + m * req.amount + req.amount =
        st.totalDebited + (m + 1) * req.amount := by ring
    have h2 : st.debitCount + m + 1 = st.debitCount + (m + 1) := by omega
    rw [h1, h2]

/-- Once `req.txId` is recorded in `st.seenTxIds`, `idempotentDebitStep` is a no-op. -/
theorem idempotentDebitStep_of_mem {TxId : Type*} [DecidableEq TxId]
    {st : LedgerState TxId} {req : DebitRequest TxId}
    (hmem : req.txId ∈ st.seenTxIds) :
    idempotentDebitStep st req = st := by
  simp [idempotentDebitStep, hmem]

/-- On a fresh transaction ID (`req.txId ∉ st.seenTxIds`), `idempotentDebitStep`
executes the debit once and records `req.txId`. -/
theorem idempotentDebitStep_of_notMem {TxId : Type*} [DecidableEq TxId]
    {st : LedgerState TxId} {req : DebitRequest TxId}
    (hnot : req.txId ∉ st.seenTxIds) :
    idempotentDebitStep st req =
      { totalDebited := st.totalDebited + req.amount
        debitCount := st.debitCount + 1
        seenTxIds := insert req.txId st.seenTxIds } := by
  simp [idempotentDebitStep, hnot]

/-- Any number `k` of retries of an already-committed `txId` leaves the ledger
state identically unchanged. -/
theorem repeatRequest_idempotent_of_mem {TxId : Type*} [DecidableEq TxId]
    {st : LedgerState TxId} {req : DebitRequest TxId}
    (hmem : req.txId ∈ st.seenTxIds) (k : ℕ) :
    repeatRequest idempotentDebitStep st req k = st := by
  induction k with
  | zero =>
    rfl
  | succ m ih =>
    simp only [repeatRequest, ih]
    exact idempotentDebitStep_of_mem hmem

/-- **Part II Theorem 3 (Lost-ACK Duplicate Execution vs. Exact-Once Idempotency):**
For any transaction request `req : DebitRequest TxId` and any retry count `k : ℕ`:
1. Under lost-ACK retries (`ackLost = true`), the unkeyed handler executes
   `k + 1` debits with `totalDebited = (k + 1) * req.amount`, strictly exceeding
   `req.amount` whenever `1 ≤ k` and `0 < req.amount`.
2. Under the transaction-ID idempotency ledger (`seenTxIds : Finset TxId`), for
   BOTH `ackLost = true` and `ackLost = false` and ALL retry counts `k : ℕ`,
   starting from `LedgerState.empty TxId` guarantees exact-once execution:
   `debitCount = 1`, `totalDebited = req.amount`, and `seenTxIds = {req.txId}`.
3. More generally, starting from ANY ledger state `st` with `req.txId ∉ st.seenTxIds`,
   delivery with arbitrary `ackLost` and arbitrary `k` adds exactly `req.amount`
   once and inserts `req.txId` into `seenTxIds`. -/
theorem unkeyed_retry_duplicates_effect_idempotency_key_preserves_exact_once
    {TxId : Type*} [DecidableEq TxId] (req : DebitRequest TxId) :
    (∀ k : ℕ,
      (deliverWithAckLoss unkeyedDebitStep (LedgerState.empty TxId) req true k).debitCount =
        k + 1 ∧
      (deliverWithAckLoss unkeyedDebitStep (LedgerState.empty TxId) req true k).totalDebited =
        (k + 1) * req.amount ∧
      (1 ≤ k → 0 < req.amount →
        req.amount <
          (deliverWithAckLoss unkeyedDebitStep (LedgerState.empty TxId) req true k).totalDebited)) ∧
    (∀ (ackLost : Bool) (k : ℕ),
      (deliverWithAckLoss idempotentDebitStep (LedgerState.empty TxId) req ackLost k).debitCount =
        1 ∧
      (deliverWithAckLoss idempotentDebitStep (LedgerState.empty TxId) req ackLost k).totalDebited =
        req.amount ∧
      (deliverWithAckLoss idempotentDebitStep (LedgerState.empty TxId) req ackLost k).seenTxIds =
        {req.txId}) ∧
    (∀ (st : LedgerState TxId), req.txId ∉ st.seenTxIds →
      ∀ (ackLost : Bool) (k : ℕ),
        deliverWithAckLoss idempotentDebitStep st req ackLost k =
          { totalDebited := st.totalDebited + req.amount
            debitCount := st.debitCount + 1
            seenTxIds := insert req.txId st.seenTxIds }) := by
  have hGeneral :
      ∀ (st : LedgerState TxId), req.txId ∉ st.seenTxIds →
        ∀ (ackLost : Bool) (k : ℕ),
          deliverWithAckLoss idempotentDebitStep st req ackLost k =
            { totalDebited := st.totalDebited + req.amount
              debitCount := st.debitCount + 1
              seenTxIds := insert req.txId st.seenTxIds } := by
    intro st hnot ackLost k
    have hfirst :
        idempotentDebitStep st req =
          { totalDebited := st.totalDebited + req.amount
            debitCount := st.debitCount + 1
            seenTxIds := insert req.txId st.seenTxIds } :=
      idempotentDebitStep_of_notMem hnot
    cases ackLost with
    | false =>
      exact hfirst
    | true =>
      simp only [deliverWithAckLoss, hfirst]
      exact repeatRequest_idempotent_of_mem (Finset.mem_insert_self req.txId st.seenTxIds) k
  refine ⟨?_, ?_, hGeneral⟩
  · intro k
    have hunkey :
        deliverWithAckLoss unkeyedDebitStep (LedgerState.empty TxId) req true k =
          { totalDebited := (k + 1) * req.amount
            debitCount := k + 1
            seenTxIds := ∅ } := by
      simp only [deliverWithAckLoss]
      rw [repeatRequest_unkeyed]
      simp only [unkeyedDebitStep, LedgerState.empty]
      have h1 : 0 + req.amount + k * req.amount = (k + 1) * req.amount := by ring
      have h2 : 0 + 1 + k = k + 1 := by omega
      rw [h1, h2]
    rw [hunkey]
    refine ⟨rfl, rfl, ?_⟩
    intro hk hpos
    have hmul : 2 * req.amount ≤ (k + 1) * req.amount :=
      Nat.mul_le_mul_right req.amount (by omega)
    dsimp only
    omega
  · intro ackLost k
    have hEmpty := hGeneral (LedgerState.empty TxId) (Finset.notMem_empty req.txId) ackLost k
    rw [hEmpty]
    refine ⟨?_, ?_, ?_⟩
    · simp [LedgerState.empty]
    · simp [LedgerState.empty]
    · exact Finset.insert_empty

/-- Distinct transactions still execute independently under the idempotency ledger:
two distinct requests `req₁`, `req₂` (`req₂.txId ≠ req₁.txId`), even when each
suffers arbitrary lost-ACK retries `k₁`, `k₂`, debit exactly `req₁.amount + req₂.amount`
across `2` committed executions. -/
theorem idempotent_ledger_distinct_tx_executes_independently
    {TxId : Type*} [DecidableEq TxId]
    (req₁ req₂ : DebitRequest TxId) (hNe : req₂.txId ≠ req₁.txId)
    (ack₁ ack₂ : Bool) (k₁ k₂ : ℕ) :
    let st₁ := deliverWithAckLoss idempotentDebitStep (LedgerState.empty TxId) req₁ ack₁ k₁
    let st₂ := deliverWithAckLoss idempotentDebitStep st₁ req₂ ack₂ k₂
    st₂.totalDebited = req₁.amount + req₂.amount ∧ st₂.debitCount = 2 := by
  have h1 :=
    (unkeyed_retry_duplicates_effect_idempotency_key_preserves_exact_once req₁).2.2
      (LedgerState.empty TxId) (Finset.notMem_empty req₁.txId) ack₁ k₁
  have hnot₂ :
      req₂.txId ∉ (deliverWithAckLoss idempotentDebitStep (LedgerState.empty TxId) req₁ ack₁ k₁).seenTxIds := by
    rw [h1]
    intro hmem
    simp only [LedgerState.empty, Finset.mem_insert] at hmem
    rcases hmem with hEq | hEmp
    · exact hNe hEq
    · exact Finset.notMem_empty req₂.txId hEmp
  have h2 :=
    (unkeyed_retry_duplicates_effect_idempotency_key_preserves_exact_once req₂).2.2
      (deliverWithAckLoss idempotentDebitStep (LedgerState.empty TxId) req₁ ack₁ k₁)
      hnot₂ ack₂ k₂
  dsimp only
  rw [h2, h1]
  constructor <;> simp [LedgerState.empty]

end CapabilityLatticeAndIdempotency

/-! ## Part III: Privacy-vs-Cybersecurity Orthogonality and Zero-Breach Permanent Accusation -/

section PrivacyOrthogonalityAndPermanentAccusation

/-- Digital public-record registry configuration:
- `p_breach`: cybersecurity breach probability parameter (interpreted in `[0, 1]`,
  with `0` representing perfect cybersecurity);
- `alpha`: factual accuracy parameter of the stored historical record (interpreted
  in `[0, 1]`, with `1` representing 100% factual accuracy);
- `T_ret`: retention horizon (`none` = indefinite retention; `some H` = active through period `H`);
- `kappa`: cross-context linkage weight applied by downstream screening. -/
structure PublicRecordRegistry where
  p_breach : ℝ
  alpha : ℝ
  T_ret : Option ℕ
  kappa : ℝ

/-- Whether a stored record remains within its active retention window at period `t`:
every period `t` under indefinite retention (`none`), and `t ≤ H` under a finite
retention horizon (`some H`). -/
def withinRetention (T_ret : Option ℕ) (t : ℕ) : Prop :=
  match T_ret with
  | none => True
  | some H => t ≤ H

/-- Exclusion predicate at period `t`: downstream screening excludes the citizen
whenever the past record remains within retention and carries linkage weight
`reg.kappa ≥ τ`. -/
def triggersExclusion (reg : PublicRecordRegistry) (τ : ℝ) (t : ℕ) : Prop :=
  withinRetention reg.T_ret t ∧ τ ≤ reg.kappa

/-- Per-period exclusion indicator (`1` if excluded at period `t`, `0` otherwise). -/
noncomputable def exclusionIndicator (reg : PublicRecordRegistry) (τ : ℝ) (t : ℕ) : ℕ :=
  open Classical in
  if triggersExclusion reg τ t then 1 else 0

/-- Cumulative false exclusions accumulated across the `N`-period window
`[T_start, T_start + N)`. -/
noncomputable def cumulativeExclusions (reg : PublicRecordRegistry) (τ : ℝ)
    (T_start N : ℕ) : ℕ :=
  ∑ t ∈ Finset.Ico T_start (T_start + N), exclusionIndicator reg τ t

/-- Rehabilitated citizen's true post-reform recidivism hazard `r(t) = r₀ * ρ ^ t`. -/
noncomputable def recidivismHazard (r₀ ρ : ℝ) (t : ℕ) : ℝ :=
  r₀ * ρ ^ t

theorem exclusionIndicator_eq_one_of_triggers
    {reg : PublicRecordRegistry} {τ : ℝ} {t : ℕ} (h : triggersExclusion reg τ t) :
    exclusionIndicator reg τ t = 1 := by
  simp [exclusionIndicator, h]

theorem exclusionIndicator_eq_zero_of_not_triggers
    {reg : PublicRecordRegistry} {τ : ℝ} {t : ℕ} (h : ¬ triggersExclusion reg τ t) :
    exclusionIndicator reg τ t = 0 := by
  simp [exclusionIndicator, h]

theorem exclusionIndicator_le_one (reg : PublicRecordRegistry) (τ : ℝ) (t : ℕ) :
    exclusionIndicator reg τ t ≤ 1 := by
  dsimp only [exclusionIndicator]
  split_ifs <;> omega

/-- For `0 < r₀` and `0 < ρ < 1`, post-reform recidivism hazard decays strictly
at every period `t → t + 1`. -/
theorem recidivismHazard_strict_antitone
    {r₀ ρ : ℝ} (hr₀ : 0 < r₀) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (t : ℕ) :
    recidivismHazard r₀ ρ (t + 1) < recidivismHazard r₀ ρ t := by
  dsimp only [recidivismHazard]
  rw [pow_succ ρ t]
  have hpow : 0 < ρ ^ t := pow_pos hρ0 t
  have hlt : ρ ^ t * ρ < ρ ^ t * 1 := mul_lt_mul_of_pos_left hρ1 hpow
  have hstep : ρ ^ t * ρ < ρ ^ t := by linarith
  exact mul_lt_mul_of_pos_left hstep hr₀

/-- For any positive initial hazard `r₀ > 0`, decay factor `0 < ρ < 1`, and
arbitrary risk tolerance `ε > 0`, there exists a finite rehabilitation horizon
`T_rehab` past which true recidivism hazard stays strictly inside `(0, ε)`. -/
theorem exists_rehab_horizon
    {r₀ ρ ε : ℝ} (hr₀ : 0 < r₀) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hε : 0 < ε) :
    ∃ T_rehab : ℕ, ∀ t : ℕ, T_rehab ≤ t →
      0 < recidivismHazard r₀ ρ t ∧ recidivismHazard r₀ ρ t < ε := by
  obtain ⟨T_rehab, hT⟩ := exists_pow_lt_of_lt_one (div_pos hε hr₀) hρ1
  refine ⟨T_rehab, fun t ht => ?_⟩
  dsimp only [recidivismHazard]
  have hpow_pos : 0 < ρ ^ t := pow_pos hρ0 t
  have hpow_le : ρ ^ t ≤ ρ ^ T_rehab := pow_le_pow_of_le_one hρ0.le hρ1.le ht
  have hpow_lt : ρ ^ t < ε / r₀ := lt_of_le_of_lt hpow_le hT
  have hmul : r₀ * ρ ^ t < r₀ * (ε / r₀) := mul_lt_mul_of_pos_left hpow_lt hr₀
  have hcancel : r₀ * (ε / r₀) = ε := mul_div_cancel₀ ε hr₀.ne'
  exact ⟨mul_pos hr₀ hpow_pos, by linarith⟩

/-- Structural invariance: changing cybersecurity breach probability `p_breach`
or factual accuracy `alpha` while keeping `(T_ret, kappa)` fixed leaves exclusion
decisions, per-period indicators, and cumulative exclusions identically unchanged. -/
theorem exclusion_invariant_under_cybersecurity_and_accuracy
    (reg : PublicRecordRegistry) (p' α' τ : ℝ) :
    let reg' : PublicRecordRegistry := { reg with p_breach := p', alpha := α' }
    (∀ t : ℕ, triggersExclusion reg' τ t ↔ triggersExclusion reg τ t) ∧
    (∀ t : ℕ, exclusionIndicator reg' τ t = exclusionIndicator reg τ t) ∧
    (∀ T_start N : ℕ, cumulativeExclusions reg' τ T_start N = cumulativeExclusions reg τ T_start N) := by
  refine ⟨fun _ => Iff.rfl, fun _ => rfl, fun _ _ => rfl⟩

/-- **Part III Theorem 1 (Zero-Breach 100%-Accurate Indefinite-Retention Permanent Accusation):**
Even under perfect cybersecurity (`reg.p_breach = 0`) and 100% factual accuracy
(`reg.alpha = 1`), indefinite retention (`reg.T_ret = none`) with cross-context
linkage weight `τ ≤ reg.kappa` (`τ > 0`) guarantees a rehabilitation horizon
`T_rehab` such that:
1. Cybersecurity and factual accuracy remain perfect (`reg.p_breach = 0 ∧ reg.alpha = 1`).
2. For every `t ≥ T_rehab`, the citizen's true recidivism hazard stays strictly
   below both `ε` and the decision threshold `τ`.
3. Yet every period `t ≥ T_rehab` still triggers false exclusion (`exclusionIndicator = 1`).
4. Cumulative post-rehabilitation false exclusion equals exactly `N` over every
   `N`-period window `[T_rehab, T_rehab + N)`.
5. Cumulative false exclusion is unbounded, strictly exceeding every finite bound `M : ℕ`. -/
theorem zero_breach_accurate_indefinite_retention_causes_unbounded_false_exclusion
    (reg : PublicRecordRegistry) {r₀ ρ τ ε : ℝ}
    (hZeroBreach : reg.p_breach = 0)
    (hAccurate : reg.alpha = 1)
    (hIndef : reg.T_ret = none)
    (hτ : 0 < τ)
    (hLink : τ ≤ reg.kappa)
    (hr₀ : 0 < r₀) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hε : 0 < ε) :
    reg.p_breach = 0 ∧
    reg.alpha = 1 ∧
    ∃ T_rehab : ℕ,
      (∀ t : ℕ, T_rehab ≤ t →
        0 < recidivismHazard r₀ ρ t ∧
        recidivismHazard r₀ ρ t < ε ∧
        recidivismHazard r₀ ρ t < τ) ∧
      (∀ t : ℕ, T_rehab ≤ t →
        triggersExclusion reg τ t ∧ exclusionIndicator reg τ t = 1) ∧
      (∀ N : ℕ, cumulativeExclusions reg τ T_rehab N = N) ∧
      (∀ M : ℕ, ∃ N : ℕ, M < cumulativeExclusions reg τ T_rehab N) := by
  obtain ⟨T_rehab, hRehab⟩ := exists_rehab_horizon hr₀ hρ0 hρ1 (lt_min hε hτ)
  have hExcl : ∀ t : ℕ, triggersExclusion reg τ t ∧ exclusionIndicator reg τ t = 1 := by
    intro t
    have hTrig : triggersExclusion reg τ t := by
      dsimp only [triggersExclusion]
      rw [hIndef]
      exact ⟨trivial, hLink⟩
    exact ⟨hTrig, exclusionIndicator_eq_one_of_triggers hTrig⟩
  have hCum : ∀ N : ℕ, cumulativeExclusions reg τ T_rehab N = N := by
    intro N
    dsimp only [cumulativeExclusions]
    have hall : ∀ t ∈ Finset.Ico T_rehab (T_rehab + N), exclusionIndicator reg τ t = 1 := by
      intro t _
      exact (hExcl t).2
    rw [Finset.sum_const_nat hall, Nat.card_Ico, Nat.add_sub_cancel_left, mul_one]
  refine ⟨hZeroBreach, hAccurate, T_rehab, ?_, fun t _ => hExcl t, hCum, ?_⟩
  · intro t ht
    have hmin := hRehab t ht
    exact ⟨hmin.1, lt_of_lt_of_le hmin.2 (min_le_left ε τ),
      lt_of_lt_of_le hmin.2 (min_le_right ε τ)⟩
  · intro M
    refine ⟨M + 1, ?_⟩
    rw [hCum (M + 1)]
    omega

/-- **Part III Theorem 2 (Finite Context-Scoped Retention Restores Recourse):**
Imposing a finite retention horizon `reg.T_ret = some H` (uniformly for any
`reg.p_breach` and unchanged factual accuracy `reg.alpha`):
1. Guarantees `0` exclusions for every period `t > H`.
2. Guarantees `0` cumulative exclusions across every window starting at `T_start > H`.
3. Uniformly caps cumulative post-rehabilitation exclusions across every horizon
   `N : ℕ` at the finite ceiling `H + 1 - T_rehab` (which equals `0` whenever `H < T_rehab`).
4. Attains that ceiling tightly: whenever `H + 1 ≤ T_rehab + N` and `τ ≤ reg.kappa`,
   cumulative post-rehabilitation exclusions equal `H + 1 - T_rehab` identically. -/
theorem finite_retention_horizon_caps_false_exclusion_and_restores_reentry
    (reg : PublicRecordRegistry) {H : ℕ} (τ : ℝ)
    (hFin : reg.T_ret = some H) :
    (∀ t : ℕ, H < t → ¬ triggersExclusion reg τ t ∧ exclusionIndicator reg τ t = 0) ∧
    (∀ T_start N : ℕ, H < T_start → cumulativeExclusions reg τ T_start N = 0) ∧
    (∀ T_rehab N : ℕ, cumulativeExclusions reg τ T_rehab N ≤ H + 1 - T_rehab) ∧
    (∀ T_rehab N : ℕ, H + 1 ≤ T_rehab + N → τ ≤ reg.kappa →
      cumulativeExclusions reg τ T_rehab N = H + 1 - T_rehab) := by
  have hZeroAfter :
      ∀ t : ℕ, H < t → ¬ triggersExclusion reg τ t ∧ exclusionIndicator reg τ t = 0 := by
    intro t hgt
    have hNot : ¬ triggersExclusion reg τ t := by
      intro hTrig
      have hWin := hTrig.1
      rw [hFin] at hWin
      dsimp only [withinRetention] at hWin
      omega
    exact ⟨hNot, exclusionIndicator_eq_zero_of_not_triggers hNot⟩
  have hZeroWin : ∀ T_start N : ℕ, H < T_start → cumulativeExclusions reg τ T_start N = 0 := by
    intro T_start N hgt
    dsimp only [cumulativeExclusions]
    apply Finset.sum_eq_zero
    intro t ht
    rw [Finset.mem_Ico] at ht
    exact (hZeroAfter t (by omega)).2
  refine ⟨hZeroAfter, hZeroWin, ?_, ?_⟩
  · intro T_rehab N
    dsimp only [cumulativeExclusions]
    have hAC :
        Finset.Ico T_rehab (T_rehab + N) ⊆
          Finset.Ico T_rehab (max (T_rehab + N) (H + 1)) := by
      intro t ht
      rw [Finset.mem_Ico] at ht ⊢
      exact ⟨ht.1, lt_of_lt_of_le ht.2 (le_max_left _ _)⟩
    have hBC :
        Finset.Ico T_rehab (H + 1) ⊆
          Finset.Ico T_rehab (max (T_rehab + N) (H + 1)) := by
      intro t ht
      rw [Finset.mem_Ico] at ht ⊢
      exact ⟨ht.1, lt_of_lt_of_le ht.2 (le_max_right _ _)⟩
    have hle1 :
        ∑ t ∈ Finset.Ico T_rehab (T_rehab + N), exclusionIndicator reg τ t ≤
          ∑ t ∈ Finset.Ico T_rehab (max (T_rehab + N) (H + 1)), exclusionIndicator reg τ t :=
      Finset.sum_le_sum_of_subset_of_nonneg hAC (fun _ _ _ => Nat.zero_le _)
    have heq :
        ∑ t ∈ Finset.Ico T_rehab (H + 1), exclusionIndicator reg τ t =
          ∑ t ∈ Finset.Ico T_rehab (max (T_rehab + N) (H + 1)), exclusionIndicator reg τ t := by
      apply Finset.sum_subset hBC
      intro t htC htB
      rw [Finset.mem_Ico] at htC htB
      have hgt : H < t := by omega
      exact (hZeroAfter t hgt).2
    have hle2 :
        ∑ t ∈ Finset.Ico T_rehab (H + 1), exclusionIndicator reg τ t ≤
          ∑ _t ∈ Finset.Ico T_rehab (H + 1), (1 : ℕ) :=
      Finset.sum_le_sum (fun t _ => exclusionIndicator_le_one reg τ t)
    have hcard : ∑ _t ∈ Finset.Ico T_rehab (H + 1), (1 : ℕ) = H + 1 - T_rehab := by
      rw [Finset.sum_const_nat (fun _ _ => rfl), Nat.card_Ico, mul_one]
    calc
      ∑ t ∈ Finset.Ico T_rehab (T_rehab + N), exclusionIndicator reg τ t
          ≤ ∑ t ∈ Finset.Ico T_rehab (max (T_rehab + N) (H + 1)), exclusionIndicator reg τ t := hle1
      _ = ∑ t ∈ Finset.Ico T_rehab (H + 1), exclusionIndicator reg τ t := heq.symm
      _ ≤ ∑ _t ∈ Finset.Ico T_rehab (H + 1), (1 : ℕ) := hle2
      _ = H + 1 - T_rehab := hcard
  · intro T_rehab N hReach hLink
    dsimp only [cumulativeExclusions]
    have hSub : Finset.Ico T_rehab (H + 1) ⊆ Finset.Ico T_rehab (T_rehab + N) := by
      intro t ht
      rw [Finset.mem_Ico] at ht ⊢
      exact ⟨ht.1, lt_of_lt_of_le ht.2 hReach⟩
    have hTrim :
        ∑ t ∈ Finset.Ico T_rehab (H + 1), exclusionIndicator reg τ t =
          ∑ t ∈ Finset.Ico T_rehab (T_rehab + N), exclusionIndicator reg τ t := by
      apply Finset.sum_subset hSub
      intro t htN htH
      rw [Finset.mem_Ico] at htN htH
      have hgt : H < t := by omega
      exact (hZeroAfter t hgt).2
    have hAllOne :
        ∀ t ∈ Finset.Ico T_rehab (H + 1), exclusionIndicator reg τ t = 1 := by
      intro t ht
      rw [Finset.mem_Ico] at ht
      have hTrig : triggersExclusion reg τ t := by
        dsimp only [triggersExclusion]
        rw [hFin]
        dsimp only [withinRetention]
        exact ⟨by omega, hLink⟩
      exact exclusionIndicator_eq_one_of_triggers hTrig
    rw [← hTrim, Finset.sum_const_nat hAllOne, Nat.card_Ico, mul_one]

/-- **Part III Theorem 3 (Privacy-vs-Cybersecurity Orthogonality Separation):**
Holding cybersecurity perfect (`p_breach = 0`), factual accuracy perfect
(`alpha = 1`), and linkage weight identical (`kappa = κ ≥ τ`), two registries
differing solely in retention policy (`T_ret = none` vs. `T_ret = some H`)
exhibit maximal privacy/recourse divergence: the indefinite registry inflicts
unbounded false exclusion on a genuinely rehabilitated citizen while the finite
registry caps total post-rehabilitation exclusion at `H + 1 - T_rehab` and
restores zero-exclusion re-entry for every period `t > H` without falsifying the
historical record. -/
theorem privacy_recourse_orthogonal_to_cybersecurity_and_accuracy
    {r₀ ρ τ ε κ : ℝ} (H : ℕ)
    (hr₀ : 0 < r₀) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hτ : 0 < τ) (hLink : τ ≤ κ) (hε : 0 < ε) :
    let regIndef : PublicRecordRegistry :=
      { p_breach := 0, alpha := 1, T_ret := none, kappa := κ }
    let regBounded : PublicRecordRegistry :=
      { p_breach := 0, alpha := 1, T_ret := some H, kappa := κ }
    regIndef.p_breach = 0 ∧
    regBounded.p_breach = 0 ∧
    regIndef.alpha = 1 ∧
    regBounded.alpha = 1 ∧
    ∃ T_rehab : ℕ,
      (∀ t : ℕ, T_rehab ≤ t →
        recidivismHazard r₀ ρ t < ε ∧ recidivismHazard r₀ ρ t < τ) ∧
      (∀ M : ℕ, ∃ N : ℕ, M < cumulativeExclusions regIndef τ T_rehab N) ∧
      (∀ N : ℕ, cumulativeExclusions regBounded τ T_rehab N ≤ H + 1 - T_rehab) ∧
      (∀ t : ℕ, H < t → exclusionIndicator regBounded τ t = 0) := by
  let regIndef : PublicRecordRegistry :=
    { p_breach := 0, alpha := 1, T_ret := none, kappa := κ }
  let regBounded : PublicRecordRegistry :=
    { p_breach := 0, alpha := 1, T_ret := some H, kappa := κ }
  have hInd :=
    zero_breach_accurate_indefinite_retention_causes_unbounded_false_exclusion
      regIndef rfl rfl rfl hτ hLink hr₀ hρ0 hρ1 hε
  have hFin :=
    finite_retention_horizon_caps_false_exclusion_and_restores_reentry regBounded τ rfl
  rcases hInd.2.2 with ⟨T_rehab, hRehab, _, _, hUnbounded⟩
  refine ⟨rfl, rfl, rfl, rfl, T_rehab, ?_, hUnbounded, hFin.2.2.1 T_rehab, ?_⟩
  · intro t ht
    exact ⟨(hRehab t ht).2.1, (hRehab t ht).2.2⟩
  · intro t hgt
    exact (hFin.1 t hgt).2

/-- Companion context-scoping law: keeping cross-context linkage strictly below
the exclusion threshold (`reg.kappa < τ`) eliminates downstream exclusion at
every period `t : ℕ` without altering historical record accuracy `reg.alpha`. -/
theorem context_scoped_linkage_eliminates_exclusion_without_falsifying_record
    (reg : PublicRecordRegistry) {τ : ℝ} (hScoped : reg.kappa < τ) :
    (∀ t : ℕ, ¬ triggersExclusion reg τ t ∧ exclusionIndicator reg τ t = 0) ∧
    (∀ T_start N : ℕ, cumulativeExclusions reg τ T_start N = 0) := by
  have hZero : ∀ t : ℕ, ¬ triggersExclusion reg τ t ∧ exclusionIndicator reg τ t = 0 := by
    intro t
    have hNot : ¬ triggersExclusion reg τ t := fun hTrig => not_le.mpr hScoped hTrig.2
    exact ⟨hNot, exclusionIndicator_eq_zero_of_not_triggers hNot⟩
  refine ⟨hZero, fun T_start N => ?_⟩
  dsimp only [cumulativeExclusions]
  apply Finset.sum_eq_zero
  intro t _
  exact (hZero t).2

end PrivacyOrthogonalityAndPermanentAccusation

/-- Indefinite linkage at the screening threshold gives unbounded post-rehabilitation
exclusion even for a secure, accurate record. Finite retention caps the count, and linkage
below the threshold makes it zero at every horizon. -/
theorem indefinite_finite_and_context_scoped_exclusion :
    (type_of% (@zero_breach_accurate_indefinite_retention_causes_unbounded_false_exclusion)) ∧
    (type_of% (@finite_retention_horizon_caps_false_exclusion_and_restores_reentry)) ∧
    (type_of% (@context_scoped_linkage_eliminates_exclusion_without_falsifying_record)) :=
  ⟨@zero_breach_accurate_indefinite_retention_causes_unbounded_false_exclusion,
   @finite_retention_horizon_caps_false_exclusion_and_restores_reentry,
   @context_scoped_linkage_eliminates_exclusion_without_falsifying_record⟩

end DDF.FrontierDiscovery.RetrainingContaminationCapabilityLatticeAndPermanentAccusation
