import Mathlib.Tactic
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Find

/-!
# Normalization of Deviance, Self-Description Shields, and the Discursive Dilemma

Standalone exact rational and combinatorial formalization of two structural
institutional failure mechanisms:

1. **Vaughan's Sequential Anomaly-Survival Risk-Threshold Ratchet and Weick's
   Self-Description Shield (`ratchet_crosses_catastrophe_before_first_failure_pos_prob`,
   `smaller_hazard_raises_catastrophic_drift_prob`,
   `rare_hazard_makes_catastrophic_drift_arbitrarily_likely`,
   `identity_shield_multiplies_expected_failures_to_correct`,
   `identity_shield_amplifies_catastrophic_drift_prob`):**
   - Sequential anomalous operations face a constant true physical failure hazard
     `p ∈ (0, 1)` per run. Each survived anomalous run ratchets the working
     institutional acceptability ceiling upward as `r_k = r₀ + k * delta`
     (`delta > 0`), crossing any physical catastrophic threshold `R_cat > r₀` at
     an explicitly constructed minimal natural step `k_cat ≥ 1` obtained via the
     Archimedean property on `ℚ` and `Nat.find`.
   - The probability of surviving all `k_cat` consecutive anomalous runs without
     a single warning failure equals `(1 - p) ^ k_cat`, which is strictly
     positive (and strictly less than `1`), while the cumulative probability of
     an intervening warning failure before reaching or crossing `R_cat` is strictly
     below `1`. Empirical survival of repeated anomalies is therefore mathematically
     compatible with drifting to or across the catastrophic safety cliff.
   - For `0 < p₁ < p₂ < 1` and `k ≥ 1`, `(1 - p₂) ^ k < (1 - p₁) ^ k`, and by
     the rational Bernoulli lower bound `1 - k * p ≤ (1 - p) ^ k`, sufficiently
     rare true catastrophic hazards drive the probability of silent catastrophic
     drift arbitrarily close to `1`.
   - Modeling an institutional self-description identity shield ("we are a safe
     organization") as a signal-recognition damping factor `lam ∈ (0, 1)` reduces
     effective per-failure correction probability from `q ∈ (0, 1]` to `lam * q`,
     multiplying expected failures until safety baseline restoration from `1 / q`
     to `1 / (lam * q) = (1 / lam) * (1 / q)` (with strict factor `1 / lam > 1`
     and unbounded growth beyond any `M : ℚ` as `lam → 0+`), and simultaneously
     raising the probability of ratcheting to or past `R_cat` without a single
     recognized corrective intervention.

2. **List-Pettit Discursive Dilemma and Corporate Epistemic Irreducibility
   (`discursive_dilemma_for_all_n_ge_three`,
   `premise_and_conclusion_rules_diverge_on_consistent_profiles`,
   `no_propositionwise_majority_preserves_consistency`,
   `propMajority_preserves_consistency_iff`,
   `list_pettit_anonymous_neutral_systematic_impossibility`):**
   - Over the three-proposition agenda `{P, Q, P ∧ Q}`, an individual ballot
     `b : Bool × Bool × Bool` is deductively consistent iff `b.2.2 = (b.1 && b.2.1)`.
   - For EVERY electorate size `n ≥ 3` (both odd and even), an explicit unified
     profile `dilemmaProfile n` makes every individual voter 100% deductively
     consistent while propositionwise strict majority outputs `(true, true, false)`,
     which is deductively inconsistent and held by ZERO individual voters.
   - On this exact profile, the premise-based corporate rule (`premiseRule`)
     outputs `true` while the conclusion-based corporate rule (`conclusionRule`)
     outputs `false`, establishing that corporate decisions depend irreducibly on
     institutional aggregation architecture rather than individual consistency alone.
   - Sharp thresholds: propositionwise strict majority preserves consistency across
     all consistent `n`-voter profiles if and only if `n ≤ 2` (since at `n = 2`
     strict majority `1 < count` reduces to unanimity, which is non-neutral on
     ties); more generally, an anonymous, neutral, systematic count-based
     aggregator preserving deductive consistency exists if and only if `n = 1`.

## Explicit Modeling Boundaries

- **Stationary hazard and additive ratchet steps:** Part I models independent
  anomalous operations with constant per-run failure hazard `p ∈ (0, 1)` and
  uniform additive acceptability increments `delta > 0` over exact rationals `ℚ`.
  Non-stationary fatigue accumulation, state-dependent hazard escalation
  `p_k` increasing with `r_k`, or convex ratchet steps alter the exact survival
  product while preserving strictly positive pre-failure drift probability
  whenever `p_k < 1` on steps `0, ..., k_cat - 1`.
- **Linear damping of correction probability:** The self-description shield
  parameter `lam ∈ (0, 1]` scales per-failure correction probability
  multiplicatively from `q` to `lam * q` in a stationary geometric renewal model.
  External regulatory shocks or non-stationary post-incident learning would
  correspond to time-varying `lam_t`.
- **Complete crisp boolean ballots:** Part II models complete two-valued
  judgments `Bool × Bool × Bool` over `{P, Q, P ∧ Q}` with strict majority
  threshold `n / 2 < count` (rejecting exact ties on even `n`). Graded credences,
  abstentions, or multi-valued logical agendas require generalized aggregation
  domains.
- **Axiom discipline:** Every proof uses exact rational or finite combinatorial
  arithmetic relying only on the standard Lean 4 axioms
  `{propext, Classical.choice, Quot.sound}`.
-/

namespace DDF.FrontierDiscovery.NormalizationOfDevianceAndDiscursiveDilemma

/-! ## Part I: Vaughan's Risk-Threshold Ratchet and Weick's Self-Description Shield -/

section NormalizationOfDeviance

/-- Sequential institutional acceptability ceiling after `k` survived anomalous
operations, starting from baseline tolerance `r₀` and ratcheting upward by
`delta` after each survived anomaly. -/
def ratchetCeiling (r₀ delta : ℚ) : ℕ → ℚ
  | 0 => r₀
  | k + 1 => ratchetCeiling r₀ delta k + delta

/-- Closed-form linear trajectory of the acceptability ratchet:
`ratchetCeiling r₀ delta k = r₀ + k * delta`. -/
theorem ratchetCeiling_eq_linear (r₀ delta : ℚ) (k : ℕ) :
    ratchetCeiling r₀ delta k = r₀ + (k : ℚ) * delta := by
  induction k with
  | zero =>
    simp [ratchetCeiling]
  | succ m ih =>
    change ratchetCeiling r₀ delta m + delta = r₀ + ((m + 1 : ℕ) : ℚ) * delta
    rw [ih, Nat.cast_add_one]
    ring

/-- Under any positive per-survival increment `delta > 0`, the acceptability
ceiling is strictly increasing in the number of survived anomalies. -/
theorem ratchetCeiling_strictMono {r₀ delta : ℚ} (hdelta : 0 < delta) :
    StrictMono (ratchetCeiling r₀ delta) := by
  intro a b hab
  rw [ratchetCeiling_eq_linear, ratchetCeiling_eq_linear]
  have hcast : (a : ℚ) < (b : ℚ) := Nat.cast_lt.mpr hab
  have hmul : (a : ℚ) * delta < (b : ℚ) * delta := mul_lt_mul_of_pos_right hcast hdelta
  linarith

/-- Probability of surviving `k` consecutive independent anomalous operations
without failure under constant true physical failure hazard `p` per run. -/
def trialSurvivalProb (p : ℚ) : ℕ → ℚ
  | 0 => 1
  | k + 1 => trialSurvivalProb p k * (1 - p)

/-- Geometric probability that the first true physical failure occurs on
anomalous run `k + 1` (surviving the first `k` runs and failing on run `k + 1`). -/
def firstFailureProb (p : ℚ) (k : ℕ) : ℚ :=
  trialSurvivalProb p k * p

/-- Closed-form product expression for surviving `k` consecutive anomalous runs:
`trialSurvivalProb p k = (1 - p) ^ k`. -/
theorem trialSurvivalProb_eq_pow (p : ℚ) (k : ℕ) :
    trialSurvivalProb p k = (1 - p) ^ k := by
  induction k with
  | zero =>
    dsimp only [trialSurvivalProb]
    rw [pow_zero]
  | succ m ih =>
    change trialSurvivalProb p m * (1 - p) = (1 - p) ^ (m + 1)
    rw [ih, pow_succ (1 - p) m]

/-- Equivalent finite-product representation over `Fin k` independent anomalous runs. -/
theorem trialSurvivalProb_eq_finset_prod (p : ℚ) (k : ℕ) :
    trialSurvivalProb p k = ∏ _ : Fin k, (1 - p) := by
  rw [trialSurvivalProb_eq_pow, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- Exact probability conservation across the first `k` anomalous runs:
the probability of encountering a first warning failure during runs `0, ..., k - 1`
plus the probability of surviving all `k` runs without failure equals `1`. -/
theorem firstFailureProb_sum_add_survival (p : ℚ) (k : ℕ) :
    (∑ j ∈ Finset.range k, firstFailureProb p j) + trialSurvivalProb p k = 1 := by
  induction k with
  | zero =>
    simp [trialSurvivalProb]
  | succ m ih =>
    have hstep : firstFailureProb p m + trialSurvivalProb p m * (1 - p) =
        trialSurvivalProb p m := by
      dsimp only [firstFailureProb]
      ring
    rw [Finset.sum_range_succ]
    change ((∑ j ∈ Finset.range m, firstFailureProb p j) + firstFailureProb p m) +
      trialSurvivalProb p m * (1 - p) = 1
    linarith

/-- Archimedean crossing existence: for any baseline `r₀`, positive ratchet
increment `delta > 0`, and catastrophic physical threshold `R_cat`, there exists
a finite step `k : ℕ` where `ratchetCeiling r₀ delta k ≥ R_cat`. -/
theorem exists_ratchet_crosses_catastrophe (r₀ delta R_cat : ℚ) (hdelta : 0 < delta) :
    ∃ k : ℕ, R_cat ≤ ratchetCeiling r₀ delta k := by
  obtain ⟨n, hn⟩ := Archimedean.arch (R_cat - r₀) hdelta
  rw [nsmul_eq_mul] at hn
  refine ⟨n, ?_⟩
  rw [ratchetCeiling_eq_linear]
  linarith

/-- Explicit minimal natural step `k_cat` at which the acceptability ratchet
`r₀ + k * delta` reaches or crosses the catastrophic physical threshold `R_cat`. -/
def catastropheStep (r₀ delta R_cat : ℚ) (hdelta : 0 < delta) : ℕ :=
  Nat.find (exists_ratchet_crosses_catastrophe r₀ delta R_cat hdelta)

/-- At `k_cat = catastropheStep r₀ delta R_cat hdelta`, the acceptability ratchet
reaches or crosses `R_cat`. -/
theorem catastropheStep_spec (r₀ delta R_cat : ℚ) (hdelta : 0 < delta) :
    R_cat ≤ ratchetCeiling r₀ delta (catastropheStep r₀ delta R_cat hdelta) :=
  Nat.find_spec (exists_ratchet_crosses_catastrophe r₀ delta R_cat hdelta)

/-- Minimality of `k_cat`: every strictly earlier step `k < k_cat` keeps the
acceptability ceiling strictly below `R_cat`. -/
theorem catastropheStep_min (r₀ delta R_cat : ℚ) (hdelta : 0 < delta)
    {k : ℕ} (hk : k < catastropheStep r₀ delta R_cat hdelta) :
    ratchetCeiling r₀ delta k < R_cat :=
  not_le.mp (Nat.find_min (exists_ratchet_crosses_catastrophe r₀ delta R_cat hdelta) hk)

/-- Whenever the initial ceiling starts strictly below the catastrophic cliff
(`r₀ < R_cat`), crossing requires at least one survived anomalous operation (`1 ≤ k_cat`). -/
theorem catastropheStep_pos (r₀ delta R_cat : ℚ) (hdelta : 0 < delta) (hgap : r₀ < R_cat) :
    1 ≤ catastropheStep r₀ delta R_cat hdelta := by
  cases h : catastropheStep r₀ delta R_cat hdelta with
  | zero =>
    have hspec := catastropheStep_spec r₀ delta R_cat hdelta
    rw [h] at hspec
    dsimp only [ratchetCeiling] at hspec
    linarith
  | succ _ =>
    omega

/-- **Theorem 1 (Vaughan's Survival-Before-Catastrophe Positive Probability).**
Under constant true physical failure hazard `p ∈ (0, 1)` per anomalous run,
initial acceptability ceiling `r₀`, positive ratchet increment `delta > 0`, and
catastrophic threshold `R_cat > r₀`, let `k_cat = catastropheStep r₀ delta R_cat hdelta`.
Then:
1. `1 ≤ k_cat`, `R_cat ≤ r₀ + k_cat * delta`, and every `k < k_cat` satisfies
   `r₀ + k * delta < R_cat`.
2. The probability of surviving all `k_cat` consecutive anomalous runs without a
   single failure equals `(1 - p) ^ k_cat`, which is strictly positive and
   strictly less than `1`.
3. Equivalently, the cumulative probability of observing a warning failure before
   reaching or crossing `R_cat` is strictly less than `1`. -/
theorem ratchet_crosses_catastrophe_before_first_failure_pos_prob
    {r₀ delta R_cat p : ℚ}
    (hdelta : 0 < delta) (hgap : r₀ < R_cat)
    (hp0 : 0 < p) (hp1 : p < 1) :
    let k_cat := catastropheStep r₀ delta R_cat hdelta
    1 ≤ k_cat ∧
    R_cat ≤ r₀ + (k_cat : ℚ) * delta ∧
    (∀ k < k_cat, r₀ + (k : ℚ) * delta < R_cat) ∧
    trialSurvivalProb p k_cat = (1 - p) ^ k_cat ∧
    0 < trialSurvivalProb p k_cat ∧
    trialSurvivalProb p k_cat < 1 ∧
    (∑ j ∈ Finset.range k_cat, firstFailureProb p j) < 1 := by
  intro k_cat
  have hk_pos : 1 ≤ k_cat := catastropheStep_pos r₀ delta R_cat hdelta hgap
  have hcross : R_cat ≤ r₀ + (k_cat : ℚ) * delta := by
    rw [← ratchetCeiling_eq_linear]
    exact catastropheStep_spec r₀ delta R_cat hdelta
  have hmin : ∀ k < k_cat, r₀ + (k : ℚ) * delta < R_cat := by
    intro k hk
    rw [← ratchetCeiling_eq_linear]
    exact catastropheStep_min r₀ delta R_cat hdelta hk
  have hsurv_eq : trialSurvivalProb p k_cat = (1 - p) ^ k_cat :=
    trialSurvivalProb_eq_pow p k_cat
  have h1mp_pos : 0 < 1 - p := sub_pos.mpr hp1
  have h1mp_lt1 : 1 - p < 1 := sub_lt_self 1 hp0
  have hsurv_pos : 0 < trialSurvivalProb p k_cat := by
    rw [hsurv_eq]
    exact pow_pos h1mp_pos k_cat
  have hsurv_lt1 : trialSurvivalProb p k_cat < 1 := by
    rw [hsurv_eq]
    exact pow_lt_one₀ (le_of_lt h1mp_pos) h1mp_lt1 (Nat.one_le_iff_ne_zero.mp hk_pos)
  have hfail_lt1 : (∑ j ∈ Finset.range k_cat, firstFailureProb p j) < 1 := by
    have hcons := firstFailureProb_sum_add_survival p k_cat
    linarith
  exact ⟨hk_pos, hcross, hmin, hsurv_eq, hsurv_pos, hsurv_lt1, hfail_lt1⟩

/-- **Theorem 2 (Monotonicity and the Rare-Catastrophe Hazard Illusion).**
For `0 < p₁ < p₂ < 1` and any positive trial count `k ≥ 1`,
`(1 - p₂) ^ k < (1 - p₁) ^ k` (and `trialSurvivalProb p₂ k < trialSurvivalProb p₁ k`),
with both probabilities strictly inside `(0, 1)`. Rarer catastrophic hazards
paradoxically increase the probability of normalizing deviance to or past the
catastrophic threshold before the first warning failure occurs. -/
theorem smaller_hazard_raises_catastrophic_drift_prob
    {p₁ p₂ : ℚ} {k : ℕ}
    (hp₁ : 0 < p₁) (hp₁₂ : p₁ < p₂) (hp₂ : p₂ < 1) (hk : 1 ≤ k) :
    (1 - p₂) ^ k < (1 - p₁) ^ k ∧
    trialSurvivalProb p₂ k < trialSurvivalProb p₁ k ∧
    0 < (1 - p₂) ^ k ∧
    (1 - p₁) ^ k < 1 := by
  have hlt : 1 - p₂ < 1 - p₁ := by linarith
  have hpos₂ : 0 < 1 - p₂ := sub_pos.mpr hp₂
  have hpos₁ : 0 < 1 - p₁ := lt_trans hpos₂ hlt
  have hlt₁ : 1 - p₁ < 1 := sub_lt_self 1 hp₁
  have hk_ne : k ≠ 0 := Nat.one_le_iff_ne_zero.mp hk
  have hpow : (1 - p₂) ^ k < (1 - p₁) ^ k :=
    pow_lt_pow_left₀ hlt (le_of_lt hpos₂) hk_ne
  refine ⟨hpow, ?_, pow_pos hpos₂ k, pow_lt_one₀ (le_of_lt hpos₁) hlt₁ hk_ne⟩
  rw [trialSurvivalProb_eq_pow, trialSurvivalProb_eq_pow]
  exact hpow

/-- Rational Bernoulli lower bound on consecutive anomaly survival:
for `0 ≤ p ≤ 1` and any `k : ℕ`, `1 - k * p ≤ (1 - p) ^ k`. -/
theorem survival_bernoulli_lower {p : ℚ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (k : ℕ) :
    1 - (k : ℚ) * p ≤ (1 - p) ^ k := by
  induction k with
  | zero =>
    simp
  | succ m ih =>
    have h1mp : 0 ≤ 1 - p := sub_nonneg.mpr hp1
    have hmul : (1 - (m : ℚ) * p) * (1 - p) ≤ (1 - p) ^ m * (1 - p) :=
      mul_le_mul_of_nonneg_right ih h1mp
    have hm : (0 : ℚ) ≤ (m : ℚ) := Nat.cast_nonneg m
    have hsq : 0 ≤ (m : ℚ) * p * p := mul_nonneg (mul_nonneg hm hp0) hp0
    have hdiff :
        (1 - (m : ℚ) * p) * (1 - p) - (1 - ((m + 1 : ℕ) : ℚ) * p) =
          (m : ℚ) * p * p := by
      rw [Nat.cast_add_one]
      ring
    rw [pow_succ (1 - p) m]
    linarith

/-- **Rare-Hazard Arbitrarily-Likely Catastrophic Drift.**
For any ratchet parameters (`0 < delta`, `r₀ < R_cat`) and any target confidence
threshold `c < 1`, there exists a strictly positive physical hazard `p ∈ (0, 1)`
under which the probability of surviving all `k_cat` anomalous runs and reaching
or crossing `R_cat` without a single warning failure strictly exceeds `c`. -/
theorem rare_hazard_makes_catastrophic_drift_arbitrarily_likely
    {r₀ delta R_cat c : ℚ} (hdelta : 0 < delta) (hgap : r₀ < R_cat) (hc : c < 1) :
    let k_cat := catastropheStep r₀ delta R_cat hdelta
    ∃ p : ℚ, 0 < p ∧ p < 1 ∧ c < trialSurvivalProb p k_cat := by
  intro k_cat
  have hk_pos : 1 ≤ k_cat := catastropheStep_pos r₀ delta R_cat hdelta hgap
  by_cases hc0 : c ≤ 0
  · refine ⟨1 / 2, by norm_num, by norm_num, ?_⟩
    have hpos : (0 : ℚ) < trialSurvivalProb (1 / 2) k_cat := by
      rw [trialSurvivalProb_eq_pow]
      exact pow_pos (by norm_num) k_cat
    linarith
  · have hc_pos : 0 < c := not_le.mp hc0
    have h1mc_pos : 0 < 1 - c := sub_pos.mpr hc
    have hk1 : (1 : ℚ) ≤ (k_cat : ℚ) := by exact_mod_cast hk_pos
    have hden_pos : (0 : ℚ) < (k_cat : ℚ) + 1 := by linarith
    have hden_ne : (k_cat : ℚ) + 1 ≠ 0 := ne_of_gt hden_pos
    let p : ℚ := (1 - c) / ((k_cat : ℚ) + 1)
    have hp0 : 0 < p := div_pos h1mc_pos hden_pos
    have hp1 : p < 1 := by
      dsimp only [p]
      rw [div_lt_one hden_pos]
      linarith
    have hkp_lt : (k_cat : ℚ) * p < 1 - c := by
      have hmul : (k_cat : ℚ) * p * ((k_cat : ℚ) + 1) = (k_cat : ℚ) * (1 - c) := by
        dsimp only [p]
        calc
          (k_cat : ℚ) * ((1 - c) / ((k_cat : ℚ) + 1)) * ((k_cat : ℚ) + 1)
              = (k_cat : ℚ) * (((1 - c) / ((k_cat : ℚ) + 1)) * ((k_cat : ℚ) + 1)) := by ring
          _ = (k_cat : ℚ) * (1 - c) := by rw [div_mul_cancel₀ (1 - c) hden_ne]
      have hprod_lt : (k_cat : ℚ) * p * ((k_cat : ℚ) + 1) < (1 - c) * ((k_cat : ℚ) + 1) := by
        have halg : (1 - c) * ((k_cat : ℚ) + 1) - (k_cat : ℚ) * (1 - c) = 1 - c := by ring
        rw [hmul]
        linarith
      by_contra hnot
      have hge : 1 - c ≤ (k_cat : ℚ) * p := not_lt.mp hnot
      have hmul_ge : (1 - c) * ((k_cat : ℚ) + 1) ≤ (k_cat : ℚ) * p * ((k_cat : ℚ) + 1) :=
        mul_le_mul_of_nonneg_right hge (le_of_lt hden_pos)
      linarith
    have hbern : 1 - (k_cat : ℚ) * p ≤ (1 - p) ^ k_cat :=
      survival_bernoulli_lower (le_of_lt hp0) (le_of_lt hp1) k_cat
    refine ⟨p, hp0, hp1, ?_⟩
    rw [trialSurvivalProb_eq_pow]
    linarith

/-- Effective per-failure correction probability when an institutional
self-description identity shield damps anomaly recognition by `lam ∈ (0, 1]`. -/
def effectiveCorrectionRate (lam q : ℚ) : ℚ :=
  lam * q

/-- Expected number of physical failures until safety baseline restoration under
stationary per-failure detection and correction rate `r > 0`. -/
def expectedFailuresToCorrect (r : ℚ) : ℚ :=
  1 / r

/-- Geometric renewal justification: any `E : ℚ` solving the one-step renewal
equation `E = 1 + (1 - r) * E` for `r > 0` uniquely equals `1 / r`. -/
theorem expectedFailures_unique_of_renewal {r E : ℚ} (hr : 0 < r)
    (hrec : E = 1 + (1 - r) * E) :
    E = expectedFailuresToCorrect r := by
  have hr_ne : r ≠ 0 := ne_of_gt hr
  have hexp : 1 + (1 - r) * E = 1 + E - E * r := by ring
  rw [hexp] at hrec
  have hmul : E * r = 1 := by linarith
  dsimp only [expectedFailuresToCorrect]
  exact (eq_div_iff hr_ne).mpr hmul

/-- Unshielded boundary check: at `lam = 1` (no self-description damping),
effective correction rate and expected failures to correct remain invariant. -/
theorem identity_shield_absent_invariant (q : ℚ) :
    effectiveCorrectionRate 1 q = q ∧
    expectedFailuresToCorrect (effectiveCorrectionRate 1 q) = expectedFailuresToCorrect q := by
  dsimp only [effectiveCorrectionRate, expectedFailuresToCorrect]
  rw [one_mul]
  exact ⟨rfl, rfl⟩

/-- **Theorem 3 (Weick Self-Description Identity-Shield Correction Delay).**
For baseline detection/correction probability `q ∈ (0, 1]` per failure and
identity-shield damping factor `lam ∈ (0, 1)`:
1. Expected failures until safety baseline restoration equals `(1 / lam) * (1 / q)`.
2. The multiplicative delay factor strictly exceeds `1` (`1 < 1 / lam`).
3. Baseline expected failures satisfy `1 ≤ 1 / q`, and the shielded expectation
   strictly exceeds baseline (`1 / q < 1 / (lam * q)`), with exact excess
   `(1 - lam) / (lam * q)`.
4. For every arbitrary threshold `M : ℚ`, sufficiently strong identity shielding
   (`lam' ∈ (0, lam₀]` with `lam₀ < 1`) pushes expected failures strictly past `M`. -/
theorem identity_shield_multiplies_expected_failures_to_correct
    {q lam : ℚ} (hq0 : 0 < q) (hq1 : q ≤ 1)
    (hlam0 : 0 < lam) (hlam1 : lam < 1) :
    expectedFailuresToCorrect (effectiveCorrectionRate lam q) =
      (1 / lam) * expectedFailuresToCorrect q ∧
    1 < 1 / lam ∧
    1 ≤ expectedFailuresToCorrect q ∧
    expectedFailuresToCorrect q < expectedFailuresToCorrect (effectiveCorrectionRate lam q) ∧
    expectedFailuresToCorrect (effectiveCorrectionRate lam q) - expectedFailuresToCorrect q =
      (1 - lam) / (lam * q) ∧
    (∀ M : ℚ, ∃ lam₀ : ℚ, 0 < lam₀ ∧ lam₀ < 1 ∧
      ∀ lam' : ℚ, 0 < lam' → lam' ≤ lam₀ →
        M < expectedFailuresToCorrect (effectiveCorrectionRate lam' q)) := by
  have hq_ne : q ≠ 0 := ne_of_gt hq0
  have hlam_ne : lam ≠ 0 := ne_of_gt hlam0
  have hprod_pos : 0 < lam * q := mul_pos hlam0 hq0
  have hprod_ne : lam * q ≠ 0 := ne_of_gt hprod_pos
  have hfactor_eq :
      expectedFailuresToCorrect (effectiveCorrectionRate lam q) =
        (1 / lam) * expectedFailuresToCorrect q := by
    dsimp only [expectedFailuresToCorrect, effectiveCorrectionRate]
    rw [eq_comm, eq_div_iff hprod_ne]
    calc
      (1 / lam) * (1 / q) * (lam * q)
          = (lam * (1 / lam)) * (q * (1 / q)) := by ring
      _ = 1 * 1 := by rw [mul_div_cancel₀ 1 hlam_ne, mul_div_cancel₀ 1 hq_ne]
      _ = 1 := by ring
  have hfactor_gt1 : 1 < 1 / lam := (one_lt_div hlam0).mpr hlam1
  have hbase_ge1 : 1 ≤ expectedFailuresToCorrect q := by
    dsimp only [expectedFailuresToCorrect]
    rw [le_div_iff₀ hq0]
    linarith
  have hstrict_gt :
      expectedFailuresToCorrect q < expectedFailuresToCorrect (effectiveCorrectionRate lam q) := by
    dsimp only [expectedFailuresToCorrect, effectiveCorrectionRate]
    have hlt_denom : lam * q < q := by
      have h := mul_lt_mul_of_pos_right hlam1 hq0
      simpa only [one_mul] using h
    exact div_lt_div_of_pos_left zero_lt_one hprod_pos hlt_denom
  have hexcess :
      expectedFailuresToCorrect (effectiveCorrectionRate lam q) - expectedFailuresToCorrect q =
        (1 - lam) / (lam * q) := by
    dsimp only [expectedFailuresToCorrect, effectiveCorrectionRate]
    rw [eq_div_iff hprod_ne]
    calc
      (1 / (lam * q) - 1 / q) * (lam * q)
          = (lam * q) * (1 / (lam * q)) - lam * (q * (1 / q)) := by ring
      _ = 1 - lam * 1 := by rw [mul_div_cancel₀ 1 hprod_ne, mul_div_cancel₀ 1 hq_ne]
      _ = 1 - lam := by ring
  have hunbounded :
      ∀ M : ℚ, ∃ lam₀ : ℚ, 0 < lam₀ ∧ lam₀ < 1 ∧
        ∀ lam' : ℚ, 0 < lam' → lam' ≤ lam₀ →
          M < expectedFailuresToCorrect (effectiveCorrectionRate lam' q) := by
    intro M
    let B : ℚ := max M 0 + 1
    have hB_pos : 0 < B := by
      dsimp only [B]
      have h0 : (0 : ℚ) ≤ max M 0 := le_max_right M 0
      linarith
    have hM_lt_B : M < B := by
      dsimp only [B]
      have hM : M ≤ max M 0 := le_max_left M 0
      linarith
    have hBq_pos : 0 < B * q := mul_pos hB_pos hq0
    let lam₀ : ℚ := min (1 / 2) (1 / (B * q))
    have hlam₀_pos : 0 < lam₀ := lt_min (by norm_num) (div_pos zero_lt_one hBq_pos)
    have hlam₀_lt1 : lam₀ < 1 :=
      lt_of_le_of_lt (min_le_left (1 / 2) (1 / (B * q))) (by norm_num)
    refine ⟨lam₀, hlam₀_pos, hlam₀_lt1, ?_⟩
    intro lam' hlam'0 hlam'le
    have hle_inv : lam' ≤ 1 / (B * q) :=
      le_trans hlam'le (min_le_right (1 / 2) (1 / (B * q)))
    have hmul_le : lam' * (B * q) ≤ 1 := (le_div_iff₀ hBq_pos).mp hle_inv
    have hprod'_pos : 0 < lam' * q := mul_pos hlam'0 hq0
    have hB_le : B ≤ 1 / (lam' * q) := by
      rw [le_div_iff₀ hprod'_pos]
      have hcomm : B * (lam' * q) = lam' * (B * q) := by ring
      rw [hcomm]
      exact hmul_le
    dsimp only [expectedFailuresToCorrect, effectiveCorrectionRate]
    exact lt_of_lt_of_le hM_lt_B hB_le
  exact ⟨hfactor_eq, hfactor_gt1, hbase_ge1, hstrict_gt, hexcess, hunbounded⟩

/-- **Coupled Vaughan-Weick Drift Amplification.**
When baseline per-run recognized-correction hazard is `p * q` (`p ∈ (0, 1)`,
`q ∈ (0, 1]`), damping anomaly recognition by an identity shield `lam ∈ (0, 1)`
lowers effective per-run correction hazard to `p * (lam * q) < p * q` and
strictly raises the probability of ratcheting to or across `R_cat`
without a single recognized corrective intervention. -/
theorem identity_shield_amplifies_catastrophic_drift_prob
    {r₀ delta R_cat p q lam : ℚ}
    (hdelta : 0 < delta) (hgap : r₀ < R_cat)
    (hp0 : 0 < p) (hp1 : p < 1)
    (hq0 : 0 < q) (hq1 : q ≤ 1)
    (hlam0 : 0 < lam) (hlam1 : lam < 1) :
    let k_cat := catastropheStep r₀ delta R_cat hdelta
    trialSurvivalProb (p * q) k_cat <
      trialSurvivalProb (p * effectiveCorrectionRate lam q) k_cat := by
  intro k_cat
  have hk_pos : 1 ≤ k_cat := catastropheStep_pos r₀ delta R_cat hdelta hgap
  have hbase_lt1 : p * q < 1 := by
    have h1 : p * q ≤ p * 1 := mul_le_mul_of_nonneg_left hq1 (le_of_lt hp0)
    linarith
  have hshield_pos : 0 < p * effectiveCorrectionRate lam q := by
    dsimp only [effectiveCorrectionRate]
    exact mul_pos hp0 (mul_pos hlam0 hq0)
  have hshield_lt : p * effectiveCorrectionRate lam q < p * q := by
    dsimp only [effectiveCorrectionRate]
    have h1 : lam * q < 1 * q := mul_lt_mul_of_pos_right hlam1 hq0
    have h2 : lam * q < q := by simpa only [one_mul] using h1
    exact mul_lt_mul_of_pos_left h2 hp0
  exact (smaller_hazard_raises_catastrophic_drift_prob hshield_pos hshield_lt hbase_lt1 hk_pos).2.1

end NormalizationOfDeviance

/-! ## Part II: List-Pettit Discursive Dilemma and Corporate Epistemic Irreducibility -/

section DiscursiveDilemma

/-- An individual or collective judgment ballot over the three-proposition
agenda `(P, Q, P ∧ Q)`. -/
abbrev Ballot := Bool × Bool × Bool

/-- A ballot `b = (p, q, pq)` is deductively consistent iff its judgment on the
conjunction `P ∧ Q` matches the conjunction of its judgments on `P` and `Q`. -/
def ConsistentBallot (b : Ballot) : Prop :=
  b.2.2 = (b.1 && b.2.1)

/-- Number of voters in `profile : Fin n → Ballot` affirming the proposition
extracted by `proj`. -/
def affirmCount {n : ℕ} (profile : Fin n → Ballot) (proj : Ballot → Bool) : ℕ :=
  (Finset.univ.filter (fun i : Fin n => proj (profile i) = true)).card

/-- Strict propositionwise majority indicator: returns `true` iff strictly more
than `n / 2` voters affirm the selected proposition. -/
def strictMajority {n : ℕ} (profile : Fin n → Ballot) (proj : Ballot → Bool) : Bool :=
  decide (n / 2 < affirmCount profile proj)

/-- Propositionwise majority decision on premise `P`. -/
def majP {n : ℕ} (profile : Fin n → Ballot) : Bool :=
  strictMajority profile (fun b => b.1)

/-- Propositionwise majority decision on premise `Q`. -/
def majQ {n : ℕ} (profile : Fin n → Ballot) : Bool :=
  strictMajority profile (fun b => b.2.1)

/-- Propositionwise majority decision on conclusion `P ∧ Q`. -/
def majPQ {n : ℕ} (profile : Fin n → Ballot) : Bool :=
  strictMajority profile (fun b => b.2.2)

/-- **Propositionwise Majority Rule** over `{P, Q, P ∧ Q}`: each proposition
passes iff strictly more than `n / 2` voters affirm it. -/
def propMajority {n : ℕ} (profile : Fin n → Ballot) : Ballot :=
  (majP profile, majQ profile, majPQ profile)

/-- **Premise-Based Corporate Rule**: determines the collective decision on
`P ∧ Q` by taking `(maj P) && (maj Q)`. -/
def premiseRule {n : ℕ} (profile : Fin n → Ballot) : Bool :=
  majP profile && majQ profile

/-- Full collective judgment vector produced by the premise-based procedure:
`(maj P, maj Q, maj P && maj Q)`. -/
def premiseJudgment {n : ℕ} (profile : Fin n → Ballot) : Ballot :=
  (majP profile, majQ profile, premiseRule profile)

/-- **Conclusion-Based Corporate Rule**: determines the collective decision on
`P ∧ Q` directly via propositionwise majority on `P ∧ Q`. -/
def conclusionRule {n : ℕ} (profile : Fin n → Ballot) : Bool :=
  majPQ profile

/-- The premise-based collective judgment vector is deductively consistent on every profile. -/
theorem premiseJudgment_consistent {n : ℕ} (profile : Fin n → Ballot) :
    ConsistentBallot (premiseJudgment profile) :=
  rfl

private theorem card_fin_filter_lt {n m : ℕ} (hmn : m ≤ n) :
    (Finset.univ.filter (fun i : Fin n => i.val < m)).card = m :=
  (Fin.card_filter_val_lt (n := n) (m := m)).trans (min_eq_right hmn)

private theorem bool_eq_of_true_iff {a b : Bool} (h : a = true ↔ b = true) : a = b := by
  cases a <;> cases b <;> simp_all

private theorem affirmCount_le_card {n : ℕ} (profile : Fin n → Ballot) (proj : Ballot → Bool) :
    affirmCount profile proj ≤ n := by
  dsimp only [affirmCount]
  calc
    (Finset.univ.filter (fun i : Fin n => proj (profile i) = true)).card
        ≤ (Finset.univ : Finset (Fin n)).card :=
      Finset.card_filter_le Finset.univ (fun i : Fin n => proj (profile i) = true)
    _ = n := by rw [Finset.card_univ, Fintype.card_fin]

/-- Unified consistent profile for any electorate size `n`:
- voter `0` casts `(true, false, false)` (affirms `P` only),
- voter `1` casts `(false, true, false)` (affirms `Q` only),
- voters `2 ≤ i < n / 2 + 2` cast `(true, true, true)` (affirm `P`, `Q`, `P ∧ Q`),
- voters `n / 2 + 2 ≤ i < n` cast `(false, false, false)` (affirm none).
For every `n ≥ 3` (both odd and even), `n / 2 + 2 ≤ n`, yielding exact counts
`n / 2 + 1` for `P`, `n / 2 + 1` for `Q`, and `n / 2` for `P ∧ Q`. -/
def dilemmaProfile (n : ℕ) (i : Fin n) : Ballot :=
  if i.val = 0 then (true, false, false)
  else if i.val = 1 then (false, true, false)
  else if i.val < n / 2 + 2 then (true, true, true)
  else (false, false, false)

/-- Every single voter in `dilemmaProfile n` submits a deductively consistent ballot. -/
theorem dilemmaProfile_consistent (n : ℕ) (i : Fin n) :
    ConsistentBallot (dilemmaProfile n i) := by
  dsimp only [ConsistentBallot, dilemmaProfile]
  split_ifs <;> rfl

/-- Exact affirmative tally for `P` on `dilemmaProfile n` (`n ≥ 3`): `n / 2 + 1`. -/
theorem dilemmaProfile_count_P {n : ℕ} (hn : 3 ≤ n) :
    affirmCount (dilemmaProfile n) (fun b => b.1) = n / 2 + 1 := by
  let s : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => i.val < n / 2 + 2)
  let i₁ : Fin n := ⟨1, by omega⟩
  have hle : n / 2 + 2 ≤ n := by omega
  have hs_card : s.card = n / 2 + 2 := card_fin_filter_lt hle
  have hi₁_mem : i₁ ∈ s := by
    dsimp only [s]
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ i₁, by change 1 < n / 2 + 2; omega⟩
  have hfilter_eq :
      Finset.univ.filter (fun i : Fin n => (dilemmaProfile n i).1 = true) = s.erase i₁ := by
    ext i
    simp only [s, i₁, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq,
      Fin.ext_iff]
    change (dilemmaProfile n i).1 = true ↔ i.val ≠ 1 ∧ i.val < n / 2 + 2
    dsimp only [dilemmaProfile]
    split_ifs with h0 h1 h2
    · exact ⟨fun _ => ⟨by omega, by omega⟩, fun _ => rfl⟩
    · exact ⟨fun h => False.elim h, fun ⟨hne, _⟩ => (hne h1).elim⟩
    · exact ⟨fun _ => ⟨h1, h2⟩, fun _ => rfl⟩
    · exact ⟨fun h => False.elim h, fun ⟨_, hlt⟩ => (h2 hlt).elim⟩
  dsimp only [affirmCount]
  rw [hfilter_eq, Finset.card_erase_of_mem hi₁_mem, hs_card]
  omega

/-- Exact affirmative tally for `Q` on `dilemmaProfile n` (`n ≥ 3`): `n / 2 + 1`. -/
theorem dilemmaProfile_count_Q {n : ℕ} (hn : 3 ≤ n) :
    affirmCount (dilemmaProfile n) (fun b => b.2.1) = n / 2 + 1 := by
  let s : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => i.val < n / 2 + 2)
  let i₀ : Fin n := ⟨0, by omega⟩
  have hle : n / 2 + 2 ≤ n := by omega
  have hs_card : s.card = n / 2 + 2 := card_fin_filter_lt hle
  have hi₀_mem : i₀ ∈ s := by
    dsimp only [s]
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ i₀, by change 0 < n / 2 + 2; omega⟩
  have hfilter_eq :
      Finset.univ.filter (fun i : Fin n => (dilemmaProfile n i).2.1 = true) = s.erase i₀ := by
    ext i
    simp only [s, i₀, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq,
      Fin.ext_iff]
    change (dilemmaProfile n i).2.1 = true ↔ i.val ≠ 0 ∧ i.val < n / 2 + 2
    dsimp only [dilemmaProfile]
    split_ifs with h0 h1 h2
    · exact ⟨fun h => False.elim h, fun ⟨hne, _⟩ => (hne h0).elim⟩
    · exact ⟨fun _ => ⟨h0, by omega⟩, fun _ => rfl⟩
    · exact ⟨fun _ => ⟨h0, h2⟩, fun _ => rfl⟩
    · exact ⟨fun h => False.elim h, fun ⟨_, hlt⟩ => (h2 hlt).elim⟩
  dsimp only [affirmCount]
  rw [hfilter_eq, Finset.card_erase_of_mem hi₀_mem, hs_card]
  omega

/-- Exact affirmative tally for `P ∧ Q` on `dilemmaProfile n` (`n ≥ 3`): `n / 2`. -/
theorem dilemmaProfile_count_PQ {n : ℕ} (hn : 3 ≤ n) :
    affirmCount (dilemmaProfile n) (fun b => b.2.2) = n / 2 := by
  let s : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => i.val < n / 2 + 2)
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  have hle : n / 2 + 2 ≤ n := by omega
  have hs_card : s.card = n / 2 + 2 := card_fin_filter_lt hle
  have hi₀_mem : i₀ ∈ s := by
    dsimp only [s]
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ i₀, by change 0 < n / 2 + 2; omega⟩
  have hi₁_mem : i₁ ∈ s.erase i₀ := by
    dsimp only [s]
    rw [Finset.mem_erase, Finset.mem_filter]
    refine ⟨?_, Finset.mem_univ i₁, by change 1 < n / 2 + 2; omega⟩
    intro heq
    have hval : (1 : ℕ) = 0 := congrArg Fin.val heq
    omega
  have hfilter_eq :
      Finset.univ.filter (fun i : Fin n => (dilemmaProfile n i).2.2 = true) =
        (s.erase i₀).erase i₁ := by
    ext i
    simp only [s, i₀, i₁, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq,
      Fin.ext_iff]
    change (dilemmaProfile n i).2.2 = true ↔ i.val ≠ 1 ∧ i.val ≠ 0 ∧ i.val < n / 2 + 2
    dsimp only [dilemmaProfile]
    split_ifs with h0 h1 h2
    · exact ⟨fun h => False.elim h, fun ⟨_, hne0, _⟩ => (hne0 h0).elim⟩
    · exact ⟨fun h => False.elim h, fun ⟨hne1, _, _⟩ => (hne1 h1).elim⟩
    · exact ⟨fun _ => ⟨h1, h0, h2⟩, fun _ => rfl⟩
    · exact ⟨fun h => False.elim h, fun ⟨_, _, hlt⟩ => (h2 hlt).elim⟩
  dsimp only [affirmCount]
  rw [hfilter_eq, Finset.card_erase_of_mem hi₁_mem, Finset.card_erase_of_mem hi₀_mem, hs_card]
  omega

/-- Strict majority affirms premise `P` on `dilemmaProfile n` for every `n ≥ 3`. -/
theorem dilemmaProfile_majP {n : ℕ} (hn : 3 ≤ n) :
    majP (dilemmaProfile n) = true := by
  dsimp only [majP, strictMajority]
  rw [decide_eq_true_eq, dilemmaProfile_count_P hn]
  omega

/-- Strict majority affirms premise `Q` on `dilemmaProfile n` for every `n ≥ 3`. -/
theorem dilemmaProfile_majQ {n : ℕ} (hn : 3 ≤ n) :
    majQ (dilemmaProfile n) = true := by
  dsimp only [majQ, strictMajority]
  rw [decide_eq_true_eq, dilemmaProfile_count_Q hn]
  omega

/-- Strict majority rejects conjunction `P ∧ Q` on `dilemmaProfile n` for every `n ≥ 3`. -/
theorem dilemmaProfile_majPQ {n : ℕ} (hn : 3 ≤ n) :
    majPQ (dilemmaProfile n) = false := by
  dsimp only [majPQ, strictMajority]
  rw [decide_eq_false_iff_not, dilemmaProfile_count_PQ hn]
  omega

/-- **Theorem 4 (Universal List-Pettit Discursive Dilemma for Every `n ≥ 3`).**
For EVERY electorate size `n ≥ 3` (both odd and even), there exists an `n`-voter
profile such that:
1. Every individual voter is 100% deductively consistent,
2. Propositionwise majority produces `maj P = true`, `maj Q = true`, and
   `maj (P ∧ Q) = false`, i.e., `propMajority profile = (true, true, false)`,
3. The collective propositionwise majority judgment is deductively inconsistent,
4. Zero individual voters hold the collective propositionwise majority judgment. -/
theorem discursive_dilemma_for_all_n_ge_three {n : ℕ} (hn : 3 ≤ n) :
    ∃ profile : Fin n → Ballot,
      (∀ i : Fin n, ConsistentBallot (profile i)) ∧
      majP profile = true ∧
      majQ profile = true ∧
      majPQ profile = false ∧
      propMajority profile = (true, true, false) ∧
      ¬ ConsistentBallot (propMajority profile) ∧
      (∀ i : Fin n, profile i ≠ propMajority profile) := by
  refine ⟨dilemmaProfile n, dilemmaProfile_consistent n, dilemmaProfile_majP hn,
    dilemmaProfile_majQ hn, dilemmaProfile_majPQ hn, ?_, ?_, ?_⟩
  · dsimp only [propMajority]
    rw [dilemmaProfile_majP hn, dilemmaProfile_majQ hn, dilemmaProfile_majPQ hn]
  · intro hcons
    dsimp only [ConsistentBallot, propMajority] at hcons
    rw [dilemmaProfile_majP hn, dilemmaProfile_majQ hn, dilemmaProfile_majPQ hn] at hcons
    exact Bool.noConfusion hcons
  · intro i heq
    have hcons : ConsistentBallot (dilemmaProfile n i) := dilemmaProfile_consistent n i
    rw [heq] at hcons
    dsimp only [ConsistentBallot, propMajority] at hcons
    rw [dilemmaProfile_majP hn, dilemmaProfile_majQ hn, dilemmaProfile_majPQ hn] at hcons
    exact Bool.noConfusion hcons

/-- **Theorem 5 (Premise-vs-Conclusion Corporate Divergence on Consistent Profiles).**
For every electorate size `n ≥ 3`, on a unanimous-consistency profile:
1. `premiseRule` outputs `true` (and its full judgment vector `premiseJudgment`
   is deductively consistent),
2. `conclusionRule` outputs `false`,
3. `premiseRule profile ≠ conclusionRule profile` while zero individual voters
   hold the inconsistent propositionwise-majority vector `(true, true, false)`,
   proving that corporate decision outcomes depend irreducibly on institutional
   aggregation architecture. -/
theorem premise_and_conclusion_rules_diverge_on_consistent_profiles {n : ℕ} (hn : 3 ≤ n) :
    ∃ profile : Fin n → Ballot,
      (∀ i : Fin n, ConsistentBallot (profile i)) ∧
      premiseRule profile = true ∧
      conclusionRule profile = false ∧
      premiseRule profile ≠ conclusionRule profile ∧
      ConsistentBallot (premiseJudgment profile) ∧
      ¬ ConsistentBallot (propMajority profile) ∧
      (∀ i : Fin n, profile i ≠ propMajority profile) := by
  obtain ⟨profile, hcons, hP, hQ, hPQ, _, hincons, hnone⟩ :=
    discursive_dilemma_for_all_n_ge_three hn
  have hprem : premiseRule profile = true := by
    dsimp only [premiseRule]
    rw [hP, hQ]
    rfl
  have hconc : conclusionRule profile = false := hPQ
  have hdiv : premiseRule profile ≠ conclusionRule profile := by
    rw [hprem, hconc]
    exact Bool.noConfusion
  exact ⟨profile, hcons, hprem, hconc, hdiv, premiseJudgment_consistent profile, hincons, hnone⟩

/-- **Theorem 6 (Impossibility of Universal Independent Deductive Majority).**
For every electorate size `n ≥ 3`, NO judgment aggregation rule
`F : (Fin n → Ballot) → Ballot` agreeing with propositionwise majority on
`{P, Q, P ∧ Q}` over all consistent profiles can remain deductively closed on
all consistent profiles. -/
theorem no_propositionwise_majority_preserves_consistency {n : ℕ} (hn : 3 ≤ n) :
    ¬ ∃ F : (Fin n → Ballot) → Ballot,
      (∀ profile : Fin n → Ballot, (∀ i, ConsistentBallot (profile i)) →
        (F profile).1 = majP profile ∧
        (F profile).2.1 = majQ profile ∧
        (F profile).2.2 = majPQ profile) ∧
      (∀ profile : Fin n → Ballot, (∀ i, ConsistentBallot (profile i)) →
        ConsistentBallot (F profile)) := by
  rintro ⟨F, hmaj, hclosed⟩
  obtain ⟨profile, hcons, hP, hQ, hPQ, _, _, _⟩ :=
    discursive_dilemma_for_all_n_ge_three hn
  obtain ⟨hF1, hF2, hF3⟩ := hmaj profile hcons
  have hFcons : ConsistentBallot (F profile) := hclosed profile hcons
  dsimp only [ConsistentBallot] at hFcons
  rw [hF1, hF2, hF3, hP, hQ, hPQ] at hFcons
  exact Bool.noConfusion hFcons

private theorem propMajority_consistent_of_zero (profile : Fin 0 → Ballot) :
    ConsistentBallot (propMajority profile) := by
  have hzero : ∀ proj : Ballot → Bool, strictMajority profile proj = false := by
    intro proj
    dsimp only [strictMajority]
    rw [decide_eq_false_iff_not]
    have hle : affirmCount profile proj ≤ 0 := affirmCount_le_card profile proj
    omega
  dsimp only [ConsistentBallot, propMajority, majP, majQ, majPQ]
  rw [hzero, hzero, hzero]
  rfl

private theorem strictMajority_one_eq (profile : Fin 1 → Ballot) (proj : Ballot → Bool) :
    strictMajority profile proj = proj (profile 0) := by
  dsimp only [strictMajority]
  cases h : proj (profile 0) with
  | false =>
    rw [decide_eq_false_iff_not]
    dsimp only [affirmCount]
    have hfilt :
        Finset.univ.filter (fun i : Fin 1 => proj (profile i) = true) = ∅ := by
      apply Finset.filter_false_of_mem
      intro i _
      have hi0 : i = 0 := Fin.ext (Fin.val_eq_zero i)
      rw [hi0, h]
      exact Bool.noConfusion
    rw [hfilt, Finset.card_empty]
    omega
  | true =>
    rw [decide_eq_true_eq]
    dsimp only [affirmCount]
    have hfilt :
        Finset.univ.filter (fun i : Fin 1 => proj (profile i) = true) = Finset.univ := by
      apply Finset.filter_true_of_mem
      intro i _
      have hi0 : i = 0 := Fin.ext (Fin.val_eq_zero i)
      rw [hi0, h]
    rw [hfilt, Finset.card_univ, Fintype.card_fin]
    omega

private theorem propMajority_consistent_of_one (profile : Fin 1 → Ballot)
    (hcons : ∀ i : Fin 1, ConsistentBallot (profile i)) :
    ConsistentBallot (propMajority profile) := by
  dsimp only [ConsistentBallot, propMajority, majP, majQ, majPQ]
  rw [strictMajority_one_eq, strictMajority_one_eq, strictMajority_one_eq]
  exact hcons 0

private theorem strictMajority_two_eq_true_iff (profile : Fin 2 → Ballot) (proj : Ballot → Bool) :
    strictMajority profile proj = true ↔ ∀ i : Fin 2, proj (profile i) = true := by
  dsimp only [strictMajority]
  rw [decide_eq_true_eq]
  dsimp only [affirmCount]
  constructor
  · intro hgt i
    by_contra hne
    have hsub :
        Finset.univ.filter (fun j : Fin 2 => proj (profile j) = true) ⊆ Finset.univ.erase i := by
      intro j hj
      rw [Finset.mem_filter] at hj
      rw [Finset.mem_erase]
      refine ⟨?_, Finset.mem_univ j⟩
      intro hji
      rw [hji] at hj
      exact hne hj.2
    have hcard :
        (Finset.univ.filter (fun j : Fin 2 => proj (profile j) = true)).card ≤
          (Finset.univ.erase i).card :=
      Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin] at hcard
    omega
  · intro hall
    have hfilt :
        Finset.univ.filter (fun j : Fin 2 => proj (profile j) = true) = Finset.univ :=
      Finset.filter_true_of_mem (fun j _ => hall j)
    rw [hfilt, Finset.card_univ, Fintype.card_fin]
    omega

private theorem propMajority_consistent_of_two (profile : Fin 2 → Ballot)
    (hcons : ∀ i : Fin 2, ConsistentBallot (profile i)) :
    ConsistentBallot (propMajority profile) := by
  dsimp only [ConsistentBallot, propMajority]
  apply bool_eq_of_true_iff
  rw [Bool.and_eq_true]
  dsimp only [majPQ, majP, majQ]
  rw [strictMajority_two_eq_true_iff, strictMajority_two_eq_true_iff,
    strictMajority_two_eq_true_iff]
  constructor
  · intro hPQ
    refine ⟨fun i => ?_, fun i => ?_⟩
    · have hc : (profile i).2.2 = ((profile i).1 && (profile i).2.1) := hcons i
      have hci : ((profile i).1 && (profile i).2.1) = true := hc.symm.trans (hPQ i)
      rw [Bool.and_eq_true] at hci
      exact hci.1
    · have hc : (profile i).2.2 = ((profile i).1 && (profile i).2.1) := hcons i
      have hci : ((profile i).1 && (profile i).2.1) = true := hc.symm.trans (hPQ i)
      rw [Bool.and_eq_true] at hci
      exact hci.2
  · rintro ⟨hP, hQ⟩ i
    have hc : (profile i).2.2 = ((profile i).1 && (profile i).2.1) := hcons i
    rw [hc, hP i, hQ i]
    rfl

/-- **Sharp Electorate Threshold for Propositionwise Majority (`n ≤ 2` vs `n ≥ 3`).**
Propositionwise strict majority preserves deductive consistency across all
consistent `n`-voter profiles if and only if `n ≤ 2` (for `n = 0` it outputs
`(false, false, false)`, for `n = 1` it copies the sole voter, and for `n = 2`
strict majority `1 < count` reduces to unanimity, which is non-neutral on ties). -/
theorem propMajority_preserves_consistency_iff (n : ℕ) :
    (∀ profile : Fin n → Ballot, (∀ i, ConsistentBallot (profile i)) →
      ConsistentBallot (propMajority profile)) ↔ n ≤ 2 := by
  constructor
  · intro hall
    by_contra hgt
    have hn : 3 ≤ n := by omega
    obtain ⟨profile, hcons, _, _, _, _, hincons, _⟩ :=
      discursive_dilemma_for_all_n_ge_three hn
    exact hincons (hall profile hcons)
  · intro hle
    cases n with
    | zero =>
      intro profile _
      exact propMajority_consistent_of_zero profile
    | succ n₁ =>
      cases n₁ with
      | zero =>
        intro profile hcons
        exact propMajority_consistent_of_one profile hcons
      | succ n₂ =>
        cases n₂ with
        | zero =>
          intro profile hcons
          exact propMajority_consistent_of_two profile hcons
        | succ _ =>
          omega

/-- An anonymous, systematic count-based judgment aggregator applies one
count function `f : ℕ → Bool` identically across `P`, `Q`, and `P ∧ Q`. -/
def systematicRule {n : ℕ} (f : ℕ → Bool) (profile : Fin n → Ballot) : Ballot :=
  (f (affirmCount profile (fun b => b.1)),
   f (affirmCount profile (fun b => b.2.1)),
   f (affirmCount profile (fun b => b.2.2)))

/-- Neutrality (negation symmetry) for a count-based rule on `n` voters:
reversing every voter's judgment (`c ↦ n - c`) reverses the collective decision. -/
def IsNeutralCountRule (n : ℕ) (f : ℕ → Bool) : Prop :=
  ∀ c : ℕ, c ≤ n → f (n - c) = !(f c)

private def disjointPremiseProfile (n m : ℕ) (i : Fin n) : Ballot :=
  if i.val < m then (true, false, false)
  else if i.val < 2 * m then (false, true, false)
  else (false, false, false)

private theorem disjointPremiseProfile_consistent (n m : ℕ) (i : Fin n) :
    ConsistentBallot (disjointPremiseProfile n m i) := by
  dsimp only [ConsistentBallot, disjointPremiseProfile]
  split_ifs <;> rfl

private theorem disjointPremiseProfile_count_P {n m : ℕ} (hm : m ≤ n) :
    affirmCount (disjointPremiseProfile n m) (fun b => b.1) = m := by
  have hfilter_eq :
      Finset.univ.filter (fun i : Fin n => (disjointPremiseProfile n m i).1 = true) =
        Finset.univ.filter (fun i : Fin n => i.val < m) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    dsimp only [disjointPremiseProfile]
    split_ifs with h1 _
    · exact ⟨fun _ => h1, fun _ => rfl⟩
    · exact ⟨fun h => False.elim h, fun hlt => (h1 hlt).elim⟩
    · exact ⟨fun h => False.elim h, fun hlt => (h1 hlt).elim⟩
  dsimp only [affirmCount]
  rw [hfilter_eq, card_fin_filter_lt hm]

private theorem disjointPremiseProfile_count_Q {n m : ℕ} (h2m : 2 * m ≤ n) :
    affirmCount (disjointPremiseProfile n m) (fun b => b.2.1) = m := by
  let s₁ : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => i.val < m)
  let s₂ : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => i.val < 2 * m)
  have hm : m ≤ n := by omega
  have hs₁ : s₁.card = m := card_fin_filter_lt hm
  have hs₂ : s₂.card = 2 * m := card_fin_filter_lt h2m
  have hsub : s₁ ⊆ s₂ := by
    intro i hi
    dsimp only [s₁, s₂] at hi ⊢
    rw [Finset.mem_filter] at hi ⊢
    have hlt : i.val < m := hi.2
    exact ⟨Finset.mem_univ i, by omega⟩
  have hfilter_eq :
      Finset.univ.filter (fun i : Fin n => (disjointPremiseProfile n m i).2.1 = true) =
        s₂ \ s₁ := by
    ext i
    simp only [s₁, s₂, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff]
    dsimp only [disjointPremiseProfile]
    split_ifs with h1 h2
    · exact ⟨fun h => False.elim h, fun ⟨_, hnot⟩ => (hnot h1).elim⟩
    · exact ⟨fun _ => ⟨h2, h1⟩, fun _ => rfl⟩
    · exact ⟨fun h => False.elim h, fun ⟨hlt, _⟩ => (h2 hlt).elim⟩
  dsimp only [affirmCount]
  rw [hfilter_eq, Finset.card_sdiff_of_subset hsub, hs₂, hs₁]
  omega

private theorem disjointPremiseProfile_count_PQ (n m : ℕ) :
    affirmCount (disjointPremiseProfile n m) (fun b => b.2.2) = 0 := by
  have hfilter_eq :
      Finset.univ.filter (fun i : Fin n => (disjointPremiseProfile n m i).2.2 = true) = ∅ := by
    apply Finset.filter_false_of_mem
    intro i _ h
    dsimp only [disjointPremiseProfile] at h
    split_ifs at h <;> exact Bool.noConfusion h
  dsimp only [affirmCount]
  rw [hfilter_eq, Finset.card_empty]

/-- **Full List-Pettit Anonymous, Neutral, Systematic Impossibility Characterization.**
An anonymous, neutral, systematic count-based judgment aggregator on `{P, Q, P ∧ Q}`
preserving deductive consistency across all consistent `n`-voter profiles exists
if and only if `n = 1` (trivial single-voter identity rule). In particular, NO such
rule exists for any `n ≥ 2`, without even assuming monotonicity. -/
theorem list_pettit_anonymous_neutral_systematic_impossibility (n : ℕ) :
    (∃ f : ℕ → Bool,
      IsNeutralCountRule n f ∧
      (∀ profile : Fin n → Ballot, (∀ i, ConsistentBallot (profile i)) →
        ConsistentBallot (systematicRule f profile))) ↔ n = 1 := by
  constructor
  · rintro ⟨f, hneut, hclosed⟩
    by_cases hpar : n % 2 = 0
    · have hhalf : n - n / 2 = n / 2 := by omega
      have hbad : f (n / 2) = !(f (n / 2)) := by
        have h := hneut (n / 2) (by omega)
        rwa [hhalf] at h
      cases hval : f (n / 2) <;> rw [hval] at hbad <;> exact Bool.noConfusion hbad
    · by_cases hn1 : n = 1
      · exact hn1
      · have hn3 : 3 ≤ n := by omega
        let pConst : Fin n → Ballot := fun _ => (true, false, false)
        have hpConst_cons : ∀ i : Fin n, ConsistentBallot (pConst i) := fun _ => rfl
        have hcntP : affirmCount pConst (fun b => b.1) = n := by
          have hfilt :
              Finset.univ.filter (fun i : Fin n => (pConst i).1 = true) = Finset.univ :=
            Finset.filter_true_of_mem (fun _ _ => rfl)
          dsimp only [affirmCount]
          rw [hfilt, Finset.card_univ, Fintype.card_fin]
        have hcntQ : affirmCount pConst (fun b => b.2.1) = 0 := by
          have hfilt :
              Finset.univ.filter (fun i : Fin n => (pConst i).2.1 = true) = ∅ :=
            Finset.filter_false_of_mem (fun _ _ h => Bool.noConfusion h)
          dsimp only [affirmCount]
          rw [hfilt, Finset.card_empty]
        have hcntPQ : affirmCount pConst (fun b => b.2.2) = 0 := by
          have hfilt :
              Finset.univ.filter (fun i : Fin n => (pConst i).2.2 = true) = ∅ :=
            Finset.filter_false_of_mem (fun _ _ h => Bool.noConfusion h)
          dsimp only [affirmCount]
          rw [hfilt, Finset.card_empty]
        have hconsConst : f 0 = (f n && f 0) := by
          have hc := hclosed pConst hpConst_cons
          dsimp only [ConsistentBallot, systematicRule] at hc
          rw [hcntP, hcntQ, hcntPQ] at hc
          exact hc
        have hneut_n : f 0 = !(f n) := by
          have h := hneut n le_rfl
          simpa only [Nat.sub_self] using h
        have hf0 : f 0 = false := by
          cases hfn : f n with
          | false =>
            rw [hfn] at hneut_n hconsConst
            rw [hneut_n] at hconsConst
            exact Bool.noConfusion hconsConst
          | true =>
            rw [hfn] at hneut_n
            exact hneut_n
        set m : ℕ := n / 2 with hm_def
        have hneut_m : f (m + 1) = !(f m) := by
          have hsub : n - m = m + 1 := by omega
          have h := hneut m (by omega)
          rwa [hsub] at h
        cases hfm : f m with
        | false =>
          have hfm1 : f (m + 1) = true := by
            rw [hfm] at hneut_m
            exact hneut_m
          have hc := hclosed (dilemmaProfile n) (dilemmaProfile_consistent n)
          dsimp only [ConsistentBallot, systematicRule] at hc
          rw [dilemmaProfile_count_P hn3, dilemmaProfile_count_Q hn3,
            dilemmaProfile_count_PQ hn3] at hc
          rw [← hm_def, hfm, hfm1] at hc
          exact Bool.noConfusion hc
        | true =>
          have hm_le : m ≤ n := by omega
          have h2m_le : 2 * m ≤ n := by omega
          have hc := hclosed (disjointPremiseProfile n m) (disjointPremiseProfile_consistent n m)
          dsimp only [ConsistentBallot, systematicRule] at hc
          rw [disjointPremiseProfile_count_P hm_le,
            disjointPremiseProfile_count_Q h2m_le,
            disjointPremiseProfile_count_PQ] at hc
          rw [hf0, hfm] at hc
          exact Bool.noConfusion hc
  · rintro rfl
    refine ⟨fun c => decide (0 < c), ?_, ?_⟩
    · intro c hc
      have hc01 : c = 0 ∨ c = 1 := by omega
      rcases hc01 with rfl | rfl <;> rfl
    · intro profile hcons
      dsimp only [ConsistentBallot, systematicRule]
      have heq : ∀ proj : Ballot → Bool,
          decide (0 < affirmCount profile proj) = proj (profile 0) := by
        intro proj
        have h := strictMajority_one_eq profile proj
        dsimp only [strictMajority] at h
        exact h
      rw [heq, heq, heq]
      exact hcons 0

end DiscursiveDilemma

end DDF.FrontierDiscovery.NormalizationOfDevianceAndDiscursiveDilemma
