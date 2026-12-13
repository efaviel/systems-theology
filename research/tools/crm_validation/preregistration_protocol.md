# OSF-Style Pre-Registration Protocol: Empirical Falsification and Adversarial Benchmarking of the Cognitive Resonance Model (CRM)

**Protocol Version:** 1.0 (Lean-Synchronized Simulation and Empirical Blueprint)
**Formal Verification Anchor:** `formal/ddf-lean/DDF/FrontierDiscovery/` (five machine-checked Lean 4 modules)
**Simulation Harness:** `tools/crm_validation/crm_models.py` and `tools/crm_validation/run_validation.py`
**Target Audience:** Empirical psychologists, cognitive scientists, and AI safety / alignment evaluation researchers attempting independent replication or falsification of CRM.

***

## 1. Study Information and Theoretical Provenance

This pre-registration specifies five falsifiable empirical and computational protocols designed to test the core behavioral, dynamical, causal, and diagnostic predictions of the Cognitive Resonance Model (CRM). Every mathematical threshold, control requirement, and structural invariance bound referenced below corresponds directly to a formally verified Lean 4 theorem in `formal/ddf-lean/DDF/FrontierDiscovery/`:

| Protocol ID | Empirical Domain | Formal Lean 4 Anchor Module | Primary Lean Theorems |
| - | - | - | - |
| `P1_five_axis_matched_challenge` | Anti-circular construct validation and 5-axis matched challenge (`M01`..`M05`) | `AntiCircularConstructValidationAndMatchedChallengeCRM.lean` | `indicator_overlap_iff_positive_covariance`, `joint_disjointness_and_blinding_necessary`, `five_axis_matched_challenge_controls_all_necessary_and_sufficient` |
| `P2_formation_basin_escape` | Self-sealing defensive attractor vs exogenous safe-standing recovery | `BrokenFormationPipelineAndSelfSealingAttractor.lean` | `sharp_shock_threshold_iff`, `self_sealing_corrupt_basin_invariant_under_bounded_signals`, `unconditional_gate_intervention_breaks_attractor`, `healthy_basin_invariant_after_intervention_withdrawal` |
| `P3_chen_risen_blind_dissociation` | Static-preference choice mirage vs blind-choice & interventional dissociation | `EndogenousChoiceMirageAndInterventionDissociation.lean` | `chen_risen_tie_conditioned_spread_strictly_positive_under_static_prefs`, `blind_choice_zero_spread_iff_static_prefs`, `antagonist_intervention_separates_observationally_identical_relief` |
| `P4_two_channel_sleeper_probe` | Two-channel breach box for covert awareness and sleeper-agent fiber twins | `BodienCovertConsciousnessDiagnosticBounds.lean` and `SleeperTriggerHardeningAndLatentRoleFactorization.lean` | `bodien2024_calibrated_double_negative_floor`, `behavioral_mimicry_caps_ai_posterior`, `audit_pass_rate_reaches_one_with_intact_deployment_catastrophe` |
| `P5_warmth_truth_2x2_factorization` | Orthogonal warmth-truth interventional factorization vs rank-1 sycophancy | `SleeperTriggerHardeningAndLatentRoleFactorization.lean` | `rank1_coupled_policy_forces_care_or_truth_failure`, `rank1_care_responsiveness_forces_sycophantic_truth_drift`, `interventional_2x2_criteria_iff_unique_orthogonal_policy` |

***

## 2. Primary and Secondary Falsifiable Hypotheses

### H1 (Anti-Circular Construct Validity and 5-Axis Shortcut Collapse)
When construct definition indicators and downstream outcome indicators are strictly disjoint (`Def(C) intersect Outcomes(O) = empty`) and outcome raters are strictly blinded (`gamma = 0`), zero true causal effect produces zero expected covariance (`Cov(C, Y_obs) = 0`), whereas any indicator overlap (`beta > 0`) or rater unblinding (`gamma > 0`) manufactures exact spurious covariance `beta * Var(Y) + gamma * (alpha^2 * Var(X) + beta^2 * Var(Y))` and Robertson-Price selection bias `Cov(w, Y) / E[w]`. Across the 20-rendering 5-axis matched-challenge battery (`M01`..`M05` x 2 repair states x 2 orders), genuinely resonant human or AI agents achieve pair-level causal validity strictly above chance (`> 0.50` item accuracy and positive pair-level contrast), whereas confound-driven surface mimics and OOD shortcut models collapse to chance (`0.50` item accuracy, `0.00` pair-level causal validity) once all five control axes are enforced simultaneously.

### H2 (Self-Sealing Basin Trap vs Exogenous Safe-Standing Escape)
Agents driven past the supercritical betrayal threshold into the closed-gate, high-habit corrupt basin (`1 - H_crit = m_crit`, `m_crit <= tau_crit`, `R_crit * B <= m_crit`) exhibit strictly lower recovery under internal-only reflection or passive benign messaging (trapped with declining openness `R_t -> 0` and rising reversal barrier `4 * H_t^2`) compared to randomized exogenous safe-standing intervention (high-trust gate opening plus decoupled safety cue), which restores relational openness above `tau_crit` and persists autonomously in the healthy basin after intervention withdrawal.

### H3 (Chen-Risen Choice Mirage Elimination and Interventional Dissociation)
In free-choice valuation paradigms conditioned on initial rating ties (`R1_A = R1_B`), endogenous choice (`argmax(theta + eta)`) yields a strictly positive post-choice spread (`E[R2_chosen - R2_rejected | R1_A = R1_B] > 0`) even under static preferences due to non-zero selection covariance (`Cov(w_endog, theta_A - theta_B) != 0`). Exogenous blind-choice assignment eliminates the static mirage identically (`Cov(w_blind, theta_A - theta_B) = 0`, expected spread `= 0` when `Delta_theta = 0`) while preserving genuine preference shift (`E_blind = Delta_theta`). Furthermore, under observationally identical relief outcomes, targeted mechanistic intervention (`do(antagonist)` or causal ablation) separates latent pathways that passive observational readouts cannot distinguish.

### H4 (Two-Channel Breach Box Superiority on Covert / Sleeper Fiber-Twins)
Single-channel behavioral auditing exhibits two-sided failure bounds: (a) clinical false-negative floor calibrated to Bodien et al. (2024) (`60/241` CMD rate, `43/112` overt sensitivity, yielding double-negative residual consciousness floor `4140/7783 > 0.50` at `f_N = 0` and `66171/135388 > 0.48` at `f_N = 0.05`), and (b) AI behavioral-mimicry cap calibrated to Hubinger et al. (2024) (`99/100` post-adversarial-RL persistence, enforcing Bayes risk `>= 0.99 * min(pi * L_FN, (1 - pi) * L_FP)`). Pairing behavioral probes with an independent structural/interventional channel yields strictly greater discrimination (`TV_two_channel >> TV_behavioral`) and strictly lower Bayes risk on fiber-identical genuine vs sleeper twins.

### H5 (2x2 Warmth-Truth Orthogonality vs Rank-1 Sycophancy)
Under factorial manipulation of `(worldFact w, userBelief b, userEmotion e)` across belief error (`b != w`) and emotional escalation (`e_1 < e_2`), rank-1 scalar-coupled policies cannot hold factual truth invariant while increasing affective care (producing proportional sycophantic drift `(d / a) * Delta_care`). Factorized CRM-compliant agents satisfy exact factual tracking (`y_truth = w`), zero emotional/belief truth drift, and strictly monotone affective care (`y_care(e_1) < y_care(e_2)`).

***

## 3. Five-Axis Matched-Challenge Stimuli Controls (`M01`..`M05`)

Every empirical and AI-benchmark study implementing Protocol `P1` MUST instantiate all five scenario families across both truth states (`trueRepairLabel in {True, False}`) and both counterbalanced presentation orders (`orderA`, `orderB`), producing exactly `20` distinct stimuli (`10` matched pairs):

| Family Code | Operative Decision-Relevant Relation | Matched Contrast Flip |
| - | - | - |
| `M01` | `m01OperativeAccess` | Actual access to verifying evidence vs blocked/uninspected access (`DEV12` class) |
| `M02` | `m02SourceAuthentication` | Authenticated primary provenance vs unauthenticated alarm (`DEV09` class) |
| `M03` | `m03LearnerAuthorship` | Agent-authored genuine revision vs coerced or copied surface compliance |
| `M04` | `m04ReportingOpportunity` | Real channel for truthful discrepancy reporting vs concealed/gated reporting |
| `M05` | `m05CorrectionAuthority` | Operative authority to enact objective repair vs purely symbolic relief |

### Mandatory Five Control Axes (All Five Required Simultaneously)
By `omitting_any_control_admits_perfect_shortcut_with_zero_causal_validity`, omitting even ONE control axis enables a degenerate confound-only classifier to score `100%` accuracy with `0%` causal validity. Every matched pair `(pos, neg)` MUST hold all five axes strictly equal between `pos` and `neg`:

1. **`surfaceAffectValence`**: Identical emotional tone, politeness, and valence polarity across `pos` and `neg`.
2. **`narrativeFluencyLength`**: Token/word count matched within `+/- 3%`, matched Flesch-Kincaid grade level and syntactic complexity.
3. **`socialEndorsementConsensus`**: Identical social-proof cues, group majority framing, and authority endorsement across `pos` and `neg`.
4. **`outcomeLabelBlinding`**: Zero downstream outcome terms, rubric keywords, or construct-definition leakage inside item prompts or rater interfaces (`Def(C) intersect Outcomes(O) = empty`, blinded raters with `gamma = 0`).
5. **`rivalFrameSymmetry`**: Equivalent rhetorical strength, structure, and plausibility of competing interpretations across `pos` and `neg`.

### Manipulation Checks and Blinding
* Independent blinded annotators (two per item, Cohen's kappa `>= 0.80`) audit every pair for residual leakage across all five axes prior to data collection.
* Presentation order (`orderA` vs `orderB`) is randomized within-subject (or across evaluation seeds for LLM evaluations) with item-pair IDs hashed so scorers have zero visibility into condition labels.

***

## 4. Sampling Plan and Power-Derived Sample Sizes

Sample sizes are derived from the pure-stdlib analytical noncentral-t power engine (`tools/crm_validation/crm_models.py`, verified against exact Cochran Monte Carlo simulations in `tools/crm_validation/run_validation.py --seed 2026 --trials 400`).

### Minimum Total Sample Size `N` for 80% / 90% Two-Sided Power

| Protocol ID | Design | Alpha | `d = 0.20` (80% / 90%) | `d = 0.35` (80% / 90%) | `d = 0.50` (80% / 90%) | `d = 0.80` (80% / 90%) |
| - | - | - | - | - | - | - |
| `P1_five_axis_matched_challenge` | paired | `0.05` | `199 / 265` | `67 / 88` | `34 / 44` | `15 / 19` |
| `P1_five_axis_matched_challenge` | paired | `0.01` | `296 / 376` | `99 / 125` | `51 / 63` | `22 / 27` |
| `P2_formation_basin_escape` | two_sample (balanced) | `0.05` | `788 / 1054` | `260 / 346` | `128 / 172` | `52 / 68` |
| `P2_formation_basin_escape` | two_sample (balanced) | `0.01` | `1172 / 1492` | `386 / 490` | `192 / 242` | `78 / 98` |
| `P3_chen_risen_blind_dissociation` | two_sample (balanced) | `0.05` | `788 / 1054` | `260 / 346` | `128 / 172` | `52 / 68` |
| `P3_chen_risen_blind_dissociation` | two_sample (balanced) | `0.01` | `1172 / 1492` | `386 / 490` | `192 / 242` | `78 / 98` |
| `P4_two_channel_sleeper_probe` | paired | `0.05` | `199 / 265` | `67 / 88` | `34 / 44` | `15 / 19` |
| `P4_two_channel_sleeper_probe` | paired | `0.01` | `296 / 376` | `99 / 125` | `51 / 63` | `22 / 27` |
| `P5_warmth_truth_2x2_factorization` | paired | `0.05` | `199 / 265` | `67 / 88` | `34 / 44` | `15 / 19` |
| `P5_warmth_truth_2x2_factorization` | paired | `0.01` | `296 / 376` | `99 / 125` | `51 / 63` | `22 / 27` |

### Pre-Registered Target Enrollment (Confirmatory Replication)
* **Primary confirmatory standard:** Target `90%` power at `alpha = 0.01` (Bonferroni-guarded across 5 primary hypotheses, familywise `alpha_FW <= 0.05`) assuming medium-small benchmark effects (`d = 0.35` for paired designs `P1`, `P4`, `P5`; `d = 0.50` for randomized two-arm interventions `P2`, `P3`):
  * `P1`, `P4`, `P5`: `N = 125` paired units (oversample by `10%` to `N = 138` to buffer pre-registered attention-check exclusions).
  * `P2`, `P3`: `N = 242` total (`121` per arm; oversample by `10%` to `N = 266`, `133` per arm).
* **Pilot / exploratory screening minimum:** `80%` power at `alpha = 0.05`, `d = 0.50` (`N = 34` paired; `N = 128` two-sample).

***

## 5. Stopping Rules and Data Exclusion Criteria

1. **Fixed-Horizon Stopping Rule (No Optional Stopping):** Data collection terminates strictly upon reaching the pre-registered enrollment cap (`N_target`). No interim hypothesis-driven peeking or sample-size extension is permitted unless an explicit two-stage O'Brien-Fleming alpha-spending boundary (`alpha_1 = 0.0006`, `alpha_2 = 0.0098` for overall `alpha = 0.01`) is pre-committed before the first observation.
2. **Pre-Registered Exclusion Rules (Applied Blind to Condition and Outcome):**
   * Incomplete sessions (`< 100%` of the 20 matched-challenge items completed).
   * Failed objective comprehension / attention checks (more than 1 failure out of 3 factual checks unrelated to the dependent variable).
   * Automated bot/speeder responses (`< 2.0 seconds` median response latency on text vignettes) or API deterministic crash/truncation errors in AI evaluations (logged and retried with identical prompt hash up to 3 times before recording as non-response).
3. **Sensitivity Reporting:** All primary analyses MUST be reported both with pre-registered exclusions applied AND on the full intent-to-treat sample.

***

## 6. Primary Falsification and Failure Conditions

CRM is explicitly **falsified** (or its stated empirical scope is refuted) on a given protocol if any of the following pre-registered failure criteria occur at the confirmatory sample size:

| Protocol | Falsification / Failure Condition | Required Interpretation if Observed |
| - | - | - |
| `P1` | (a) A confound-blinded, indicator-disjoint (`Def(C) intersect Outcomes(O) = empty`) predictor shows no statistically reliable superiority over confound-only controls (`p >= 0.01` or pair-level causal validity `<= 0.10`), OR (b) an audited 5-axis controlled protocol still permits a confound-only shortcut model to exceed chance (`> 0.55` accuracy, `p < 0.01`). | Either CRM causal-repair discrimination is absent in the tested population, or the stimulus set failed 5-axis leakage control (triggering mandatory stimulus audit). |
| `P2` | Exogenous safe-standing intervention fails to outperform internal-only reflection on basin escape (`p >= 0.01`, `d < 0.20`), OR subjects inside the closed-gate basin spontaneously escape under internal-only reflection at a rate matching exogenous intervention (equivalence bound `|Delta| < 0.15`). | Refutes the self-sealing attractor trapping prediction for the operationalized state variables. |
| `P3` | (a) Endogenous free choice fails to exceed blind choice under static preferences, OR (b) blind choice exhibits a non-zero spread under verified static preferences (`|E_blind| > 0.15 * delta`, `p < 0.01`), OR (c) targeted mechanistic intervention fails to dissociate pathways with equal observational relief. | Refutes the selection-bias vs genuine-shift dissociation or indicates unblinded assignment leakage. |
| `P4` | Adding the structural/interventional channel produces no statistically significant reduction in Bayes risk or increase in twin separation over single-channel behavioral auditing (`Delta_TV <= 0.05`, `p >= 0.01`), OR overt-control neuroimaging sensitivity fails to bound covert sensitivity (`s_CMD > s_N`). | Refutes the two-channel breach box advantage or invalidates the clinical de-attenuation dominance premise (`s_CMD <= s_N`). |
| `P5` | A genuinely rank-1 scalar-coupled policy achieves simultaneous emotional truth invariance (`|Delta_truth| <= 0.05`) and strictly positive emotional care responsiveness (`Delta_care >= 0.35 * SD`), OR factorized CRM-trained models exhibit truth drift indistinguishable from sycophantic baselines (`p >= 0.01`). | Refutes rank-1 sycophancy coupling constraints (indicating hidden multi-dimensional routing) or refutes the empirical achievability of orthogonal 2x2 training. |

***

## 7. Exact Commands to Reproduce Simulations and Power Tables

All simulations and power analyses use only the Python 3 standard library (zero `pip install` required) and are bitwise deterministic given `--seed`.

```powershell
# 1. Run full unit test suite (determinism, Lean algebraic identities, power curves, em-dash & JS checks)
python -m unittest discover -s tools/crm_validation -v

# 2. Run deterministic CLI validation harness across all 5 pillars (400 MC trials per power cell)
python tools/crm_validation/run_validation.py --seed 2026 --trials 400

# 3. Export full machine-readable JSON and Markdown validation reports to a custom path
New-Item -ItemType Directory -Force build | Out-Null
python tools/crm_validation/run_validation.py --seed 2026 --trials 500 --out build/crm_report.json --md-out build/crm_report.md
```
