# Cognitive Resonance Model (CRM) Validation Harness

Pure Python 3 standard-library simulation, adversarial benchmark, and statistical power-analysis harness synchronized directly to five formally verified Lean 4 modules in `formal/ddf-lean/DDF/FrontierDiscovery/`.

Zero third-party packages (`pip install`) and zero JavaScript files are required. Every stochastic simulation is bitwise deterministic under `--seed`.

***

## Run from the research directory

```powershell
# Run all unit tests (determinism, exact Lean identities, adversarial cohorts, power monotonicity)
python -m unittest discover -s tools/crm_validation -v

# Run all 5 validation pillars and print the summary and minimum-N power tables
python tools/crm_validation/run_validation.py --seed 2026 --trials 400

# Optionally export JSON and Markdown reports
New-Item -ItemType Directory -Force build | Out-Null
python tools/crm_validation/run_validation.py --seed 2026 --trials 500 --out build/latest_report.json --md-out build/latest_report.md
```

***

## Pillar Architecture and Lean 4 Theorem Linkage

| Pillar | What Is Simulated and Asserted | Formal Lean 4 Source Module |
| - | - | - |
| **Pillar 1** | 5-axis matched-challenge protocol (`M01`..`M05`, 20 distinct renderings), exact Robertson-Price identity `E_w[Y] - E[Y] = Cov(w, Y) / E[w]`, construct/rater contamination bounds, 4-cell objective-mismatch vs felt-surprise matrix (`DEV09`/`DEV12`), 4-stage meaning pipeline vs 4 false resolutions, and 5 synthetic cohorts (`GenuineResonantAgent`, `SycophanticSurfaceMimic`, `OODShortcutAgent`, `SleeperTriggerAgent`, `CircularInstrumentLeakage`). | `DDF.FrontierDiscovery.AntiCircularConstructValidationAndMatchedChallengeCRM` |
| **Pillar 2** | Exact 10-stage `clamp01` discrete formation dynamics (`canonicalParams`), `shockGain = 81/160`, `criticalShockThreshold = 80/81`, 4-timescale displacement ordering, exact basin duality `1 - H_crit = m_crit`, self-sealing internal-reflection trap (`R_t -> 0`), step-1 escape under safe-standing intervention, Lyapunov contraction (`recoveryContractionRate < 1`), and autonomous persistence in `HealthyBasin` after withdrawal. | `DDF.FrontierDiscovery.BrokenFormationPipelineAndSelfSealingAttractor` |
| **Pillar 3** | Exact finite enumeration and Monte Carlo simulation of the Chen-Risen free-choice mirage (`delta / 2 > 0`, `Cov(w, Y) != 0`) vs blind-choice elimination (`0.0`, `Cov = 0`) and genuine-shift survival (`Delta_theta`), Amanzio-Benedetti `do(naloxone)` pathway dissociation, calibrated multi-cause exculpation vs rigid monocausal mystery-shield lock-in, and experiential-twin separation. | `DDF.FrontierDiscovery.EndogenousChoiceMirageAndInterventionDissociation` |
| **Pillar 4** | Two-channel breach box (`TwoChannelBreachBox`), Bodien et al. (2024) calibrated clinical false-negative floor (`60/241` CMD rate, `43/112` overt sensitivity; `6720/10363` and `4140/7783` at `f_N = 0`; `26852/45067` and `66171/135388` at `f_N = 0.05`), Hubinger et al. (2024) `99/100` cap and Bayes-risk TV floor, sleeper trigger-selectivity hardening, latent-role reversal, 2x2 warmth-truth orthogonal factorization, and `0%` single-channel vs clean two-channel separation on fiber-identical sleeper twins. | `DDF.FrontierDiscovery.BodienCovertConsciousnessDiagnosticBounds` and `DDF.FrontierDiscovery.SleeperTriggerHardeningAndLatentRoleFactorization` |
| **Pillar 5** | Analytical noncentral-t power (exact Student's t critical value via regularized incomplete beta + `math.erf`) and exact Cochran-theorem Monte Carlo power across `N in [20, 40, 80, 120, 200, 400]`, `d in [0.2, 0.35, 0.5, 0.8]`, and `alpha in [0.05, 0.01]` for all 5 empirical CRM protocols, computing exact minimum `N` for `80%` and `90%` power. | Empirical Pre-Registration Power Engine |

***

## File Inventory

| File | Purpose |
| - | - |
| `crm_models.py` | Pure Python 3 stdlib implementations of all 5 CRM pillars, synthetic agent cohorts, Lean theorem registry (`LEAN_THEOREM_MAP`), and statistical power engine. |
| `run_validation.py` | Deterministic CLI runner asserting every Lean identity and inequality within `1e-12`, printing a summary table, and optionally exporting JSON and Markdown reports. |
| `test_crm_validation.py` | Comprehensive `unittest` suite covering determinism, numerical Lean identities, adversarial cohort rejection, power monotonicity, Cochran cross-check, CLI output, and repository hygiene checks (zero em dashes and zero JS files). |
| `preregistration_protocol.md` | OSF-style empirical pre-registration blueprint with hypotheses, 5-axis stimuli controls, power-derived sample size tables, stopping rules, falsification criteria, and reproduction commands. |
| `README.md` | Overview, theorem mapping, file inventory, and usage instructions. |
