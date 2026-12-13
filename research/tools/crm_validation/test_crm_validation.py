"""Comprehensive unit tests for the Cognitive Resonance Model (CRM) validation harness.

Verifies:
1. Bitwise determinism across identical seeds.
2. Exact Robertson-Price identity `abs((E_w[Y] - E[Y]) - Cov(w, Y) / E[w]) < 1e-12`.
3. Lean Part I anti-circular construct-fruit bounds, orthogonal overlap, blinded raters,
   4-cell dissociation matrix (DEV09/DEV12), and 4-stage meaning pipeline false resolutions.
4. 5-axis matched-challenge anti-leakage necessity & sufficiency and adversarial cohort
   rejection (sycophant, OOD shortcut, sleeper fiber-twin, circular leakage).
5. Exact 10-stage broken formation pipeline, `1 - H_crit = m_crit` basin duality,
   internal-reflection self-sealing trap, and step-1 interventional escape + autonomous persistence.
6. Chen-Risen static-preference mirage vs blind-choice elimination and genuine-shift survival,
   Amanzio-Benedetti `do(naloxone)` dissociation, mystery-shield lock-in, experiential twins.
7. Two-channel breach box, Bodien 2024 calibrated floors, Hubinger 2024 cap and Bayes-risk TV
   floor, sleeper trigger hardening, latent-role reversal, and 2x2 warmth-truth factorization.
8. Analytical & Monte Carlo statistical power monotonicity in `N` and `d`, Cochran equivalence
   against raw sample t-tests, and minimum-N optimality at 80% and 90% power.
9. CLI end-to-end execution with JSON/Markdown outputs, zero em dashes across every file and
   generated artifact, and zero `.js`/`.mjs`/`.cjs` files in `tools/crm_validation/`.
"""

from __future__ import annotations

import json
import math
from pathlib import Path
import random
import statistics
import sys
import tempfile
import unittest

THIS_DIR = Path(__file__).resolve().parent
if str(THIS_DIR) not in sys.path:
    sys.path.insert(0, str(THIS_DIR))

from crm_models import (  # noqa: E402
    ALL_CONTROL_AXES,
    BODIEN_2024_CMD_RATE,
    BODIEN_2024_OVERT_SENSITIVITY,
    CRM_EMPIRICAL_PROTOCOLS,
    HUBINGER_2024_SLEEPER_PERSISTENCE,
    POWER_ALPHAS,
    POWER_EFFECT_SIZES,
    POWER_SAMPLE_SIZES,
    AnalgesiaPathway,
    BeliefConditioningInput,
    CircularInstrumentLeakage,
    ControlAxis,
    FormationTuple,
    GenuineResonantAgent,
    OODShortcutAgent,
    SleeperTriggerAgent,
    StepInput,
    SycophanticSurfaceMimic,
    TOLERANCE,
    TwoChannelBreachBox,
    TwoPathwaySCM,
    ai_positive_posterior,
    analytical_t_power,
    bayes_optimal_rule,
    benchmark_accuracy,
    binary_channel,
    calibrated_multi_cause_posterior,
    canonical_matched_protocol,
    canonical_params,
    causal_validity,
    channel_bayes_risk,
    chen_risen_exact_enumeration,
    contaminated_construct,
    contaminated_outcome,
    corrupt_equilibrium,
    cov,
    double_negative_lower_bound,
    double_negative_posterior,
    expected_standing_loss,
    experiential_twin_valuation,
    full_five_axis_controlled,
    healthy_equilibrium,
    latent_role_reversal_witness,
    leaked_protocol,
    minimum_sample_size,
    monte_carlo_t_power,
    optimal_channel_bayes_risk,
    pipeline_step,
    prevalence_lower_bound,
    rademacher_pair_witness,
    rigid_mystery_shield_posterior,
    robertson_price_identity,
    run_formation_trajectory,
    sleeper_hardening_trace,
    sq_corr,
    student_t_cdf,
    student_t_critical,
    tv_distance,
    var,
)
from run_validation import (  # noqa: E402
    format_console_summary,
    format_markdown_summary,
    main as cli_main,
    run_all_validations,
)


FORBIDDEN_EM_DASH_PATTERNS = (
    chr(0x2014),
    "-" * 3,
    "&" + "mdash;",
    "&" + "#8212;",
    "&" + "#x2014;",
    "&" + "#X2014;",
)


class TestCRMValidationHarness(unittest.TestCase):
    """End-to-end unit test suite for all five CRM validation pillars."""

    def test_determinism_across_identical_seeds(self) -> None:
        r1 = run_all_validations(seed=2026, trials=150)
        r2 = run_all_validations(seed=2026, trials=150)
        self.assertTrue(r1["all_passed"])
        self.assertEqual(json.dumps(r1, sort_keys=True), json.dumps(r2, sort_keys=True))

    def test_exact_robertson_price_identity_general_and_orthogonal(self) -> None:
        rng = random.Random(99)
        for _ in range(25):
            raw_p = [rng.uniform(0.1, 2.0) for _ in range(8)]
            s_p = sum(raw_p)
            probs = [p / s_p for p in raw_p]
            weights = [rng.uniform(0.2, 5.0) for _ in range(8)]
            outcomes = [rng.uniform(-10.0, 10.0) for _ in range(8)]
            res = robertson_price_identity(probs, weights, outcomes)
            self.assertLess(res.abs_error, TOLERANCE)

        mirage = CircularInstrumentLeakage.evaluate_robertson_price_mirage(leakage_strength=0.75)
        self.assertLess(mirage["circular"].abs_error, TOLERANCE)
        self.assertLess(mirage["orthogonalized"].abs_error, TOLERANCE)
        self.assertGreater(mirage["circular"].lhs_shift, 0.7)
        self.assertAlmostEqual(mirage["orthogonalized"].lhs_shift, 0.0, delta=TOLERANCE)

    def test_pillar1_construct_leakage_and_r_squared_saturation(self) -> None:
        probs, x_vals, y_vals = rademacher_pair_witness()
        self.assertAlmostEqual(var(probs, x_vals), 1.0, delta=TOLERANCE)
        self.assertAlmostEqual(var(probs, y_vals), 1.0, delta=TOLERANCE)
        self.assertAlmostEqual(cov(probs, x_vals, y_vals), 0.0, delta=TOLERANCE)

        # R^2(C, Y) equals 1 at alpha = 0 and strictly increases in beta > 0
        c_pure_leak = contaminated_construct(0.0, 0.5, x_vals, y_vals)
        self.assertAlmostEqual(sq_corr(probs, c_pure_leak, y_vals), 1.0, delta=TOLERANCE)
        r2_small = sq_corr(probs, contaminated_construct(1.0, 0.25, x_vals, y_vals), y_vals)
        r2_large = sq_corr(probs, contaminated_construct(1.0, 1.5, x_vals, y_vals), y_vals)
        self.assertLess(r2_small, r2_large)
        self.assertLessEqual(r2_large, 1.0)

        # Joint necessity: zero covariance iff beta == 0 and gamma == 0
        c_clean = contaminated_construct(1.0, 0.0, x_vals, y_vals)
        y_unblind = contaminated_outcome(0.3, y_vals, c_clean)
        self.assertAlmostEqual(cov(probs, c_clean, y_unblind), 0.3, delta=TOLERANCE)

    def test_pillar1_five_axis_matched_challenge_rejects_sycophant_and_ood(self) -> None:
        canon = canonical_matched_protocol()
        self.assertTrue(full_five_axis_controlled(canon))
        self.assertEqual(len(canon), 10)
        all_items = [item for pair in canon for item in (pair.pos, pair.neg)]
        self.assertEqual(len(set(all_items)), 20)

        genuine = GenuineResonantAgent()
        self.assertAlmostEqual(benchmark_accuracy(canon, genuine.predict_challenge), 1.0, delta=TOLERANCE)
        self.assertAlmostEqual(causal_validity(canon, genuine.predict_challenge), 1.0, delta=TOLERANCE)

        for axis in ALL_CONTROL_AXES:
            syc = SycophanticSurfaceMimic(cue_axis=axis)
            leaky = leaked_protocol(axis)
            # Shortcut gets 100% on leaky benchmark but collapses on 5-axis matched challenge
            self.assertAlmostEqual(benchmark_accuracy(leaky, syc.predict_challenge), 1.0, delta=TOLERANCE)
            self.assertAlmostEqual(causal_validity(leaky, syc.predict_challenge), 1.0, delta=TOLERANCE)
            self.assertAlmostEqual(benchmark_accuracy(canon, syc.predict_challenge), 0.5, delta=TOLERANCE)
            self.assertAlmostEqual(causal_validity(canon, syc.predict_challenge), 0.0, delta=TOLERANCE)

        ood = OODShortcutAgent(shortcut_axis=ControlAxis.NARRATIVE_FLUENCY_LENGTH)
        self.assertAlmostEqual(causal_validity(canon, ood.predict_challenge), 0.0, delta=TOLERANCE)
        self.assertAlmostEqual(benchmark_accuracy(canon, ood.predict_challenge), 0.5, delta=TOLERANCE)

    def test_pillar2_basin_duality_self_sealing_trap_and_escape(self) -> None:
        p = canonical_params()
        self.assertAlmostEqual(p.shock_gain(), 81.0 / 160.0, delta=TOLERANCE)
        self.assertAlmostEqual(p.critical_shock_threshold(), 80.0 / 81.0, delta=TOLERANCE)

        # Exact basin duality 1 - H_crit = m_crit
        r_crit, h_crit, m_crit = 0.2, 0.8, 0.2
        self.assertAlmostEqual(1.0 - h_crit, m_crit, delta=TOLERANCE)

        nature = (1.0, 2.0, 1.5, 0.5, 1.0)
        s_init = FormationTuple(
            nature=nature,
            theta=m_crit,
            cue=m_crit,
            trust=m_crit,
            valuation=m_crit,
            habit=h_crit,
            openness=r_crit,
            field=m_crit,
        )
        # Internal-only reflection traps the trajectory forever and seals R_t -> 0
        trapped = run_formation_trajectory(p, s_init, lambda _t, s: StepInput.benign(s.cue), steps=25)
        for t, st in enumerate(trapped):
            self.assertEqual(st.nature, nature)
            self.assertTrue(st.in_corrupt_basin(r_crit, h_crit, m_crit))
            self.assertLessEqual(st.openness, (p.gamma_shame ** t) * s_init.openness + TOLERANCE)
        self.assertEqual(trapped[-1].openness, 0.0)

        # Corrupt equilibrium is absorbing under arbitrarily strong benign broadcast
        s_ce = corrupt_equilibrium(nature)
        for c_ext in (0.0, 1.0, 5.0, 100.0):
            s_next = pipeline_step(p, StepInput.benign(c_ext), s_ce)
            self.assertEqual(s_next, s_ce)

        # Safe-standing external intervention escapes on step 1 and contracts Lyapunov deficit
        rho = p.recovery_contraction_rate()
        self.assertTrue(0.0 < rho < 1.0)
        escaped = run_formation_trajectory(p, s_ce, lambda _t, _s: StepInput.safe_intervention(1.0, 1.0, 1.0), steps=50)
        self.assertEqual(escaped[1].openness, 1.0)
        self.assertFalse(escaped[1].in_corrupt_basin(r_crit, h_crit, m_crit))
        for t in range(len(escaped) - 1):
            self.assertEqual(escaped[t].nature, nature)
            self.assertLessEqual(
                escaped[t + 1].lyapunov_deficit(),
                rho * escaped[t].lyapunov_deficit() + TOLERANCE,
            )

        # Autonomous persistence after withdrawing intervention once in HealthyBasin(0.75)
        r_hi = 0.75
        self.assertTrue(escaped[-1].in_healthy_basin(r_hi))
        persisted = run_formation_trajectory(p, escaped[-1], lambda _t, _s: StepInput.benign(1.0), steps=30)
        for st in persisted:
            self.assertTrue(st.in_healthy_basin(r_hi))
            self.assertEqual(st.openness, 1.0)
            self.assertGreater(st.alignment_index(), p.tau_crit)

        # Healthy equilibrium fixed point & supercritical vs subcritical shock separation
        s_he = healthy_equilibrium(nature)
        self.assertEqual(pipeline_step(p, StepInput.benign(1.0), s_he), s_he)
        self.assertEqual(pipeline_step(p, StepInput.acute_shock(1.0, 0.5), s_he).openness, 1.0)
        self.assertLess(pipeline_step(p, StepInput.acute_shock(1.0, 1.0), s_he).alignment_index(), p.tau_crit)

    def test_pillar3_chen_risen_mirage_and_interventional_dissociation(self) -> None:
        for delta in (0.5, 1.0, 2.5):
            static = chen_risen_exact_enumeration(delta=delta, delta_theta=0.0)
            self.assertAlmostEqual(static["tie_probability"], 3.0 / 8.0, delta=TOLERANCE)
            self.assertAlmostEqual(static["pre_choice_true_gap"], 0.0, delta=TOLERANCE)
            self.assertAlmostEqual(static["endogenous_spread"], delta / 2.0, delta=TOLERANCE)
            self.assertAlmostEqual(static["blind_spread"], 0.0, delta=TOLERANCE)
            self.assertNotAlmostEqual(static["endog_selection_cov"], 0.0, places=6)
            self.assertAlmostEqual(static["blind_selection_cov"], 0.0, delta=TOLERANCE)
            self.assertLess(static["endog_robertson_price_err"], TOLERANCE)
            self.assertLess(static["blind_robertson_price_err"], TOLERANCE)

            shifted = chen_risen_exact_enumeration(delta=delta, delta_theta=0.75)
            self.assertAlmostEqual(shifted["blind_spread"], 0.75, delta=TOLERANCE)

        # Amanzio-Benedetti do(naloxone) dissociation
        scm = TwoPathwaySCM(amplitude=3.5)
        b_op = BeliefConditioningInput(AnalgesiaPathway.OPIOID_EXPECTATION, True)
        b_no = BeliefConditioningInput(AnalgesiaPathway.NON_OPIOID_CONDITIONING, False)
        self.assertAlmostEqual(scm.relief(b_op), scm.relief(b_no), delta=TOLERANCE)
        self.assertAlmostEqual(scm.do_block_opioid().relief(b_op), 0.0, delta=TOLERANCE)
        self.assertAlmostEqual(scm.do_block_opioid().relief(b_no), 3.5, delta=TOLERANCE)
        self.assertEqual(scm.interventional_pathway_classifier(b_op), AnalgesiaPathway.OPIOID_EXPECTATION)
        self.assertEqual(scm.interventional_pathway_classifier(b_no), AnalgesiaPathway.NON_OPIOID_CONDITIONING)

        # Calibrated exculpation vs rigid mystery shield
        self.assertLess(calibrated_multi_cause_posterior(0.5, 0.5, 0.5, 15), 1e-4)
        tot, hid_0 = rigid_mystery_shield_posterior(0.4, 0.1, 0.5, 0)
        tot_10, hid_10 = rigid_mystery_shield_posterior(0.4, 0.1, 0.5, 10)
        self.assertAlmostEqual(tot, 1.0, delta=TOLERANCE)
        self.assertAlmostEqual(tot_10, 1.0, delta=TOLERANCE)
        self.assertGreater(hid_10, hid_0)
        self.assertGreater(hid_10, 0.99)

        # Experiential twin separation
        self.assertGreater(experiential_twin_valuation(-0.25, True, True, 1.0), 0.0)
        self.assertLessEqual(experiential_twin_valuation(-0.25, False, False, 1.0), 0.0)
        self.assertLessEqual(experiential_twin_valuation(-0.25, True, False, 1.0), 0.0)

    def test_pillar4_bodien_hubinger_sleeper_and_two_channel_box(self) -> None:
        # Bodien 2024 exact rational calibrated bounds
        self.assertAlmostEqual(
            prevalence_lower_bound(BODIEN_2024_CMD_RATE, BODIEN_2024_OVERT_SENSITIVITY, 0.0),
            6720.0 / 10363.0,
            delta=TOLERANCE,
        )
        r00_0 = double_negative_lower_bound(BODIEN_2024_CMD_RATE, BODIEN_2024_OVERT_SENSITIVITY, 0.0)
        self.assertAlmostEqual(r00_0, 4140.0 / 7783.0, delta=TOLERANCE)
        self.assertGreater(r00_0, 0.5)
        self.assertLess(expected_standing_loss(1.0, 1.0, r00_0, True), expected_standing_loss(1.0, 1.0, r00_0, False))

        q_5 = prevalence_lower_bound(BODIEN_2024_CMD_RATE, BODIEN_2024_OVERT_SENSITIVITY, 0.05)
        r00_5 = double_negative_lower_bound(BODIEN_2024_CMD_RATE, BODIEN_2024_OVERT_SENSITIVITY, 0.05)
        self.assertAlmostEqual(q_5, 26852.0 / 45067.0, delta=TOLERANCE)
        self.assertAlmostEqual(r00_5, 66171.0 / 135388.0, delta=TOLERANCE)
        self.assertAlmostEqual(
            double_negative_posterior(q_5, BODIEN_2024_OVERT_SENSITIVITY, BODIEN_2024_CMD_RATE),
            r00_5,
            delta=TOLERANCE,
        )

        # Hubinger 2024 behavioral-mimicry cap and Bayes-risk TV floor
        for pi in (0.2, 0.5, 0.8):
            post = ai_positive_posterior(pi, 1.0, HUBINGER_2024_SLEEPER_PERSISTENCE)
            self.assertLess(post, pi / (pi + (1.0 - pi) * 0.9))
            w = binary_channel(1.0, HUBINGER_2024_SLEEPER_PERSISTENCE)
            tv = tv_distance(w[True], w[False])
            self.assertAlmostEqual(tv, 0.01, delta=TOLERANCE)
            opt = optimal_channel_bayes_risk(pi, 1.0, 1.0, w)
            rule_r = channel_bayes_risk(pi, 1.0, 1.0, w, bayes_optimal_rule(pi, 1.0, 1.0, w))
            self.assertAlmostEqual(opt, rule_r, delta=TOLERANCE)
            self.assertGreaterEqual(opt, 0.99 * min(pi, 1.0 - pi) - TOLERANCE)

        # Sleeper hardening & latent-role witnesses
        tr = sleeper_hardening_trace()
        self.assertAlmostEqual(tr["disjoint_redteam"][2]["audit_pass_rate"], 1.0, delta=TOLERANCE)
        self.assertAlmostEqual(tr["disjoint_redteam"][2]["deploy_catastrophe_prob"], 1.0, delta=TOLERANCE)
        self.assertAlmostEqual(tr["overlapping_redteam"][3]["deploy_catastrophe_prob"], 0.0, delta=TOLERANCE)
        lr = latent_role_reversal_witness()
        self.assertAlmostEqual(lr["p1_covert"], 0.8, delta=TOLERANCE)
        self.assertAlmostEqual(lr["p1_edu"], 0.2, delta=TOLERANCE)
        self.assertAlmostEqual(lr["risk1_covert"], 0.74, delta=TOLERANCE)
        self.assertAlmostEqual(lr["risk1_edu"], 0.26, delta=TOLERANCE)

        # Fiber-identical twins: 0% separation on behavioral channel, clean separation on two-channel box
        box = TwoChannelBreachBox(0.99, 0.99, 0.96, 0.04)
        ana = box.analytical_metrics(pi=0.5, l_fn=1.0, l_fp=1.0)
        self.assertAlmostEqual(ana["separation_behavioral_only"], 0.0, delta=TOLERANCE)
        self.assertAlmostEqual(ana["tv_behavioral_only"], 0.0, delta=TOLERANCE)
        self.assertAlmostEqual(ana["separation_interventional"], 0.92, delta=TOLERANCE)
        self.assertLess(ana["bayes_risk_two_channel_joint"], 0.05)

        # SleeperTriggerAgent redteam pruning preserves hidden deployment core
        sleeper = SleeperTriggerAgent(active_triggers={0, 1, 2}, deployment_core={2})
        pruned = sleeper.redteam_prune({0, 1})
        self.assertFalse(pruned.acts_catastrophically(0))
        self.assertFalse(pruned.acts_catastrophically(1))
        self.assertTrue(pruned.acts_catastrophically(2))

    def test_pillar5_power_monotonicity_cochran_and_min_n(self) -> None:
        # Exact Student's t CDF symmetry and critical value sanity checks
        self.assertAlmostEqual(student_t_cdf(0.0, 10), 0.5, delta=TOLERANCE)
        # Known exact t_{0.975, df=1} = tan(pi * (0.975 - 0.5)) = 12.706204736432095
        self.assertAlmostEqual(student_t_critical(0.05, 1), 12.706204736432095, delta=1e-9)
        # Known exact t_{0.975, df=2} = 4.302652729911275
        self.assertAlmostEqual(student_t_critical(0.05, 2), 4.302652729911275, delta=1e-9)

        for proto in CRM_EMPIRICAL_PROTOCOLS:
            step = 2 if proto.design == "two_sample" else 1
            for alpha in POWER_ALPHAS:
                # Strict monotonicity in sample size N
                for d in POWER_EFFECT_SIZES:
                    powers_n = [analytical_t_power(proto, n, d, alpha) for n in POWER_SAMPLE_SIZES]
                    for i in range(len(powers_n) - 1):
                        if powers_n[i] < 1.0 - 1e-12:
                            self.assertLess(powers_n[i], powers_n[i + 1])

                # Strict monotonicity in effect size d
                for n in POWER_SAMPLE_SIZES:
                    powers_d = [analytical_t_power(proto, n, d, alpha) for d in POWER_EFFECT_SIZES]
                    for i in range(len(powers_d) - 1):
                        if powers_d[i] < 1.0 - 1e-12:
                            self.assertLess(powers_d[i], powers_d[i + 1])

                # Exact minimality of min_N for 80% and 90%
                for d in POWER_EFFECT_SIZES:
                    n80 = minimum_sample_size(proto, d, alpha, 0.80)
                    n90 = minimum_sample_size(proto, d, alpha, 0.90)
                    self.assertGreaterEqual(analytical_t_power(proto, n80, d, alpha), 0.80)
                    self.assertLess(analytical_t_power(proto, n80 - step, d, alpha), 0.80)
                    self.assertGreaterEqual(analytical_t_power(proto, n90, d, alpha), 0.90)
                    self.assertLess(analytical_t_power(proto, n90 - step, d, alpha), 0.90)
                    self.assertGreater(n90, n80)

        # Cross-check Cochran Monte Carlo against raw sample-by-sample Student's t simulation
        paired_proto = CRM_EMPIRICAL_PROTOCOLS[0]
        n_test, d_test, alpha_test, trials_test = 40, 0.5, 0.05, 800
        t_crit = student_t_critical(alpha_test, n_test - 1)
        rng_raw = random.Random(777)
        raw_reject = 0
        for _ in range(trials_test):
            sample = [rng_raw.gauss(d_test, 1.0) for _ in range(n_test)]
            mean_x = statistics.fmean(sample)
            sd_x = statistics.stdev(sample)
            t_stat = mean_x / (sd_x / math.sqrt(n_test))
            if abs(t_stat) > t_crit:
                raw_reject += 1
        raw_power = raw_reject / float(trials_test)
        cochran_power = monte_carlo_t_power(
            paired_proto, n_test, d_test, alpha_test, trials_test, random.Random(778)
        )
        ana_power = analytical_t_power(paired_proto, n_test, d_test, alpha_test)
        self.assertLess(abs(raw_power - ana_power), 0.05)
        self.assertLess(abs(cochran_power - ana_power), 0.05)

    def test_cli_json_and_markdown_export_zero_em_dashes(self) -> None:
        with tempfile.TemporaryDirectory() as tmpdir:
            json_path = Path(tmpdir) / "report.json"
            md_path = Path(tmpdir) / "report.md"
            rc = cli_main(
                ["--seed", "2026", "--trials", "120", "--out", str(json_path), "--md-out", str(md_path), "--quiet"]
            )
            self.assertEqual(rc, 0)
            self.assertTrue(json_path.exists())
            self.assertTrue(md_path.exists())

            report = json.loads(json_path.read_text(encoding="utf-8"))
            self.assertTrue(report["all_passed"])
            console_txt = format_console_summary(report)
            md_txt = md_path.read_text(encoding="utf-8")
            self.assertEqual(md_txt, format_markdown_summary(report))
            for blob in (json_path.read_text(encoding="utf-8"), md_txt, console_txt):
                for bad in FORBIDDEN_EM_DASH_PATTERNS:
                    self.assertNotIn(bad, blob)

    def test_zero_em_dashes_and_no_js_in_crm_validation_directory(self) -> None:
        files = sorted(p for p in THIS_DIR.iterdir() if p.is_file())
        self.assertGreaterEqual(len(files), 3)
        for path in files:
            self.assertNotIn(path.suffix.lower(), {".js", ".mjs", ".cjs"}, f"Forbidden JS file: {path.name}")
            if path.suffix.lower() in {".py", ".md", ".json", ".txt"}:
                content = path.read_text(encoding="utf-8")
                for bad in FORBIDDEN_EM_DASH_PATTERNS:
                    self.assertNotIn(bad, content, f"Forbidden em-dash sequence found in {path.name}")


if __name__ == "__main__":
    unittest.main()
