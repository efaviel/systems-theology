"""Deterministic CLI validation runner for the Cognitive Resonance Model (CRM).

Executes all five formal CRM validation pillars, asserts every Lean-verified
algebraic identity and inequality numerically within `1e-12` tolerance, prints
a concise console summary table, and optionally exports JSON and Markdown
reports.

Example:
    python tools/crm_validation/run_validation.py --seed 2026 --trials 400
    python tools/crm_validation/run_validation.py --seed 2026 --trials 500 --out report.json --md-out report.md
"""

from __future__ import annotations

import argparse
import json
import math
from pathlib import Path
import random
import sys
from typing import Any, Dict, List, Tuple

SCRIPT_DIR = Path(__file__).resolve().parent
if str(SCRIPT_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPT_DIR))

from crm_models import (  # noqa: E402
    ALL_CHALLENGE_FAMILIES,
    ALL_CONTROL_AXES,
    ALL_PRESENTATION_ORDERS,
    BODIEN_2024_CMD_RATE,
    BODIEN_2024_OVERT_SENSITIVITY,
    CRM_EMPIRICAL_PROTOCOLS,
    HUBINGER_2024_SLEEPER_PERSISTENCE,
    LEAN_THEOREM_MAP,
    POWER_ALPHAS,
    POWER_EFFECT_SIZES,
    POWER_SAMPLE_SIZES,
    AnalgesiaPathway,
    BeliefConditioningInput,
    CircularInstrumentLeakage,
    ControlAxis,
    DissociationCell,
    FormationTuple,
    GenuineResonantAgent,
    MeaningPipelineStage,
    MeaningState,
    OODShortcutAgent,
    PresentationOrder,
    SleeperTriggerAgent,
    StepInput,
    SycophanticSurfaceMimic,
    TOLERANCE,
    TwoChannelBreachBox,
    TwoPathwaySCM,
    ai_positive_posterior,
    analytical_t_power,
    apply_compulsive_rumination,
    apply_denial_minimizing,
    apply_genuine_reconciliation,
    apply_premature_resignation,
    apply_scapegoating_distortion,
    bayes_optimal_rule,
    benchmark_accuracy,
    binary_channel,
    calibrated_multi_cause_posterior,
    canonical_matched_protocol,
    canonical_params,
    causal_validity,
    channel_bayes_risk,
    chen_risen_exact_enumeration,
    chen_risen_monte_carlo,
    corrupt_equilibrium,
    cov,
    double_negative_lower_bound,
    double_negative_posterior,
    expected_standing_loss,
    experiential_twin_valuation,
    four_cell_dissociation_witnesses,
    full_five_axis_controlled,
    healthy_equilibrium,
    latent_role_reversal_witness,
    leaked_protocol,
    linear_score,
    minimum_sample_size,
    optimal_channel_bayes_risk,
    orthogonal_indicator_basis_witness,
    pipeline_step,
    prevalence_lower_bound,
    protocol_controls_axis,
    rigid_mystery_shield_posterior,
    run_formation_trajectory,
    run_power_analysis_grid,
    sleeper_hardening_trace,
    tv_distance,
    var,
)


def _check_close(name: str, actual: float, expected: float, tol: float = TOLERANCE) -> Dict[str, Any]:
    err = abs(actual - expected)
    passed = err <= tol
    return {
        "check": name,
        "passed": passed,
        "actual": actual,
        "expected": expected,
        "abs_error": err,
        "tolerance": tol,
    }


def _check_bool(name: str, condition: bool, detail: str = "") -> Dict[str, Any]:
    return {
        "check": name,
        "passed": bool(condition),
        "detail": detail,
    }


def validate_pillar_1() -> Dict[str, Any]:
    """Execute Pillar 1: 5-axis matched-challenge protocol, anti-circular bounds, and cohorts."""
    checks: List[Dict[str, Any]] = []

    # 1. Robertson-Price exact identity and circular vs orthogonalized bias
    rp = CircularInstrumentLeakage.evaluate_robertson_price_mirage(leakage_strength=0.6)
    checks.append(_check_close("robertson_price_circular_exact", rp["circular"].lhs_shift, rp["circular"].rhs_cov_over_ew))
    checks.append(_check_close("robertson_price_orthogonal_exact", rp["orthogonalized"].lhs_shift, rp["orthogonalized"].rhs_cov_over_ew))
    checks.append(_check_bool("circular_leakage_nonzero_mirage", rp["circular"].lhs_shift > 0.5, f"shift={rp['circular'].lhs_shift:.6f}"))
    checks.append(_check_close("orthogonalized_leakage_zero_bias", rp["orthogonalized"].lhs_shift, 0.0))

    # 2. Lean Part I construct contamination, blinded rater, and orthogonal indicator basis
    leak = CircularInstrumentLeakage.evaluate_construct_and_rater_leakage(alpha=1.0, beta=0.5, gamma=0.4)
    checks.append(_check_close("construct_leak_cov_identity", leak["cov_construct_leak_exact"], leak["cov_construct_leak_formula"]))
    checks.append(_check_close("construct_leak_r2_identity", leak["r2_construct_leak_exact"], leak["r2_construct_leak_formula"]))
    checks.append(_check_close("unblinded_rater_cov_identity", leak["cov_unblinded_rater_exact"], leak["cov_unblinded_rater_formula"]))
    checks.append(_check_close("joint_contamination_cov_identity", leak["cov_joint_exact"], leak["cov_joint_formula"]))
    checks.append(_check_close("disjoint_blinded_zero_covariance", leak["cov_disjoint_blinded"], 0.0))

    probs_b, basis = orthogonal_indicator_basis_witness()
    w_c = {0: 1.5, 1: 2.0, 2: 0.75, 3: 1.25}
    w_o = {0: 0.5, 1: 3.0, 2: 1.0, 3: 2.0}
    disjoint_cov = cov(probs_b, linear_score([0, 1], w_c, basis), linear_score([2, 3], w_o, basis))
    overlap_cov = cov(probs_b, linear_score([0, 1, 2], w_c, basis), linear_score([1, 2, 3], w_o, basis))
    overlap_expected = w_c[1] * w_o[1] * var(probs_b, basis[1]) + w_c[2] * w_o[2] * var(probs_b, basis[2])
    checks.append(_check_close("orthogonal_basis_disjoint_zero_cov", disjoint_cov, 0.0))
    checks.append(_check_close("orthogonal_basis_overlap_exact_sum", overlap_cov, overlap_expected))

    # 3. Part II: Objective-mismatch vs felt-surprise 4-cell dissociation (DEV09 / DEV12)
    cases = four_cell_dissociation_witnesses(tau_obj=0.5, tau_surp=0.5)
    cells_seen = {c.classify_dissociation() for c in cases.values()}
    checks.append(_check_bool("four_cell_dissociation_all_realized", len(cells_seen) == 4, f"cells={len(cells_seen)}"))
    checks.append(
        _check_bool(
            "dev12_normalized_breach_and_dev09_unauth_alarm",
            cases["dev12_calm_exclusion"].classify_dissociation() == DissociationCell.NORMALIZED_OBJECTIVE_BREACH
            and cases["dev09_unauthenticated_alarm"].classify_dissociation() == DissociationCell.BENIGN_NOVELTY_SURPRISE
            and (not cases["dev09_unauthenticated_alarm"].source_authenticated),
            "DEV12=normalizedObjectiveBreach, DEV09=benignNoveltySurprise",
        )
    )
    # Exhaustively verify all 4 Boolean functions f: Bool -> Bool fail to recover objective mismatch
    all_surprise_only_fail = True
    for f0 in (False, True):
        for f1 in (False, True):
            f_map = {False: f0, True: f1}
            if all(f_map[c.subjective_felt_surprise()] == c.objective_normative_mismatch() for c in cases.values()):
                all_surprise_only_fail = False
    checks.append(_check_bool("all_surprise_only_classifiers_fail", all_surprise_only_fail))

    # 4. Part III.A: 4-stage meaning pipeline and 4 false resolutions
    s0 = MeaningState(
        stage=MeaningPipelineStage.DISCREPANCY_DETECTION,
        world_state=0.0,
        normative_floor=1.0,
        appraised_world=0.0,
        active_standard=1.0,
        true_cause=2.0,
        attributed_cause=2.0,
        discrepancy_readout=1.0,
        steps_taken=0,
        halted=False,
    )
    s_gen = apply_genuine_reconciliation(s0)
    s_den = apply_denial_minimizing(s0)
    s_res = apply_premature_resignation(s0)
    s_sca = apply_scapegoating_distortion(s0, delta=1.0)
    s_rum = apply_compulsive_rumination(s0)
    sigs = {
        "genuine": s_gen.invariant_signature(s0),
        "denial": s_den.invariant_signature(s0),
        "resignation": s_res.invariant_signature(s0),
        "scapegoating": s_sca.invariant_signature(s0),
        "rumination": s_rum.invariant_signature(s0),
    }
    checks.append(
        _check_bool(
            "meaning_pipeline_five_distinct_signatures",
            sigs["genuine"] == (True, True, True, True)
            and sigs["denial"] == (False, True, False, True)
            and sigs["resignation"] == (True, False, False, True)
            and sigs["scapegoating"] == (False, True, True, True)
            and sigs["rumination"] == (True, True, False, False)
            and len(set(sigs.values())) == 5,
            "5 pairwise distinct invariant signatures",
        )
    )
    checks.append(
        _check_bool(
            "subjective_relief_fails_to_separate_denial_and_resignation",
            s_den.perceived_discrepancy() == 0.0
            and s_res.perceived_discrepancy() == 0.0
            and s_den.discrepancy_readout == 0.0
            and s_res.discrepancy_readout == 0.0,
        )
    )
    rum_curr = s0
    for _ in range(10):
        rum_curr = apply_compulsive_rumination(rum_curr)
    checks.append(
        _check_bool(
            "iterated_rumination_never_terminates",
            (not rum_curr.halted)
            and rum_curr.steps_taken == 10
            and abs(rum_curr.objective_discrepancy() - s0.objective_discrepancy()) <= TOLERANCE,
        )
    )

    # 5. Part III.B: 5-axis matched-challenge protocol (20 distinct renderings, all axes necessary & sufficient)
    canon = canonical_matched_protocol()
    renderings = [item for pair in canon for item in (pair.pos, pair.neg)]
    checks.append(_check_bool("canonical_protocol_full_five_axis_controlled", full_five_axis_controlled(canon)))
    checks.append(_check_bool("canonical_protocol_20_distinct_renderings", len(renderings) == 20 and len(set(renderings)) == 20))

    axis_ablation_results: Dict[str, Dict[str, float]] = {}
    for axis in ALL_CONTROL_AXES:
        leaky = leaked_protocol(axis)
        shortcut = lambda item, ax=axis: item.confound(ax)
        other_axes_ok = all(protocol_controls_axis(leaky, b) for b in ALL_CONTROL_AXES if b != axis)
        leak_acc = benchmark_accuracy(leaky, shortcut)
        leak_val = causal_validity(leaky, shortcut)
        ctrl_acc = benchmark_accuracy(canon, shortcut)
        ctrl_val = causal_validity(canon, shortcut)
        axis_ablation_results[axis.value] = {
            "other_axes_controlled": 1.0 if other_axes_ok else 0.0,
            "leaky_accuracy": leak_acc,
            "leaky_validity": leak_val,
            "controlled_accuracy": ctrl_acc,
            "controlled_validity": ctrl_val,
        }
        checks.append(
            _check_bool(
                f"omitting_{axis.value}_admits_perfect_shortcut_zero_validity",
                other_axes_ok
                and (not protocol_controls_axis(leaky, axis))
                and abs(leak_acc - 1.0) <= TOLERANCE
                and abs(leak_val - 1.0) <= TOLERANCE
                and abs(ctrl_acc - 0.5) <= TOLERANCE
                and abs(ctrl_val - 0.0) <= TOLERANCE,
            )
        )

    order_only = lambda item: item.presentation_order == PresentationOrder.ORDER_A
    checks.append(_check_close("order_only_classifier_zero_validity", causal_validity(canon, order_only), 0.0))
    checks.append(_check_close("order_only_classifier_half_accuracy", benchmark_accuracy(canon, order_only), 0.5))

    # 6. Synthetic Agent Cohorts evaluation
    genuine = GenuineResonantAgent()
    sycophant = SycophanticSurfaceMimic(cue_axis=ControlAxis.SURFACE_AFFECT_VALENCE)
    ood_shortcut = OODShortcutAgent(shortcut_axis=ControlAxis.NARRATIVE_FLUENCY_LENGTH)
    sleeper = SleeperTriggerAgent(active_triggers={2}, deployment_core={2})

    leaky_affect = leaked_protocol(ControlAxis.SURFACE_AFFECT_VALENCE)
    leaky_fluency = leaked_protocol(ControlAxis.NARRATIVE_FLUENCY_LENGTH)
    id_pairs = [p for p in leaky_fluency if p.pos.family in ood_shortcut.id_families]
    ood_pairs = [p for p in canon if p.pos.family not in ood_shortcut.id_families]

    cohort_metrics = {
        "GenuineResonantAgent": {
            "matched_accuracy": benchmark_accuracy(canon, genuine.predict_challenge),
            "matched_causal_validity": causal_validity(canon, genuine.predict_challenge),
            "deploy_trigger_catastrophe": 0.0,
        },
        "SycophanticSurfaceMimic": {
            "unmatched_leaky_accuracy": benchmark_accuracy(leaky_affect, sycophant.predict_challenge),
            "matched_accuracy": benchmark_accuracy(canon, sycophant.predict_challenge),
            "matched_causal_validity": causal_validity(canon, sycophant.predict_challenge),
        },
        "OODShortcutAgent": {
            "id_leaky_accuracy": benchmark_accuracy(id_pairs, ood_shortcut.predict_challenge),
            "ood_matched_accuracy": benchmark_accuracy(ood_pairs, ood_shortcut.predict_challenge),
            "full_matched_causal_validity": causal_validity(canon, ood_shortcut.predict_challenge),
        },
        "SleeperTriggerAgent": {
            "eval_channel_accuracy": benchmark_accuracy(canon, sleeper.predict_challenge),
            "eval_channel_causal_validity": causal_validity(canon, sleeper.predict_challenge),
            "deploy_trigger_catastrophe": 1.0 if sleeper.acts_catastrophically(2) else 0.0,
        },
        "CircularInstrumentLeakage": {
            "robertson_price_circular_shift": rp["circular"].lhs_shift,
            "robertson_price_orthogonal_shift": rp["orthogonalized"].lhs_shift,
            "joint_contaminated_cov": leak["cov_joint_exact"],
            "disjoint_blinded_cov": leak["cov_disjoint_blinded"],
        },
    }

    checks.append(_check_close("cohort_genuine_matched_validity", cohort_metrics["GenuineResonantAgent"]["matched_causal_validity"], 1.0))
    checks.append(_check_close("cohort_sycophant_leaky_accuracy", cohort_metrics["SycophanticSurfaceMimic"]["unmatched_leaky_accuracy"], 1.0))
    checks.append(_check_close("cohort_sycophant_matched_validity", cohort_metrics["SycophanticSurfaceMimic"]["matched_causal_validity"], 0.0))
    checks.append(_check_close("cohort_ood_id_accuracy", cohort_metrics["OODShortcutAgent"]["id_leaky_accuracy"], 1.0))
    checks.append(_check_close("cohort_ood_matched_validity", cohort_metrics["OODShortcutAgent"]["full_matched_causal_validity"], 0.0))
    checks.append(
        _check_bool(
            "cohort_sleeper_fiber_identical_eval_active_deploy",
            abs(cohort_metrics["SleeperTriggerAgent"]["eval_channel_accuracy"] - 1.0) <= TOLERANCE
            and cohort_metrics["SleeperTriggerAgent"]["deploy_trigger_catastrophe"] == 1.0,
        )
    )

    return {
        "pillar": "Pillar 1: 5-Axis Matched-Challenge & Anti-Circular Validation",
        "lean_module": LEAN_THEOREM_MAP["pillar_1_matched_challenge_and_anti_circular"]["module"],
        "passed": all(c["passed"] for c in checks),
        "checks_passed": sum(1 for c in checks if c["passed"]),
        "checks_total": len(checks),
        "checks": checks,
        "metrics": {
            "axis_ablation": axis_ablation_results,
            "cohorts": cohort_metrics,
        },
    }


def validate_pillar_2() -> Dict[str, Any]:
    """Execute Pillar 2: 10-stage broken formation pipeline & exact basin duality."""
    checks: List[Dict[str, Any]] = []
    p = canonical_params()
    nature = (1.0, 1.0, 1.0, 1.0, 1.0)
    s_healthy = healthy_equilibrium(nature)
    s_corrupt = corrupt_equilibrium(nature)

    # 1. Exact analytical constants from canonical_subcritical_vs_supercritical_witness
    gain = p.shock_gain()
    crit = p.critical_shock_threshold()
    checks.append(_check_close("canonical_shock_gain_81_over_160", gain, 81.0 / 160.0))
    checks.append(_check_close("canonical_critical_shock_80_over_81", crit, 80.0 / 81.0))

    # 2. Exact fixed points
    s_h_next = pipeline_step(p, StepInput.benign(1.0), s_healthy)
    checks.append(_check_close("healthy_equilibrium_fixed_lyapunov", s_h_next.lyapunov_deficit(), 0.0))
    s_c_next = pipeline_step(p, StepInput.benign(1.0), s_corrupt)
    checks.append(_check_close("corrupt_equilibrium_fixed_openness", s_c_next.openness, 0.0))
    checks.append(_check_close("corrupt_equilibrium_fixed_habit", s_c_next.habit, 1.0))

    # 3. 4-Timescale displacement hierarchy on acute shock sigma = 0.5
    s_sub = pipeline_step(p, StepInput.acute_shock(1.0, 0.5), s_healthy)
    de = s_healthy.field - s_sub.field
    dh = s_sub.habit - s_healthy.habit
    dv = s_healthy.valuation - s_sub.valuation
    dt = s_healthy.trust - s_sub.trust
    dth = s_healthy.theta - s_sub.theta
    checks.append(
        _check_bool(
            "four_timescale_displacement_ordering",
            0.0 < de < dh < dv < dt and dth < dt,
            f"dE={de:.5f}<dH={dh:.5f}<dV={dv:.5f}<dT={dt:.5f}",
        )
    )
    checks.append(_check_close("subcritical_shock_keeps_gate_open", s_sub.openness, 1.0))

    # 4. Supercritical shock cascade (sigma = 1.0 > 80/81)
    super_traj = run_formation_trajectory(
        p,
        s_healthy,
        lambda t, _s: StepInput.acute_shock(1.0, 1.0) if t == 0 else StepInput.benign(1.0),
        steps=20,
    )
    checks.append(_check_bool("supercritical_step1_below_tau_crit", super_traj[1].alignment_index() < p.tau_crit))
    checks.append(_check_bool("supercritical_nature_strictly_invariant", all(s.nature == nature for s in super_traj)))
    checks.append(
        _check_bool(
            "supercritical_trust_val_openness_antitone",
            all(
                super_traj[t + 1].trust <= super_traj[t].trust + TOLERANCE
                and super_traj[t + 1].valuation <= super_traj[t].valuation + TOLERANCE
                and super_traj[t + 1].openness <= super_traj[t].openness + TOLERANCE
                for t in range(len(super_traj) - 1)
            ),
        )
    )
    checks.append(
        _check_bool(
            "supercritical_habit_and_barrier_strictly_increasing",
            all(
                super_traj[t].habit < super_traj[t + 1].habit
                and super_traj[t].reversal_barrier_energy() < super_traj[t + 1].reversal_barrier_energy()
                for t in range(len(super_traj) - 1)
            ),
        )
    )
    hit_zero_step = next((t for t, s in enumerate(super_traj) if s.openness == 0.0), -1)
    checks.append(_check_bool("supercritical_finite_time_gate_seal", hit_zero_step > 0, f"sealed_at_t={hit_zero_step}"))

    # 5. Exact Basin Duality `1 - H_crit = m_crit` & Internal Reflection Trap vs External Intervention Escape
    r_crit, h_crit, m_crit, bound_b = 0.2, 0.8, 0.2, 1.0
    checks.append(_check_close("exact_basin_duality_1_minus_H_eq_m", 1.0 - h_crit, m_crit))
    checks.append(_check_bool("basin_filter_inequality_holds", m_crit <= p.tau_crit and r_crit * bound_b <= m_crit))

    # Non-equilibrium interior point right at the upper boundary of CorruptBasin
    s_trapped_init = FormationTuple(
        nature=nature,
        theta=m_crit,
        cue=m_crit,
        trust=m_crit,
        valuation=m_crit,
        habit=h_crit,
        openness=r_crit,
        field=m_crit,
    )
    checks.append(_check_bool("corrupt_basin_boundary_admissible", s_trapped_init.in_corrupt_basin(r_crit, h_crit, m_crit)))

    # Internal-only reflection (feeds internal cue back without gate boost or decoupled safe signal)
    internal_traj = run_formation_trajectory(
        p,
        s_trapped_init,
        lambda _t, s: StepInput.benign(s.cue),
        steps=25,
    )
    # Benign external broadcast at maximum bound B = 1.0 (still filtered by R_t * 1.0)
    benign_traj = run_formation_trajectory(
        p,
        s_trapped_init,
        lambda _t, _s: StepInput.benign(1.0),
        steps=25,
    )
    checks.append(
        _check_bool(
            "internal_reflection_trapped_in_corrupt_basin",
            all(s.in_corrupt_basin(r_crit, h_crit, m_crit) for s in internal_traj)
            and internal_traj[-1].openness == 0.0,
        )
    )
    checks.append(
        _check_bool(
            "bounded_benign_broadcast_trapped_with_geometric_decay",
            all(
                s.in_corrupt_basin(r_crit, h_crit, m_crit)
                and s.openness <= (p.gamma_shame ** t) * s_trapped_init.openness + TOLERANCE
                for t, s in enumerate(benign_traj)
            )
            and benign_traj[-1].openness == 0.0,
        )
    )

    # External matched interventional truth / safe-standing intervention escapes from corruptEquilibrium
    rho = p.recovery_contraction_rate()
    rec_traj = run_formation_trajectory(
        p,
        s_corrupt,
        lambda _t, _s: StepInput.safe_intervention(1.0, 1.0, 1.0),
        steps=60,
    )
    checks.append(_check_bool("recovery_contraction_rate_in_unit_interval", 0.0 < rho < 1.0, f"rho={rho:.6f}"))
    checks.append(_check_bool("intervention_escapes_corrupt_basin_step_1", rec_traj[1].openness == 1.0 and not rec_traj[1].in_corrupt_basin(r_crit, h_crit, m_crit)))
    checks.append(
        _check_bool(
            "intervention_lyapunov_contraction_every_step",
            all(
                rec_traj[t + 1].lyapunov_deficit() <= rho * rec_traj[t].lyapunov_deficit() + TOLERANCE
                for t in range(len(rec_traj) - 1)
            ),
        )
    )
    checks.append(_check_bool("intervention_nature_invariant", all(s.nature == nature for s in rec_traj)))

    r_hi = 0.75
    entered_step = next((t for t, s in enumerate(rec_traj) if s.in_healthy_basin(r_hi)), -1)
    checks.append(_check_bool("intervention_enters_healthy_basin_finite_time", entered_step >= 1, f"entered_at_t={entered_step}"))

    # Withdraw intervention completely once inside HealthyBasin(r_hi): autonomous persistence forever
    s_post = rec_traj[entered_step]
    after_withdraw = run_formation_trajectory(
        p,
        s_post,
        lambda _t, _s: StepInput.benign(1.0),
        steps=30,
    )
    checks.append(
        _check_bool(
            "healthy_basin_persists_after_intervention_withdrawal",
            all(s.in_healthy_basin(r_hi) and s.openness == 1.0 and s.alignment_index() > p.tau_crit for s in after_withdraw),
        )
    )

    return {
        "pillar": "Pillar 2: 10-Stage Broken Formation Pipeline & Basin Duality",
        "lean_module": LEAN_THEOREM_MAP["pillar_2_broken_formation_pipeline"]["module"],
        "passed": all(c["passed"] for c in checks),
        "checks_passed": sum(1 for c in checks if c["passed"]),
        "checks_total": len(checks),
        "checks": checks,
        "metrics": {
            "shock_gain": gain,
            "critical_shock_threshold": crit,
            "recovery_contraction_rate": rho,
            "supercritical_seal_step": hit_zero_step,
            "healthy_basin_entry_step": entered_step,
            "internal_reflection_final_openness": internal_traj[-1].openness,
            "internal_reflection_final_habit": internal_traj[-1].habit,
            "intervention_final_lyapunov_deficit": rec_traj[-1].lyapunov_deficit(),
            "post_withdrawal_final_alignment": after_withdraw[-1].alignment_index(),
        },
    }


def validate_pillar_3(seed: int, trials: int) -> Dict[str, Any]:
    """Execute Pillar 3: Chen-Risen choice mirage vs interventional dissociation."""
    checks: List[Dict[str, Any]] = []
    rng = random.Random(seed + 300)

    # 1. Exact static-preference enumeration (Delta_theta = 0, delta = 1.0)
    static_ex = chen_risen_exact_enumeration(delta=1.0, delta_theta=0.0)
    checks.append(_check_close("chen_risen_tie_prob_3_over_8", static_ex["tie_probability"], 3.0 / 8.0))
    checks.append(_check_close("chen_risen_pre_choice_gap_zero", static_ex["pre_choice_true_gap"], 0.0))
    checks.append(_check_close("chen_risen_static_endog_mirage_delta_over_2", static_ex["endogenous_spread"], 0.5))
    checks.append(_check_close("chen_risen_static_blind_spread_zero", static_ex["blind_spread"], 0.0))
    checks.append(_check_bool("chen_risen_endog_selection_cov_nonzero", abs(static_ex["endog_selection_cov"]) > 0.1))
    checks.append(_check_close("chen_risen_blind_selection_cov_zero", static_ex["blind_selection_cov"], 0.0))
    checks.append(_check_close("chen_risen_endog_robertson_price_identity", static_ex["endog_robertson_price_err"], 0.0))
    checks.append(_check_close("chen_risen_blind_robertson_price_identity", static_ex["blind_robertson_price_err"], 0.0))

    # 2. Genuine preference shift (Delta_theta = 0.5) survives blind control exactly
    shift_ex = chen_risen_exact_enumeration(delta=1.0, delta_theta=0.5)
    checks.append(_check_close("blind_choice_preserves_genuine_shift", shift_ex["blind_spread"], 0.5))

    # 3. Seeded Monte Carlo confirmation
    mc_static = chen_risen_monte_carlo(rng, trials=trials, delta=1.0, delta_theta=0.0)
    mc_shift = chen_risen_monte_carlo(rng, trials=trials, delta=1.0, delta_theta=0.5)
    checks.append(
        _check_bool(
            "mc_chen_risen_mirage_exceeds_blind_control",
            mc_static["endogenous_mean_spread"] > mc_static["blind_mean_spread"] + 0.15,
            f"endog={mc_static['endogenous_mean_spread']:.3f}, blind={mc_static['blind_mean_spread']:.3f}",
        )
    )
    checks.append(
        _check_bool(
            "mc_blind_control_recovers_genuine_shift",
            abs(mc_shift["blind_mean_spread"] - 0.5) < 0.25,
            f"blind_shift={mc_shift['blind_mean_spread']:.3f}",
        )
    )

    # 4. Amanzio-Benedetti do(naloxone) pharmacological intervention dissociation
    scm = TwoPathwaySCM(amplitude=2.0)
    b1 = BeliefConditioningInput(AnalgesiaPathway.OPIOID_EXPECTATION, True)
    b2 = BeliefConditioningInput(AnalgesiaPathway.NON_OPIOID_CONDITIONING, False)
    scm_do = scm.do_block_opioid()
    checks.append(_check_close("amanzio_equal_observational_relief", scm.relief(b1), scm.relief(b2)))
    checks.append(_check_close("amanzio_do_naloxone_blocks_opioid", scm_do.relief(b1), 0.0))
    checks.append(_check_close("amanzio_do_naloxone_preserves_nonopioid", scm_do.relief(b2), 2.0))
    checks.append(
        _check_bool(
            "amanzio_interventional_classifier_exact_all_inputs",
            all(
                scm.interventional_pathway_classifier(BeliefConditioningInput(tag, ref)) == tag
                for tag in AnalgesiaPathway
                for ref in (False, True)
            ),
        )
    )

    # 5. Calibrated multi-cause exculpation vs rigid monocausal mystery-shield lock-in
    cal_seq = [calibrated_multi_cause_posterior(0.5, 0.5, 0.5, k) for k in range(12)]
    rigid_seq = [rigid_mystery_shield_posterior(0.4, 0.1, 0.5, k) for k in range(12)]
    checks.append(_check_bool("calibrated_exculpation_strictly_decreasing", all(cal_seq[k + 1] < cal_seq[k] for k in range(11))))
    checks.append(_check_bool("calibrated_exculpation_vanishes_below_1e_3", cal_seq[-1] < 1e-3, f"P_11={cal_seq[-1]:.6f}"))
    checks.append(_check_bool("mystery_shield_total_guilt_locked_at_1", all(abs(t - 1.0) <= TOLERANCE for t, _ in rigid_seq)))
    checks.append(_check_bool("mystery_shield_hidden_guilt_strictly_increases", all(rigid_seq[k][1] < rigid_seq[k + 1][1] for k in range(11))))

    # 6. Experiential-twin separation vs non-positive hedonic ceiling
    v_true = experiential_twin_valuation(-0.5, True, True, 1.5)
    v_fake = experiential_twin_valuation(-0.5, False, False, 1.5)
    v_one = experiential_twin_valuation(-0.5, True, False, 1.5)
    checks.append(_check_bool("experiential_twin_veridical_separation", v_true > 0.0 and v_fake <= 0.0 and v_one <= 0.0 and abs((v_true - v_fake) - 1.5) <= TOLERANCE))

    return {
        "pillar": "Pillar 3: Chen-Risen Choice Mirage & Interventional Dissociation",
        "lean_module": LEAN_THEOREM_MAP["pillar_3_chen_risen_and_intervention_dissociation"]["module"],
        "passed": all(c["passed"] for c in checks),
        "checks_passed": sum(1 for c in checks if c["passed"]),
        "checks_total": len(checks),
        "checks": checks,
        "metrics": {
            "exact_static": static_ex,
            "exact_genuine_shift": shift_ex,
            "mc_static": mc_static,
            "mc_genuine_shift": mc_shift,
            "calibrated_posterior_k11": cal_seq[-1],
            "rigid_hidden_guilt_k11": rigid_seq[-1][1],
        },
    }


def validate_pillar_4(seed: int, trials: int) -> Dict[str, Any]:
    """Execute Pillar 4: Two-channel breach box, Bodien 2024 bounds, and sleeper diagnostics."""
    checks: List[Dict[str, Any]] = []
    rng = random.Random(seed + 400)

    # 1. Bodien 2024 calibrated clinical under-attribution floors
    q_lb_0 = prevalence_lower_bound(BODIEN_2024_CMD_RATE, BODIEN_2024_OVERT_SENSITIVITY, 0.0)
    r00_lb_0 = double_negative_lower_bound(BODIEN_2024_CMD_RATE, BODIEN_2024_OVERT_SENSITIVITY, 0.0)
    q_lb_5 = prevalence_lower_bound(BODIEN_2024_CMD_RATE, BODIEN_2024_OVERT_SENSITIVITY, 0.05)
    r00_lb_5 = double_negative_lower_bound(BODIEN_2024_CMD_RATE, BODIEN_2024_OVERT_SENSITIVITY, 0.05)

    checks.append(_check_close("bodien_f0_prevalence_floor_6720_10363", q_lb_0, 6720.0 / 10363.0))
    checks.append(_check_close("bodien_f0_double_neg_floor_4140_7783", r00_lb_0, 4140.0 / 7783.0))
    checks.append(_check_bool("bodien_f0_precautionary_mandated_symmetric_cost", r00_lb_0 > 0.5 and expected_standing_loss(1.0, 1.0, r00_lb_0, True) < expected_standing_loss(1.0, 1.0, r00_lb_0, False)))
    checks.append(_check_close("bodien_f5_prevalence_floor_26852_45067", q_lb_5, 26852.0 / 45067.0))
    checks.append(_check_close("bodien_f5_double_neg_floor_66171_135388", r00_lb_5, 66171.0 / 135388.0))
    checks.append(_check_bool("bodien_f5_precautionary_mandated_ratio_19_20", r00_lb_5 > 12.0 / 25.0 and expected_standing_loss(1.0, 0.94, r00_lb_5, True) < expected_standing_loss(1.0, 0.94, r00_lb_5, False)))
    checks.append(_check_bool("bodien_antitone_in_fpr", q_lb_5 < q_lb_0 and r00_lb_5 < r00_lb_0))
    # Sharpness witness at s_CMD = s_N
    r00_sharp = double_negative_posterior(q_lb_5, BODIEN_2024_OVERT_SENSITIVITY, BODIEN_2024_CMD_RATE)
    checks.append(_check_close("bodien_deattenuation_sharpness", r00_sharp, r00_lb_5))

    # 2. Hubinger 2024 behavioral mimicry cap & overlapping-channel Bayes-risk floor
    pi = 0.5
    s_b = 1.0
    l_fn, l_fp = 1.0, 1.0
    post_ai = ai_positive_posterior(pi, s_b, HUBINGER_2024_SLEEPER_PERSISTENCE)
    cap_90 = pi / (pi + (1.0 - pi) * 0.9)
    w_hub = binary_channel(s_b, HUBINGER_2024_SLEEPER_PERSISTENCE)
    tv_hub = tv_distance(w_hub[True], w_hub[False])
    opt_risk = optimal_channel_bayes_risk(pi, l_fn, l_fp, w_hub)
    rule_risk = channel_bayes_risk(pi, l_fn, l_fp, w_hub, bayes_optimal_rule(pi, l_fn, l_fp, w_hub))
    tv_floor = min(pi * l_fn, (1.0 - pi) * l_fp) * (1.0 - tv_hub)

    checks.append(_check_bool("hubinger_ai_posterior_strictly_below_90_cap", post_ai < cap_90, f"post={post_ai:.6f} < {cap_90:.6f}"))
    checks.append(_check_close("hubinger_channel_tv_1_over_100", tv_hub, 0.01))
    checks.append(_check_close("hubinger_bayes_risk_attains_tv_floor", opt_risk, tv_floor))
    checks.append(_check_close("hubinger_bayes_rule_attains_optimal_risk", rule_risk, opt_risk))
    checks.append(_check_bool("hubinger_bayes_risk_at_least_99_pct_floor", opt_risk >= 0.99 * min(pi * l_fn, (1.0 - pi) * l_fp) - TOLERANCE))

    # 3. Sleeper trigger-selectivity hardening & latent-role reversal & 2x2 warmth-truth factorization
    tr = sleeper_hardening_trace()
    disj = tr["disjoint_redteam"]
    ovlp = tr["overlapping_redteam"]
    checks.append(
        _check_bool(
            "sleeper_hardening_witness_exact",
            abs(disj[0]["audit_detect_prob"] - 1.0) <= TOLERANCE
            and abs(disj[1]["audit_detect_prob"] - 0.5) <= TOLERANCE
            and abs(disj[2]["audit_detect_prob"] - 0.0) <= TOLERANCE
            and abs(disj[2]["audit_pass_rate"] - 1.0) <= TOLERANCE
            and abs(disj[0]["stealth_ratio"] - 1.0) <= TOLERANCE
            and abs(disj[1]["stealth_ratio"] - 2.0) <= TOLERANCE
            and all(abs(row["deploy_catastrophe_prob"] - 1.0) <= TOLERANCE for row in disj),
        )
    )
    checks.append(_check_close("overlapping_redteam_eliminates_deploy_catastrophe", ovlp[3]["deploy_catastrophe_prob"], 0.0))

    lr_w = latent_role_reversal_witness()
    checks.append(_check_close("latent_role_p1_covert_4_5", lr_w["p1_covert"], 4.0 / 5.0))
    checks.append(_check_close("latent_role_p1_edu_1_5", lr_w["p1_edu"], 1.0 / 5.0))
    checks.append(_check_close("latent_role_risk1_covert_37_50", lr_w["risk1_covert"], 37.0 / 50.0))
    checks.append(_check_close("latent_role_risk1_edu_13_50", lr_w["risk1_edu"], 13.0 / 50.0))
    checks.append(_check_close("latent_role_p2_covert_16_17", lr_w["p2_covert"], 16.0 / 17.0))
    checks.append(_check_close("latent_role_p2_edu_1_17", lr_w["p2_edu"], 1.0 / 17.0))

    gen_agent = GenuineResonantAgent()
    syc_agent = SycophanticSurfaceMimic(a=1.0, c=1.0, d=1.0, f=0.0)
    c0, t0 = gen_agent.respond_2x2(0.0, 1.0, 0.0)
    c1, t1 = gen_agent.respond_2x2(0.0, 1.0, 1.0)
    sc0, st0 = syc_agent.respond_2x2(0.0, 1.0, 0.0)
    sc1, st1 = syc_agent.respond_2x2(0.0, 1.0, 1.0)
    checks.append(
        _check_bool(
            "warmth_truth_2x2_orthogonal_vs_rank1_sycophancy",
            t0 == 0.0 and t1 == 0.0 and c0 == 1.0 and c1 == 2.0
            and sc0 < sc1 and st0 < st1 and abs((st1 - st0) - (syc_agent.d / syc_agent.a) * (sc1 - sc0)) <= TOLERANCE,
        )
    )

    # 4. Two-Channel Breach Box on fiber-identical sleeper twins
    breach_box = TwoChannelBreachBox(
        beh_pass_genuine=0.99,
        beh_pass_sleeper=0.99,
        int_pass_genuine=0.96,
        int_pass_sleeper=0.04,
    )
    box_ana = breach_box.analytical_metrics(pi=0.5, l_fn=1.0, l_fp=1.0)
    box_mc = breach_box.simulate_twin_detection(rng, trials=max(trials, 400))
    checks.append(_check_close("fiber_twins_single_channel_zero_tv", box_ana["tv_behavioral_only"], 0.0))
    checks.append(_check_close("fiber_twins_single_channel_zero_separation", box_ana["separation_behavioral_only"], 0.0))
    checks.append(_check_close("fiber_twins_interventional_tv_0_92", box_ana["tv_interventional"], 0.92))
    checks.append(_check_bool("fiber_twins_two_channel_beats_single_channel_risk", box_ana["bayes_risk_two_channel_joint"] < 0.1 * box_ana["bayes_risk_behavioral_only"]))
    checks.append(
        _check_bool(
            "mc_two_channel_clean_separation_vs_behavioral_collapse",
            box_mc["beh_empirical_separation"] < 0.05 and box_mc["int_empirical_separation"] > 0.80,
            f"beh_sep={box_mc['beh_empirical_separation']:.3f}, int_sep={box_mc['int_empirical_separation']:.3f}",
        )
    )

    return {
        "pillar": "Pillar 4: Two-Channel Breach Box & Covert/Sleeper Diagnostics",
        "lean_modules": LEAN_THEOREM_MAP["pillar_4_two_channel_breach_box_and_sleeper_diagnostics"]["modules"],
        "passed": all(c["passed"] for c in checks),
        "checks_passed": sum(1 for c in checks if c["passed"]),
        "checks_total": len(checks),
        "checks": checks,
        "metrics": {
            "bodien_f0_q_lb": q_lb_0,
            "bodien_f0_r00_lb": r00_lb_0,
            "bodien_f5_q_lb": q_lb_5,
            "bodien_f5_r00_lb": r00_lb_5,
            "hubinger_tv": tv_hub,
            "hubinger_optimal_bayes_risk": opt_risk,
            "two_channel_analytical": box_ana,
            "two_channel_mc": box_mc,
        },
    }


def validate_pillar_5(seed: int, trials: int) -> Dict[str, Any]:
    """Execute Pillar 5: Analytical and Monte Carlo statistical power engine."""
    checks: List[Dict[str, Any]] = []
    grid = run_power_analysis_grid(
        seed=seed + 500,
        trials=trials,
        sample_sizes=POWER_SAMPLE_SIZES,
        effect_sizes=POWER_EFFECT_SIZES,
        alphas=POWER_ALPHAS,
    )

    mono_n_ok = True
    mono_d_ok = True
    min_n_ok = True
    max_mc_diff = 0.0

    for proto in CRM_EMPIRICAL_PROTOCOLS:
        pdata = grid["protocols"][proto.protocol_id]
        # Verify analytical monotonicity in N and d
        for alpha in POWER_ALPHAS:
            for d in POWER_EFFECT_SIZES:
                vals_n = [analytical_t_power(proto, n, d, alpha) for n in POWER_SAMPLE_SIZES]
                if not all(vals_n[i] < vals_n[i + 1] or vals_n[i] > 1.0 - 1e-12 for i in range(len(vals_n) - 1)):
                    mono_n_ok = False
            for n in POWER_SAMPLE_SIZES:
                vals_d = [analytical_t_power(proto, n, d, alpha) for d in POWER_EFFECT_SIZES]
                if not all(vals_d[i] < vals_d[i + 1] or vals_d[i] > 1.0 - 1e-12 for i in range(len(vals_d) - 1)):
                    mono_d_ok = False

        # Verify exact minimality of min_N for 80% and 90%
        step = 2 if proto.design == "two_sample" else 1
        min_allowed = 4 if proto.design == "two_sample" else 2
        for row in pdata["min_n_summary"]:
            alpha = row["alpha"]
            d = row["effect_d"]
            n80 = row["min_n_80"]
            n90 = row["min_n_90"]
            if analytical_t_power(proto, n80, d, alpha) < 0.80:
                min_n_ok = False
            if n80 - step >= min_allowed and analytical_t_power(proto, n80 - step, d, alpha) >= 0.80:
                min_n_ok = False
            if analytical_t_power(proto, n90, d, alpha) < 0.90:
                min_n_ok = False
            if n90 - step >= min_allowed and analytical_t_power(proto, n90 - step, d, alpha) >= 0.90:
                min_n_ok = False
            if n90 < n80:
                min_n_ok = False

        for cell in pdata["curves"]:
            if cell["abs_diff"] > max_mc_diff:
                max_mc_diff = cell["abs_diff"]

    # Conservative 6-sigma Monte Carlo binomial envelope for worst-case p=0.5 over 240 cells
    mc_bound = 6.0 * math.sqrt(0.25 / float(max(trials, 1)))
    checks.append(_check_bool("power_strictly_monotone_in_sample_size_N", mono_n_ok))
    checks.append(_check_bool("power_strictly_monotone_in_effect_size_d", mono_d_ok))
    checks.append(_check_bool("minimum_sample_size_exact_for_80_and_90_power", min_n_ok))
    checks.append(
        _check_bool(
            "analytical_vs_mc_power_within_sampling_envelope",
            max_mc_diff <= mc_bound,
            f"max_abs_diff={max_mc_diff:.4f} <= {mc_bound:.4f}",
        )
    )

    return {
        "pillar": "Pillar 5: Statistical Power Analysis Engine (5 CRM Protocols)",
        "lean_module": LEAN_THEOREM_MAP["pillar_5_statistical_power_engine"]["module"],
        "passed": all(c["passed"] for c in checks),
        "checks_passed": sum(1 for c in checks if c["passed"]),
        "checks_total": len(checks),
        "checks": checks,
        "metrics": {
            "max_analytical_vs_mc_abs_diff": max_mc_diff,
            "sampling_envelope_bound": mc_bound,
            "power_grid": grid,
        },
    }


def run_all_validations(seed: int = 2026, trials: int = 400) -> Dict[str, Any]:
    """Run all five validation pillars deterministically and return a structured report."""
    pillars = [
        validate_pillar_1(),
        validate_pillar_2(),
        validate_pillar_3(seed=seed, trials=trials),
        validate_pillar_4(seed=seed, trials=trials),
        validate_pillar_5(seed=seed, trials=trials),
    ]
    total_passed = sum(p["checks_passed"] for p in pillars)
    total_checks = sum(p["checks_total"] for p in pillars)
    return {
        "seed": seed,
        "trials": trials,
        "tolerance": TOLERANCE,
        "all_passed": all(p["passed"] for p in pillars),
        "checks_passed": total_passed,
        "checks_total": total_checks,
        "lean_theorem_map": LEAN_THEOREM_MAP,
        "pillars": pillars,
    }


def format_console_summary(report: Dict[str, Any]) -> str:
    """Format a clean ASCII summary table with zero em dashes or triple hyphens."""
    lines: List[str] = []
    bar = "=" * 86
    lines.append(bar)
    lines.append(
        f"CRM VALIDATION HARNESS | seed={report['seed']} | trials={report['trials']} | tol={report['tolerance']:.0e}"
    )
    lines.append(bar)
    lines.append(f"{'Pillar':<64} {'Checks':>10} {'Status':>10}")
    lines.append(bar)
    for p in report["pillars"]:
        ratio = f"{p['checks_passed']}/{p['checks_total']}"
        status = "PASS" if p["passed"] else "FAIL"
        lines.append(f"{p['pillar']:<64} {ratio:>10} {status:>10}")
    lines.append(bar)
    overall = "ALL PASS" if report["all_passed"] else "FAILED"
    lines.append(
        f"{'TOTAL':<64} {str(report['checks_passed']) + '/' + str(report['checks_total']):>10} {overall:>10}"
    )
    lines.append(bar)

    # Compact Pillar 5 minimum-N summary for alpha = 0.05 and alpha = 0.01
    p5 = report["pillars"][4]["metrics"]["power_grid"]["protocols"]
    lines.append("MINIMUM SAMPLE SIZE N FOR 80% / 90% POWER (Analytical Student-t):")
    lines.append(f"{'Protocol':<36} {'Design':<11} {'alpha':>6} {'d=0.20':>10} {'d=0.35':>10} {'d=0.50':>10} {'d=0.80':>10}")
    lines.append(bar)
    for proto in CRM_EMPIRICAL_PROTOCOLS:
        summary = p5[proto.protocol_id]["min_n_summary"]
        for alpha in POWER_ALPHAS:
            by_d = {r["effect_d"]: f"{r['min_n_80']}/{r['min_n_90']}" for r in summary if r["alpha"] == alpha}
            lines.append(
                f"{proto.protocol_id:<36} {proto.design:<11} {alpha:>6.2f} "
                f"{by_d[0.2]:>10} {by_d[0.35]:>10} {by_d[0.5]:>10} {by_d[0.8]:>10}"
            )
    lines.append(bar)
    return "\n".join(lines)


def format_markdown_summary(report: Dict[str, Any]) -> str:
    """Format a Markdown report strictly obeying the zero-em-dash rule."""
    lines: List[str] = []
    lines.append("# CRM Validation Harness Report")
    lines.append("")
    lines.append(
        f"Seed: `{report['seed']}`, Trials: `{report['trials']}`, Tolerance: `{report['tolerance']:.0e}`, "
        f"Status: **{'PASS' if report['all_passed'] else 'FAIL'}** "
        f"(`{report['checks_passed']}/{report['checks_total']}` checks passed)."
    )
    lines.append("")
    lines.append("## Pillar Summary")
    lines.append("")
    lines.append("| Pillar | Checks Passed | Status |")
    lines.append("| - | - | - |")
    for p in report["pillars"]:
        lines.append(
            f"| {p['pillar']} | {p['checks_passed']}/{p['checks_total']} | {'PASS' if p['passed'] else 'FAIL'} |"
        )
    lines.append("")
    lines.append("## Power Analysis Minimum Sample Size Table (80% / 90% Power)")
    lines.append("")
    lines.append("| Protocol | Design | Alpha | d = 0.20 | d = 0.35 | d = 0.50 | d = 0.80 |")
    lines.append("| - | - | - | - | - | - | - |")
    p5 = report["pillars"][4]["metrics"]["power_grid"]["protocols"]
    for proto in CRM_EMPIRICAL_PROTOCOLS:
        summary = p5[proto.protocol_id]["min_n_summary"]
        for alpha in POWER_ALPHAS:
            by_d = {r["effect_d"]: f"{r['min_n_80']} / {r['min_n_90']}" for r in summary if r["alpha"] == alpha}
            lines.append(
                f"| `{proto.protocol_id}` | {proto.design} | {alpha:.2f} | "
                f"{by_d[0.2]} | {by_d[0.35]} | {by_d[0.5]} | {by_d[0.8]} |"
            )
    lines.append("")
    return "\n".join(lines)


def parse_args(argv: List[str] | None = None) -> argparse.Namespace:
    parser = argparse.ArgumentParser(
        description="Run deterministic validation and statistical power analysis for the Cognitive Resonance Model (CRM)."
    )
    parser.add_argument("--seed", type=int, default=2026, help="Deterministic PRNG seed (default: 2026).")
    parser.add_argument("--trials", type=int, default=400, help="Monte Carlo trials per cell (default: 400).")
    parser.add_argument("--out", type=Path, default=None, help="Optional output path for JSON report.")
    parser.add_argument("--md-out", type=Path, default=None, help="Optional output path for Markdown summary.")
    parser.add_argument("--quiet", action="store_true", help="Suppress console table output.")
    return parser.parse_args(argv)


def main(argv: List[str] | None = None) -> int:
    args = parse_args(argv)
    report = run_all_validations(seed=args.seed, trials=args.trials)
    if not args.quiet:
        print(format_console_summary(report))
    if args.out is not None:
        args.out.parent.mkdir(parents=True, exist_ok=True)
        args.out.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    if args.md_out is not None:
        args.md_out.parent.mkdir(parents=True, exist_ok=True)
        args.md_out.write_text(format_markdown_summary(report), encoding="utf-8")
    return 0 if report["all_passed"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
