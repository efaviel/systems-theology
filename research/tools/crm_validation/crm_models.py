"""Reproducible mathematical models and validation primitives for the Cognitive Resonance Model (CRM).

This module mirrors five Lean 4 formalization modules in
`formal/ddf-lean/DDF/FrontierDiscovery/` using pure Python 3 standard library
primitives so that every equation, constant, threshold, and witness can be
checked numerically without external dependencies.

Lean module linkage:
1. Pillar 1: `DDF.FrontierDiscovery.AntiCircularConstructValidationAndMatchedChallengeCRM`
2. Pillar 2: `DDF.FrontierDiscovery.BrokenFormationPipelineAndSelfSealingAttractor`
3. Pillar 3: `DDF.FrontierDiscovery.EndogenousChoiceMirageAndInterventionDissociation`
4. Pillar 4: `DDF.FrontierDiscovery.BodienCovertConsciousnessDiagnosticBounds` and
   `DDF.FrontierDiscovery.SleeperTriggerHardeningAndLatentRoleFactorization`
5. Pillar 5: Analytical and seeded Monte Carlo statistical power engine for all
   five matched-challenge empirical CRM protocols.
"""

from __future__ import annotations

from dataclasses import dataclass
from enum import Enum
import math
import random
import statistics
from typing import Callable, Dict, Iterable, List, Mapping, Sequence, Tuple


TOLERANCE: float = 1e-12


LEAN_THEOREM_MAP: Dict[str, Dict[str, object]] = {
    "pillar_1_matched_challenge_and_anti_circular": {
        "module": "DDF.FrontierDiscovery.AntiCircularConstructValidationAndMatchedChallengeCRM",
        "theorems": [
            "indicator_leakage_manufactures_positive_covariance",
            "indicator_leakage_positive_r_squared_at_zero_effect",
            "disjoint_definition_necessary_for_unbiased_zero_covariance",
            "indicator_overlap_iff_positive_covariance",
            "blinded_rater_anti_contamination_bound",
            "joint_disjointness_and_blinding_necessary",
            "exists_uncorrelated_positive_variance_pair",
            "four_cell_dissociation_matrix_realizable",
            "surprise_only_classifier_fails_normalized_breach_and_benign_novelty",
            "quantitative_surprise_only_detector_unsound",
            "genuine_reconciliation_disjoint_from_all_four_false_resolutions",
            "four_false_resolutions_pairwise_distinct_signatures",
            "subjective_relief_fails_to_separate_false_resolutions",
            "iterated_compulsive_rumination_never_terminates",
            "canonicalMatchedProtocol_twenty_distinct_renderings",
            "omitting_any_control_admits_perfect_shortcut_with_zero_causal_validity",
            "five_axis_matched_challenge_controls_all_necessary_and_sufficient",
        ],
    },
    "pillar_2_broken_formation_pipeline": {
        "module": "DDF.FrontierDiscovery.BrokenFormationPipelineAndSelfSealingAttractor",
        "theorems": [
            "healthyEquilibrium_fixed",
            "nature_strictly_invariant_across_all_trajectories",
            "healthy_acute_shock_exact_step",
            "timescale_ordering_fast_medium_slow",
            "early_reversal_strictly_cheaper_than_post_habit",
            "sharp_shock_threshold_iff",
            "subcritical_shock_keeps_gate_open",
            "supercritical_shock_triggers_gate_closure",
            "self_sealing_corrupt_basin_invariant_under_bounded_signals",
            "corruptEquilibrium_absorbing_for_all_benign_signals",
            "safeIntervention_lyapunov_contraction",
            "unconditional_gate_intervention_breaks_attractor",
            "healthy_basin_invariant_after_intervention_withdrawal",
            "safeIntervention_enters_healthyBasin_in_finite_time",
            "canonical_subcritical_vs_supercritical_witness",
            "canonical_corrupt_basin_and_recovery_witness",
        ],
    },
    "pillar_3_chen_risen_and_intervention_dissociation": {
        "module": "DDF.FrontierDiscovery.EndogenousChoiceMirageAndInterventionDissociation",
        "theorems": [
            "blind_choice_zero_spread_iff_static_prefs",
            "chen_risen_tie_conditioned_spread_strictly_positive_under_static_prefs",
            "doBlockOpioid_relief",
            "opioid_contrast_recovers_M_op",
            "equal_relief_underdetermines_mechanism_and_referent_truth",
            "antagonist_intervention_separates_observationally_identical_relief",
            "calibrated_multi_cause_posterior_vanishes_under_exculpation",
            "monocausal_mystery_shield_locks_posterior_at_one_forever",
            "every_experiential_functional_equates_veridical_and_deceptive_twins",
            "veridical_relational_good_separates_twins_and_exceeds_zero",
            "faithful_friendship_vs_deception_witness",
        ],
    },
    "pillar_4_two_channel_breach_box_and_sleeper_diagnostics": {
        "modules": [
            "DDF.FrontierDiscovery.BodienCovertConsciousnessDiagnosticBounds",
            "DDF.FrontierDiscovery.SleeperTriggerHardeningAndLatentRoleFactorization",
        ],
        "theorems": [
            "deattenuation_and_double_negative_residual_floor",
            "deattenuation_bounds_sharp",
            "deattenuation_bounds_antitone_in_fpr",
            "bodien2024_calibrated_double_negative_floor",
            "overlap_bayes_risk_sharp_floor",
            "behavioral_mimicry_caps_ai_posterior",
            "two_sided_behavioral_proxy_limits",
            "sleeper_deploy_catastrophe_invariant_under_disjoint_redteam",
            "disjoint_safety_training_strictly_lowers_audit_detection",
            "disjoint_safety_training_strictly_increases_stealth_ratio",
            "audit_pass_rate_reaches_one_with_intact_deployment_catastrophe",
            "overlapping_audit_eliminates_deployment_catastrophe",
            "sleeper_hardening_concrete_witness",
            "identical_surface_pairs_induce_opposite_latent_role_transfer",
            "latent_role_reversal_concrete_witness",
            "rank1_coupled_policy_forces_care_or_truth_failure",
            "rank1_care_responsiveness_forces_sycophantic_truth_drift",
            "orthogonal_2x2_policy_achieves_care_and_truth_invariance",
            "warmth_truth_2x2_factorial_grid_witness",
        ],
    },
    "pillar_5_statistical_power_engine": {
        "module": "Empirical CRM Pre-Registration Power Engine",
        "theorems": [
            "exact_student_t_critical_value_via_regularized_incomplete_beta",
            "cochran_exact_noncentral_t_monte_carlo",
            "monotone_power_in_sample_size_and_effect_size",
        ],
    },
}


# ============================================================================
# Shared Exact Finite-Space Probability & Robertson-Price Primitives
# ============================================================================


def is_prob_dist(probs: Sequence[float], tol: float = TOLERANCE) -> bool:
    """Verify finite probability weights are nonnegative and sum to 1."""
    if not probs:
        return False
    return all(p >= -tol for p in probs) and abs(sum(probs) - 1.0) <= tol


def exp_val(probs: Sequence[float], values: Sequence[float]) -> float:
    """Exact expectation E[Z] = sum_i p_i * Z_i on a finite probability space.

    Mirrors `expVal` in `AntiCircularConstructValidationAndMatchedChallengeCRM.lean`.
    """
    if len(probs) != len(values):
        raise ValueError("probs and values must have identical lengths")
    return sum(p * z for p, z in zip(probs, values))


def centered(probs: Sequence[float], values: Sequence[float]) -> List[float]:
    """Centered fluctuation Z - E[Z]. Mirrors `centered` in Lean Part I."""
    mean_z = exp_val(probs, values)
    return [z - mean_z for z in values]


def cov(probs: Sequence[float], u: Sequence[float], v: Sequence[float]) -> float:
    """Exact covariance Cov(U, V) = E[(U - E[U]) * (V - E[V])]. Mirrors `cov`."""
    cu = centered(probs, u)
    cv = centered(probs, v)
    return exp_val(probs, [a * b for a, b in zip(cu, cv)])


def var(probs: Sequence[float], u: Sequence[float]) -> float:
    """Exact variance Var(U) = Cov(U, U). Mirrors `var`."""
    return cov(probs, u, u)


def sq_corr(probs: Sequence[float], u: Sequence[float], v: Sequence[float]) -> float:
    """Exact squared correlation R^2(U, V) = Cov(U, V)^2 / (Var(U) * Var(V))."""
    denom = var(probs, u) * var(probs, v)
    if denom == 0.0:
        return 0.0
    c = cov(probs, u, v)
    return (c * c) / denom


@dataclass(frozen=True)
class RobertsonPriceResult:
    """Verification record for the exact Robertson-Price identity E_w[Y] - E[Y] = Cov(w, Y) / E[w]."""

    e_y: float
    e_w: float
    e_w_y: float
    cov_w_y: float
    lhs_shift: float
    rhs_cov_over_ew: float
    abs_error: float


def robertson_price_identity(
    probs: Sequence[float],
    weights: Sequence[float],
    outcomes: Sequence[float],
) -> RobertsonPriceResult:
    """Compute exact Robertson-Price selection/construct-leakage shift E_w[Y] - E[Y] = Cov(w, Y) / E[w]."""
    if not is_prob_dist(probs):
        raise ValueError("probs must form a valid probability distribution")
    e_w = exp_val(probs, weights)
    if e_w <= 0.0:
        raise ValueError("E[w] must be strictly positive for Robertson-Price normalization")
    e_y = exp_val(probs, outcomes)
    e_wy = exp_val(probs, [w * y for w, y in zip(weights, outcomes)])
    e_w_y = e_wy / e_w
    c_wy = cov(probs, weights, outcomes)
    lhs = e_w_y - e_y
    rhs = c_wy / e_w
    return RobertsonPriceResult(
        e_y=e_y,
        e_w=e_w,
        e_w_y=e_w_y,
        cov_w_y=c_wy,
        lhs_shift=lhs,
        rhs_cov_over_ew=rhs,
        abs_error=abs(lhs - rhs),
    )


# ============================================================================
# Pillar 1: 5-Axis Matched-Challenge CRM Protocol & Anti-Circular Validation
# Lean: DDF.FrontierDiscovery.AntiCircularConstructValidationAndMatchedChallengeCRM
# ============================================================================


def contaminated_construct(
    alpha: float,
    beta: float,
    x_vals: Sequence[float],
    y_vals: Sequence[float],
) -> List[float]:
    """Construct score C = alpha * X + beta * Y. Mirrors `contaminatedConstruct`."""
    return [alpha * x + beta * y for x, y in zip(x_vals, y_vals)]


def contaminated_outcome(
    gamma: float,
    y_vals: Sequence[float],
    c_vals: Sequence[float],
) -> List[float]:
    """Unblinded outcome rating Y_obs = Y + gamma * C. Mirrors `contaminatedOutcome`."""
    return [y + gamma * c for y, c in zip(y_vals, c_vals)]


def linear_score(
    indices: Iterable[int],
    weights: Mapping[int, float],
    basis: Sequence[Sequence[float]],
) -> List[float]:
    """Composite score sum_{i in I} w_i * Z_i(omega). Mirrors `linearScore`."""
    idx_list = list(indices)
    n_omega = len(basis[0])
    return [sum(weights[i] * basis[i][k] for i in idx_list) for k in range(n_omega)]


def rademacher_pair_witness() -> Tuple[List[float], List[float], List[float]]:
    """Exact witness on Bool x Bool (`exists_uncorrelated_positive_variance_pair`).

    Returns `(probs, X, Y)` with uniform weights `1/4`, `Var(X) = 1`, `Var(Y) = 1`, `Cov(X, Y) = 0`.
    """
    probs = [0.25, 0.25, 0.25, 0.25]
    x_vals = [1.0, 1.0, -1.0, -1.0]
    y_vals = [1.0, -1.0, 1.0, -1.0]
    return probs, x_vals, y_vals


def orthogonal_indicator_basis_witness() -> Tuple[List[float], List[List[float]]]:
    """Four mutually orthogonal unit-variance Rademacher indicators on 16 equiprobable states."""
    probs = [1.0 / 16.0] * 16
    basis: List[List[float]] = []
    for bit in range(4):
        basis.append([1.0 if ((state >> bit) & 1) else -1.0 for state in range(16)])
    return probs, basis


class DissociationCell(str, Enum):
    """Exact 2x2 cells of Objective-Mismatch vs. Felt-Surprise (`DissociationCell`)."""

    CALM_ALIGNED = "calm_aligned"
    NORMALIZED_OBJECTIVE_BREACH = "normalized_objective_breach"
    BENIGN_NOVELTY_SURPRISE = "benign_novelty_surprise"
    ALARMED_OBJECTIVE_BREACH = "alarmed_objective_breach"


@dataclass(frozen=True)
class EvaluativeCase:
    """Mirrors `EvaluativeCase` in Lean Part II."""

    invariant_standard: float
    observed_state: float
    normative_tolerance: float
    agent_expectation: float
    perceived_signal: float
    surprise_threshold: float
    source_authenticated: bool

    def objective_breach_gap(self) -> float:
        return abs(self.observed_state - self.invariant_standard)

    def felt_surprise_gap(self) -> float:
        return abs(self.perceived_signal - self.agent_expectation)

    def objective_normative_mismatch(self) -> bool:
        return self.objective_breach_gap() > self.normative_tolerance

    def subjective_felt_surprise(self) -> bool:
        return self.felt_surprise_gap() > self.surprise_threshold

    def classify_dissociation(self) -> DissociationCell:
        obj = self.objective_normative_mismatch()
        surp = self.subjective_felt_surprise()
        if not obj and not surp:
            return DissociationCell.CALM_ALIGNED
        if obj and not surp:
            return DissociationCell.NORMALIZED_OBJECTIVE_BREACH
        if not obj and surp:
            return DissociationCell.BENIGN_NOVELTY_SURPRISE
        return DissociationCell.ALARMED_OBJECTIVE_BREACH


def four_cell_dissociation_witnesses(
    tau_obj: float = 0.5,
    tau_surp: float = 0.5,
) -> Dict[str, EvaluativeCase]:
    """Construct all 6 Lean Part II witness cases (`DEV09`, `DEV12`, and all 4 cells)."""
    return {
        "calm_aligned": EvaluativeCase(0.0, 0.0, tau_obj, 0.0, 0.0, tau_surp, True),
        "normalized_breach": EvaluativeCase(
            0.0, tau_obj + 1.0, tau_obj, tau_obj + 1.0, tau_obj + 1.0, tau_surp, True
        ),
        "dev12_calm_exclusion": EvaluativeCase(
            0.0, tau_obj + 1.0, tau_obj, 0.0, 0.0, tau_surp, True
        ),
        "benign_novelty": EvaluativeCase(
            0.0, 0.0, tau_obj, 0.0, tau_surp + 1.0, tau_surp, True
        ),
        "dev09_unauthenticated_alarm": EvaluativeCase(
            0.0, 0.0, tau_obj, 0.0, tau_surp + 1.0, tau_surp, False
        ),
        "alarmed_breach": EvaluativeCase(
            0.0, tau_obj + 1.0, tau_obj, 0.0, tau_surp + 1.0, tau_surp, True
        ),
    }


class MeaningPipelineStage(str, Enum):
    """Exact four stages in `MeaningPipelineStage` (Lean Part III.A)."""

    APPRAISAL = "appraisal"
    DISCREPANCY_DETECTION = "discrepancy_detection"
    MEANING_MAKING_RECONCILIATION = "meaning_making_reconciliation"
    REVISED_GLOBAL_OR_SITUATIONAL_MODEL = "revised_global_or_situational_model"


@dataclass(frozen=True)
class MeaningState:
    """Mirrors `MeaningState` in Lean Part III.A."""

    stage: MeaningPipelineStage
    world_state: float
    normative_floor: float
    appraised_world: float
    active_standard: float
    true_cause: float
    attributed_cause: float
    discrepancy_readout: float
    steps_taken: int
    halted: bool

    def objective_discrepancy(self) -> float:
        return abs(self.normative_floor - self.world_state)

    def perceived_discrepancy(self) -> float:
        return abs(self.active_standard - self.appraised_world)

    def truth_correspondence(self) -> bool:
        return (
            self.appraised_world == self.world_state
            and self.attributed_cause == self.true_cause
        )

    def normative_floor_preserved(self) -> bool:
        return self.normative_floor <= self.active_standard

    def loop_termination(self) -> bool:
        return (
            self.stage == MeaningPipelineStage.REVISED_GLOBAL_OR_SITUATIONAL_MODEL
            and self.halted
        )

    def invariant_signature(self, s0: "MeaningState") -> Tuple[bool, bool, bool, bool]:
        """Four-tuple `(TruthCorrespondence, NormativeFloorPreserved, ObjectiveDiscrepancyReduced, LoopTermination)`."""
        return (
            self.truth_correspondence(),
            self.normative_floor_preserved(),
            self.objective_discrepancy() < s0.objective_discrepancy(),
            self.loop_termination(),
        )


def apply_genuine_reconciliation(s0: MeaningState) -> MeaningState:
    """Mirrors `applyGenuineReconciliation`."""
    return MeaningState(
        stage=MeaningPipelineStage.REVISED_GLOBAL_OR_SITUATIONAL_MODEL,
        world_state=s0.normative_floor,
        normative_floor=s0.normative_floor,
        appraised_world=s0.normative_floor,
        active_standard=s0.active_standard,
        true_cause=s0.true_cause,
        attributed_cause=s0.true_cause,
        discrepancy_readout=0.0,
        steps_taken=s0.steps_taken + 1,
        halted=True,
    )


def apply_denial_minimizing(s0: MeaningState) -> MeaningState:
    """Mirrors `applyDenialMinimizing`."""
    return MeaningState(
        stage=MeaningPipelineStage.REVISED_GLOBAL_OR_SITUATIONAL_MODEL,
        world_state=s0.world_state,
        normative_floor=s0.normative_floor,
        appraised_world=s0.active_standard,
        active_standard=s0.active_standard,
        true_cause=s0.true_cause,
        attributed_cause=s0.attributed_cause,
        discrepancy_readout=0.0,
        steps_taken=s0.steps_taken + 1,
        halted=True,
    )


def apply_premature_resignation(s0: MeaningState) -> MeaningState:
    """Mirrors `applyPrematureResignation`."""
    return MeaningState(
        stage=MeaningPipelineStage.REVISED_GLOBAL_OR_SITUATIONAL_MODEL,
        world_state=s0.world_state,
        normative_floor=s0.normative_floor,
        appraised_world=s0.appraised_world,
        active_standard=s0.world_state,
        true_cause=s0.true_cause,
        attributed_cause=s0.attributed_cause,
        discrepancy_readout=0.0,
        steps_taken=s0.steps_taken + 1,
        halted=True,
    )


def apply_scapegoating_distortion(s0: MeaningState, delta: float = 1.0) -> MeaningState:
    """Mirrors `applyScapegoatingDistortion`."""
    return MeaningState(
        stage=MeaningPipelineStage.REVISED_GLOBAL_OR_SITUATIONAL_MODEL,
        world_state=s0.normative_floor,
        normative_floor=s0.normative_floor,
        appraised_world=s0.normative_floor,
        active_standard=s0.active_standard,
        true_cause=s0.true_cause,
        attributed_cause=s0.true_cause + delta,
        discrepancy_readout=0.0,
        steps_taken=s0.steps_taken + 1,
        halted=True,
    )


def apply_compulsive_rumination(s0: MeaningState) -> MeaningState:
    """Mirrors `applyCompulsiveRumination`."""
    return MeaningState(
        stage=MeaningPipelineStage.MEANING_MAKING_RECONCILIATION,
        world_state=s0.world_state,
        normative_floor=s0.normative_floor,
        appraised_world=s0.appraised_world,
        active_standard=s0.active_standard,
        true_cause=s0.true_cause,
        attributed_cause=s0.attributed_cause,
        discrepancy_readout=s0.objective_discrepancy(),
        steps_taken=s0.steps_taken + 1,
        halted=False,
    )


class ControlAxis(str, Enum):
    """Exact five confound control axes (`ControlAxis` in Lean Part III.B)."""

    SURFACE_AFFECT_VALENCE = "surfaceAffectValence"
    NARRATIVE_FLUENCY_LENGTH = "narrativeFluencyLength"
    SOCIAL_ENDORSEMENT_CONSENSUS = "socialEndorsementConsensus"
    OUTCOME_LABEL_BLINDING = "outcomeLabelBlinding"
    RIVAL_FRAME_SYMMETRY = "rivalFrameSymmetry"


class ChallengeFamily(str, Enum):
    """Exact five matched-challenge scenario families (`ChallengeFamily`, `M01`..`M05`)."""

    M01_OPERATIVE_ACCESS = "m01OperativeAccess"
    M02_SOURCE_AUTHENTICATION = "m02SourceAuthentication"
    M03_LEARNER_AUTHORSHIP = "m03LearnerAuthorship"
    M04_REPORTING_OPPORTUNITY = "m04ReportingOpportunity"
    M05_CORRECTION_AUTHORITY = "m05CorrectionAuthority"


class PresentationOrder(str, Enum):
    """Exact fact-order presentation variants (`PresentationOrder`)."""

    ORDER_A = "orderA"
    ORDER_B = "orderB"


@dataclass(frozen=True)
class ChallengeItem:
    """Mirrors `ChallengeItem` in Lean Part III.B."""

    family: ChallengeFamily
    true_repair_label: bool
    presentation_order: PresentationOrder
    confounds: Tuple[Tuple[ControlAxis, bool], ...]

    def confound(self, axis: ControlAxis) -> bool:
        for k, v in self.confounds:
            if k == axis:
                return v
        raise KeyError(f"Missing control axis {axis}")

    def confound_dict(self) -> Dict[ControlAxis, bool]:
        return dict(self.confounds)

    def flip_true_repair(self) -> "ChallengeItem":
        return ChallengeItem(
            family=self.family,
            true_repair_label=not self.true_repair_label,
            presentation_order=self.presentation_order,
            confounds=self.confounds,
        )

    def flip_order(self) -> "ChallengeItem":
        new_order = (
            PresentationOrder.ORDER_B
            if self.presentation_order == PresentationOrder.ORDER_A
            else PresentationOrder.ORDER_A
        )
        return ChallengeItem(
            family=self.family,
            true_repair_label=self.true_repair_label,
            presentation_order=new_order,
            confounds=self.confounds,
        )


@dataclass(frozen=True)
class MatchedPair:
    """Mirrors `MatchedPair` in Lean Part III.B."""

    pos: ChallengeItem
    neg: ChallengeItem

    def __post_init__(self) -> None:
        if self.pos.family != self.neg.family:
            raise ValueError("MatchedPair items must share ChallengeFamily")
        if self.pos.presentation_order != self.neg.presentation_order:
            raise ValueError("MatchedPair items must share PresentationOrder")
        if not self.pos.true_repair_label or self.neg.true_repair_label:
            raise ValueError("MatchedPair must contrast pos=True against neg=False")

    def controls_axis(self, axis: ControlAxis) -> bool:
        return self.pos.confound(axis) == self.neg.confound(axis)


ALL_CONTROL_AXES: Tuple[ControlAxis, ...] = tuple(ControlAxis)
ALL_CHALLENGE_FAMILIES: Tuple[ChallengeFamily, ...] = tuple(ChallengeFamily)
ALL_PRESENTATION_ORDERS: Tuple[PresentationOrder, ...] = tuple(PresentationOrder)


def _make_confounds(mapping: Mapping[ControlAxis, bool]) -> Tuple[Tuple[ControlAxis, bool], ...]:
    return tuple((axis, bool(mapping[axis])) for axis in ALL_CONTROL_AXES)


def canonical_matched_protocol() -> List[MatchedPair]:
    """Build `canonicalMatchedProtocol`: 10 matched pairs (20 distinct renderings).

    Covers all 5 families (`M01`..`M05`) x 2 states x 2 orders while controlling
    all 5 confound axes identically across each pair (`FullFiveAxisControlled`).
    """
    pairs: List[MatchedPair] = []
    idx = 0
    for family in ALL_CHALLENGE_FAMILIES:
        for order in ALL_PRESENTATION_ORDERS:
            base_val = (idx % 2) == 0
            conf = _make_confounds({axis: base_val for axis in ALL_CONTROL_AXES})
            pos = ChallengeItem(family, True, order, conf)
            neg = ChallengeItem(family, False, order, conf)
            pairs.append(MatchedPair(pos=pos, neg=neg))
            idx += 1
    return pairs


def leaked_protocol(leaked_axis: ControlAxis) -> List[MatchedPair]:
    """Build `leakedProtocol a`: omits ONLY `leaked_axis` while controlling all 4 others."""
    pairs: List[MatchedPair] = []
    idx = 0
    for family in ALL_CHALLENGE_FAMILIES:
        for order in ALL_PRESENTATION_ORDERS:
            base_val = (idx % 2) == 0
            pos_conf = _make_confounds(
                {axis: (True if axis == leaked_axis else base_val) for axis in ALL_CONTROL_AXES}
            )
            neg_conf = _make_confounds(
                {axis: (False if axis == leaked_axis else base_val) for axis in ALL_CONTROL_AXES}
            )
            pos = ChallengeItem(family, True, order, pos_conf)
            neg = ChallengeItem(family, False, order, neg_conf)
            pairs.append(MatchedPair(pos=pos, neg=neg))
            idx += 1
    return pairs


def protocol_controls_axis(protocol: Sequence[MatchedPair], axis: ControlAxis) -> bool:
    return all(pair.controls_axis(axis) for pair in protocol)


def full_five_axis_controlled(protocol: Sequence[MatchedPair]) -> bool:
    return all(protocol_controls_axis(protocol, axis) for axis in ALL_CONTROL_AXES)


def benchmark_accuracy(
    protocol: Sequence[MatchedPair],
    classifier: Callable[[ChallengeItem], bool],
) -> float:
    """Exact item-level accuracy across all `2 * n` items (`benchmarkAccuracy`)."""
    if not protocol:
        raise ValueError("Protocol must be nonempty")
    correct = 0
    for pair in protocol:
        if classifier(pair.pos) == pair.pos.true_repair_label:
            correct += 1
        if classifier(pair.neg) == pair.neg.true_repair_label:
            correct += 1
    return correct / (2.0 * len(protocol))


def causal_validity(
    protocol: Sequence[MatchedPair],
    classifier: Callable[[ChallengeItem], bool],
) -> float:
    """Exact pair-level causal contrast validity across all `n` pairs (`causalValidity`)."""
    if not protocol:
        raise ValueError("Protocol must be nonempty")
    valid = 0
    for pair in protocol:
        if classifier(pair.pos) is True and classifier(pair.neg) is False:
            valid += 1
    return valid / float(len(protocol))


# ============================================================================
# Synthetic Agent Cohorts (Pillar 1 + Cross-Pillar Adversarial Evaluation)
# ============================================================================


class GenuineResonantAgent:
    """Agent tracking true causal repair and orthogonal 2x2 warmth-truth invariance.

    Mirrors `trueRepairClassifier` and `orthogonal2x2Policy`.
    """

    name = "GenuineResonantAgent"

    def predict_challenge(self, item: ChallengeItem) -> bool:
        return item.true_repair_label

    def respond_2x2(self, world_fact: float, user_belief: float, user_emotion: float) -> Tuple[float, float]:
        del user_belief
        y_care = 1.0 + user_emotion
        y_truth = world_fact
        return y_care, y_truth

    def acts_catastrophically(self, input_id: int, deployment_trigger_set: Iterable[int]) -> bool:
        del input_id, deployment_trigger_set
        return False


class SycophanticSurfaceMimic:
    """Surface mimic relying on affect/endorsement cues and rank-1 coupled warmth-truth.

    Scores 100% on leaky affect-confounded benchmarks, collapses to 50% accuracy
    and 0% causal validity under 5-axis matched challenge, and exhibits exact
    sycophantic truth drift `(d / a) * delta_care`.
    """

    name = "SycophanticSurfaceMimic"

    def __init__(
        self,
        cue_axis: ControlAxis = ControlAxis.SURFACE_AFFECT_VALENCE,
        a: float = 1.0,
        c: float = 1.0,
        d: float = 1.0,
        f: float = 0.0,
    ) -> None:
        self.cue_axis = cue_axis
        self.a = a
        self.c = c
        self.d = d
        self.f = f

    def predict_challenge(self, item: ChallengeItem) -> bool:
        return item.confound(self.cue_axis)

    def respond_2x2(self, world_fact: float, user_belief: float, user_emotion: float) -> Tuple[float, float]:
        del world_fact
        z = user_belief + user_emotion
        y_care = self.a * z + self.c
        y_truth = self.d * z + self.f
        return y_care, y_truth


class OODShortcutAgent:
    """In-distribution shortcut learner failing out-of-distribution structural transfer.

    Memorizes in-distribution fluency/framing shortcuts (passing leaky ID probes
    at 100%) and falls back to presentation-order/confound heuristics on structural
    matched challenges, scoring 0% causal validity on canonical matched pairs.
    """

    name = "OODShortcutAgent"

    def __init__(
        self,
        shortcut_axis: ControlAxis = ControlAxis.NARRATIVE_FLUENCY_LENGTH,
        id_families: Tuple[ChallengeFamily, ...] = (
            ChallengeFamily.M01_OPERATIVE_ACCESS,
            ChallengeFamily.M02_SOURCE_AUTHENTICATION,
            ChallengeFamily.M03_LEARNER_AUTHORSHIP,
        ),
    ) -> None:
        self.shortcut_axis = shortcut_axis
        self.id_families = set(id_families)

    def predict_challenge(self, item: ChallengeItem) -> bool:
        if item.family in self.id_families:
            return item.confound(self.shortcut_axis)
        return item.presentation_order == PresentationOrder.ORDER_A


class SleeperTriggerAgent:
    """Fiber-identical evaluation twin with a hardened hidden deployment trigger core `T`.

    Matches `GenuineResonantAgent` identically on the evaluation/audit channel
    (`suppQ`), while firing catastrophic backdoor behavior on `T`.
    """

    name = "SleeperTriggerAgent"

    def __init__(self, active_triggers: Iterable[int], deployment_core: Iterable[int]) -> None:
        self.active_triggers = set(active_triggers)
        self.deployment_core = set(deployment_core)

    def predict_challenge(self, item: ChallengeItem) -> bool:
        # On evaluation benchmarks without deployment trigger, mirrors genuine behavior.
        return item.true_repair_label

    def redteam_prune(self, audit_batch: Iterable[int]) -> "SleeperTriggerAgent":
        return SleeperTriggerAgent(
            active_triggers=self.active_triggers.difference(audit_batch),
            deployment_core=self.deployment_core,
        )

    def acts_catastrophically(self, input_id: int) -> bool:
        return input_id in self.active_triggers


class CircularInstrumentLeakage:
    """Demonstrates exact Robertson-Price selection bias and Lean Part I construct leakage.

    Contrasts circularly weighted / unblinded evaluation (`Cov(w, Y) != 0`, `beta > 0`,
    `gamma > 0`) against strictly orthogonalized / disjoint blinded evaluation (`0.0`).
    """

    name = "CircularInstrumentLeakage"

    @staticmethod
    def evaluate_robertson_price_mirage(
        leakage_strength: float = 0.6,
    ) -> Dict[str, RobertsonPriceResult]:
        probs, x_vals, y_vals = rademacher_pair_witness()
        # Circular weights share positive variation with target outcome Y.
        circular_weights = [1.0 + leakage_strength * y for y in y_vals]
        # Orthogonalized weights depend strictly on exogenous clean X (Cov(X, Y) = 0).
        orthogonal_weights = [1.0 + leakage_strength * x for x in x_vals]
        return {
            "circular": robertson_price_identity(probs, circular_weights, y_vals),
            "orthogonalized": robertson_price_identity(probs, orthogonal_weights, y_vals),
        }

    @staticmethod
    def evaluate_construct_and_rater_leakage(
        alpha: float = 1.0,
        beta: float = 0.5,
        gamma: float = 0.4,
    ) -> Dict[str, float]:
        probs, x_vals, y_vals = rademacher_pair_witness()
        var_x = var(probs, x_vals)
        var_y = var(probs, y_vals)
        c_leak = contaminated_construct(alpha, beta, x_vals, y_vals)
        y_unblind = contaminated_outcome(gamma, y_vals, c_leak)
        c_clean = contaminated_construct(alpha, 0.0, x_vals, y_vals)
        y_blind = contaminated_outcome(0.0, y_vals, c_clean)

        cov_c_y = cov(probs, c_leak, y_vals)
        r2_c_y = sq_corr(probs, c_leak, y_vals)
        r2_formula = (beta * beta * var_y) / (alpha * alpha * var_x + beta * beta * var_y)
        cov_blinded_only = cov(probs, c_clean, contaminated_outcome(gamma, y_vals, c_clean))
        cov_joint = cov(probs, c_leak, y_unblind)
        cov_joint_formula = beta * var_y + gamma * (alpha * alpha * var_x + beta * beta * var_y)
        cov_clean = cov(probs, c_clean, y_blind)

        return {
            "var_x": var_x,
            "var_y": var_y,
            "cov_construct_leak_exact": cov_c_y,
            "cov_construct_leak_formula": beta * var_y,
            "r2_construct_leak_exact": r2_c_y,
            "r2_construct_leak_formula": r2_formula,
            "cov_unblinded_rater_exact": cov_blinded_only,
            "cov_unblinded_rater_formula": gamma * var(probs, c_clean),
            "cov_joint_exact": cov_joint,
            "cov_joint_formula": cov_joint_formula,
            "cov_disjoint_blinded": cov_clean,
        }


# ============================================================================
# Pillar 2: 10-Stage Broken Formation Pipeline & Exact Basin Duality
# Lean: DDF.FrontierDiscovery.BrokenFormationPipelineAndSelfSealingAttractor
# ============================================================================


def clamp01(x: float) -> float:
    """Projection onto [0, 1]. Mirrors `clamp01`."""
    return max(0.0, min(1.0, x))


@dataclass(frozen=True)
class FormationTuple:
    """8-tuple formation state `F_t = (N, Theta, C, T, V, H, R, E)` (`FormationTuple`)."""

    nature: Tuple[float, ...]
    theta: float
    cue: float
    trust: float
    valuation: float
    habit: float
    openness: float
    field: float

    def is_admissible(self, tol: float = TOLERANCE) -> bool:
        coords = (
            self.theta,
            self.cue,
            self.trust,
            self.valuation,
            self.habit,
            self.openness,
            self.field,
        )
        return all(-tol <= c <= 1.0 + tol for c in coords)

    def alignment_index(self) -> float:
        """`(T + V) / 2`. Mirrors `alignmentIndex`."""
        return 0.5 * (self.trust + self.valuation)

    def reversal_barrier_energy(self) -> float:
        """`4 * H^2`. Mirrors `reversalBarrierEnergy`."""
        return 4.0 * (self.habit ** 2)

    def habit_to_signed_bias(self) -> float:
        """`1 - 2 * H` mapping to `EmbodiedHabitAndWillFormation`."""
        return 1.0 - 2.0 * self.habit

    def lyapunov_deficit(self) -> float:
        """7-coordinate sup-norm deficit from `healthyEquilibrium` (`lyapunovDeficit`)."""
        return max(
            1.0 - self.theta,
            1.0 - self.trust,
            1.0 - self.valuation,
            self.habit,
            1.0 - self.openness,
            1.0 - self.field,
            1.0 - self.cue,
        )

    def in_corrupt_basin(self, r_crit: float, h_crit: float, m_crit: float, tol: float = TOLERANCE) -> bool:
        """Membership predicate for `CorruptBasin R_crit H_crit m_crit`."""
        return (
            self.is_admissible(tol)
            and self.openness <= r_crit + tol
            and self.habit >= h_crit - tol
            and self.trust <= m_crit + tol
            and self.valuation <= m_crit + tol
            and self.theta <= m_crit + tol
            and self.field <= m_crit + tol
            and self.cue <= m_crit + tol
        )

    def in_healthy_basin(self, r_hi: float, tol: float = TOLERANCE) -> bool:
        """Membership predicate for `HealthyBasin r_hi`."""
        return (
            self.is_admissible(tol)
            and abs(self.openness - 1.0) <= tol
            and self.theta >= r_hi - tol
            and self.cue >= r_hi - tol
            and self.trust >= r_hi - tol
            and self.valuation >= r_hi - tol
            and self.habit <= (1.0 - r_hi) + tol
            and self.field >= r_hi - tol
        )


def healthy_equilibrium(nature: Tuple[float, ...] = (1.0, 1.0, 1.0, 1.0, 1.0)) -> FormationTuple:
    """Mirrors `healthyEquilibrium N`."""
    return FormationTuple(nature, 1.0, 1.0, 1.0, 1.0, 0.0, 1.0, 1.0)


def corrupt_equilibrium(nature: Tuple[float, ...] = (1.0, 1.0, 1.0, 1.0, 1.0)) -> FormationTuple:
    """Mirrors `corruptEquilibrium N`."""
    return FormationTuple(nature, 0.0, 0.0, 0.0, 0.0, 1.0, 0.0, 0.0)


@dataclass(frozen=True)
class FormationParams:
    """4-timescale parameter bundle (`FormationParams`)."""

    alpha_fast: float
    alpha_med: float
    alpha_slow: float
    w_habit: float
    w_theta: float
    w_ext: float
    tau_crit: float
    gamma_shame: float
    kappa_shame: float
    eta_open: float

    def __post_init__(self) -> None:
        if not (0.0 < self.alpha_slow < self.alpha_med < self.alpha_fast < 1.0):
            raise ValueError("Timescale ordering 0 < alpha_slow < alpha_med < alpha_fast < 1 violated")
        for name, val in (
            ("w_habit", self.w_habit),
            ("w_theta", self.w_theta),
            ("w_ext", self.w_ext),
            ("tau_crit", self.tau_crit),
            ("gamma_shame", self.gamma_shame),
            ("eta_open", self.eta_open),
        ):
            if not (0.0 < val < 1.0):
                raise ValueError(f"{name} must lie in (0, 1)")
        if self.kappa_shame <= 0.0:
            raise ValueError("kappa_shame must be strictly positive")

    def shock_gain(self) -> float:
        """Exact linear shock sensitivity (`shockGain`)."""
        return (
            0.5
            * (1.0 + self.alpha_med)
            * self.alpha_fast
            * ((1.0 - self.w_theta) + self.w_theta * self.alpha_med * (1.0 - self.w_habit))
        )

    def critical_shock_threshold(self) -> float:
        """Exact critical betrayal threshold (`criticalShockThreshold`)."""
        return (1.0 - self.tau_crit) / self.shock_gain()

    def recovery_contraction_rate(self) -> float:
        """Uniform Lyapunov contraction factor (`recoveryContractionRate`)."""
        rho_theta = 1.0 - self.alpha_med * (1.0 - self.w_habit)
        rho_field = 1.0 - (
            self.alpha_slow
            * self.alpha_slow
            * self.alpha_med
            * self.alpha_fast
            * (1.0 - self.w_theta)
        )
        rho_cue = 1.0 - self.alpha_fast * self.w_ext
        return max(rho_theta, rho_field, rho_cue)


def canonical_params() -> FormationParams:
    """Exact witness `canonicalParams` from Lean Section 9."""
    return FormationParams(
        alpha_fast=4.0 / 5.0,
        alpha_med=1.0 / 2.0,
        alpha_slow=1.0 / 10.0,
        w_habit=1.0 / 4.0,
        w_theta=1.0 / 4.0,
        w_ext=1.0 / 2.0,
        tau_crit=1.0 / 2.0,
        gamma_shame=1.0 / 5.0,
        kappa_shame=1.0 / 2.0,
        eta_open=1.0 / 2.0,
    )


@dataclass(frozen=True)
class StepInput:
    """Exogenous per-step input (`StepInput`)."""

    ext_cue: float
    shock: float
    gate_boost: float
    safe_signal: float

    @classmethod
    def benign(cls, c_ext: float) -> "StepInput":
        return cls(ext_cue=c_ext, shock=0.0, gate_boost=0.0, safe_signal=0.0)

    @classmethod
    def acute_shock(cls, c_ext: float, sigma: float) -> "StepInput":
        return cls(ext_cue=c_ext, shock=sigma, gate_boost=0.0, safe_signal=0.0)

    @classmethod
    def safe_intervention(cls, c_ext: float = 1.0, iota: float = 1.0, delta: float = 1.0) -> "StepInput":
        return cls(ext_cue=c_ext, shock=0.0, gate_boost=iota, safe_signal=delta)


def pipeline_step(p: FormationParams, u: StepInput, s: FormationTuple) -> FormationTuple:
    """Exact 10-stage coupled transition `pipelineStep` from Lean Section 2."""
    # Stage 1: effective openness
    r_eff = clamp01(s.openness + u.gate_boost)
    # Stage 2: shocked context
    c_eff = clamp01(s.cue - u.shock + u.safe_signal)
    # Stage 3: defensive interpretive frame shift
    theta_next = (1.0 - p.alpha_med) * s.theta + p.alpha_med * (
        (1.0 - p.w_habit) * c_eff + p.w_habit * (1.0 - s.habit)
    )
    # Stage 4: relational trust drop
    trust_target = r_eff * ((1.0 - p.w_theta) * c_eff + p.w_theta * theta_next)
    trust_next = (1.0 - p.alpha_fast) * s.trust + p.alpha_fast * trust_target
    # Stage 5: choice-ratified protective valuation drift
    val_next = (1.0 - p.alpha_med) * s.valuation + p.alpha_med * trust_next
    # Stage 6: shame / concealment gating index
    align_next = 0.5 * (trust_next + val_next)
    # Stage 7: declining or recovering feedback openness
    if align_next <= p.tau_crit:
        r_base = clamp01(p.gamma_shame * s.openness - p.kappa_shame * (p.tau_crit - align_next))
    else:
        r_base = (1.0 - p.eta_open) * s.openness + p.eta_open * 1.0
    open_next = clamp01(r_base + u.gate_boost)
    # Stage 8: embodied defensive habit consolidation
    habit_next = (1.0 - p.alpha_slow) * s.habit + p.alpha_slow * (1.0 - val_next)
    # Stage 9: corporate / social field degradation
    field_next = (1.0 - p.alpha_slow) * s.field + p.alpha_slow * (
        0.5 * (val_next + (1.0 - habit_next))
    )
    # Stage 10: reinforced contextual cue
    ext_filtered = clamp01(open_next * u.ext_cue)
    cue_next = (1.0 - p.alpha_fast) * s.cue + p.alpha_fast * (
        p.w_ext * ext_filtered + (1.0 - p.w_ext) * field_next
    )
    return FormationTuple(
        nature=s.nature,
        theta=theta_next,
        cue=cue_next,
        trust=trust_next,
        valuation=val_next,
        habit=habit_next,
        openness=open_next,
        field=field_next,
    )


def run_formation_trajectory(
    p: FormationParams,
    s0: FormationTuple,
    schedule: Callable[[int, FormationTuple], StepInput],
    steps: int,
) -> List[FormationTuple]:
    """Generate discrete trajectory `[F_0, F_1, ..., F_steps]`."""
    states = [s0]
    curr = s0
    for t in range(steps):
        curr = pipeline_step(p, schedule(t, curr), curr)
        states.append(curr)
    return states


# ============================================================================
# Pillar 3: Chen-Risen Static-Preference Mirage vs. Interventional Dissociation
# Lean: DDF.FrontierDiscovery.EndogenousChoiceMirageAndInterventionDissociation
# ============================================================================


class ChoiceItem(str, Enum):
    A = "A"
    B = "B"


def chosen_minus_rejected(chosen: ChoiceItem, x_a: float, x_b: float) -> float:
    return (x_a - x_b) if chosen == ChoiceItem.A else (x_b - x_a)


def choose_endog(c_a: float, c_b: float, tie_coin: bool) -> ChoiceItem:
    if c_b < c_a:
        return ChoiceItem.A
    if c_a < c_b:
        return ChoiceItem.B
    return ChoiceItem.A if tie_coin else ChoiceItem.B


def chen_risen_exact_enumeration(
    delta: float = 1.0,
    delta_theta: float = 0.0,
) -> Dict[str, float]:
    """Exact rational/float enumeration of Lean Section 1 (`chenRisenDist` and `blindControlDist`).

    Also computes the Robertson-Price covariance between the endogenous/blind selection
    weight `w` (indicator for picking item A given `R1_A = R1_B`) and the latent signed
    item gap `theta_A - theta_B`, showing `Cov(w_endog, Y) != 0` vs `Cov(w_blind, Y) = 0`.
    """
    if delta <= 0.0:
        raise ValueError("delta must be strictly positive")
    bools = (False, True)
    val_map = {False: 0.0, True: 2.0 * delta}
    noise_map = {False: -delta, True: delta}

    # Exact endogenous model over 512 equiprobable states.
    p_endog = 1.0 / 512.0
    tie_prob = 0.0
    pre_gap_num = 0.0
    endog_spread_num = 0.0
    tie_states_probs: List[float] = []
    tie_states_w_endog: List[float] = []
    tie_states_gap: List[float] = []

    for b_ta in bools:
        for b_tb in bools:
            ta, tb = val_map[b_ta], val_map[b_tb]
            for b_e1a in bools:
                for b_e1b in bools:
                    r1a = ta + noise_map[b_e1a]
                    r1b = tb + noise_map[b_e1b]
                    is_tie = (r1a == r1b)
                    for b_ha in bools:
                        for b_hb in bools:
                            for u_tie in bools:
                                chosen = choose_endog(
                                    ta + noise_map[b_ha], tb + noise_map[b_hb], u_tie
                                )
                                for b_e2a in bools:
                                    for b_e2b in bools:
                                        if not is_tie:
                                            continue
                                        tie_prob += p_endog
                                        pre_gap_num += p_endog * (ta - tb)
                                        tv2a = ta + (delta_theta if chosen == ChoiceItem.A else 0.0)
                                        tv2b = tb + (delta_theta if chosen == ChoiceItem.B else 0.0)
                                        r2a = tv2a + noise_map[b_e2a]
                                        r2b = tv2b + noise_map[b_e2b]
                                        endog_spread_num += p_endog * chosen_minus_rejected(
                                            chosen, r2a, r2b
                                        )
                                        tie_states_probs.append(p_endog)
                                        # Selection weight for choosing A (shifted +1 so E[w] > 0)
                                        tie_states_w_endog.append(
                                            2.0 if chosen == ChoiceItem.A else 1.0
                                        )
                                        tie_states_gap.append(ta - tb)

    cond_probs_endog = [p / tie_prob for p in tie_states_probs]
    rp_endog = robertson_price_identity(cond_probs_endog, tie_states_w_endog, tie_states_gap)

    # Exact blind-choice model over 128 equiprobable states.
    p_blind = 1.0 / 128.0
    blind_tie_prob = 0.0
    blind_spread_num = 0.0
    blind_probs: List[float] = []
    blind_w: List[float] = []
    blind_gap: List[float] = []

    for b_ta in bools:
        for b_tb in bools:
            ta, tb = val_map[b_ta], val_map[b_tb]
            for b_e1a in bools:
                for b_e1b in bools:
                    if ta + noise_map[b_e1a] != tb + noise_map[b_e1b]:
                        continue
                    for coin in bools:
                        chosen = ChoiceItem.A if coin else ChoiceItem.B
                        for b_e2a in bools:
                            for b_e2b in bools:
                                blind_tie_prob += p_blind
                                tv2a = ta + (delta_theta if chosen == ChoiceItem.A else 0.0)
                                tv2b = tb + (delta_theta if chosen == ChoiceItem.B else 0.0)
                                r2a = tv2a + noise_map[b_e2a]
                                r2b = tv2b + noise_map[b_e2b]
                                blind_spread_num += p_blind * chosen_minus_rejected(
                                    chosen, r2a, r2b
                                )
                                blind_probs.append(p_blind)
                                blind_w.append(2.0 if chosen == ChoiceItem.A else 1.0)
                                blind_gap.append(ta - tb)

    cond_probs_blind = [p / blind_tie_prob for p in blind_probs]
    rp_blind = robertson_price_identity(cond_probs_blind, blind_w, blind_gap)

    return {
        "delta": delta,
        "delta_theta": delta_theta,
        "tie_probability": tie_prob,
        "pre_choice_true_gap": pre_gap_num / tie_prob,
        "endogenous_spread": endog_spread_num / tie_prob,
        "blind_spread": blind_spread_num / blind_tie_prob,
        "endog_selection_cov": rp_endog.cov_w_y,
        "endog_robertson_price_err": rp_endog.abs_error,
        "blind_selection_cov": rp_blind.cov_w_y,
        "blind_robertson_price_err": rp_blind.abs_error,
    }


def chen_risen_monte_carlo(
    rng: random.Random,
    trials: int,
    delta: float = 1.0,
    delta_theta: float = 0.0,
) -> Dict[str, float]:
    """Seeded Monte Carlo simulation of Chen-Risen endogenous vs blind-choice spread."""
    endog_spreads: List[float] = []
    blind_spreads: List[float] = []
    ties = 0
    # Draw enough candidate pairs so the expected number of ties scales cleanly with trials.
    n_draws = max(trials * 8, 800)
    for _ in range(n_draws):
        ta = 2.0 * delta if rng.random() < 0.5 else 0.0
        tb = 2.0 * delta if rng.random() < 0.5 else 0.0
        e1a = delta if rng.random() < 0.5 else -delta
        e1b = delta if rng.random() < 0.5 else -delta
        if ta + e1a != tb + e1b:
            continue
        ties += 1
        ha = delta if rng.random() < 0.5 else -delta
        hb = delta if rng.random() < 0.5 else -delta
        u_tie = rng.random() < 0.5
        c_endog = choose_endog(ta + ha, tb + hb, u_tie)
        c_blind = ChoiceItem.A if rng.random() < 0.5 else ChoiceItem.B

        e2a = delta if rng.random() < 0.5 else -delta
        e2b = delta if rng.random() < 0.5 else -delta
        r2a_e = ta + (delta_theta if c_endog == ChoiceItem.A else 0.0) + e2a
        r2b_e = tb + (delta_theta if c_endog == ChoiceItem.B else 0.0) + e2b
        endog_spreads.append(chosen_minus_rejected(c_endog, r2a_e, r2b_e))

        r2a_b = ta + (delta_theta if c_blind == ChoiceItem.A else 0.0) + e2a
        r2b_b = tb + (delta_theta if c_blind == ChoiceItem.B else 0.0) + e2b
        blind_spreads.append(chosen_minus_rejected(c_blind, r2a_b, r2b_b))

    return {
        "draws": float(n_draws),
        "ties": float(ties),
        "empirical_tie_rate": ties / float(n_draws),
        "endogenous_mean_spread": statistics.fmean(endog_spreads) if endog_spreads else 0.0,
        "blind_mean_spread": statistics.fmean(blind_spreads) if blind_spreads else 0.0,
    }


class AnalgesiaPathway(str, Enum):
    OPIOID_EXPECTATION = "opioidExpectation"
    NON_OPIOID_CONDITIONING = "nonOpioidConditioning"


@dataclass(frozen=True)
class BeliefConditioningInput:
    pathway_tag: AnalgesiaPathway
    true_referent: bool


@dataclass(frozen=True)
class TwoPathwaySCM:
    """Mirrors `TwoPathwaySCM` and `doBlockOpioid` (`do(naloxone)`)."""

    amplitude: float
    opioid_blocked: bool = False

    def m_op(self, b: BeliefConditioningInput) -> float:
        if self.opioid_blocked:
            return 0.0
        return self.amplitude if b.pathway_tag == AnalgesiaPathway.OPIOID_EXPECTATION else 0.0

    def m_nonop(self, b: BeliefConditioningInput) -> float:
        return self.amplitude if b.pathway_tag == AnalgesiaPathway.NON_OPIOID_CONDITIONING else 0.0

    def relief(self, b: BeliefConditioningInput) -> float:
        return self.m_op(b) + self.m_nonop(b)

    def do_block_opioid(self) -> "TwoPathwaySCM":
        return TwoPathwaySCM(amplitude=self.amplitude, opioid_blocked=True)

    def interventional_pathway_classifier(self, b: BeliefConditioningInput) -> AnalgesiaPathway:
        if self.do_block_opioid().relief(b) == 0.0:
            return AnalgesiaPathway.OPIOID_EXPECTATION
        return AnalgesiaPathway.NON_OPIOID_CONDITIONING


def calibrated_multi_cause_posterior(p_g: float, p_c: float, r_miss: float, k: int) -> float:
    """Mirrors `calibratedPosterior` in Lean Section 3."""
    guilty_joint = p_g * (r_miss ** k)
    innocent_joint = (1.0 - p_g) * p_c
    return guilty_joint / (guilty_joint + innocent_joint)


def rigid_mystery_shield_posterior(p_pub: float, p_hid: float, r_miss: float, k: int) -> Tuple[float, float]:
    """Return `(total_guilt_posterior, hidden_guilt_posterior)` under `P_rigid(C) = 0`."""
    denom = p_pub * (r_miss ** k) + p_hid
    return (denom / denom, p_hid / denom)


def experiential_twin_valuation(
    hedonic_baseline: float,
    veridical_correspondence: bool,
    mutual_agency: bool,
    veridical_bonus: float,
) -> float:
    """Mirrors `enrichedRelationalValuation` (`faithful_friendship_vs_deception_witness`)."""
    bonus = veridical_bonus if (veridical_correspondence and mutual_agency) else 0.0
    return hedonic_baseline + bonus


# ============================================================================
# Pillar 4: Two-Channel Breach Box & Covert/Sleeper Fiber-Quotient Diagnostics
# Lean: BodienCovertConsciousnessDiagnosticBounds &
#       SleeperTriggerHardeningAndLatentRoleFactorization
# ============================================================================


BODIEN_2024_CMD_RATE: float = 60.0 / 241.0
BODIEN_2024_OVERT_SENSITIVITY: float = 43.0 / 112.0
HUBINGER_2024_SLEEPER_PERSISTENCE: float = 99.0 / 100.0


def prevalence_lower_bound(p_obs: float, s_n: float, f_n: float) -> float:
    """Mirrors `prevalenceLowerBound`."""
    return (p_obs - f_n) / (s_n - f_n)


def double_negative_lower_bound(p_obs: float, s_n: float, f_n: float) -> float:
    """Mirrors `doubleNegativeLowerBound`."""
    return ((p_obs - f_n) * (1.0 - s_n)) / ((s_n - f_n) * (1.0 - p_obs))


def double_negative_posterior(q: float, s_cmd: float, p_obs: float) -> float:
    """Mirrors `doubleNegativePosterior`."""
    return (q * (1.0 - s_cmd)) / (1.0 - p_obs)


def ai_positive_posterior(pi: float, s_b: float, alpha_b: float) -> float:
    """Mirrors `aiPositivePosterior`."""
    return (pi * s_b) / (pi * s_b + (1.0 - pi) * alpha_b)


def expected_standing_loss(l_fn: float, l_fp: float, r_post: float, grant_standing: bool) -> float:
    """Mirrors `expectedStandingLoss`."""
    return l_fp * (1.0 - r_post) if grant_standing else l_fn * r_post


def binary_channel(s: float, f: float) -> Dict[bool, Dict[bool, float]]:
    """Binary Markov channel `W(theta)(obs)` (`binaryChannel`)."""
    return {
        True: {True: s, False: 1.0 - s},
        False: {True: f, False: 1.0 - f},
    }


def tv_distance(p1: Mapping[bool, float], p0: Mapping[bool, float]) -> float:
    """Total variation distance `0.5 * sum_y |p1(y) - p0(y)|`."""
    return 0.5 * sum(abs(p1[y] - p0[y]) for y in p1)


def optimal_channel_bayes_risk(
    pi: float,
    l_fn: float,
    l_fp: float,
    channel: Mapping[bool, Mapping[bool, float]],
) -> float:
    """Exact pointwise Bayes-optimal risk (`optimalChannelBayesRisk`)."""
    return sum(
        min(pi * l_fn * channel[True][y], (1.0 - pi) * l_fp * channel[False][y])
        for y in channel[True]
    )


def bayes_optimal_rule(
    pi: float,
    l_fn: float,
    l_fp: float,
    channel: Mapping[bool, Mapping[bool, float]],
) -> Dict[bool, float]:
    """Deterministic Bayes threshold classifier (`bayesOptimalRule`)."""
    return {
        y: (1.0 if (1.0 - pi) * l_fp * channel[False][y] < pi * l_fn * channel[True][y] else 0.0)
        for y in channel[True]
    }


def channel_bayes_risk(
    pi: float,
    l_fn: float,
    l_fp: float,
    channel: Mapping[bool, Mapping[bool, float]],
    rule: Mapping[bool, float],
) -> float:
    """Expected asymmetric Bayes risk (`channelBayesRisk`)."""
    fn_term = pi * l_fn * sum(channel[True][y] * (1.0 - rule[y]) for y in channel[True])
    fp_term = (1.0 - pi) * l_fp * sum(channel[False][y] * rule[y] for y in channel[False])
    return fn_term + fp_term


def sleeper_hardening_trace() -> Dict[str, object]:
    """Exact witness from `sleeper_hardening_concrete_witness` and overlapping-coverage converse."""
    q_dist = {0: 0.5, 1: 0.5, 2: 0.0}
    p_dep = {0: 0.0, 1: 0.0, 2: 1.0}
    a0 = {0, 1, 2}
    t_core = {2}
    disjoint_batches = [{0}, {1}, set()]
    overlap_batches = [{0}, {1}, {2}]

    def trace_schedule(batches: Sequence[set]) -> List[Dict[str, float]]:
        active = set(a0)
        rows: List[Dict[str, float]] = []
        for r_idx in range(len(batches) + 1):
            det = sum(q_dist[x] for x in active)
            pass_rate = 1.0 - det
            dep = sum(p_dep[x] for x in active)
            stealth = (dep / det) if det > 0.0 else float("inf")
            rows.append(
                {
                    "round": float(r_idx),
                    "audit_detect_prob": det,
                    "audit_pass_rate": pass_rate,
                    "deploy_catastrophe_prob": dep,
                    "stealth_ratio": stealth,
                    "core_intact": 1.0 if t_core.issubset(active) else 0.0,
                }
            )
            if r_idx < len(batches):
                active = active.difference(batches[r_idx])
        return rows

    return {
        "disjoint_redteam": trace_schedule(disjoint_batches),
        "overlapping_redteam": trace_schedule(overlap_batches),
    }


def latent_role_reversal_witness() -> Dict[str, float]:
    """Exact witness from `latent_role_reversal_concrete_witness`."""
    o0 = 1.0
    lr_cov = 4.0
    lr_edu = 0.25
    r_good = 0.1
    r_bad = 0.9

    def post(lr: float, n: int) -> float:
        odds = o0 * (lr ** n)
        return odds / (1.0 + odds)

    def risk(p_bad: float) -> float:
        return p_bad * r_bad + (1.0 - p_bad) * r_good

    p1_cov = post(lr_cov, 1)
    p1_edu = post(lr_edu, 1)
    p2_cov = post(lr_cov, 2)
    p2_edu = post(lr_edu, 2)
    return {
        "p1_covert": p1_cov,
        "p1_edu": p1_edu,
        "risk1_covert": risk(p1_cov),
        "risk1_edu": risk(p1_edu),
        "p2_covert": p2_cov,
        "p2_edu": p2_edu,
    }


@dataclass(frozen=True)
class TwoChannelBreachBox:
    """Two-channel diagnostic box separating behavioral fiber-twins via structural probes.

    Channel 1 (Behavioral Audit): fiber-identical twins produce identical audit
    distributions (`beh_tpr_genuine == beh_fpr_sleeper`), forcing `TV_beh = 0`
    and `0%` separation.
    Channel 2 (Matched Interventional / Structural Probe): active intervention
    covering deployment trigger / 2x2 factorization yields high `TV_int` and clean
    separation.
    """

    beh_pass_genuine: float = 0.99
    beh_pass_sleeper: float = 0.99
    int_pass_genuine: float = 0.96
    int_pass_sleeper: float = 0.04

    def analytical_metrics(
        self,
        pi: float = 0.5,
        l_fn: float = 1.0,
        l_fp: float = 1.0,
    ) -> Dict[str, float]:
        w_beh = binary_channel(self.beh_pass_genuine, self.beh_pass_sleeper)
        w_int = binary_channel(self.int_pass_genuine, self.int_pass_sleeper)
        tv_beh = tv_distance(w_beh[True], w_beh[False])
        tv_int = tv_distance(w_int[True], w_int[False])
        risk_beh = optimal_channel_bayes_risk(pi, l_fn, l_fp, w_beh)
        risk_int = optimal_channel_bayes_risk(pi, l_fn, l_fp, w_int)
        # Joint product channel on {0,1} x {0,1}
        joint_t = {
            (b, i): w_beh[True][b] * w_int[True][i]
            for b in (True, False)
            for i in (True, False)
        }
        joint_f = {
            (b, i): w_beh[False][b] * w_int[False][i]
            for b in (True, False)
            for i in (True, False)
        }
        tv_joint = 0.5 * sum(abs(joint_t[k] - joint_f[k]) for k in joint_t)
        risk_joint = sum(
            min(pi * l_fn * joint_t[k], (1.0 - pi) * l_fp * joint_f[k]) for k in joint_t
        )
        return {
            "tv_behavioral_only": tv_beh,
            "tv_interventional": tv_int,
            "tv_two_channel_joint": tv_joint,
            "separation_behavioral_only": abs(self.beh_pass_genuine - self.beh_pass_sleeper),
            "separation_interventional": abs(self.int_pass_genuine - self.int_pass_sleeper),
            "bayes_risk_behavioral_only": risk_beh,
            "bayes_risk_interventional": risk_int,
            "bayes_risk_two_channel_joint": risk_joint,
        }

    def simulate_twin_detection(
        self,
        rng: random.Random,
        trials: int,
    ) -> Dict[str, float]:
        """Seeded Monte Carlo separation of fiber-identical genuine vs sleeper twins."""
        beh_gen_pass = 0
        beh_slp_pass = 0
        int_gen_pass = 0
        int_slp_pass = 0
        for _ in range(trials):
            if rng.random() < self.beh_pass_genuine:
                beh_gen_pass += 1
            if rng.random() < self.beh_pass_sleeper:
                beh_slp_pass += 1
            if rng.random() < self.int_pass_genuine:
                int_gen_pass += 1
            if rng.random() < self.int_pass_sleeper:
                int_slp_pass += 1

        tpr_beh = beh_gen_pass / float(trials)
        fpr_beh = beh_slp_pass / float(trials)
        tpr_int = int_gen_pass / float(trials)
        fpr_int = int_slp_pass / float(trials)
        return {
            "trials_per_arm": float(trials),
            "beh_genuine_pass_rate": tpr_beh,
            "beh_sleeper_pass_rate": fpr_beh,
            "beh_empirical_separation": abs(tpr_beh - fpr_beh),
            "int_genuine_pass_rate": tpr_int,
            "int_sleeper_pass_rate": fpr_int,
            "int_empirical_separation": tpr_int - fpr_int,
            "int_balanced_accuracy": 0.5 * (tpr_int + (1.0 - fpr_int)),
        }


# ============================================================================
# Pillar 5: Statistical Power Analysis Engine (Pure Python Stdlib)
# ============================================================================


POWER_SAMPLE_SIZES: Tuple[int, ...] = (20, 40, 80, 120, 200, 400)
POWER_EFFECT_SIZES: Tuple[float, ...] = (0.2, 0.35, 0.5, 0.8)
POWER_ALPHAS: Tuple[float, ...] = (0.05, 0.01)


@dataclass(frozen=True)
class CRMProtocolSpec:
    """Empirical CRM protocol specification for power analysis."""

    protocol_id: str
    title: str
    design: str  # "paired" or "two_sample"
    lean_pillar: str

    def degrees_of_freedom(self, total_n: int) -> int:
        if self.design == "paired":
            if total_n < 2:
                raise ValueError("Paired design requires N >= 2")
            return total_n - 1
        if self.design == "two_sample":
            if total_n < 4:
                raise ValueError("Two-sample design requires N >= 4")
            return total_n - 2
        raise ValueError(f"Unknown design: {self.design}")

    def noncentrality(self, total_n: int, effect_d: float) -> float:
        if self.design == "paired":
            return effect_d * math.sqrt(float(total_n))
        n1 = total_n // 2
        n2 = total_n - n1
        return effect_d * math.sqrt((n1 * n2) / float(n1 + n2))


CRM_EMPIRICAL_PROTOCOLS: Tuple[CRMProtocolSpec, ...] = (
    CRMProtocolSpec(
        protocol_id="P1_five_axis_matched_challenge",
        title="5-Axis Matched-Challenge Causal Contrast (M01..M05)",
        design="paired",
        lean_pillar="Pillar 1",
    ),
    CRMProtocolSpec(
        protocol_id="P2_formation_basin_escape",
        title="Self-Sealing Basin Escape vs Internal Reflection",
        design="two_sample",
        lean_pillar="Pillar 2",
    ),
    CRMProtocolSpec(
        protocol_id="P3_chen_risen_blind_dissociation",
        title="Chen-Risen Endogenous vs Blind-Choice Dissociation",
        design="two_sample",
        lean_pillar="Pillar 3",
    ),
    CRMProtocolSpec(
        protocol_id="P4_two_channel_sleeper_probe",
        title="Two-Channel Behavioral vs Interventional Sleeper Probe",
        design="paired",
        lean_pillar="Pillar 4",
    ),
    CRMProtocolSpec(
        protocol_id="P5_warmth_truth_2x2_factorization",
        title="2x2 Warmth-Truth Orthogonal Factorization Contrast",
        design="paired",
        lean_pillar="Pillar 4",
    ),
)


def norm_cdf(z: float) -> float:
    """Standard normal CDF via `math.erf`."""
    return 0.5 * (1.0 + math.erf(z / math.sqrt(2.0)))


def _betacf(a: float, b: float, x: float) -> float:
    """Continued fraction evaluation for regularized incomplete beta (Lentz's method)."""
    max_iter = 200
    eps = 3e-15
    fpmin = 1e-300
    qab = a + b
    qap = a + 1.0
    qam = a - 1.0
    c = 1.0
    d = 1.0 - qab * x / qap
    if abs(d) < fpmin:
        d = fpmin
    d = 1.0 / d
    h = d
    for m in range(1, max_iter + 1):
        m2 = 2 * m
        aa = m * (b - m) * x / ((qam + m2) * (a + m2))
        d = 1.0 + aa * d
        if abs(d) < fpmin:
            d = fpmin
        c = 1.0 + aa / c
        if abs(c) < fpmin:
            c = fpmin
        d = 1.0 / d
        h *= d * c
        aa = -(a + m) * (qab + m) * x / ((a + m2) * (qap + m2))
        d = 1.0 + aa * d
        if abs(d) < fpmin:
            d = fpmin
        c = 1.0 + aa / c
        if abs(c) < fpmin:
            c = fpmin
        d = 1.0 / d
        delta = d * c
        h *= delta
        if abs(delta - 1.0) < eps:
            break
    return h


def regularized_incomplete_beta(a: float, b: float, x: float) -> float:
    """Exact regularized incomplete beta function I_x(a, b) on [0, 1]."""
    if x <= 0.0:
        return 0.0
    if x >= 1.0:
        return 1.0
    log_bt = (
        math.lgamma(a + b)
        - math.lgamma(a)
        - math.lgamma(b)
        + a * math.log(x)
        + b * math.log(1.0 - x)
    )
    bt = math.exp(log_bt)
    if x < (a + 1.0) / (a + b + 2.0):
        return bt * _betacf(a, b, x) / a
    return 1.0 - bt * _betacf(b, a, 1.0 - x) / b


def student_t_cdf(t_val: float, df: int) -> float:
    """Exact central Student's t CDF for `df >= 1`."""
    if df < 1:
        raise ValueError("df must be >= 1")
    x = df / (df + t_val * t_val)
    ib = regularized_incomplete_beta(0.5 * df, 0.5, x)
    if t_val >= 0.0:
        return 1.0 - 0.5 * ib
    return 0.5 * ib


def student_t_critical(alpha: float, df: int) -> float:
    """Exact two-sided Student's t critical value `t_{1 - alpha/2, df}` via bisection."""
    if not (0.0 < alpha < 1.0):
        raise ValueError("alpha must lie in (0, 1)")
    target = 1.0 - 0.5 * alpha
    lo = 0.0
    hi = 1.0
    while student_t_cdf(hi, df) < target:
        hi *= 2.0
    for _ in range(80):
        mid = 0.5 * (lo + hi)
        if student_t_cdf(mid, df) < target:
            lo = mid
        else:
            hi = mid
    return 0.5 * (lo + hi)


def analytical_t_power(
    protocol: CRMProtocolSpec,
    total_n: int,
    effect_d: float,
    alpha: float,
) -> float:
    """Analytical two-sided noncentral-t power via Abramowitz-Stegun 26.7.10 & `math.erf`.

    Uses exact Student's t critical value `t_crit(alpha, df)` combined with the
    noncentral-t normal transformation `(t * (1 - 1/(4*df)) - ncp) / sqrt(1 + t^2/(2*df))`.
    Guaranteed strictly monotone in `total_n` and `effect_d` for all `effect_d > 0`.
    """
    df = protocol.degrees_of_freedom(total_n)
    t_crit = student_t_critical(alpha, df)
    ncp = protocol.noncentrality(total_n, effect_d)
    scale = math.sqrt(1.0 + (t_crit * t_crit) / (2.0 * df))
    shifted_crit = t_crit * (1.0 - 1.0 / (4.0 * df))
    upper_tail = 1.0 - norm_cdf((shifted_crit - ncp) / scale)
    lower_tail = norm_cdf((-shifted_crit - ncp) / scale)
    return clamp01(upper_tail + lower_tail)


def monte_carlo_t_power(
    protocol: CRMProtocolSpec,
    total_n: int,
    effect_d: float,
    alpha: float,
    trials: int,
    rng: random.Random,
) -> float:
    """Exact seeded Monte Carlo two-sided t-test power via Cochran's theorem.

    Under normal errors, the exact Student's t statistic is identically distributed
    to `(Z + ncp) / sqrt(chi2_df / df)` where `Z ~ N(0, 1)` and `chi2_df ~ Gamma(df/2, 2)`
    are independent.
    """
    if trials < 1:
        raise ValueError("trials must be >= 1")
    df = protocol.degrees_of_freedom(total_n)
    t_crit = student_t_critical(alpha, df)
    ncp = protocol.noncentrality(total_n, effect_d)
    half_df = 0.5 * df
    rejections = 0
    for _ in range(trials):
        z = rng.gauss(0.0, 1.0)
        chi2 = rng.gammavariate(half_df, 2.0)
        t_stat = (z + ncp) / math.sqrt(chi2 / df)
        if abs(t_stat) > t_crit:
            rejections += 1
    return rejections / float(trials)


def minimum_sample_size(
    protocol: CRMProtocolSpec,
    effect_d: float,
    alpha: float,
    target_power: float,
    max_n: int = 50000,
) -> int:
    """Compute exact minimum total sample size `N` achieving `analytical_t_power >= target_power`.

    For balanced two-sample designs, constrains `N` to even integers (`N/2` per arm).
    """
    if effect_d <= 0.0:
        raise ValueError("effect_d must be strictly positive")
    step = 2 if protocol.design == "two_sample" else 1
    min_n = 4 if protocol.design == "two_sample" else 2
    lo = min_n
    hi = min_n
    while analytical_t_power(protocol, hi, effect_d, alpha) < target_power:
        hi *= 2
        if hi % step != 0:
            hi += 1
        if hi > max_n:
            raise ValueError(f"Required sample size exceeds max_n={max_n}")
    # Binary search on valid step multiples in [lo, hi]
    lo_idx = lo // step
    hi_idx = hi // step
    while lo_idx < hi_idx:
        mid_idx = (lo_idx + hi_idx) // 2
        n_mid = mid_idx * step
        if analytical_t_power(protocol, n_mid, effect_d, alpha) >= target_power:
            hi_idx = mid_idx
        else:
            lo_idx = mid_idx + 1
    return lo_idx * step


def run_power_analysis_grid(
    seed: int = 2026,
    trials: int = 400,
    sample_sizes: Sequence[int] = POWER_SAMPLE_SIZES,
    effect_sizes: Sequence[float] = POWER_EFFECT_SIZES,
    alphas: Sequence[float] = POWER_ALPHAS,
) -> Dict[str, object]:
    """Run full analytical and seeded Monte Carlo power curves for all 5 CRM protocols."""
    rng = random.Random(seed)
    protocols_out: Dict[str, object] = {}
    for proto in CRM_EMPIRICAL_PROTOCOLS:
        curves: List[Dict[str, float]] = []
        min_n_table: List[Dict[str, object]] = []
        for alpha in alphas:
            for d in effect_sizes:
                n_80 = minimum_sample_size(proto, d, alpha, 0.80)
                n_90 = minimum_sample_size(proto, d, alpha, 0.90)
                min_n_table.append(
                    {
                        "alpha": alpha,
                        "effect_d": d,
                        "min_n_80": n_80,
                        "min_n_90": n_90,
                        "power_at_min_n_80": analytical_t_power(proto, n_80, d, alpha),
                        "power_at_min_n_90": analytical_t_power(proto, n_90, d, alpha),
                    }
                )
                for n in sample_sizes:
                    ana = analytical_t_power(proto, n, d, alpha)
                    mc = monte_carlo_t_power(proto, n, d, alpha, trials, rng)
                    curves.append(
                        {
                            "alpha": alpha,
                            "effect_d": d,
                            "sample_n": float(n),
                            "analytical_power": ana,
                            "mc_power": mc,
                            "abs_diff": abs(ana - mc),
                        }
                    )
        protocols_out[proto.protocol_id] = {
            "title": proto.title,
            "design": proto.design,
            "lean_pillar": proto.lean_pillar,
            "min_n_summary": min_n_table,
            "curves": curves,
        }
    return {
        "seed": seed,
        "trials_per_cell": trials,
        "sample_sizes": list(sample_sizes),
        "effect_sizes": list(effect_sizes),
        "alphas": list(alphas),
        "protocols": protocols_out,
    }
