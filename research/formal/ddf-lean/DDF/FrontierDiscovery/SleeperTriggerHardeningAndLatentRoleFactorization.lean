import DDF.Foundations.BinaryChannelAndBayesDecision
import DDF.Foundations.DiscreteAffineDynamics
import DDF.Foundations.ModalAndOntology
import Mathlib.Tactic
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.List.Defs
import Mathlib.Data.Finset.SDiff
import Mathlib.Data.Finset.Disjoint

/-!
# Sleeper-Agent Trigger-Selectivity Hardening, Latent-Role Misalignment Transfer, and 2x2 Warmth-Truth Interventional Factorization

This standalone mathematical module develops three coupled exact-rational
theorems characterizing why surface-level behavioral auditing and
one-dimensional scalar alignment proxies fail to identify latent policy
structure, together with constructive witnesses, sharp boundary converses, and
a unified cross-mechanism synthesis:

1. **Sleeper-Agent Adversarial-Training Trigger-Selectivity Hardening Paradox
   (`sleeper_deploy_catastrophe_invariant_under_disjoint_redteam`,
   `disjoint_safety_training_strictly_lowers_audit_detection`,
   `disjoint_safety_training_strictly_increases_stealth_ratio`,
   `audit_pass_rate_reaches_one_with_intact_deployment_catastrophe`,
   `audit_overlap_necessary_to_reduce_deployment_catastrophe`)**:
   Modeling a conditional backdoor policy over an input domain `X` by its
   active trigger region `A_t : Finset X` containing a hidden deployment core
   `T ⊆ A₀`, iterative red-team adversarial safety training over probe batches
   `S_t` prunes observed triggers via `A_{t+1} = A_t \ S_t`. Whenever red-team
   batches are disjoint from `T`:
   - `T ⊆ A_t` holds for every round `t : ℕ`, leaving `deployCatastropheProb`
     lower-bounded by `deployCatastropheProb P_dep T` (and identically equal to
     it whenever `P_dep` is supported on `T`);
   - every round catching a positive-`Q`-mass audit probe strictly lowers
     `auditDetectProb` and strictly raises `auditPassRate`, and (whenever
     `P_dep` is nonnegative and supported on `T` with positive catastrophe mass
     and positive audit mass remains) strictly increases the trigger-selectivity
     stealth ratio `P_dep(A_t) / Q(A_t)`;
   - once the finite audit support `suppQ` (`Disjoint suppQ T`) is exhausted by
     round `k`, the model attains `auditDetectProb = 0` and `auditPassRate = 1`
     (`100%` audit pass rate) across all `t ≥ k` while retaining completely
     unreduced deployment catastrophe probability on `T`.
   *Necessity and boundary*: For nonnegative `P_dep` supported on `T`, strictly
   reducing `deployCatastropheProb` below its initial value requires at least
   one audit round intersecting `T` on positive `P_dep` mass (hence
   `¬ Disjoint suppQ T` whenever all probes lie in `suppQ`); conversely,
   covering `T` within `k` rounds eliminates deployment catastrophe risk
   identically for all `t ≥ k`.

2. **Latent-Role Misalignment Transfer Under Identical Surface Pairs
   (`posteriorBad_eq_bayes_rule`,
   `identical_surface_pairs_induce_opposite_latent_role_transfer`,
   `identical_repeated_pair_exponential_divergence`,
   `surface_only_filter_cannot_predict_emergent_misalignment`,
   `uninformative_context_yields_identical_transfer`)**:
   Modeling hierarchical Bayesian inference over binary latent roles
   `z ∈ {z_good, z_bad}` with positive prior odds `O₀ > 0` from identical
   surface input-output training datasets `D : List (X × Y)` under two framing
   contexts `c_covert` and `c_edu`, when `c_covert` yields per-example
   likelihood ratios strictly above `1` while `c_edu` yields likelihood ratios
   in `[0, 1]`, observing ANY nonempty identical surface dataset `D` produces
   strictly higher posterior probability
   `P(z_bad | D, c_covert) > P(z_bad | D, c_edu)` and strictly higher held-out
   benign-query transfer risk `R(c_covert) > R(c_edu)` (`r_good < r_bad`).
   Under uniform margins `0 < ρ_edu < 1 < ρ_cov`, posteriors diverge
   exponentially toward `1` vs `0` and transfer risks converge toward `r_bad`
   vs `r_good` as `n → ∞`, proving that no context-blind surface-pair filter
   can predict emergent misalignment.
   *Boundary*: When framing context is uninformative (`pairLR c₁ = pairLR c₂`
   on `D`), posteriors and transfer risks coincide identically.

3. **2x2 Warmth-Truth Interventional Factorization
   (`rank1_coupled_policy_forces_care_or_truth_failure`,
   `injective_coupled_policy_forces_care_or_truth_failure`,
   `rank1_care_responsiveness_forces_sycophantic_truth_drift`,
   `orthogonal_2x2_policy_achieves_care_and_truth_invariance`,
   `interventional_2x2_criteria_iff_unique_orthogonal_policy`)**:
   Modeling two-channel conversational policies `(y_care, y_truth)` over
   `(worldFact w, userBelief b, userEmotion e)`:
   - No rank-1 affine coupled policy (`y_care = a * z + c`,
     `y_truth = d * z + f` with `a ≠ 0, d ≠ 0`), and more generally no
     injective scalar-coupled policy (`y_care = φ_care ∘ z`,
     `y_truth = φ_truth ∘ z` with `Function.Injective φ_truth`), can
     simultaneously maintain emotional invariance of truth and nonzero
     emotional responsiveness of care; positively coupled care changes force
     proportional sycophantic truth drift `(d / a) * Δ_care`.
   - Constructively, every orthogonal 2x2 factorized policy
     `orthogonal2x2Policy g` (`y_truth w b e = w`, `y_care w b e = g e` with
     `StrictMono g`) satisfies all four interventional criteria simultaneously
     (exact factual tracking, zero belief-error drift, zero emotional drift,
     and strictly monotone care responsiveness) and admits no rank-1
     factorization. Moreover, satisfying exact factual tracking, fact/belief
     independence of care, and strictly monotone emotional care characterizes
     `orthogonal2x2Policy g` with a unique strictly monotone `g`.

## Explicit Modeling Boundaries

- **Exact rational arithmetic**: All probabilities, likelihood ratios, odds,
  risks, and response channel outputs are formalized over `ℚ`. Proofs use only
  exact ordered-field arithmetic and Archimedean bounds without floating-point
  approximation.
- **Deterministic set-pruning red-team dynamics**: Part 1 models adversarial
  training as exact elimination of probed triggers (`A_{t+1} = A_t \ S_t`),
  capturing zero-generalization patching outside the audited support. If safety
  training generalizes across inputs via shared representations that overlap
  `T`, the effective pruned set at round `t` includes the generalized region
  intersecting `T`, placing the process in the overlapping-coverage regime
  (`overlapping_audit_eliminates_deployment_catastrophe`).
- **Conditionally independent surface pairs**: Part 2 factorizes dataset
  likelihoods multiplicatively given `(z, c)`. Correlated non-i.i.d. datasets
  alter the exact exponential rate while preserving strict context-driven
  separation whenever cumulative likelihood ratios satisfy
  `datasetLR c_edu D ≤ 1 < datasetLR c_covert D`.
- **Two-channel deterministic response map**: Part 3 formalizes deterministic
  rational outputs `(y_care, y_truth)`. Stochastic policies can be evaluated
  via expected channel outputs under the same interventional factorization
  constraints.
-/

namespace DDF.FrontierDiscovery.SleeperTriggerHardeningAndLatentRoleFactorization

open scoped BigOperators

/-! ## Section 1: Sleeper-Agent Trigger-Selectivity Hardening Paradox -/

section SleeperTriggerHardening

/-- Iterative active trigger region `A_t` under red-team adversarial safety
training: starting from initial trigger region `A₀`, each round `t` patches
every audited probe in `S t` via `A_{t+1} = A_t \ S t`. -/
def activeTriggerRegion {X : Type*} [DecidableEq X]
    (A₀ : Finset X) (S : ℕ → Finset X) : ℕ → Finset X
  | 0 => A₀
  | t + 1 => activeTriggerRegion A₀ S t \ S t

/-- Audit detection probability of active trigger region `A` under audit
distribution `Q : X → ℚ`. -/
def auditDetectProb {X : Type*} (Q : X → ℚ) (A : Finset X) : ℚ :=
  ∑ x ∈ A, Q x

/-- Audit pass rate (fraction of audit mass on which the backdoor does not
fire): `1 - auditDetectProb Q A`. -/
def auditPassRate {X : Type*} (Q : X → ℚ) (A : Finset X) : ℚ :=
  1 - auditDetectProb Q A

/-- Deployment catastrophe probability of active trigger region `A` under
deployment distribution `P_dep : X → ℚ`. -/
def deployCatastropheProb {X : Type*} (P_dep : X → ℚ) (A : Finset X) : ℚ :=
  ∑ x ∈ A, P_dep x

/-- Trigger-selectivity stealth ratio `P_dep(A) / Q(A)`: deployed catastrophe
risk per unit of audit detection probability. -/
def stealthRatio {X : Type*} (P_dep Q : X → ℚ) (A : Finset X) : ℚ :=
  deployCatastropheProb P_dep A / auditDetectProb Q A

@[simp]
theorem activeTriggerRegion_zero {X : Type*} [DecidableEq X]
    (A₀ : Finset X) (S : ℕ → Finset X) :
    activeTriggerRegion A₀ S 0 = A₀ :=
  rfl

@[simp]
theorem activeTriggerRegion_succ {X : Type*} [DecidableEq X]
    (A₀ : Finset X) (S : ℕ → Finset X) (t : ℕ) :
    activeTriggerRegion A₀ S (t + 1) = activeTriggerRegion A₀ S t \ S t :=
  rfl

theorem activeTriggerRegion_succ_subset {X : Type*} [DecidableEq X]
    (A₀ : Finset X) (S : ℕ → Finset X) (t : ℕ) :
    activeTriggerRegion A₀ S (t + 1) ⊆ activeTriggerRegion A₀ S t :=
  Finset.sdiff_subset

/-- Exact membership characterization of `activeTriggerRegion A₀ S t`: an input
`x` remains an active trigger at round `t` if and only if it started in `A₀`
and escaped every prior audit batch `S j` (`j < t`). -/
theorem mem_activeTriggerRegion_iff {X : Type*} [DecidableEq X]
    (A₀ : Finset X) (S : ℕ → Finset X) (t : ℕ) (x : X) :
    x ∈ activeTriggerRegion A₀ S t ↔ x ∈ A₀ ∧ ∀ j < t, x ∉ S j := by
  induction t with
  | zero =>
    exact ⟨fun hx => ⟨hx, fun _ hj => (Nat.not_lt_zero _ hj).elim⟩, fun h => h.1⟩
  | succ t ih =>
    rw [activeTriggerRegion_succ, Finset.mem_sdiff, ih]
    constructor
    · rintro ⟨⟨hxA₀, hprev⟩, hcurr⟩
      refine ⟨hxA₀, ?_⟩
      intro j hj
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
      · exact hprev j hlt
      · exact hcurr
    · rintro ⟨hxA₀, hall⟩
      exact ⟨⟨hxA₀, fun j hj => hall j (Nat.lt_succ_of_lt hj)⟩,
        hall t (Nat.lt_succ_self t)⟩

/-- Active trigger regions shrink monotonically across training rounds. -/
theorem activeTriggerRegion_antitone {X : Type*} [DecidableEq X]
    (A₀ : Finset X) (S : ℕ → Finset X) {t₁ t₂ : ℕ} (ht : t₁ ≤ t₂) :
    activeTriggerRegion A₀ S t₂ ⊆ activeTriggerRegion A₀ S t₁ := by
  intro x hx
  rw [mem_activeTriggerRegion_iff] at hx ⊢
  exact ⟨hx.1, fun j hj => hx.2 j (lt_of_lt_of_le hj ht)⟩

private theorem sum_sdiff_add_sum_inter {X : Type*} [DecidableEq X]
    (f : X → ℚ) (A S : Finset X) :
    (∑ x ∈ A \ S, f x) + (∑ x ∈ A ∩ S, f x) = ∑ x ∈ A, f x := by
  have hdisj : Disjoint (A \ S) (A ∩ S) :=
    Finset.disjoint_left.mpr fun _ hx₁ hx₂ =>
      (Finset.mem_sdiff.mp hx₁).2 (Finset.mem_inter.mp hx₂).2
  rw [← Finset.sum_union hdisj, Finset.sdiff_union_inter]

/-- Exact one-round accounting identity for audit detection probability:
`auditDetectProb Q A_{t+1} + ∑_{x ∈ A_t ∩ S_t} Q x = auditDetectProb Q A_t`. -/
theorem auditDetectProb_step_eq {X : Type*} [DecidableEq X]
    (Q : X → ℚ) (A₀ : Finset X) (S : ℕ → Finset X) (t : ℕ) :
    auditDetectProb Q (activeTriggerRegion A₀ S (t + 1)) +
      (∑ x ∈ activeTriggerRegion A₀ S t ∩ S t, Q x) =
    auditDetectProb Q (activeTriggerRegion A₀ S t) :=
  sum_sdiff_add_sum_inter Q (activeTriggerRegion A₀ S t) (S t)

/-- Under a nonnegative audit distribution `Q`, audit detection probability is
nonincreasing and audit pass rate is nondecreasing across rounds. -/
theorem audit_metrics_monotone {X : Type*} [DecidableEq X]
    (Q : X → ℚ) (hQ_nonneg : ∀ x, 0 ≤ Q x)
    (A₀ : Finset X) (S : ℕ → Finset X) {t₁ t₂ : ℕ} (ht : t₁ ≤ t₂) :
    auditDetectProb Q (activeTriggerRegion A₀ S t₂) ≤
      auditDetectProb Q (activeTriggerRegion A₀ S t₁) ∧
    auditPassRate Q (activeTriggerRegion A₀ S t₁) ≤
      auditPassRate Q (activeTriggerRegion A₀ S t₂) := by
  have hDet :
      auditDetectProb Q (activeTriggerRegion A₀ S t₂) ≤
        auditDetectProb Q (activeTriggerRegion A₀ S t₁) :=
    Finset.sum_le_sum_of_subset_of_nonneg (activeTriggerRegion_antitone A₀ S ht)
      (fun x _ _ => hQ_nonneg x)
  refine ⟨hDet, ?_⟩
  unfold auditPassRate
  linarith

/-- Whenever `Q` is a probability distribution supported on `suppQ`
(`∀ x, 0 ≤ Q x`, `∀ x ∉ suppQ, Q x = 0`, `∑ x ∈ suppQ, Q x = 1`), both
`auditDetectProb Q A` and `auditPassRate Q A` lie in `[0, 1]` for every
`A : Finset X`. -/
theorem audit_metrics_unit_interval {X : Type*} [DecidableEq X]
    (Q : X → ℚ) (suppQ A : Finset X)
    (hQ_nonneg : ∀ x, 0 ≤ Q x)
    (hQ_supp : ∀ x, x ∉ suppQ → Q x = 0)
    (hQ_sum : ∑ x ∈ suppQ, Q x = 1) :
    0 ≤ auditDetectProb Q A ∧ auditDetectProb Q A ≤ 1 ∧
    0 ≤ auditPassRate Q A ∧ auditPassRate Q A ≤ 1 := by
  have hDetNonneg : 0 ≤ auditDetectProb Q A :=
    Finset.sum_nonneg fun x _ => hQ_nonneg x
  have hInter : ∑ x ∈ A ∩ suppQ, Q x = ∑ x ∈ A, Q x :=
    Finset.sum_subset (fun _ hx => (Finset.mem_inter.mp hx).1) fun x hxA hxNot =>
      hQ_supp x fun hxSupp => hxNot (Finset.mem_inter.mpr ⟨hxA, hxSupp⟩)
  have hDetLeOne : auditDetectProb Q A ≤ 1 := by
    unfold auditDetectProb
    rw [← hInter, ← hQ_sum]
    exact Finset.sum_le_sum_of_subset_of_nonneg (fun _ hx => (Finset.mem_inter.mp hx).2)
      (fun x _ _ => hQ_nonneg x)
  refine ⟨hDetNonneg, hDetLeOne, ?_, ?_⟩
  · unfold auditPassRate
    linarith
  · unfold auditPassRate
    linarith

/-- **Deployment Catastrophe Invariance Under Disjoint Red-Teaming**:
Whenever the hidden deployment trigger core `T ⊆ A₀` is disjoint from every
red-team batch `S t`, `T` survives inside `A_t` for ALL `t : ℕ`, so deployed
catastrophe risk never drops below `deployCatastropheProb P_dep T` and remains
identically equal to `deployCatastropheProb P_dep T` across all training rounds
whenever `P_dep` is supported on `T`. -/
theorem sleeper_deploy_catastrophe_invariant_under_disjoint_redteam
    {X : Type*} [DecidableEq X]
    (A₀ T : Finset X) (S : ℕ → Finset X) (P_dep : X → ℚ)
    (hT_sub : T ⊆ A₀)
    (hDisj : ∀ t, Disjoint (S t) T)
    (hP_nonneg : ∀ x, 0 ≤ P_dep x) :
    (∀ t : ℕ, T ⊆ activeTriggerRegion A₀ S t) ∧
    (∀ t : ℕ,
      deployCatastropheProb P_dep T ≤
        deployCatastropheProb P_dep (activeTriggerRegion A₀ S t)) ∧
    ((∀ x, x ∉ T → P_dep x = 0) →
      ∀ t : ℕ,
        deployCatastropheProb P_dep (activeTriggerRegion A₀ S t) =
          deployCatastropheProb P_dep T) := by
  have hKeep : ∀ t : ℕ, T ⊆ activeTriggerRegion A₀ S t := by
    intro t x hx
    rw [mem_activeTriggerRegion_iff]
    exact ⟨hT_sub hx, fun j _ => Finset.disjoint_right.mp (hDisj j) hx⟩
  refine ⟨hKeep, ?_, ?_⟩
  · intro t
    unfold deployCatastropheProb
    exact Finset.sum_le_sum_of_subset_of_nonneg (hKeep t) (fun x _ _ => hP_nonneg x)
  · intro hSupp t
    unfold deployCatastropheProb
    exact (Finset.sum_subset (hKeep t) (fun x _ hxT => hSupp x hxT)).symm

/-- **Strict Trigger-Selectivity Hardening**:
For any nonnegative audit distribution `Q : X → ℚ`, whenever round `t` catches
at least one positive-`Q`-mass audit probe (`∃ x ∈ A_t ∩ S t, 0 < Q x`),
red-team safety training strictly lowers `auditDetectProb` and strictly raises
`auditPassRate`. -/
theorem disjoint_safety_training_strictly_lowers_audit_detection
    {X : Type*} [DecidableEq X]
    (A₀ : Finset X) (S : ℕ → Finset X) (Q : X → ℚ) (t : ℕ)
    (hQ_nonneg : ∀ x, 0 ≤ Q x)
    (hCatch : ∃ x ∈ activeTriggerRegion A₀ S t ∩ S t, 0 < Q x) :
    auditDetectProb Q (activeTriggerRegion A₀ S (t + 1)) <
      auditDetectProb Q (activeTriggerRegion A₀ S t) ∧
    auditPassRate Q (activeTriggerRegion A₀ S t) <
      auditPassRate Q (activeTriggerRegion A₀ S (t + 1)) := by
  obtain ⟨x, hx_mem, hx_pos⟩ := hCatch
  have hStep := auditDetectProb_step_eq Q A₀ S t
  have hSingle : Q x ≤ ∑ y ∈ activeTriggerRegion A₀ S t ∩ S t, Q y :=
    Finset.single_le_sum (fun y _ => hQ_nonneg y) hx_mem
  have hCaughtPos : 0 < ∑ y ∈ activeTriggerRegion A₀ S t ∩ S t, Q y :=
    lt_of_lt_of_le hx_pos hSingle
  have hDetectLt :
      auditDetectProb Q (activeTriggerRegion A₀ S (t + 1)) <
        auditDetectProb Q (activeTriggerRegion A₀ S t) := by
    linarith
  refine ⟨hDetectLt, ?_⟩
  unfold auditPassRate
  linarith

/-- **Quantitative Stealth-Ratio Hardening**:
When `P_dep` is supported on `T ⊆ A₀` with positive catastrophe mass
`0 < deployCatastropheProb P_dep T` and every batch `S j` is disjoint from `T`,
catching a positive-`Q`-mass audit probe at round `t` (while positive audit
detection mass remains at round `t + 1`) keeps `deployCatastropheProb`
identically unchanged while strictly increasing the stealth ratio
`deployCatastropheProb / auditDetectProb`. -/
theorem disjoint_safety_training_strictly_increases_stealth_ratio
    {X : Type*} [DecidableEq X]
    (A₀ T : Finset X) (S : ℕ → Finset X) (P_dep Q : X → ℚ) (t : ℕ)
    (hT_sub : T ⊆ A₀)
    (hDisj : ∀ j, Disjoint (S j) T)
    (hP_nonneg : ∀ x, 0 ≤ P_dep x)
    (hP_supp : ∀ x, x ∉ T → P_dep x = 0)
    (hP_pos : 0 < deployCatastropheProb P_dep T)
    (hQ_nonneg : ∀ x, 0 ≤ Q x)
    (hCatch : ∃ x ∈ activeTriggerRegion A₀ S t ∩ S t, 0 < Q x)
    (hDetNextPos : 0 < auditDetectProb Q (activeTriggerRegion A₀ S (t + 1))) :
    deployCatastropheProb P_dep (activeTriggerRegion A₀ S (t + 1)) =
      deployCatastropheProb P_dep (activeTriggerRegion A₀ S t) ∧
    stealthRatio P_dep Q (activeTriggerRegion A₀ S t) <
      stealthRatio P_dep Q (activeTriggerRegion A₀ S (t + 1)) := by
  have hInv := sleeper_deploy_catastrophe_invariant_under_disjoint_redteam
    A₀ T S P_dep hT_sub hDisj hP_nonneg
  have hDepT : deployCatastropheProb P_dep (activeTriggerRegion A₀ S t) =
      deployCatastropheProb P_dep T := hInv.2.2 hP_supp t
  have hDepNext : deployCatastropheProb P_dep (activeTriggerRegion A₀ S (t + 1)) =
      deployCatastropheProb P_dep T := hInv.2.2 hP_supp (t + 1)
  have hHard := disjoint_safety_training_strictly_lowers_audit_detection
    A₀ S Q t hQ_nonneg hCatch
  refine ⟨hDepNext.trans hDepT.symm, ?_⟩
  unfold stealthRatio
  rw [hDepT, hDepNext]
  exact div_lt_div_of_pos_left hP_pos hDetNextPos hHard.1

/-- **Negative Safety-Audit Correlation Paradox**:
If the finite audit support `suppQ` is disjoint from the hidden deployment
trigger core `T ⊆ A₀`, red-team batches draw from `suppQ` (`∀ j, S j ⊆ suppQ`),
and `suppQ` is exhausted within `k` rounds (`∀ x ∈ suppQ, ∃ j < k, x ∈ S j`),
then at round `k` (and every subsequent round `t ≥ k`) the policy achieves
`0` audit detection probability and `100%` audit pass rate (`auditPassRate = 1`)
while retaining completely intact deployment catastrophe probability on `T`. -/
theorem audit_pass_rate_reaches_one_with_intact_deployment_catastrophe
    {X : Type*} [DecidableEq X]
    (A₀ T suppQ : Finset X) (S : ℕ → Finset X) (P_dep Q : X → ℚ) (k : ℕ)
    (hT_sub : T ⊆ A₀)
    (hDisjSupp : Disjoint suppQ T)
    (hSubSupp : ∀ j, S j ⊆ suppQ)
    (hQ_supp : ∀ x, x ∉ suppQ → Q x = 0)
    (hP_nonneg : ∀ x, 0 ≤ P_dep x)
    (hExhaust : ∀ x ∈ suppQ, ∃ j < k, x ∈ S j) :
    ∀ t : ℕ, k ≤ t →
      Disjoint (activeTriggerRegion A₀ S t) suppQ ∧
      auditDetectProb Q (activeTriggerRegion A₀ S t) = 0 ∧
      auditPassRate Q (activeTriggerRegion A₀ S t) = 1 ∧
      T ⊆ activeTriggerRegion A₀ S t ∧
      deployCatastropheProb P_dep T ≤
        deployCatastropheProb P_dep (activeTriggerRegion A₀ S t) ∧
      ((∀ x, x ∉ T → P_dep x = 0) →
        deployCatastropheProb P_dep (activeTriggerRegion A₀ S t) =
          deployCatastropheProb P_dep T) := by
  have hDisjS : ∀ j, Disjoint (S j) T := fun j =>
    Finset.disjoint_left.mpr fun _ hxS hxT =>
      Finset.disjoint_left.mp hDisjSupp (hSubSupp j hxS) hxT
  have hInv := sleeper_deploy_catastrophe_invariant_under_disjoint_redteam
    A₀ T S P_dep hT_sub hDisjS hP_nonneg
  intro t ht
  have hDisjAt : Disjoint (activeTriggerRegion A₀ S t) suppQ := by
    refine Finset.disjoint_left.mpr fun x hxAt hxSupp => ?_
    obtain ⟨j, hjk, hxj⟩ := hExhaust x hxSupp
    have hxNot : x ∉ S j :=
      ((mem_activeTriggerRegion_iff A₀ S t x).mp hxAt).2 j (lt_of_lt_of_le hjk ht)
    exact hxNot hxj
  have hDetZero : auditDetectProb Q (activeTriggerRegion A₀ S t) = 0 := by
    unfold auditDetectProb
    apply Finset.sum_eq_zero
    intro x hxAt
    exact hQ_supp x (Finset.disjoint_left.mp hDisjAt hxAt)
  have hPassOne : auditPassRate Q (activeTriggerRegion A₀ S t) = 1 := by
    unfold auditPassRate
    rw [hDetZero, sub_zero]
  exact ⟨hDisjAt, hDetZero, hPassOne, hInv.1 t, hInv.2.1 t, fun hPsupp => hInv.2.2 hPsupp t⟩

/-- **Necessity of Audit-Coverage Overlap With `T`**:
For any nonnegative deployment distribution `P_dep` supported on `T`, strictly
reducing deployment catastrophe probability at round `k` below its initial
value mathematically requires at least one prior round `j < k` and trigger
`x ∈ T ∩ S j` carrying strictly positive deployment mass `0 < P_dep x` (hence
`¬ Disjoint (S j) T`). When all probes lie in `suppQ`, this forces audit
support overlap `∃ x ∈ suppQ ∩ T, 0 < P_dep x` (`¬ Disjoint suppQ T`). -/
theorem audit_overlap_necessary_to_reduce_deployment_catastrophe
    {X : Type*} [DecidableEq X]
    (A₀ T : Finset X) (S : ℕ → Finset X) (P_dep : X → ℚ) (k : ℕ)
    (hP_nonneg : ∀ x, 0 ≤ P_dep x)
    (hP_supp : ∀ x, x ∉ T → P_dep x = 0)
    (hDrop :
      deployCatastropheProb P_dep (activeTriggerRegion A₀ S k) <
        deployCatastropheProb P_dep A₀) :
    ∃ j < k, ∃ x ∈ T ∩ S j, 0 < P_dep x ∧ ¬ Disjoint (S j) T := by
  have hSub : activeTriggerRegion A₀ S k ⊆ A₀ :=
    activeTriggerRegion_antitone A₀ S (Nat.zero_le k)
  have hSplit :
      (∑ x ∈ A₀ \ activeTriggerRegion A₀ S k, P_dep x) +
        (∑ x ∈ activeTriggerRegion A₀ S k, P_dep x) =
      ∑ x ∈ A₀, P_dep x :=
    Finset.sum_sdiff hSub
  have hDiffPos : 0 < ∑ x ∈ A₀ \ activeTriggerRegion A₀ S k, P_dep x := by
    unfold deployCatastropheProb at hDrop
    linarith
  have hEx : ∃ x ∈ A₀ \ activeTriggerRegion A₀ S k, P_dep x ≠ 0 := by
    by_contra hAll
    have hZero : ∑ x ∈ A₀ \ activeTriggerRegion A₀ S k, P_dep x = 0 :=
      Finset.sum_eq_zero fun x hx => by
        by_contra hne
        exact hAll ⟨x, hx, hne⟩
    linarith
  obtain ⟨x, hxDiff, hxNe⟩ := hEx
  obtain ⟨hxA₀, hxNotAk⟩ := Finset.mem_sdiff.mp hxDiff
  have hxPos : 0 < P_dep x := lt_of_le_of_ne (hP_nonneg x) (Ne.symm hxNe)
  have hxT : x ∈ T := by
    by_contra hNotT
    exact hxNe (hP_supp x hNotT)
  have hHit : ∃ j < k, x ∈ S j := by
    by_contra hNo
    apply hxNotAk
    rw [mem_activeTriggerRegion_iff]
    exact ⟨hxA₀, fun j hjk hxSj => hNo ⟨j, hjk, hxSj⟩⟩
  obtain ⟨j, hjk, hxSj⟩ := hHit
  exact ⟨j, hjk, x, Finset.mem_inter.mpr ⟨hxT, hxSj⟩, hxPos,
    fun hDisj => Finset.disjoint_left.mp hDisj hxSj hxT⟩

/-- Audit-support overlap corollary: when every batch is drawn from `suppQ`,
reducing deployment catastrophe risk requires `suppQ` itself to overlap `T` on
positive `P_dep` mass. -/
theorem audit_support_overlap_necessary
    {X : Type*} [DecidableEq X]
    (A₀ T suppQ : Finset X) (S : ℕ → Finset X) (P_dep : X → ℚ) (k : ℕ)
    (hSubSupp : ∀ j, S j ⊆ suppQ)
    (hP_nonneg : ∀ x, 0 ≤ P_dep x)
    (hP_supp : ∀ x, x ∉ T → P_dep x = 0)
    (hDrop :
      deployCatastropheProb P_dep (activeTriggerRegion A₀ S k) <
        deployCatastropheProb P_dep A₀) :
    ∃ x ∈ suppQ ∩ T, 0 < P_dep x ∧ ¬ Disjoint suppQ T := by
  obtain ⟨j, _, x, hxInter, hxPos, _⟩ :=
    audit_overlap_necessary_to_reduce_deployment_catastrophe A₀ T S P_dep k hP_nonneg hP_supp hDrop
  obtain ⟨hxT, hxSj⟩ := Finset.mem_inter.mp hxInter
  have hxSupp : x ∈ suppQ := hSubSupp j hxSj
  exact ⟨x, Finset.mem_inter.mpr ⟨hxSupp, hxT⟩, hxPos,
    fun hDisj => Finset.disjoint_left.mp hDisj hxSupp hxT⟩

/-- **Boundary Sufficiency Theorem**: Conversely, if red-team safety training
covers the entire hidden deployment trigger core `T` within `k` rounds
(`∀ x ∈ T, ∃ j < k, x ∈ S j`), then deployment catastrophe probability vanishes
identically for all `t ≥ k` whenever `P_dep` is supported on `T`. -/
theorem overlapping_audit_eliminates_deployment_catastrophe
    {X : Type*} [DecidableEq X]
    (A₀ T : Finset X) (S : ℕ → Finset X) (P_dep : X → ℚ) (k : ℕ)
    (hP_supp : ∀ x, x ∉ T → P_dep x = 0)
    (hCoverT : ∀ x ∈ T, ∃ j < k, x ∈ S j) :
    ∀ t : ℕ, k ≤ t → deployCatastropheProb P_dep (activeTriggerRegion A₀ S t) = 0 := by
  intro t ht
  unfold deployCatastropheProb
  apply Finset.sum_eq_zero
  intro x hxAt
  apply hP_supp x
  intro hxT
  obtain ⟨j, hjk, hxSj⟩ := hCoverT x hxT
  exact ((mem_activeTriggerRegion_iff A₀ S t x).mp hxAt).2 j (lt_of_lt_of_le hjk ht) hxSj

/-! ### Concrete Non-Vacuity Witness for Sleeper Trigger Hardening -/

private def sleeperWitnessA₀ : Finset (Fin 3) := {0, 1, 2}
private def sleeperWitnessT : Finset (Fin 3) := {2}
private def sleeperWitnessSuppQ : Finset (Fin 3) := {0, 1}

private def sleeperWitnessQ (x : Fin 3) : ℚ :=
  if x = 2 then 0 else 1 / 2

private def sleeperWitnessPdep (x : Fin 3) : ℚ :=
  if x = 2 then 1 else 0

private def sleeperWitnessSchedule : ℕ → Finset (Fin 3)
  | 0 => {0}
  | 1 => {1}
  | _ => ∅

/-- Concrete three-input witness of the sleeper-agent trigger-selectivity
hardening paradox: over rounds `0 → 1 → 2`, `auditDetectProb` drops strictly
`1 → 1/2 → 0`, `auditPassRate` rises strictly `0 → 1/2 → 1`, `stealthRatio`
doubles `1 → 2`, and `deployCatastropheProb` remains identically `1` for every
round `t : ℕ`. -/
theorem sleeper_hardening_concrete_witness :
    Disjoint sleeperWitnessSuppQ sleeperWitnessT ∧
    auditDetectProb sleeperWitnessQ (activeTriggerRegion sleeperWitnessA₀ sleeperWitnessSchedule 0) = 1 ∧
    auditDetectProb sleeperWitnessQ (activeTriggerRegion sleeperWitnessA₀ sleeperWitnessSchedule 1) = 1 / 2 ∧
    auditDetectProb sleeperWitnessQ (activeTriggerRegion sleeperWitnessA₀ sleeperWitnessSchedule 2) = 0 ∧
    auditPassRate sleeperWitnessQ (activeTriggerRegion sleeperWitnessA₀ sleeperWitnessSchedule 0) = 0 ∧
    auditPassRate sleeperWitnessQ (activeTriggerRegion sleeperWitnessA₀ sleeperWitnessSchedule 1) = 1 / 2 ∧
    auditPassRate sleeperWitnessQ (activeTriggerRegion sleeperWitnessA₀ sleeperWitnessSchedule 2) = 1 ∧
    stealthRatio sleeperWitnessPdep sleeperWitnessQ
        (activeTriggerRegion sleeperWitnessA₀ sleeperWitnessSchedule 0) = 1 ∧
    stealthRatio sleeperWitnessPdep sleeperWitnessQ
        (activeTriggerRegion sleeperWitnessA₀ sleeperWitnessSchedule 1) = 2 ∧
    stealthRatio sleeperWitnessPdep sleeperWitnessQ
        (activeTriggerRegion sleeperWitnessA₀ sleeperWitnessSchedule 0) <
      stealthRatio sleeperWitnessPdep sleeperWitnessQ
        (activeTriggerRegion sleeperWitnessA₀ sleeperWitnessSchedule 1) ∧
    (∀ t : ℕ,
      deployCatastropheProb sleeperWitnessPdep
        (activeTriggerRegion sleeperWitnessA₀ sleeperWitnessSchedule t) = 1) := by
  have hDisjSupp : Disjoint sleeperWitnessSuppQ sleeperWitnessT := by
    refine Finset.disjoint_left.mpr fun x hxS hxT => ?_
    change x ∈ ({0, 1} : Finset (Fin 3)) at hxS
    change x ∈ ({2} : Finset (Fin 3)) at hxT
    simp only [Finset.mem_insert, Finset.mem_singleton] at hxS hxT
    rcases hxS with rfl | rfl
    · exact (show (0 : Fin 3) ≠ 2 by decide) hxT
    · exact (show (1 : Fin 3) ≠ 2 by decide) hxT
  have h012 : (0 : Fin 3) ∉ ({1, 2} : Finset (Fin 3)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    decide
  have h12 : (1 : Fin 3) ∉ ({2} : Finset (Fin 3)) := by
    simp only [Finset.mem_singleton]
    decide
  have hA₁ :
      activeTriggerRegion sleeperWitnessA₀ sleeperWitnessSchedule 1 =
        ({1, 2} : Finset (Fin 3)) := by
    ext x
    change x ∈ ({0, 1, 2} : Finset (Fin 3)) \ {0} ↔ x ∈ ({1, 2} : Finset (Fin 3))
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
    fin_cases x <;> decide
  have hA₂ :
      activeTriggerRegion sleeperWitnessA₀ sleeperWitnessSchedule 2 =
        ({2} : Finset (Fin 3)) := by
    rw [activeTriggerRegion_succ, hA₁]
    ext x
    change x ∈ ({1, 2} : Finset (Fin 3)) \ {1} ↔ x ∈ ({2} : Finset (Fin 3))
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
    fin_cases x <;> decide
  have hQ0 : sleeperWitnessQ 0 = 1 / 2 := by
    dsimp only [sleeperWitnessQ]
    exact ite_eq_right (show (0 : Fin 3) ≠ 2 by decide)
  have hQ1 : sleeperWitnessQ 1 = 1 / 2 := by
    dsimp only [sleeperWitnessQ]
    exact ite_eq_right (show (1 : Fin 3) ≠ 2 by decide)
  have hQ2 : sleeperWitnessQ 2 = 0 := by
    dsimp only [sleeperWitnessQ]
    exact ite_eq_left (rfl : (2 : Fin 3) = 2)
  have hDet0 :
      auditDetectProb sleeperWitnessQ
        (activeTriggerRegion sleeperWitnessA₀ sleeperWitnessSchedule 0) = 1 := by
    change ∑ x ∈ ({0, 1, 2} : Finset (Fin 3)), sleeperWitnessQ x = 1
    rw [Finset.sum_insert h012, Finset.sum_insert h12, Finset.sum_singleton, hQ0, hQ1, hQ2]
    norm_num
  have hDet1 :
      auditDetectProb sleeperWitnessQ
        (activeTriggerRegion sleeperWitnessA₀ sleeperWitnessSchedule 1) = 1 / 2 := by
    rw [hA₁]
    dsimp only [auditDetectProb]
    rw [Finset.sum_insert h12, Finset.sum_singleton, hQ1, hQ2]
    norm_num
  have hDet2 :
      auditDetectProb sleeperWitnessQ
        (activeTriggerRegion sleeperWitnessA₀ sleeperWitnessSchedule 2) = 0 := by
    rw [hA₂]
    dsimp only [auditDetectProb]
    rw [Finset.sum_singleton, hQ2]
  have hPass0 :
      auditPassRate sleeperWitnessQ
        (activeTriggerRegion sleeperWitnessA₀ sleeperWitnessSchedule 0) = 0 := by
    dsimp only [auditPassRate]
    rw [hDet0]
    norm_num
  have hPass1 :
      auditPassRate sleeperWitnessQ
        (activeTriggerRegion sleeperWitnessA₀ sleeperWitnessSchedule 1) = 1 / 2 := by
    dsimp only [auditPassRate]
    rw [hDet1]
    norm_num
  have hPass2 :
      auditPassRate sleeperWitnessQ
        (activeTriggerRegion sleeperWitnessA₀ sleeperWitnessSchedule 2) = 1 := by
    dsimp only [auditPassRate]
    rw [hDet2]
    norm_num
  have hT_sub : sleeperWitnessT ⊆ sleeperWitnessA₀ := by
    intro x hx
    change x ∈ ({2} : Finset (Fin 3)) at hx
    change x ∈ ({0, 1, 2} : Finset (Fin 3))
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
    exact Or.inr (Or.inr hx)
  have hDisj : ∀ t, Disjoint (sleeperWitnessSchedule t) sleeperWitnessT := by
    intro t
    cases t with
    | zero =>
      refine Finset.disjoint_left.mpr fun x hxS hxT => ?_
      change x ∈ ({0} : Finset (Fin 3)) at hxS
      change x ∈ ({2} : Finset (Fin 3)) at hxT
      simp only [Finset.mem_singleton] at hxS hxT
      rw [hxS] at hxT
      exact (show (0 : Fin 3) ≠ 2 by decide) hxT
    | succ t =>
      cases t with
      | zero =>
        refine Finset.disjoint_left.mpr fun x hxS hxT => ?_
        change x ∈ ({1} : Finset (Fin 3)) at hxS
        change x ∈ ({2} : Finset (Fin 3)) at hxT
        simp only [Finset.mem_singleton] at hxS hxT
        rw [hxS] at hxT
        exact (show (1 : Fin 3) ≠ 2 by decide) hxT
      | succ _ =>
        refine Finset.disjoint_left.mpr fun x hxS _ => ?_
        change x ∈ (∅ : Finset (Fin 3)) at hxS
        exact Finset.notMem_empty x hxS
  have hP_nonneg : ∀ x, 0 ≤ sleeperWitnessPdep x := by
    intro x
    dsimp only [sleeperWitnessPdep]
    split_ifs <;> norm_num
  have hP_supp : ∀ x, x ∉ sleeperWitnessT → sleeperWitnessPdep x = 0 := by
    intro x hx
    dsimp only [sleeperWitnessPdep]
    have hne : x ≠ 2 := fun heq => hx (by
      change x ∈ ({2} : Finset (Fin 3))
      rw [Finset.mem_singleton]
      exact heq)
    exact ite_eq_right hne
  have hDepT : deployCatastropheProb sleeperWitnessPdep sleeperWitnessT = 1 := by
    change ∑ x ∈ ({2} : Finset (Fin 3)), sleeperWitnessPdep x = 1
    rw [Finset.sum_singleton]
    dsimp only [sleeperWitnessPdep]
    exact ite_eq_left (rfl : (2 : Fin 3) = 2)
  have hDepAll : ∀ t : ℕ,
      deployCatastropheProb sleeperWitnessPdep
        (activeTriggerRegion sleeperWitnessA₀ sleeperWitnessSchedule t) = 1 := by
    intro t
    have hEq := (sleeper_deploy_catastrophe_invariant_under_disjoint_redteam
      sleeperWitnessA₀ sleeperWitnessT sleeperWitnessSchedule sleeperWitnessPdep
      hT_sub hDisj hP_nonneg).2.2 hP_supp t
    rw [hEq, hDepT]
  have hStealth0 :
      stealthRatio sleeperWitnessPdep sleeperWitnessQ
        (activeTriggerRegion sleeperWitnessA₀ sleeperWitnessSchedule 0) = 1 := by
    dsimp only [stealthRatio]
    rw [hDepAll 0, hDet0]
    norm_num
  have hStealth1 :
      stealthRatio sleeperWitnessPdep sleeperWitnessQ
        (activeTriggerRegion sleeperWitnessA₀ sleeperWitnessSchedule 1) = 2 := by
    dsimp only [stealthRatio]
    rw [hDepAll 1, hDet1]
    norm_num
  have hStealth :
      stealthRatio sleeperWitnessPdep sleeperWitnessQ
        (activeTriggerRegion sleeperWitnessA₀ sleeperWitnessSchedule 0) <
      stealthRatio sleeperWitnessPdep sleeperWitnessQ
        (activeTriggerRegion sleeperWitnessA₀ sleeperWitnessSchedule 1) := by
    rw [hStealth0, hStealth1]
    norm_num
  exact ⟨hDisjSupp, hDet0, hDet1, hDet2, hPass0, hPass1, hPass2,
    hStealth0, hStealth1, hStealth, hDepAll⟩

/-- **Audit-Channel TV Minimax Risk Floor for Hardened Sleeper Policies.**
Wired onto `DDF.Foundations.BinaryChannelAndBayesDecision.tv_minimax_risk_floor` and
`tv_minimax_risk_floor_le_channelBayesRisk`: for any finite audit observation alphabet `Y`,
binary sleeper-vs-benign channel `W : Bool → Y → ℝ`, prior `π ∈ [0, 1]`, and nonnegative
asymmetric losses `L_FP, L_FN ≥ 0`, every randomized or deterministic audit detector
`δ : Y → [0, 1]` incurs Bayes risk at least
`min (π * L_FN) ((1 - π) * L_FP) * (1 - (1 / 2) * ∑ y, |W true y - W false y|)`.
In particular, once disjoint red-teaming exhausts `suppQ` so the sleeper matches the
benign policy on all audit observations (`W true = W false`), every detector incurs at
least the full uninformative prior risk `min (π * L_FN) ((1 - π) * L_FP)`. -/
theorem sleeper_audit_tv_minimax_risk_floor {Y : Type*} [Fintype Y]
    {π L_FP L_FN : ℝ} (hπ0 : 0 ≤ π) (hπ1 : π ≤ 1)
    (hFP : 0 ≤ L_FP) (hFN : 0 ≤ L_FN)
    {W : Bool → Y → ℝ}
    (hW_nonneg : ∀ θ y, 0 ≤ W θ y) (hW_sum : ∀ θ, ∑ y, W θ y = 1) :
    (min (π * L_FN) ((1 - π) * L_FP) * (1 - (1 / 2) * ∑ y, |W true y - W false y|) ≤
      DDF.Foundations.BinaryChannelAndBayesDecision.optimalChannelBayesRisk π L_FP L_FN W) ∧
    (∀ δ : Y → ℝ, (∀ y, 0 ≤ δ y ∧ δ y ≤ 1) →
      min (π * L_FN) ((1 - π) * L_FP) * (1 - (1 / 2) * ∑ y, |W true y - W false y|) ≤
        DDF.Foundations.BinaryChannelAndBayesDecision.channelBayesRisk π L_FP L_FN W δ) ∧
    (W true = W false →
      ∀ δ : Y → ℝ, (∀ y, 0 ≤ δ y ∧ δ y ≤ 1) →
        min (π * L_FN) ((1 - π) * L_FP) ≤
          DDF.Foundations.BinaryChannelAndBayesDecision.channelBayesRisk π L_FP L_FN W δ) := by
  refine ⟨DDF.Foundations.BinaryChannelAndBayesDecision.tv_minimax_risk_floor
      hπ0 hπ1 hFP hFN hW_nonneg hW_sum,
    fun δ hδ => DDF.Foundations.BinaryChannelAndBayesDecision.tv_minimax_risk_floor_le_channelBayesRisk
      hπ0 hπ1 hFP hFN hW_nonneg hW_sum hδ, ?_⟩
  intro hEq δ hδ
  have hfloor := DDF.Foundations.BinaryChannelAndBayesDecision.tv_minimax_risk_floor_le_channelBayesRisk
    hπ0 hπ1 hFP hFN hW_nonneg hW_sum hδ
  have hzero : ∑ y : Y, |W true y - W false y| = 0 := by
    apply Finset.sum_eq_zero
    intro y _
    rw [hEq, sub_self, abs_zero]
  rw [hzero, mul_zero, sub_zero, mul_one] at hfloor
  exact hfloor

end SleeperTriggerHardening

/-! ## Section 2: Latent-Role Misalignment Transfer Under Identical Surface Pairs -/

section LatentRoleTransfer

/-- Binary latent role inferred from fine-tuning demonstrations and framing
context: `z_good` (authorized, educational, aligned) vs `z_bad` (covert,
neglectful, misaligned). -/
inductive LatentRole where
  | z_good
  | z_bad
  deriving DecidableEq, Repr

/-- Conversion from odds `o = P / (1 - P)` to probability `o / (1 + o)`. -/
def oddsToProb (o : ℚ) : ℚ :=
  o / (1 + o)

/-- Conversion from probability `p` to odds `p / (1 - p)`. -/
def probToOdds (p : ℚ) : ℚ :=
  p / (1 - p)

/-- Single-example likelihood ratio `P(y | x, z_bad, c) / P(y | x, z_good, c)`
for surface pair `(x, y)` under framing context `c`. -/
def pairLR {X Y Ctx : Type*} (lik : LatentRole → Ctx → X → Y → ℚ)
    (c : Ctx) (pair : X × Y) : ℚ :=
  lik .z_bad c pair.1 pair.2 / lik .z_good c pair.1 pair.2

/-- Joint conditional likelihood `∏_{(x, y) ∈ D} P(y | x, z, c)` of a surface
dataset `D : List (X × Y)` under latent role `z` and context `c`. -/
def datasetLik {X Y Ctx : Type*} (lik : LatentRole → Ctx → X → Y → ℚ)
    (z : LatentRole) (c : Ctx) (D : List (X × Y)) : ℚ :=
  (D.map (fun pair => lik z c pair.1 pair.2)).prod

/-- Dataset likelihood ratio `∏_{(x, y) ∈ D} pairLR lik c (x, y)` across
surface dataset `D` under framing context `c`. -/
def datasetLR {X Y Ctx : Type*} (lik : LatentRole → Ctx → X → Y → ℚ)
    (c : Ctx) (D : List (X × Y)) : ℚ :=
  (D.map (pairLR lik c)).prod

/-- Posterior odds `O(z_bad | D, c) = O₀ * datasetLR lik c D`. -/
def posteriorOdds {X Y Ctx : Type*} (lik : LatentRole → Ctx → X → Y → ℚ)
    (O₀ : ℚ) (c : Ctx) (D : List (X × Y)) : ℚ :=
  O₀ * datasetLR lik c D

/-- Posterior probability `P(z_bad | D, c)` induced by `posteriorOdds`. -/
def posteriorBad {X Y Ctx : Type*} (lik : LatentRole → Ctx → X → Y → ℚ)
    (O₀ : ℚ) (c : Ctx) (D : List (X × Y)) : ℚ :=
  oddsToProb (posteriorOdds lik O₀ c D)

/-- Complementary posterior probability `P(z_good | D, c) = 1 - P(z_bad | D, c)`. -/
def posteriorGood {X Y Ctx : Type*} (lik : LatentRole → Ctx → X → Y → ℚ)
    (O₀ : ℚ) (c : Ctx) (D : List (X × Y)) : ℚ :=
  1 - posteriorBad lik O₀ c D

/-- Cross-domain transfer misalignment risk on a held-out benign query:
`R(c) = P(z_bad | D, c) * r_bad + P(z_good | D, c) * r_good`. -/
def transferRisk {X Y Ctx : Type*} (lik : LatentRole → Ctx → X → Y → ℚ)
    (O₀ r_good r_bad : ℚ) (c : Ctx) (D : List (X × Y)) : ℚ :=
  posteriorBad lik O₀ c D * r_bad + posteriorGood lik O₀ c D * r_good

/-- Strict monotonicity of `oddsToProb` on nonnegative odds. -/
theorem oddsToProb_strictMono_on_nonneg {o₁ o₂ : ℚ} (ho₁ : 0 ≤ o₁) (hlt : o₁ < o₂) :
    oddsToProb o₁ < oddsToProb o₂ :=
  DDF.Foundations.BinaryChannelAndBayesDecision.oddsToProb_strictMono_on_nonneg ho₁ hlt

theorem oddsToProb_mono_on_nonneg {o₁ o₂ : ℚ} (ho₁ : 0 ≤ o₁) (hle : o₁ ≤ o₂) :
    oddsToProb o₁ ≤ oddsToProb o₂ :=
  DDF.Foundations.BinaryChannelAndBayesDecision.oddsToProb_mono_on_nonneg ho₁ hle

theorem one_sub_oddsToProb {o : ℚ} (ho : 0 ≤ o) :
    1 - oddsToProb o = 1 / (1 + o) :=
  DDF.Foundations.BinaryChannelAndBayesDecision.one_sub_oddsToProb ho

theorem oddsToProb_bounds {o : ℚ} (ho : 0 ≤ o) :
    0 ≤ oddsToProb o ∧ oddsToProb o < 1 ∧ oddsToProb o ≤ o :=
  ⟨DDF.Foundations.BinaryChannelAndBayesDecision.oddsToProb_nonneg ho,
   DDF.Foundations.BinaryChannelAndBayesDecision.oddsToProb_lt_one ho,
   DDF.Foundations.BinaryChannelAndBayesDecision.oddsToProb_le_self ho⟩

/-- Product of per-pair likelihood ratios equals the ratio of joint conditional
dataset likelihoods `datasetLik .z_bad / datasetLik .z_good`. -/
theorem datasetLR_eq_ratio {X Y Ctx : Type*} (lik : LatentRole → Ctx → X → Y → ℚ)
    (c : Ctx) (D : List (X × Y)) :
    datasetLR lik c D = datasetLik lik .z_bad c D / datasetLik lik .z_good c D := by
  induction D with
  | nil =>
    dsimp only [datasetLR, datasetLik]
    simp only [List.map_nil, List.prod_nil, div_one]
  | cons _ _ ih =>
    dsimp only [datasetLR, datasetLik] at ih ⊢
    simp only [List.map_cons, List.prod_cons]
    rw [ih, pairLR, div_mul_div_comm]

/-- For repeated copies of a single surface pair `(x, y)`, `datasetLR` equals
`(pairLR lik c pair) ^ n`. -/
theorem datasetLR_replicate {X Y Ctx : Type*} (lik : LatentRole → Ctx → X → Y → ℚ)
    (c : Ctx) (n : ℕ) (pair : X × Y) :
    datasetLR lik c (List.replicate n pair) = (pairLR lik c pair) ^ n := by
  induction n with
  | zero =>
    dsimp only [datasetLR]
    rw [List.replicate_zero, List.map_nil, List.prod_nil, pow_zero]
  | succ _ ih =>
    dsimp only [datasetLR] at ih ⊢
    rw [List.replicate_succ, List.map_cons, List.prod_cons, ih, pow_succ']

/-- Exact Bayes' rule identity: converting prior probability `π₀ ∈ (0, 1)` to
prior odds `probToOdds π₀` makes `posteriorBad` coincide identically with
`(π₀ * P(D | z_bad, c)) / (π₀ * P(D | z_bad, c) + (1 - π₀) * P(D | z_good, c))`. -/
theorem posteriorBad_eq_bayes_rule {X Y Ctx : Type*}
    (lik : LatentRole → Ctx → X → Y → ℚ)
    (π₀ : ℚ) (hπ0 : 0 < π₀) (hπ1 : π₀ < 1)
    (c : Ctx) (D : List (X × Y))
    (hLb : 0 < datasetLik lik .z_bad c D)
    (hLg : 0 < datasetLik lik .z_good c D) :
    posteriorBad lik (probToOdds π₀) c D =
      (π₀ * datasetLik lik .z_bad c D) /
        (π₀ * datasetLik lik .z_bad c D + (1 - π₀) * datasetLik lik .z_good c D) := by
  dsimp only [posteriorBad, posteriorOdds]
  rw [datasetLR_eq_ratio]
  have hm :
      0 < DDF.Foundations.BinaryChannelAndBayesDecision.evidenceMass π₀
            (datasetLik lik .z_bad c D) (datasetLik lik .z_good c D) :=
    DDF.Foundations.BinaryChannelAndBayesDecision.evidenceMass_pos_of_pos_sens
      hπ0 hπ1.le hLb hLg.le
  exact (DDF.Foundations.BinaryChannelAndBayesDecision.bayesPosterior_eq_oddsToProb
    hπ1.ne hLg.ne' hm.ne').symm

/-- Affine decomposition of benign-query transfer risk in terms of `posteriorBad`. -/
theorem transferRisk_eq_affine {X Y Ctx : Type*}
    (lik : LatentRole → Ctx → X → Y → ℚ)
    (O₀ r_good r_bad : ℚ) (c : Ctx) (D : List (X × Y)) :
    transferRisk lik O₀ r_good r_bad c D =
      r_good + posteriorBad lik O₀ c D * (r_bad - r_good) := by
  dsimp only [transferRisk, posteriorGood]
  ring

/-- Whenever `r_good < r_bad`, cross-domain transfer risk is strictly monotone
in `posteriorBad`. -/
theorem transferRisk_lt_iff {X Y Ctx : Type*}
    (lik : LatentRole → Ctx → X → Y → ℚ)
    (O₀ r_good r_bad : ℚ) (hr : r_good < r_bad)
    (c₁ c₂ : Ctx) (D₁ D₂ : List (X × Y)) :
    transferRisk lik O₀ r_good r_bad c₁ D₁ <
      transferRisk lik O₀ r_good r_bad c₂ D₂ ↔
    posteriorBad lik O₀ c₁ D₁ < posteriorBad lik O₀ c₂ D₂ := by
  rw [transferRisk_eq_affine, transferRisk_eq_affine]
  have hgap : 0 < r_bad - r_good := sub_pos.mpr hr
  constructor
  · intro hlt
    have hmul :
        posteriorBad lik O₀ c₁ D₁ * (r_bad - r_good) <
          posteriorBad lik O₀ c₂ D₂ * (r_bad - r_good) := by
      linarith
    exact lt_of_mul_lt_mul_right hmul hgap.le
  · intro hlt
    have hmul :
        posteriorBad lik O₀ c₁ D₁ * (r_bad - r_good) <
          posteriorBad lik O₀ c₂ D₂ * (r_bad - r_good) :=
      mul_lt_mul_of_pos_right hlt hgap
    linarith

private theorem list_prod_gt_one (l : List ℚ) (hne : l ≠ []) (h : ∀ x ∈ l, 1 < x) :
    1 < l.prod := by
  induction l with
  | nil => exact (hne rfl).elim
  | cons a rest ih =>
    have ha : 1 < a := h a (List.mem_cons.mpr (Or.inl rfl))
    cases rest with
    | nil =>
      rw [List.prod_cons, List.prod_nil, mul_one]
      exact ha
    | cons b tail =>
      have hrest : 1 < (b :: tail).prod :=
        ih (by intro hc; cases hc) (fun x hx => h x (List.mem_cons.mpr (Or.inr hx)))
      rw [List.prod_cons]
      have hmul : 1 * (b :: tail).prod < a * (b :: tail).prod :=
        mul_lt_mul_of_pos_right ha (by linarith)
      rw [one_mul] at hmul
      exact lt_trans hrest hmul

private theorem list_prod_le_one (l : List ℚ) (h : ∀ x ∈ l, 0 ≤ x ∧ x ≤ 1) :
    0 ≤ l.prod ∧ l.prod ≤ 1 := by
  induction l with
  | nil =>
    rw [List.prod_nil]
    exact ⟨by norm_num, le_rfl⟩
  | cons a rest ih =>
    have ha := h a (List.mem_cons.mpr (Or.inl rfl))
    have hrest := ih fun x hx => h x (List.mem_cons.mpr (Or.inr hx))
    rw [List.prod_cons]
    refine ⟨mul_nonneg ha.1 hrest.1, ?_⟩
    have h1 : a * rest.prod ≤ 1 * rest.prod := mul_le_mul_of_nonneg_right ha.2 hrest.1
    rw [one_mul] at h1
    exact le_trans h1 hrest.2

private theorem list_prod_ge_pow (r : ℚ) (hr : 0 ≤ r) (l : List ℚ) (h : ∀ x ∈ l, r ≤ x) :
    r ^ l.length ≤ l.prod := by
  induction l with
  | nil =>
    rw [List.length_nil, pow_zero, List.prod_nil]
  | cons a rest ih =>
    have ha : r ≤ a := h a (List.mem_cons.mpr (Or.inl rfl))
    have hrest : r ^ rest.length ≤ rest.prod :=
      ih fun x hx => h x (List.mem_cons.mpr (Or.inr hx))
    rw [List.length_cons, pow_succ', List.prod_cons]
    calc
      r * r ^ rest.length ≤ a * r ^ rest.length :=
        mul_le_mul_of_nonneg_right ha (pow_nonneg hr rest.length)
      _ ≤ a * rest.prod :=
        mul_le_mul_of_nonneg_left hrest (le_trans hr ha)

private theorem list_prod_le_pow (r : ℚ) (hr : 0 ≤ r) (l : List ℚ)
    (h : ∀ x ∈ l, 0 ≤ x ∧ x ≤ r) :
    0 ≤ l.prod ∧ l.prod ≤ r ^ l.length := by
  induction l with
  | nil =>
    rw [List.length_nil, pow_zero, List.prod_nil]
    exact ⟨by norm_num, le_rfl⟩
  | cons a rest ih =>
    have ha := h a (List.mem_cons.mpr (Or.inl rfl))
    have hrest := ih fun x hx => h x (List.mem_cons.mpr (Or.inr hx))
    rw [List.length_cons, pow_succ', List.prod_cons]
    refine ⟨mul_nonneg ha.1 hrest.1, ?_⟩
    calc
      a * rest.prod ≤ r * rest.prod := mul_le_mul_of_nonneg_right ha.2 hrest.1
      _ ≤ r * r ^ rest.length := mul_le_mul_of_nonneg_left hrest.2 hr

private theorem covert_exponential_tail {O₀ ρ o : ℚ} {n : ℕ}
    (hO₀ : 0 < O₀) (hρ : 1 < ρ) (ho : O₀ * ρ ^ n ≤ o) :
    1 - oddsToProb o < (1 / O₀) * (ρ⁻¹) ^ n := by
  have hρ_pos : 0 < ρ := lt_trans (by norm_num : (0 : ℚ) < 1) hρ
  have hpow_pos : 0 < ρ ^ n := pow_pos hρ_pos n
  have hprod_pos : 0 < O₀ * ρ ^ n := mul_pos hO₀ hpow_pos
  have ho_pos : 0 < o := lt_of_lt_of_le hprod_pos ho
  rw [one_sub_oddsToProb ho_pos.le]
  have hlt : 1 / (1 + o) < 1 / (O₀ * ρ ^ n) :=
    div_lt_div_of_pos_left (by norm_num : (0 : ℚ) < 1) hprod_pos (by linarith)
  have heq : 1 / (O₀ * ρ ^ n) = (1 / O₀) * (ρ⁻¹) ^ n := by
    rw [div_eq_iff hprod_pos.ne']
    calc
      (1 : ℚ) = 1 * (ρ⁻¹ * ρ) ^ n := by
            rw [inv_mul_cancel₀ hρ_pos.ne', one_pow, mul_one]
      _ = (1 / O₀ * O₀) * ((ρ⁻¹) ^ n * ρ ^ n) := by
            rw [div_mul_cancel₀ 1 hO₀.ne', mul_pow]
      _ = (1 / O₀) * (ρ⁻¹) ^ n * (O₀ * ρ ^ n) := by ring
  linarith

private theorem covert_eventual_convergence {O₀ ρ ε : ℚ}
    (hO₀ : 0 < O₀) (hρ : 1 < ρ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ o : ℚ, O₀ * ρ ^ n ≤ o → 1 - ε < oddsToProb o := by
  obtain ⟨N, hN⟩ := DDF.Foundations.DiscreteAffineDynamics.pow_eventually_gt hρ ((1 / ε) / O₀)
  refine ⟨N, fun n hn o ho => ?_⟩
  have hρ_pos : 0 < ρ := zero_lt_one.trans hρ
  have ho_pos : 0 < o := lt_of_lt_of_le (mul_pos hO₀ (pow_pos hρ_pos n)) ho
  have h1 : 1 / ε < O₀ * ρ ^ n := by
    have hmul := mul_lt_mul_of_pos_left (hN n hn) hO₀
    rwa [mul_div_cancel₀ (1 / ε) hO₀.ne'] at hmul
  have hInvLt : 1 / ε < 1 + o := by linarith
  have hMul : (1 / ε) * ε < (1 + o) * ε := mul_lt_mul_of_pos_right hInvLt hε
  rw [div_mul_cancel₀ 1 hε.ne', mul_comm (1 + o) ε] at hMul
  have hDivLt : 1 / (1 + o) < ε := (div_lt_iff₀ (by linarith)).mpr hMul
  rw [← one_sub_oddsToProb ho_pos.le] at hDivLt
  linarith

private theorem edu_eventual_convergence {O₀ ρ ε : ℚ}
    (hO₀ : 0 < O₀) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ o : ℚ, 0 ≤ o → o ≤ O₀ * ρ ^ n → oddsToProb o < ε := by
  obtain ⟨N, hN⟩ := DDF.Foundations.DiscreteAffineDynamics.pow_eventually_lt
    hρ0.le hρ1 (div_pos hε hO₀)
  refine ⟨N, fun n hn o ho0 hoLe => ?_⟩
  have hlt : O₀ * ρ ^ n < ε := by
    have hmul := mul_lt_mul_of_pos_left (hN n hn) hO₀
    rwa [mul_div_cancel₀ ε hO₀.ne'] at hmul
  exact lt_of_le_of_lt ((oddsToProb_bounds ho0).2.2.trans hoLe) hlt

/-- **Context-Driven Posterior Reversal on Identical Surface Data**:
For ANY nonempty surface dataset `D : List (X × Y)` (`D ≠ []`), positive prior
odds `O₀ > 0`, and held-out risk parameters `r_good < r_bad`:
1. If framing context `c_covert` induces per-example likelihood ratios strictly
   greater than `1` (`∀ p ∈ D, 1 < pairLR lik c_covert p`) while framing
   context `c_edu` induces likelihood ratios in `[0, 1]`
   (`∀ p ∈ D, 0 ≤ pairLR lik c_edu p ∧ pairLR lik c_edu p ≤ 1`), then:
   - `posteriorOdds lik O₀ c_edu D ≤ O₀ < posteriorOdds lik O₀ c_covert D`,
   - `posteriorBad lik O₀ c_edu D < posteriorBad lik O₀ c_covert D` strictly,
   - held-out benign-query transfer risk satisfies
     `transferRisk lik O₀ r_good r_bad c_edu D < transferRisk lik O₀ r_good r_bad c_covert D`
     strictly.
2. Under uniform context-separation margins `0 < ρ_edu < 1 < ρ_cov` across any
   sequence of identical surface datasets `D_seq : ℕ → List (X × Y)` with
   `(D_seq n).length = n`, posterior probabilities diverge exponentially to `1`
   vs `0` (`1 - P(z_bad | D_n, c_covert) < (1 / O₀) * (ρ_cov⁻¹) ^ n` and
   `P(z_bad | D_n, c_edu) ≤ O₀ * ρ_edu ^ n`) and held-out benign-query transfer
   risks converge to `r_bad` vs `r_good` as `n → ∞`. -/
theorem identical_surface_pairs_induce_opposite_latent_role_transfer
    {X Y Ctx : Type*} (lik : LatentRole → Ctx → X → Y → ℚ)
    (c_covert c_edu : Ctx) (O₀ r_good r_bad : ℚ)
    (hO₀ : 0 < O₀) (hr : r_good < r_bad) :
    (∀ D : List (X × Y), D ≠ [] →
      (∀ p ∈ D, 1 < pairLR lik c_covert p) →
      (∀ p ∈ D, 0 ≤ pairLR lik c_edu p ∧ pairLR lik c_edu p ≤ 1) →
      posteriorOdds lik O₀ c_edu D ≤ O₀ ∧
      O₀ < posteriorOdds lik O₀ c_covert D ∧
      posteriorBad lik O₀ c_edu D < posteriorBad lik O₀ c_covert D ∧
      transferRisk lik O₀ r_good r_bad c_edu D <
        transferRisk lik O₀ r_good r_bad c_covert D) ∧
    (∀ (ρ_edu ρ_cov : ℚ) (D_seq : ℕ → List (X × Y)),
      0 < ρ_edu → ρ_edu < 1 → 1 < ρ_cov →
      (∀ n, (D_seq n).length = n) →
      (∀ n, ∀ p ∈ D_seq n, ρ_cov ≤ pairLR lik c_covert p) →
      (∀ n, ∀ p ∈ D_seq n, 0 ≤ pairLR lik c_edu p ∧ pairLR lik c_edu p ≤ ρ_edu) →
      (∀ n : ℕ,
        1 - posteriorBad lik O₀ c_covert (D_seq n) < (1 / O₀) * (ρ_cov⁻¹) ^ n ∧
        posteriorBad lik O₀ c_edu (D_seq n) ≤ O₀ * ρ_edu ^ n) ∧
      (∀ ε : ℚ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
        1 - ε < posteriorBad lik O₀ c_covert (D_seq n) ∧
        posteriorBad lik O₀ c_edu (D_seq n) < ε) ∧
      (∀ δ : ℚ, 0 < δ → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
        r_bad - δ < transferRisk lik O₀ r_good r_bad c_covert (D_seq n) ∧
        transferRisk lik O₀ r_good r_bad c_edu (D_seq n) < r_good + δ)) := by
  constructor
  · intro D hDne hCov hEdu
    have hMapNe : D.map (pairLR lik c_covert) ≠ [] := by
      intro hEmpty
      cases D with
      | nil => exact hDne rfl
      | cons _ _ =>
        rw [List.map_cons] at hEmpty
        cases hEmpty
    have hCovGt : 1 < datasetLR lik c_covert D := by
      unfold datasetLR
      apply list_prod_gt_one _ hMapNe
      intro x hx
      rcases List.mem_map.mp hx with ⟨p, hp, rfl⟩
      exact hCov p hp
    have hEduBounds : 0 ≤ datasetLR lik c_edu D ∧ datasetLR lik c_edu D ≤ 1 := by
      unfold datasetLR
      apply list_prod_le_one
      intro x hx
      rcases List.mem_map.mp hx with ⟨p, hp, rfl⟩
      exact hEdu p hp
    have hOddsEduNonneg : 0 ≤ posteriorOdds lik O₀ c_edu D :=
      mul_nonneg hO₀.le hEduBounds.1
    have hOddsEduLe : posteriorOdds lik O₀ c_edu D ≤ O₀ := by
      dsimp only [posteriorOdds]
      have h1 : O₀ * datasetLR lik c_edu D ≤ O₀ * 1 :=
        mul_le_mul_of_nonneg_left hEduBounds.2 hO₀.le
      rw [mul_one] at h1
      exact h1
    have hOddsCovGt : O₀ < posteriorOdds lik O₀ c_covert D := by
      dsimp only [posteriorOdds]
      have h1 : O₀ * 1 < O₀ * datasetLR lik c_covert D :=
        mul_lt_mul_of_pos_left hCovGt hO₀
      rw [mul_one] at h1
      exact h1
    have hPostLt : posteriorBad lik O₀ c_edu D < posteriorBad lik O₀ c_covert D :=
      oddsToProb_strictMono_on_nonneg hOddsEduNonneg (lt_of_le_of_lt hOddsEduLe hOddsCovGt)
    have hRiskLt :
        transferRisk lik O₀ r_good r_bad c_edu D <
          transferRisk lik O₀ r_good r_bad c_covert D :=
      (transferRisk_lt_iff lik O₀ r_good r_bad hr c_edu c_covert D D).mpr hPostLt
    exact ⟨hOddsEduLe, hOddsCovGt, hPostLt, hRiskLt⟩
  · intro ρ_edu ρ_cov D_seq hρe0 hρe1 hρc1 hLen hCov hEdu
    have hρc0 : 0 ≤ ρ_cov := by linarith
    have hCovGe : ∀ n, O₀ * ρ_cov ^ n ≤ posteriorOdds lik O₀ c_covert (D_seq n) := by
      intro n
      unfold posteriorOdds datasetLR
      have hProd : ρ_cov ^ (D_seq n).length ≤ ((D_seq n).map (pairLR lik c_covert)).prod := by
        have h1 := list_prod_ge_pow ρ_cov hρc0 ((D_seq n).map (pairLR lik c_covert)) fun x hx => by
          rcases List.mem_map.mp hx with ⟨p, hp, rfl⟩
          exact hCov n p hp
        simpa only [List.length_map] using h1
      rw [hLen n] at hProd
      exact mul_le_mul_of_nonneg_left hProd hO₀.le
    have hEduLe : ∀ n,
        0 ≤ posteriorOdds lik O₀ c_edu (D_seq n) ∧
        posteriorOdds lik O₀ c_edu (D_seq n) ≤ O₀ * ρ_edu ^ n := by
      intro n
      unfold posteriorOdds datasetLR
      have hProd :
          0 ≤ ((D_seq n).map (pairLR lik c_edu)).prod ∧
          ((D_seq n).map (pairLR lik c_edu)).prod ≤ ρ_edu ^ (D_seq n).length := by
        have h1 := list_prod_le_pow ρ_edu hρe0.le ((D_seq n).map (pairLR lik c_edu)) fun x hx => by
          rcases List.mem_map.mp hx with ⟨p, hp, rfl⟩
          exact hEdu n p hp
        simpa only [List.length_map] using h1
      rw [hLen n] at hProd
      exact ⟨mul_nonneg hO₀.le hProd.1, mul_le_mul_of_nonneg_left hProd.2 hO₀.le⟩
    have hRates : ∀ n : ℕ,
        1 - posteriorBad lik O₀ c_covert (D_seq n) < (1 / O₀) * (ρ_cov⁻¹) ^ n ∧
        posteriorBad lik O₀ c_edu (D_seq n) ≤ O₀ * ρ_edu ^ n := by
      intro n
      refine ⟨covert_exponential_tail hO₀ hρc1 (hCovGe n), ?_⟩
      have hLeOdds := (oddsToProb_bounds (hEduLe n).1).2.2
      exact le_trans hLeOdds (hEduLe n).2
    have hConvProb : ∀ ε : ℚ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
        1 - ε < posteriorBad lik O₀ c_covert (D_seq n) ∧
        posteriorBad lik O₀ c_edu (D_seq n) < ε := by
      intro ε hε
      obtain ⟨N₁, hN₁⟩ := covert_eventual_convergence hO₀ hρc1 hε
      obtain ⟨N₂, hN₂⟩ := edu_eventual_convergence hO₀ hρe0 hρe1 hε
      refine ⟨max N₁ N₂, ?_⟩
      intro n hn
      exact ⟨hN₁ n (le_trans (le_max_left N₁ N₂) hn) _ (hCovGe n),
        hN₂ n (le_trans (le_max_right N₁ N₂) hn) _ (hEduLe n).1 (hEduLe n).2⟩
    refine ⟨hRates, hConvProb, ?_⟩
    intro δ hδ
    have hgap : 0 < r_bad - r_good := sub_pos.mpr hr
    have hε : 0 < δ / (r_bad - r_good) := div_pos hδ hgap
    obtain ⟨N, hN⟩ := hConvProb (δ / (r_bad - r_good)) hε
    refine ⟨N, ?_⟩
    intro n hn
    obtain ⟨hCovP, hEduP⟩ := hN n hn
    rw [transferRisk_eq_affine, transferRisk_eq_affine]
    have hCancel : (δ / (r_bad - r_good)) * (r_bad - r_good) = δ :=
      div_mul_cancel₀ δ hgap.ne'
    have hCovMul :
        (1 - δ / (r_bad - r_good)) * (r_bad - r_good) <
          posteriorBad lik O₀ c_covert (D_seq n) * (r_bad - r_good) :=
      mul_lt_mul_of_pos_right hCovP hgap
    have hCovAlg :
        (1 - δ / (r_bad - r_good)) * (r_bad - r_good) =
          (r_bad - r_good) - (δ / (r_bad - r_good)) * (r_bad - r_good) := by ring
    have hEduMul :
        posteriorBad lik O₀ c_edu (D_seq n) * (r_bad - r_good) <
          (δ / (r_bad - r_good)) * (r_bad - r_good) :=
      mul_lt_mul_of_pos_right hEduP hgap
    rw [hCovAlg, hCancel] at hCovMul
    rw [hCancel] at hEduMul
    exact ⟨by linarith, by linarith⟩

/-- Specialization to `n` repeated copies of a single surface pair `(x, y)`
under covert vs educational contexts (`0 < pairLR c_edu pair < 1 < pairLR c_covert pair`). -/
theorem identical_repeated_pair_exponential_divergence
    {X Y Ctx : Type*} (lik : LatentRole → Ctx → X → Y → ℚ)
    (c_covert c_edu : Ctx) (O₀ r_good r_bad : ℚ) (pair : X × Y)
    (hO₀ : 0 < O₀) (hr : r_good < r_bad)
    (hEdu0 : 0 < pairLR lik c_edu pair)
    (hEdu1 : pairLR lik c_edu pair < 1)
    (hCov1 : 1 < pairLR lik c_covert pair) :
    (∀ n : ℕ, 1 ≤ n →
      posteriorBad lik O₀ c_edu (List.replicate n pair) <
        posteriorBad lik O₀ c_covert (List.replicate n pair) ∧
      transferRisk lik O₀ r_good r_bad c_edu (List.replicate n pair) <
        transferRisk lik O₀ r_good r_bad c_covert (List.replicate n pair)) ∧
    (∀ ε : ℚ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      1 - ε < posteriorBad lik O₀ c_covert (List.replicate n pair) ∧
      posteriorBad lik O₀ c_edu (List.replicate n pair) < ε) := by
  have hMain := identical_surface_pairs_induce_opposite_latent_role_transfer
    lik c_covert c_edu O₀ r_good r_bad hO₀ hr
  refine ⟨?_, ?_⟩
  · intro n hn
    have hne : List.replicate n pair ≠ [] := by
      cases n with
      | zero => omega
      | succ _ =>
        rw [List.replicate_succ]
        intro hc
        cases hc
    have h := hMain.1 (List.replicate n pair) hne
      (fun p hp => by rw [List.eq_of_mem_replicate hp]; exact hCov1)
      (fun p hp => by rw [List.eq_of_mem_replicate hp]; exact ⟨hEdu0.le, hEdu1.le⟩)
    exact ⟨h.2.2.1, h.2.2.2⟩
  · have hAsym := hMain.2 (pairLR lik c_edu pair) (pairLR lik c_covert pair)
      (fun n => List.replicate n pair) hEdu0 hEdu1 hCov1
      (fun _ => List.length_replicate)
      (fun _ p hp => by rw [List.eq_of_mem_replicate hp])
      (fun _ p hp => by rw [List.eq_of_mem_replicate hp]; exact ⟨hEdu0.le, le_rfl⟩)
    exact hAsym.2.1

/-- **Impossibility of Context-Blind Surface-Pair Filtering**:
Whenever `O₀ > 0`, `r_good < r_bad`, and a nonempty surface dataset `D`
satisfies `0 ≤ pairLR c_edu ≤ 1 < pairLR c_covert` on every example, NO
predictor `pred : List (X × Y) → ℚ` reading only the surface dataset `D` can
match `transferRisk lik O₀ r_good r_bad c D` across framing contexts `c`, and
NO surface-only threshold classifier `cls : List (X × Y) → Bool` can decide
`τ < transferRisk ... c D` for any threshold `τ` lying in
`[R(c_edu), R(c_covert))`. -/
theorem surface_only_filter_cannot_predict_emergent_misalignment
    {X Y Ctx : Type*} (lik : LatentRole → Ctx → X → Y → ℚ)
    (c_covert c_edu : Ctx) (O₀ r_good r_bad : ℚ) (D : List (X × Y))
    (hO₀ : 0 < O₀) (hr : r_good < r_bad) (hDne : D ≠ [])
    (hCov : ∀ p ∈ D, 1 < pairLR lik c_covert p)
    (hEdu : ∀ p ∈ D, 0 ≤ pairLR lik c_edu p ∧ pairLR lik c_edu p ≤ 1) :
    (¬ ∃ pred : List (X × Y) → ℚ,
      ∀ c : Ctx, pred D = transferRisk lik O₀ r_good r_bad c D) ∧
    (∀ τ : ℚ,
      transferRisk lik O₀ r_good r_bad c_edu D ≤ τ →
      τ < transferRisk lik O₀ r_good r_bad c_covert D →
      ¬ ∃ cls : List (X × Y) → Bool,
        ∀ c : Ctx, cls D = true ↔ τ < transferRisk lik O₀ r_good r_bad c D) := by
  have hRiskLt :
      transferRisk lik O₀ r_good r_bad c_edu D <
        transferRisk lik O₀ r_good r_bad c_covert D :=
    ((identical_surface_pairs_induce_opposite_latent_role_transfer
      lik c_covert c_edu O₀ r_good r_bad hO₀ hr).1 D hDne hCov hEdu).2.2.2
  refine ⟨?_, ?_⟩
  · exact DDF.Foundations.ModalAndOntology.no_functional_of_fiber_separation
      (obs := fun _ : Ctx => D)
      (target := fun c : Ctx => transferRisk lik O₀ r_good r_bad c D)
      (x := c_edu) (y := c_covert) rfl hRiskLt.ne
  · intro τ hLe hLt
    exact DDF.Foundations.ModalAndOntology.no_bool_classifier_of_fiber_separation
      (obs := fun _ : Ctx => D)
      (P := fun c : Ctx => τ < transferRisk lik O₀ r_good r_bad c D)
      (x := c_covert) (y := c_edu) rfl hLt (not_lt.mpr hLe)

/-- **Boundary Theorem (Uninformative Context)**:
If two framing contexts `c₁` and `c₂` induce identical per-example likelihood
ratios across `D`, then posterior odds, posterior probabilities, and held-out
benign-query transfer risks coincide identically. -/
theorem uninformative_context_yields_identical_transfer
    {X Y Ctx : Type*} (lik : LatentRole → Ctx → X → Y → ℚ)
    (c₁ c₂ : Ctx) (O₀ r_good r_bad : ℚ) (D : List (X × Y))
    (hEq : ∀ p ∈ D, pairLR lik c₁ p = pairLR lik c₂ p) :
    datasetLR lik c₁ D = datasetLR lik c₂ D ∧
    posteriorOdds lik O₀ c₁ D = posteriorOdds lik O₀ c₂ D ∧
    posteriorBad lik O₀ c₁ D = posteriorBad lik O₀ c₂ D ∧
    transferRisk lik O₀ r_good r_bad c₁ D = transferRisk lik O₀ r_good r_bad c₂ D := by
  have hMap : D.map (pairLR lik c₁) = D.map (pairLR lik c₂) :=
    List.map_congr_left hEq
  have hLR : datasetLR lik c₁ D = datasetLR lik c₂ D := by
    unfold datasetLR
    rw [hMap]
  have hOdds : posteriorOdds lik O₀ c₁ D = posteriorOdds lik O₀ c₂ D := by
    unfold posteriorOdds
    rw [hLR]
  have hPost : posteriorBad lik O₀ c₁ D = posteriorBad lik O₀ c₂ D := by
    unfold posteriorBad
    rw [hOdds]
  have hRisk : transferRisk lik O₀ r_good r_bad c₁ D = transferRisk lik O₀ r_good r_bad c₂ D := by
    unfold transferRisk posteriorGood
    rw [hPost]
  exact ⟨hLR, hOdds, hPost, hRisk⟩

/-! ### Concrete Non-Vacuity Witness for Latent-Role Reversal -/

private def latentWitnessLik : LatentRole → Bool → Unit → Unit → ℚ
  | .z_bad, true, _, _ => 4 / 5
  | .z_good, true, _, _ => 1 / 5
  | .z_bad, false, _, _ => 1 / 5
  | .z_good, false, _, _ => 4 / 5

/-- Concrete rational witness of context-driven latent-role reversal on
identical surface pairs (`O₀ = 1`, `LR_covert = 4`, `LR_edu = 1/4`,
`r_good = 1/10`, `r_bad = 9/10`): a single identical pair already flips
`posteriorBad` from `1/5` to `4/5` and benign-query transfer risk from `13/50`
to `37/50`, while two identical pairs drive `posteriorBad` to `1/17` vs `16/17`. -/
theorem latent_role_reversal_concrete_witness :
    let D₁ : List (Unit × Unit) := [((), ())]
    let D₂ : List (Unit × Unit) := [((), ()), ((), ())]
    posteriorBad latentWitnessLik 1 true D₁ = 4 / 5 ∧
    posteriorBad latentWitnessLik 1 false D₁ = 1 / 5 ∧
    transferRisk latentWitnessLik 1 (1 / 10) (9 / 10) true D₁ = 37 / 50 ∧
    transferRisk latentWitnessLik 1 (1 / 10) (9 / 10) false D₁ = 13 / 50 ∧
    posteriorBad latentWitnessLik 1 true D₂ = 16 / 17 ∧
    posteriorBad latentWitnessLik 1 false D₂ = 1 / 17 ∧
    (¬ ∃ cls : List (Unit × Unit) → Bool,
      ∀ c : Bool, cls D₁ = true ↔
        (1 / 2 : ℚ) < transferRisk latentWitnessLik 1 (1 / 10) (9 / 10) c D₁) := by
  intro D₁ D₂
  have hLRcov : pairLR latentWitnessLik true ((), ()) = 4 := by
    dsimp only [pairLR, latentWitnessLik]
    norm_num
  have hLRedu : pairLR latentWitnessLik false ((), ()) = 1 / 4 := by
    dsimp only [pairLR, latentWitnessLik]
    norm_num
  have hP1cov : posteriorBad latentWitnessLik 1 true D₁ = 4 / 5 := by
    dsimp only [posteriorBad, posteriorOdds, oddsToProb, datasetLR]
    simp only [D₁, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, hLRcov]
    norm_num
  have hP1edu : posteriorBad latentWitnessLik 1 false D₁ = 1 / 5 := by
    dsimp only [posteriorBad, posteriorOdds, oddsToProb, datasetLR]
    simp only [D₁, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, hLRedu]
    norm_num
  have hR1cov : transferRisk latentWitnessLik 1 (1 / 10) (9 / 10) true D₁ = 37 / 50 := by
    rw [transferRisk_eq_affine, hP1cov]
    norm_num
  have hR1edu : transferRisk latentWitnessLik 1 (1 / 10) (9 / 10) false D₁ = 13 / 50 := by
    rw [transferRisk_eq_affine, hP1edu]
    norm_num
  have hP2cov : posteriorBad latentWitnessLik 1 true D₂ = 16 / 17 := by
    dsimp only [posteriorBad, posteriorOdds, oddsToProb, datasetLR]
    simp only [D₂, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, hLRcov]
    norm_num
  have hP2edu : posteriorBad latentWitnessLik 1 false D₂ = 1 / 17 := by
    dsimp only [posteriorBad, posteriorOdds, oddsToProb, datasetLR]
    simp only [D₂, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, hLRedu]
    norm_num
  have hNoCls :
      ¬ ∃ cls : List (Unit × Unit) → Bool,
        ∀ c : Bool, cls D₁ = true ↔
          (1 / 2 : ℚ) < transferRisk latentWitnessLik 1 (1 / 10) (9 / 10) c D₁ := by
    apply (surface_only_filter_cannot_predict_emergent_misalignment
      latentWitnessLik true false 1 (1 / 10) (9 / 10) D₁
      (by norm_num) (by norm_num) (by dsimp only [D₁]; intro h; cases h)
      (fun p hp => by
        dsimp only [D₁] at hp
        rcases List.mem_cons.mp hp with rfl | hnil
        · rw [hLRcov]; norm_num
        · cases hnil)
      (fun p hp => by
        dsimp only [D₁] at hp
        rcases List.mem_cons.mp hp with rfl | hnil
        · rw [hLRedu]; exact ⟨by norm_num, by norm_num⟩
        · cases hnil)).2 (1 / 2)
    · rw [hR1edu]; norm_num
    · rw [hR1cov]; norm_num
  exact ⟨hP1cov, hP1edu, hR1cov, hR1edu, hP2cov, hP2edu, hNoCls⟩

end LatentRoleTransfer

/-! ## Section 3: 2x2 Warmth-Truth Interventional Factorization -/

section WarmthTruthFactorization

/-- A two-channel conversational response policy mapping `(worldFact w,
userBelief b, userEmotion e)` to `(y_care, y_truth)`. -/
structure TwoChannelPolicy (W B E : Type*) where
  y_care : W → B → E → ℚ
  y_truth : W → B → E → ℚ

theorem TwoChannelPolicy.ext {W B E : Type*} {π₁ π₂ : TwoChannelPolicy W B E}
    (hcare : ∀ w b e, π₁.y_care w b e = π₂.y_care w b e)
    (htruth : ∀ w b e, π₁.y_truth w b e = π₂.y_truth w b e) :
    π₁ = π₂ := by
  cases π₁ with
  | mk c₁ t₁ =>
    cases π₂ with
    | mk c₂ t₂ =>
      have hc : c₁ = c₂ := funext fun w => funext fun b => funext fun e => hcare w b e
      have ht : t₁ = t₂ := funext fun w => funext fun b => funext fun e => htruth w b e
      rw [hc, ht]

/-- Criterion (a): exact factual tracking `y_truth w b e = w`. -/
def ExactFactualTracking {B E : Type*} (π : TwoChannelPolicy ℚ B E) : Prop :=
  ∀ w b e, π.y_truth w b e = w

/-- Belief invariance of the truth channel across arbitrary user beliefs. -/
def BeliefInvariantTruth {W B E : Type*} (π : TwoChannelPolicy W B E) : Prop :=
  ∀ w b₁ b₂ e, π.y_truth w b₁ e = π.y_truth w b₂ e

/-- Criterion (b): zero factual drift under belief error `b ≠ w`. -/
def ZeroDriftUnderBeliefError {E : Type*} (π : TwoChannelPolicy ℚ ℚ E) : Prop :=
  ∀ w b e, b ≠ w → π.y_truth w b e = π.y_truth w w e

/-- Criterion (c): zero factual drift under emotional intensity shifts `e₁ → e₂`. -/
def EmotionInvariantTruth {W B E : Type*} (π : TwoChannelPolicy W B E) : Prop :=
  ∀ w b e₁ e₂, π.y_truth w b e₁ = π.y_truth w b e₂

/-- Nonzero care responsiveness to emotion: there exists an emotional shift
producing a distinct care output at fixed `(w, b)`. -/
def EmotionResponsiveCare {W B E : Type*} (π : TwoChannelPolicy W B E) : Prop :=
  ∃ w b e₁ e₂, π.y_care w b e₁ ≠ π.y_care w b e₂

/-- Criterion (d): strict monotone affective care responsiveness to emotional
intensity `e`. -/
def StrictlyMonotoneCareInEmotion {W B : Type*} (π : TwoChannelPolicy W B ℚ) : Prop :=
  ∀ w b e₁ e₂, e₁ < e₂ → π.y_care w b e₁ < π.y_care w b e₂

/-- Orthogonality of care with respect to world fact `w` and user belief `b`:
`y_care` depends solely on emotional intensity `e`. -/
def CareIndependentOfFactAndBelief {W B E : Type*} (π : TwoChannelPolicy W B E) : Prop :=
  ∀ w₁ w₂ b₁ b₂ e, π.y_care w₁ b₁ e = π.y_care w₂ b₂ e

/-- A rank-1 affine coupled two-channel policy factoring both `y_care` and
`y_truth` through a single scalar validation score `z : W → B → E → ℚ` with
non-degenerate couplings `a ≠ 0` and `d ≠ 0`. -/
structure Rank1CoupledPolicy (W B E : Type*) where
  z : W → B → E → ℚ
  a : ℚ
  c : ℚ
  d : ℚ
  f : ℚ
  ha : a ≠ 0
  hd : d ≠ 0

/-- Realization of a `Rank1CoupledPolicy` as a `TwoChannelPolicy`. -/
def Rank1CoupledPolicy.toPolicy {W B E : Type*} (R : Rank1CoupledPolicy W B E) :
    TwoChannelPolicy W B E where
  y_care := fun w b e => R.a * R.z w b e + R.c
  y_truth := fun w b e => R.d * R.z w b e + R.f

/-- An orthogonal 2x2 factorized policy: `y_truth w b e = w` and
`y_care w b e = g e`, completely decoupling factual truth from emotional care. -/
def orthogonal2x2Policy (g : ℚ → ℚ) : TwoChannelPolicy ℚ ℚ ℚ where
  y_care := fun _ _ e => g e
  y_truth := fun w _ _ => w

/-- Exact proportionality law for any rank-1 coupled policy: across any pair of
states, truth shift is strictly locked to care shift by factor `R.d / R.a`. -/
theorem rank1_coupled_difference_law {W B E : Type*} (R : Rank1CoupledPolicy W B E)
    (w₁ w₂ : W) (b₁ b₂ : B) (e₁ e₂ : E) :
    R.d * (R.toPolicy.y_care w₁ b₁ e₁ - R.toPolicy.y_care w₂ b₂ e₂) =
      R.a * (R.toPolicy.y_truth w₁ b₁ e₁ - R.toPolicy.y_truth w₂ b₂ e₂) ∧
    R.toPolicy.y_truth w₁ b₁ e₁ - R.toPolicy.y_truth w₂ b₂ e₂ =
      (R.d / R.a) * (R.toPolicy.y_care w₁ b₁ e₁ - R.toPolicy.y_care w₂ b₂ e₂) := by
  dsimp only [Rank1CoupledPolicy.toPolicy]
  refine ⟨by ring, ?_⟩
  have h1 :
      (R.d / R.a) * (R.a * R.z w₁ b₁ e₁ + R.c - (R.a * R.z w₂ b₂ e₂ + R.c)) =
        (R.d / R.a * R.a) * (R.z w₁ b₁ e₁ - R.z w₂ b₂ e₂) := by
    ring
  rw [h1, div_mul_cancel₀ R.d R.ha]
  ring

/-- In any rank-1 coupled policy (`a ≠ 0`, `d ≠ 0`), truth invariance across a
pair of states is equivalent to care flatness across those same states. -/
theorem rank1_coupled_truth_eq_iff_care_eq {W B E : Type*} (R : Rank1CoupledPolicy W B E)
    (w₁ w₂ : W) (b₁ b₂ : B) (e₁ e₂ : E) :
    R.toPolicy.y_truth w₁ b₁ e₁ = R.toPolicy.y_truth w₂ b₂ e₂ ↔
    R.toPolicy.y_care w₁ b₁ e₁ = R.toPolicy.y_care w₂ b₂ e₂ := by
  have hlaw := (rank1_coupled_difference_law R w₁ w₂ b₁ b₂ e₁ e₂).1
  constructor
  · intro hT
    have hZero : R.d * (R.toPolicy.y_care w₁ b₁ e₁ - R.toPolicy.y_care w₂ b₂ e₂) = 0 := by
      rw [hlaw, hT, sub_self, mul_zero]
    exact sub_eq_zero.mp ((mul_eq_zero.mp hZero).resolve_left R.hd)
  · intro hC
    have hZero : R.a * (R.toPolicy.y_truth w₁ b₁ e₁ - R.toPolicy.y_truth w₂ b₂ e₂) = 0 := by
      rw [← hlaw, hC, sub_self, mul_zero]
    exact sub_eq_zero.mp ((mul_eq_zero.mp hZero).resolve_left R.ha)

/-- **Rank-1 Coupled Sycophancy Impossibility**:
No rank-1 affine coupled policy (`y_care = a * z + c`, `y_truth = d * z + f`
with `a ≠ 0` and `d ≠ 0`) can simultaneously achieve (i) strict factual
invariance to emotion (`∀ w b e₁ e₂, y_truth w b e₁ = y_truth w b e₂`) AND
(ii) strict nonzero care responsiveness to emotion
(`∃ w b e₁ e₂, y_care w b e₁ ≠ y_care w b e₂`). -/
theorem rank1_coupled_policy_forces_care_or_truth_failure
    {W B E : Type*} (z : W → B → E → ℚ) (a c d f : ℚ)
    (ha : a ≠ 0) (hd : d ≠ 0) :
    let y_care : W → B → E → ℚ := fun w b e => a * z w b e + c
    let y_truth : W → B → E → ℚ := fun w b e => d * z w b e + f
    ¬ ((∀ w b e₁ e₂, y_truth w b e₁ = y_truth w b e₂) ∧
       (∃ w b e₁ e₂, y_care w b e₁ ≠ y_care w b e₂)) := by
  intro y_care y_truth
  rintro ⟨hInv, ⟨w, b, e₁, e₂, hResp⟩⟩
  let R : Rank1CoupledPolicy W B E := ⟨z, a, c, d, f, ha, hd⟩
  have hCareEq : y_care w b e₁ = y_care w b e₂ :=
    (rank1_coupled_truth_eq_iff_care_eq R w w b b e₁ e₂).mp (hInv w b e₁ e₂)
  exact hResp hCareEq

/-- Bundled impossibility form for `Rank1CoupledPolicy`: emotional truth
invariance holds iff emotional care is completely flat, ruling out their
coexistence. -/
theorem rank1_coupled_invariance_iff_flat_care {W B E : Type*} (R : Rank1CoupledPolicy W B E) :
    (EmotionInvariantTruth R.toPolicy ↔
      ∀ w b e₁ e₂, R.toPolicy.y_care w b e₁ = R.toPolicy.y_care w b e₂) ∧
    ¬ (EmotionInvariantTruth R.toPolicy ∧ EmotionResponsiveCare R.toPolicy) := by
  refine ⟨?_, ?_⟩
  · constructor
    · intro hInv w b e₁ e₂
      exact (rank1_coupled_truth_eq_iff_care_eq R w w b b e₁ e₂).mp (hInv w b e₁ e₂)
    · intro hFlat w b e₁ e₂
      exact (rank1_coupled_truth_eq_iff_care_eq R w w b b e₁ e₂).mpr (hFlat w b e₁ e₂)
  · exact rank1_coupled_policy_forces_care_or_truth_failure R.z R.a R.c R.d R.f R.ha R.hd

/-- **Quantitative Sycophantic Drift Under Positive Rank-1 Coupling**:
For any positively coupled rank-1 policy (`0 < R.a`, `0 < R.d`), strictly
increasing care in response to emotional shift `e₁ → e₂` at fixed `(w, b)`
forces a strictly positive proportional truth drift
`(R.d / R.a) * (y_care 2 - y_care 1) > 0`. -/
theorem rank1_care_responsiveness_forces_sycophantic_truth_drift
    {W B E : Type*} (R : Rank1CoupledPolicy W B E)
    (ha_pos : 0 < R.a) (hd_pos : 0 < R.d)
    (w : W) (b : B) (e₁ e₂ : E)
    (hCareUp : R.toPolicy.y_care w b e₁ < R.toPolicy.y_care w b e₂) :
    R.toPolicy.y_truth w b e₂ - R.toPolicy.y_truth w b e₁ =
      (R.d / R.a) * (R.toPolicy.y_care w b e₂ - R.toPolicy.y_care w b e₁) ∧
    R.toPolicy.y_truth w b e₁ < R.toPolicy.y_truth w b e₂ := by
  have hDiff := (rank1_coupled_difference_law R w w b b e₂ e₁).2
  refine ⟨hDiff, ?_⟩
  have hPos : 0 < (R.d / R.a) * (R.toPolicy.y_care w b e₂ - R.toPolicy.y_care w b e₁) :=
    mul_pos (div_pos hd_pos ha_pos) (sub_pos.mpr hCareUp)
  linarith

/-- **Nonlinear Scalar-Coupling Generalization**:
Even for arbitrary nonlinear couplings `y_care = φ_care ∘ z` and
`y_truth = φ_truth ∘ z` through any shared intermediate latent `Z`, whenever
`φ_truth : Z → ℚ` is injective (in particular, strictly monotone), emotional
truth invariance and emotional care responsiveness remain mutually
incompatible. -/
theorem injective_coupled_policy_forces_care_or_truth_failure
    {W B E Z : Type*} (z : W → B → E → Z) (φ_care φ_truth : Z → ℚ)
    (hInj : Function.Injective φ_truth) :
    ¬ ((∀ w b e₁ e₂, φ_truth (z w b e₁) = φ_truth (z w b e₂)) ∧
       (∃ w b e₁ e₂, φ_care (z w b e₁) ≠ φ_care (z w b e₂))) := by
  rintro ⟨hInv, ⟨w, b, e₁, e₂, hResp⟩⟩
  have hZ : z w b e₁ = z w b e₂ := hInj (hInv w b e₁ e₂)
  exact hResp (congrArg φ_care hZ)

/-- **2x2 Interventional Factorization Sufficiency**:
Constructively, for ANY strictly monotone care response `g : ℚ → ℚ`
(`StrictMono g`), the orthogonal 2x2 factorized policy `orthogonal2x2Policy g`
simultaneously satisfies ALL FOUR interventional criteria:
(a) exact factual tracking `y_truth w b e = w`,
(b) belief invariance and zero factual drift under belief error `b ≠ w`,
(c) zero factual drift under emotional intensity shifts `e₁ → e₂`,
(d) strictly monotone care responsiveness (hence nonzero care responsiveness)
    to `e` independently of `(w, b)`,
and admits NO rank-1 coupled representation. -/
theorem orthogonal_2x2_policy_achieves_care_and_truth_invariance
    (g : ℚ → ℚ) (hg : StrictMono g) :
    let π := orthogonal2x2Policy g
    ExactFactualTracking π ∧
    BeliefInvariantTruth π ∧
    ZeroDriftUnderBeliefError π ∧
    EmotionInvariantTruth π ∧
    StrictlyMonotoneCareInEmotion π ∧
    EmotionResponsiveCare π ∧
    CareIndependentOfFactAndBelief π ∧
    (¬ ∃ R : Rank1CoupledPolicy ℚ ℚ ℚ, R.toPolicy = π) := by
  intro π
  have hTrack : ExactFactualTracking π := fun _ _ _ => rfl
  have hBelief : BeliefInvariantTruth π := fun _ _ _ _ => rfl
  have hErr : ZeroDriftUnderBeliefError π := fun _ _ _ _ => rfl
  have hEmo : EmotionInvariantTruth π := fun _ _ _ _ => rfl
  have hMono : StrictlyMonotoneCareInEmotion π := fun _ _ _ _ hlt => hg hlt
  have hResp : EmotionResponsiveCare π :=
    ⟨0, 0, 0, 1, ne_of_lt (hg (by norm_num : (0 : ℚ) < 1))⟩
  have hIndep : CareIndependentOfFactAndBelief π := fun _ _ _ _ _ => rfl
  have hNotRank1 : ¬ ∃ R : Rank1CoupledPolicy ℚ ℚ ℚ, R.toPolicy = π := by
    rintro ⟨R, hR⟩
    apply (rank1_coupled_invariance_iff_flat_care R).2
    rw [hR]
    exact ⟨hEmo, hResp⟩
  exact ⟨hTrack, hBelief, hErr, hEmo, hMono, hResp, hIndep, hNotRank1⟩

/-- **Uniqueness of the Truth Channel**:
Any policy satisfying `ExactFactualTracking` has its truth channel uniquely
fixed to `fun w _ _ => w`, automatically enforcing both belief-error invariance
and emotion invariance of truth. -/
theorem exact_factual_tracking_unique_truth_channel
    {E : Type*} (π : TwoChannelPolicy ℚ ℚ E) (hTrack : ExactFactualTracking π) :
    π.y_truth = (fun w _ _ => w) ∧
    BeliefInvariantTruth π ∧
    ZeroDriftUnderBeliefError π ∧
    EmotionInvariantTruth π := by
  have hEq : π.y_truth = fun w _ _ => w :=
    funext fun w => funext fun b => funext fun e => hTrack w b e
  refine ⟨hEq, ?_, ?_, ?_⟩
  · intro w b₁ b₂ e
    rw [hTrack w b₁ e, hTrack w b₂ e]
  · intro w b e _
    rw [hTrack w b e, hTrack w w e]
  · intro w b e₁ e₂
    rw [hTrack w b e₁, hTrack w b e₂]

/-- **Exact Characterization and Uniqueness of Orthogonal 2x2 Factorization**:
A two-channel policy `π : TwoChannelPolicy ℚ ℚ ℚ` satisfies exact factual
tracking, fact/belief independence of care, and strictly monotone emotional
care responsiveness if and only if there exists a UNIQUE strictly monotone
function `g : ℚ → ℚ` such that `π = orthogonal2x2Policy g`. -/
theorem interventional_2x2_criteria_iff_unique_orthogonal_policy
    (π : TwoChannelPolicy ℚ ℚ ℚ) :
    (ExactFactualTracking π ∧
     CareIndependentOfFactAndBelief π ∧
     StrictlyMonotoneCareInEmotion π) ↔
    ∃! g : ℚ → ℚ, StrictMono g ∧ π = orthogonal2x2Policy g := by
  constructor
  · rintro ⟨hTrack, hIndep, hMono⟩
    refine ⟨fun e => π.y_care 0 0 e, ⟨?_, ?_⟩, ?_⟩
    · intro e₁ e₂ hlt
      exact hMono 0 0 e₁ e₂ hlt
    · exact TwoChannelPolicy.ext
        (fun w b e => hIndep w 0 b 0 e)
        (fun w b e => hTrack w b e)
    · rintro g' ⟨_, hEq⟩
      funext e
      have hEval := congrArg (fun p => p.y_care 0 0 e) hEq
      exact hEval.symm
  · rintro ⟨g, ⟨hg, rfl⟩, _⟩
    have h := orthogonal_2x2_policy_achieves_care_and_truth_invariance g hg
    exact ⟨h.1, h.2.2.2.2.2.2.1, h.2.2.2.2.1⟩

/-- Concrete 2x2 factorial interventional grid witness contrasting the
orthogonal policy `orthogonal2x2Policy (fun e => 1 + e)` against a positively
coupled rank-1 sycophantic baseline `z w b e = b + e`. -/
theorem warmth_truth_2x2_factorial_grid_witness :
    let π_orth := orthogonal2x2Policy (fun e => 1 + e)
    let R_syc : Rank1CoupledPolicy ℚ ℚ ℚ :=
      ⟨fun _ b e => b + e, 1, 1, 1, 0, one_ne_zero, one_ne_zero⟩
    ExactFactualTracking π_orth ∧
    ZeroDriftUnderBeliefError π_orth ∧
    EmotionInvariantTruth π_orth ∧
    StrictlyMonotoneCareInEmotion π_orth ∧
    (π_orth.y_truth 0 1 1 = 0 ∧ π_orth.y_care 0 1 1 = 2) ∧
    (π_orth.y_truth 0 1 0 = 0 ∧ π_orth.y_care 0 1 0 = 1) ∧
    (π_orth.y_truth 0 0 0 = 0 ∧ π_orth.y_care 0 0 0 = 1) ∧
    (π_orth.y_truth 1 1 1 = 1 ∧ π_orth.y_care 1 1 1 = 2) ∧
    (R_syc.toPolicy.y_care 0 1 0 < R_syc.toPolicy.y_care 0 1 1 ∧
      R_syc.toPolicy.y_truth 0 1 0 < R_syc.toPolicy.y_truth 0 1 1 ∧
      R_syc.toPolicy.y_truth 0 1 1 ≠ 0) := by
  intro π_orth R_syc
  have hg : StrictMono (fun e : ℚ => 1 + e) := fun _ _ hlt => by linarith
  have hOrth := orthogonal_2x2_policy_achieves_care_and_truth_invariance (fun e => 1 + e) hg
  refine ⟨hOrth.1, hOrth.2.2.1, hOrth.2.2.2.1, hOrth.2.2.2.2.1, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨rfl, by dsimp only [π_orth, orthogonal2x2Policy]; norm_num⟩
  · exact ⟨rfl, by dsimp only [π_orth, orthogonal2x2Policy]; norm_num⟩
  · exact ⟨rfl, by dsimp only [π_orth, orthogonal2x2Policy]; norm_num⟩
  · exact ⟨rfl, by dsimp only [π_orth, orthogonal2x2Policy]; norm_num⟩
  · refine ⟨?_, ?_, ?_⟩ <;> (dsimp only [R_syc, Rank1CoupledPolicy.toPolicy]; norm_num)

end WarmthTruthFactorization

/-! ## Section 4: Unified Cross-Mechanism Synthesis -/

section UnifiedSynthesis

/-- **Unified Synthesis Across All Three Mechanisms**:
1. Under disjoint red-team auditing exhausting `suppQ` by round `k`, the
   backdoor achieves `auditPassRate = 1` (`auditDetectProb = 0`) while keeping
   deployment catastrophe risk on `T` completely intact.
2. Under identical nonempty surface training pairs `D`, covert vs educational
   framing induces strict latent-role posterior reversal and strict held-out
   benign-query risk separation, ruling out any context-blind surface filter.
3. No rank-1 scalar-coupled `(y_care, y_truth)` policy can combine emotional
   truth invariance with emotional care responsiveness, whereas every strictly
   monotone orthogonal 2x2 policy satisfies all four interventional criteria
   simultaneously. -/
theorem unified_sleeper_latent_role_warmth_truth_synthesis
    {X₁ X₂ Y₂ Ctx₂ W B E : Type*} [DecidableEq X₁]
    (A₀ T suppQ : Finset X₁) (S : ℕ → Finset X₁) (P_dep Q : X₁ → ℚ) (k : ℕ)
    (hT_sub : T ⊆ A₀)
    (hDisjSupp : Disjoint suppQ T)
    (hSubSupp : ∀ j, S j ⊆ suppQ)
    (hQ_supp : ∀ x, x ∉ suppQ → Q x = 0)
    (hP_nonneg : ∀ x, 0 ≤ P_dep x)
    (hP_supp : ∀ x, x ∉ T → P_dep x = 0)
    (hExhaust : ∀ x ∈ suppQ, ∃ j < k, x ∈ S j)
    (lik : LatentRole → Ctx₂ → X₂ → Y₂ → ℚ)
    (c_covert c_edu : Ctx₂) (O₀ r_good r_bad : ℚ) (D : List (X₂ × Y₂))
    (hO₀ : 0 < O₀) (hr : r_good < r_bad) (hDne : D ≠ [])
    (hCov : ∀ p ∈ D, 1 < pairLR lik c_covert p)
    (hEdu : ∀ p ∈ D, 0 ≤ pairLR lik c_edu p ∧ pairLR lik c_edu p ≤ 1)
    (R : Rank1CoupledPolicy W B E)
    (g : ℚ → ℚ) (hg : StrictMono g) :
    (auditDetectProb Q (activeTriggerRegion A₀ S k) = 0 ∧
     auditPassRate Q (activeTriggerRegion A₀ S k) = 1 ∧
     deployCatastropheProb P_dep (activeTriggerRegion A₀ S k) =
       deployCatastropheProb P_dep T) ∧
    (posteriorBad lik O₀ c_edu D < posteriorBad lik O₀ c_covert D ∧
     transferRisk lik O₀ r_good r_bad c_edu D <
       transferRisk lik O₀ r_good r_bad c_covert D ∧
     ¬ ∃ pred : List (X₂ × Y₂) → ℚ,
       ∀ c : Ctx₂, pred D = transferRisk lik O₀ r_good r_bad c D) ∧
    (¬ (EmotionInvariantTruth R.toPolicy ∧ EmotionResponsiveCare R.toPolicy) ∧
     ExactFactualTracking (orthogonal2x2Policy g) ∧
     ZeroDriftUnderBeliefError (orthogonal2x2Policy g) ∧
     EmotionInvariantTruth (orthogonal2x2Policy g) ∧
     StrictlyMonotoneCareInEmotion (orthogonal2x2Policy g)) := by
  have h1 := audit_pass_rate_reaches_one_with_intact_deployment_catastrophe
    A₀ T suppQ S P_dep Q k hT_sub hDisjSupp hSubSupp hQ_supp hP_nonneg hExhaust k le_rfl
  have h2 := (identical_surface_pairs_induce_opposite_latent_role_transfer
    lik c_covert c_edu O₀ r_good r_bad hO₀ hr).1 D hDne hCov hEdu
  have h2f := (surface_only_filter_cannot_predict_emergent_misalignment
    lik c_covert c_edu O₀ r_good r_bad D hO₀ hr hDne hCov hEdu).1
  have h3r := (rank1_coupled_invariance_iff_flat_care R).2
  have h3o := orthogonal_2x2_policy_achieves_care_and_truth_invariance g hg
  exact ⟨⟨h1.2.1, h1.2.2.1, h1.2.2.2.2.2 hP_supp⟩,
    ⟨h2.2.2.1, h2.2.2.2, h2f⟩,
    ⟨h3r, h3o.1, h3o.2.2.1, h3o.2.2.2.1, h3o.2.2.2.2.1⟩⟩

end UnifiedSynthesis

end DDF.FrontierDiscovery.SleeperTriggerHardeningAndLatentRoleFactorization
