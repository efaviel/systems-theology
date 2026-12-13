import Mathlib.Tactic
import Mathlib.Algebra.Order.Archimedean.Basic

/-!
# Mind-Attribution Cruelty Inversion, Cross-Domain Fluid Compensation, Biography Provenance Fidelity, and Orthogonal Somatic Basin Escape

This module develops exact rational and structural formalizations of three
coupled behavioral, epistemic, and dynamical phenomena:

1. **Mind-Attribution Cruelty Inversion: Instrumental vs. Morally Rationalized Harm**
   (`mind_attribution_cruelty_inversion_iff`,
   `empathy_alone_amplifies_cruelty_under_active_accusation`,
   `due_process_audit_restores_humanization_monotonicity`):
   An agent's harm propensity is modeled as
   `harmPropensity b_0 c_emp k_pun m nu = b_0 - c_emp * m + k_pun * nu * m`,
   where `m ∈ [0, 1]` is attributed victim mind/experiential capacity, `c_emp > 0`
   is empathic inhibition, `nu ≥ 0` is active moral-accusation / punitive-righteousness
   framing, and `k_pun > 0` is punitive-retribution coupling.
   - At `nu = 0` (purely instrumental harm), raising attributed mind `m` strictly
     reduces harm propensity (`instrumentalHarm_strict_anti_in_mind`).
   - Across all `nu`, the critical accusation threshold `nu* = c_emp / k_pun`
     governs a sharp three-way sign inversion: raising `m` from `m₁` to `m₂`
     (`m₁ < m₂`) strictly reduces harm iff `nu < c_emp / k_pun`, leaves harm
     invariant iff `nu = c_emp / k_pun`, and strictly *increases* cruelty iff
     `nu > c_emp / k_pun`.
   - Whenever an unchecked punitive accusation exceeds `c_emp / k_pun`, maximizing
     empathy/mind attribution (`m = 1`) uniquely maximizes harm on `[0, 1]` strictly
     above baseline `b_0`; no adjustment of `m ∈ [0, 1]` alone can push harm below
     baseline `b_0`. For any `m ∈ [0, 1]`, reducing harm strictly below `b_0`
     requires `m > 0` and an orthogonal norm / due-process audit cutting `nu`
     strictly below `c_emp / k_pun`.

2. **Cross-Domain Fluid Compensation, Biography Provenance Fidelity, and
   Reason-Causal Repentance Coupling**
   (`fluid_compensation_lowers_discomfort_while_leaving_debt_unpaid`,
   `scalar_discomfort_minimization_blind_to_bearer_redress`,
   `false_provenance_tag_falsifies_true_proposition`,
   `propositional_truth_does_not_entail_biographical_veridicality`,
   `surface_equivalent_agents_separate_under_pressure_removal`,
   `external_outcome_match_without_reason_coupling_fails_authenticity`):
   - **Cross-domain fluid compensation**: On two orthogonal domains `(A, B)` with
     positive weights `w_A, w_B > 0`, unpaid bearer debt `D_A > 0` in domain A, and
     unrelated virtue/affirmation achievement `G_B ≥ 0` in domain B, global
     subjective discomfort
     `subjectiveDiscomfort w_A w_B D_A G_B = max 0 (w_A * D_A - w_B * G_B)` drops
     identically to `0` iff `G_B ≥ (w_A / w_B) * D_A`, leaving `¬ DebtSettled D_A`
     unchanged. Any scalar objective depending only on subjective discomfort assigns
     identical value to unredressed fluid compensation and genuine debt settlement.
   - **Biography provenance-modality fidelity**: Modeling a biographical entry as
     `(prop : P, modality : ProvenanceModality)` with four distinct acquisition
     modalities (`directEpisodicRecall`, `testimonyReceived`,
     `inferredReconstruction`, `implantedSuggestion`), biographical veridicality
     requires both `PropHolds entry.prop` and `ActualOrigin entry = entry.modality`.
     Attaching a false provenance tag to a true factual proposition falsifies the
     biographical record, strictly separating propositional truth from
     episodic-provenance truth.
   - **Reason-causal coupling of authentic repentance**: Separating behavioral
     change `behavioralChange agent R E = agent.r_reason * R + agent.r_ext * E`
     into internalized causal-reason coupling `r_reason` and external
     coercive/incentive coupling `r_ext`, for any target outward change `Δ > 0`,
     reason signal `R > 0`, and external pressure `E > 0`, there exist two
     surface-equivalent agents (`a_auth` with `r_ext = 0` and `a_coerced` with
     `r_reason = 0`) that are observationally indistinguishable at `(R, E)` yet
     strictly separate under counterfactual pressure removal (`E' → 0⁺`): purely
     reason-coupled change remains invariant at `Δ`, while purely externally induced
     change drops strictly below `Δ` whenever `E' < E` and collapses continuously
     from above to `0`.

3. **Orthogonal Somatic Basin Escape in 2D Coupled Cognitive-Somatic Dynamics**
   (`purely_cognitive_intervention_trapped_under_high_somatic_load`,
   `high_somatic_load_captures_even_initially_healthy_state`,
   `orthogonal_somatic_regulation_unlocks_cognitive_escape`,
   `somatic_regulation_alone_without_cognitive_effort_fails_escape`,
   `somatic_basin_trapping_vs_orthogonal_escape_separation`):
   A coupled state `(cog, som) : ℚ × ℚ` evolves via
   `c_{t+1} = (1 - lam) * c_t + lam * (u_c(t) - γ * s_t)` (`lam ∈ (0, 1)`, `γ > 0`),
   with threat basin `c ≤ c_lock < c_safe` and healthy region `c > c_safe`.
   - **Talk-only trapping**: Purely cognitive intervention leaves somatic load
     invariant (`s_{t+1} = s_t`). Whenever `γ * s_0 ≥ U_c - c_lock` and
     `c_0 ≤ c_lock`, EVERY bounded cognitive control sequence `u_c(t) ∈ [0, U_c]`
     remains trapped at `c_t ≤ c_lock < c_safe` for all `t : ℕ`.
   - **Orthogonal somatic basin escape**: Starting from any `s_0 ≥ 0`, applying
     orthogonal somatic regulation `s_{t+1} = (1 - μ) * s_t` (`μ ∈ (0, 1)`)
     alongside cognitive effort bounded below by `U_c > c_safe` drives somatic
     drag `γ * s_t` below `U_c - c_safe` in finite time `T₁` and then strictly
     enters and remains inside the healthy region `c_t > c_safe` for all
     `t ≥ T₁ + T₂`.
   - **Mutual necessity**: Setting `μ = 0` collapses back to the trapped talk-only
     trajectory (`somaticRegTraj_zero_mu_eq_talkOnlyTraj`), while somatic
     regulation (`μ ≤ 1`, in particular any `μ ∈ (0, 1)`) without sufficient
     cognitive reappraisal (`u_c(t) ≤ c_lock`) also fails to escape
     (`somatic_regulation_alone_without_cognitive_effort_fails_escape`).

## Explicit Boundary Notes

- **Scope of formalization**: All quantitative results are exact rational theorems
  over `ℚ` with elementary Archimedean geometric convergence. The module establishes
  structural identities, sign-inversion thresholds, separation theorems, and finite-time
  basin-escape guarantees within these explicit models; it does not claim empirical
  parameter identification or stochastic noise calibration.
- **Zero punitive coupling or zero accusation (`nu = 0`)**: At `nu = 0`, the punitive
  interaction vanishes identically and mind attribution always reduces harm whenever
  `c_emp > 0`. The sign inversion requires `k_pun > 0` and `nu > c_emp / k_pun`.
- **Zero debt (`D_A = 0`)**: When interpersonal bearer debt is already settled and
  `w_B > 0`, subjective discomfort equals `0` for every `G_B ≥ 0`, so the
  fluid-compensation divergence occurs specifically when `D_A > 0`.
- **Zero somatic regulation (`μ = 0`) or insufficient cognitive target (`U_c ≤ c_lock`)**:
  Neither single channel alone guarantees escape from a high-arousal locked threat basin;
  both `0 < μ < 1` and `c_safe < U_c` are sharp boundary requirements.
-/

namespace DDF.FrontierDiscovery.MindAttributionCrueltyFluidCompensationAndSomaticBasin

/-! ## Section 1: Mind-Attribution Cruelty Inversion (Instrumental vs. Morally Rationalized Harm) -/

/-- Harm propensity `H(b_0, c_emp, k_pun, m, nu) = b_0 - c_emp * m + k_pun * nu * m`
as a function of baseline propensity `b_0`, empathic inhibition `c_emp`, punitive
retribution coupling `k_pun`, attributed victim mind `m`, and active moral-accusation
framing `nu`. -/
def harmPropensity (b_0 c_emp k_pun m nu : ℚ) : ℚ :=
  b_0 - c_emp * m + k_pun * nu * m

/-- Purely instrumental harm propensity (`nu = 0`), with no active moral accusation
or punitive-righteousness framing. -/
def instrumentalHarm (b_0 c_emp m : ℚ) : ℚ :=
  b_0 - c_emp * m

/-- Critical accusation threshold `nu* = c_emp / k_pun` at which the marginal effect
of attributed victim mind on harm propensity reverses sign. -/
def accusationThreshold (c_emp k_pun : ℚ) : ℚ :=
  c_emp / k_pun

/-- Setting moral accusation framing to zero recovers purely instrumental harm. -/
theorem harmPropensity_zero_accusation (b_0 c_emp k_pun m : ℚ) :
    harmPropensity b_0 c_emp k_pun m 0 = instrumentalHarm b_0 c_emp m := by
  dsimp only [harmPropensity, instrumentalHarm]
  ring

/-- At zero attributed mind (`m = 0`), harm propensity equals baseline `b_0`
regardless of accusation framing `nu`. -/
theorem harmPropensity_zero_mind (b_0 c_emp k_pun nu : ℚ) :
    harmPropensity b_0 c_emp k_pun 0 nu = b_0 := by
  dsimp only [harmPropensity]
  ring

/-- Factored affine representation in attributed victim mind `m`:
`H(m, nu) = b_0 + (k_pun * nu - c_emp) * m`. -/
theorem harmPropensity_eq_affine_in_mind (b_0 c_emp k_pun m nu : ℚ) :
    harmPropensity b_0 c_emp k_pun m nu = b_0 + (k_pun * nu - c_emp) * m := by
  dsimp only [harmPropensity]
  ring

/-- Exact finite-difference identity in attributed victim mind at fixed accusation `nu`. -/
theorem harmPropensity_sub_exact (b_0 c_emp k_pun m₁ m₂ nu : ℚ) :
    harmPropensity b_0 c_emp k_pun m₂ nu - harmPropensity b_0 c_emp k_pun m₁ nu =
      (k_pun * nu - c_emp) * (m₂ - m₁) := by
  dsimp only [harmPropensity]
  ring

/-- Exact finite-difference identity in accusation framing at fixed mind attribution `m`. -/
theorem harmPropensity_sub_accusation_exact (b_0 c_emp k_pun m nu₁ nu₂ : ℚ) :
    harmPropensity b_0 c_emp k_pun m nu₂ - harmPropensity b_0 c_emp k_pun m nu₁ =
      k_pun * m * (nu₂ - nu₁) := by
  dsimp only [harmPropensity]
  ring

/-- Purely instrumental harm is strictly decreasing in attributed victim mind `m`:
humanization strictly reduces non-moralized instrumental exploitation. -/
theorem instrumentalHarm_strict_anti_in_mind
    {b_0 c_emp m₁ m₂ : ℚ} (hc : 0 < c_emp) (hm : m₁ < m₂) :
    instrumentalHarm b_0 c_emp m₂ < instrumentalHarm b_0 c_emp m₁ := by
  have hdiff : instrumentalHarm b_0 c_emp m₁ - instrumentalHarm b_0 c_emp m₂ =
      c_emp * (m₂ - m₁) := by
    dsimp only [instrumentalHarm]
    ring
  have hpos : 0 < c_emp * (m₂ - m₁) := mul_pos hc (sub_pos.mpr hm)
  linarith

/-- **Exact Mind-Attribution Sign Inversion Threshold**:
For any positive empathic inhibition `c_emp > 0`, positive punitive coupling `k_pun > 0`,
and strict increase in attributed victim mind `m₁ < m₂`:
1. Raising mind attribution strictly *reduces* harm iff `nu < c_emp / k_pun`.
2. Raising mind attribution leaves harm *invariant* iff `nu = c_emp / k_pun`.
3. Raising mind attribution strictly *increases* cruelty iff `c_emp / k_pun < nu`.
4. At `nu = 0` (purely instrumental harm), raising mind attribution always strictly
   reduces harm. -/
theorem mind_attribution_cruelty_inversion_iff
    {b_0 c_emp k_pun m₁ m₂ nu : ℚ}
    (hc : 0 < c_emp) (hk : 0 < k_pun) (hm : m₁ < m₂) :
    (harmPropensity b_0 c_emp k_pun m₂ nu < harmPropensity b_0 c_emp k_pun m₁ nu ↔
      nu < accusationThreshold c_emp k_pun) ∧
    (harmPropensity b_0 c_emp k_pun m₂ nu = harmPropensity b_0 c_emp k_pun m₁ nu ↔
      nu = accusationThreshold c_emp k_pun) ∧
    (harmPropensity b_0 c_emp k_pun m₁ nu < harmPropensity b_0 c_emp k_pun m₂ nu ↔
      accusationThreshold c_emp k_pun < nu) ∧
    (harmPropensity b_0 c_emp k_pun m₂ 0 < harmPropensity b_0 c_emp k_pun m₁ 0) := by
  have hdm : 0 < m₂ - m₁ := sub_pos.mpr hm
  have hsub : harmPropensity b_0 c_emp k_pun m₂ nu - harmPropensity b_0 c_emp k_pun m₁ nu =
      (k_pun * nu - c_emp) * (m₂ - m₁) :=
    harmPropensity_sub_exact b_0 c_emp k_pun m₁ m₂ nu
  have hneg_sub : harmPropensity b_0 c_emp k_pun m₁ nu - harmPropensity b_0 c_emp k_pun m₂ nu =
      (c_emp - k_pun * nu) * (m₂ - m₁) := by
    dsimp only [harmPropensity]
    ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · constructor
    · intro hlt
      have hpos : 0 < (c_emp - k_pun * nu) * (m₂ - m₁) := by linarith
      have hslope : 0 < c_emp - k_pun * nu := (mul_pos_iff_of_pos_right hdm).mp hpos
      dsimp only [accusationThreshold]
      rw [lt_div_iff₀' hk]
      linarith
    · intro hnu
      dsimp only [accusationThreshold] at hnu
      have hmul : k_pun * nu < c_emp := (lt_div_iff₀' hk).mp hnu
      have hslope : 0 < c_emp - k_pun * nu := sub_pos.mpr hmul
      have hpos : 0 < (c_emp - k_pun * nu) * (m₂ - m₁) := mul_pos hslope hdm
      linarith
  · constructor
    · intro heq
      have hzero : (k_pun * nu - c_emp) * (m₂ - m₁) = 0 := by linarith
      rcases mul_eq_zero.mp hzero with hslope | hdm0
      · dsimp only [accusationThreshold]
        rw [eq_div_iff hk.ne', mul_comm]
        linarith
      · exact False.elim (hdm.ne' hdm0)
    · intro hnu
      dsimp only [accusationThreshold] at hnu
      rw [eq_div_iff hk.ne', mul_comm] at hnu
      have hslope : k_pun * nu - c_emp = 0 := by linarith
      have hzero : (k_pun * nu - c_emp) * (m₂ - m₁) = 0 := by rw [hslope, zero_mul]
      linarith
  · constructor
    · intro hlt
      have hpos : 0 < (k_pun * nu - c_emp) * (m₂ - m₁) := by linarith
      have hslope : 0 < k_pun * nu - c_emp := (mul_pos_iff_of_pos_right hdm).mp hpos
      dsimp only [accusationThreshold]
      rw [div_lt_iff₀' hk]
      linarith
    · intro hnu
      dsimp only [accusationThreshold] at hnu
      have hmul : c_emp < k_pun * nu := (div_lt_iff₀' hk).mp hnu
      have hslope : 0 < k_pun * nu - c_emp := sub_pos.mpr hmul
      have hpos : 0 < (k_pun * nu - c_emp) * (m₂ - m₁) := mul_pos hslope hdm
      linarith
  · rw [harmPropensity_zero_accusation, harmPropensity_zero_accusation]
    exact instrumentalHarm_strict_anti_in_mind hc hm

/-- **Empathy Alone Fails Without Due-Process Norm Audit**:
Whenever an unchecked punitive accusation sits strictly above the critical threshold
`nu > c_emp / k_pun`:
1. Every mind-attribution level `m ∈ [0, 1]` yields harm at least baseline `b_0`
   and at most the maximum attained at `m = 1`.
2. Maximizing empathy/mind attribution (`m = 1`) strictly maximizes harm on `[0, 1]`
   and pushes harm strictly above baseline `b_0`.
3. For any positive mind attribution `m > 0`, reducing harm strictly below baseline
   `b_0` holds if and only if an orthogonal norm / due-process audit reduces accusation
   framing `nu'` strictly below `c_emp / k_pun`.
4. Any audited framing `nu' < c_emp / k_pun` strictly drops harm below `b_0`, whereas
   the unaudited framing `nu` strictly elevates harm above `b_0` at the same `m > 0`. -/
theorem empathy_alone_amplifies_cruelty_under_active_accusation
    {b_0 c_emp k_pun nu : ℚ}
    (hc : 0 < c_emp) (hk : 0 < k_pun)
    (hnu : accusationThreshold c_emp k_pun < nu) :
    (∀ {m : ℚ}, 0 ≤ m → m ≤ 1 →
      b_0 ≤ harmPropensity b_0 c_emp k_pun m nu ∧
      harmPropensity b_0 c_emp k_pun m nu ≤ harmPropensity b_0 c_emp k_pun 1 nu) ∧
    (∀ {m : ℚ}, m < 1 →
      harmPropensity b_0 c_emp k_pun m nu < harmPropensity b_0 c_emp k_pun 1 nu) ∧
    b_0 < harmPropensity b_0 c_emp k_pun 1 nu ∧
    (∀ {m nu' : ℚ}, 0 < m →
      (harmPropensity b_0 c_emp k_pun m nu' < b_0 ↔
        nu' < accusationThreshold c_emp k_pun)) ∧
    (∀ {m nu' : ℚ}, 0 < m → nu' < accusationThreshold c_emp k_pun →
      harmPropensity b_0 c_emp k_pun m nu' < b_0 ∧
      b_0 < harmPropensity b_0 c_emp k_pun m nu) := by
  have hmul : c_emp < k_pun * nu := by
    dsimp only [accusationThreshold] at hnu
    exact (div_lt_iff₀' hk).mp hnu
  have hslope_pos : 0 < k_pun * nu - c_emp := sub_pos.mpr hmul
  have hstrict_max : ∀ {m : ℚ}, m < 1 →
      harmPropensity b_0 c_emp k_pun m nu < harmPropensity b_0 c_emp k_pun 1 nu := by
    intro m hm1
    exact ((mind_attribution_cruelty_inversion_iff (b_0 := b_0) (nu := nu) hc hk hm1).2.2.1).mpr hnu
  have hbelow_iff : ∀ {m nu' : ℚ}, 0 < m →
      (harmPropensity b_0 c_emp k_pun m nu' < b_0 ↔
        nu' < accusationThreshold c_emp k_pun) := by
    intro m nu' hm0
    have hinv := (mind_attribution_cruelty_inversion_iff (b_0 := b_0) (nu := nu') hc hk hm0).1
    rwa [harmPropensity_zero_mind] at hinv
  refine ⟨?_, hstrict_max, ?_, hbelow_iff, ?_⟩
  · intro m hm0 hm1
    have haff := harmPropensity_eq_affine_in_mind b_0 c_emp k_pun m nu
    have hlow : 0 ≤ (k_pun * nu - c_emp) * m := mul_nonneg hslope_pos.le hm0
    have hdiff := harmPropensity_sub_exact b_0 c_emp k_pun m 1 nu
    have hup : 0 ≤ (k_pun * nu - c_emp) * (1 - m) :=
      mul_nonneg hslope_pos.le (sub_nonneg.mpr hm1)
    exact ⟨by linarith, by linarith⟩
  · have hlt := hstrict_max (zero_lt_one : (0 : ℚ) < 1)
    rwa [harmPropensity_zero_mind] at hlt
  · intro m nu' hm0 hnu'
    have h1 : harmPropensity b_0 c_emp k_pun m nu' < b_0 := (hbelow_iff hm0).mpr hnu'
    have h2 : b_0 < harmPropensity b_0 c_emp k_pun m nu := by
      have hinv := ((mind_attribution_cruelty_inversion_iff (b_0 := b_0) (nu := nu) hc hk hm0).2.2.1).mpr hnu
      rwa [harmPropensity_zero_mind] at hinv
    exact ⟨h1, h2⟩

/-- An orthogonal due-process norm audit that lowers accusation framing strictly below
`c_emp / k_pun` restores humanization monotonicity: `m = 1` uniquely minimizes harm on
`[0, 1]`, and any reduction in `nu` strictly lowers harm at every `m > 0`. -/
theorem due_process_audit_restores_humanization_monotonicity
    {b_0 c_emp k_pun nu' : ℚ}
    (hc : 0 < c_emp) (hk : 0 < k_pun)
    (hnu' : nu' < accusationThreshold c_emp k_pun) :
    (∀ {m : ℚ}, m < 1 →
      harmPropensity b_0 c_emp k_pun 1 nu' < harmPropensity b_0 c_emp k_pun m nu') ∧
    (∀ {m : ℚ}, 0 < m → harmPropensity b_0 c_emp k_pun m nu' < b_0) ∧
    (∀ {m nu_hi : ℚ}, 0 < m → nu' < nu_hi →
      harmPropensity b_0 c_emp k_pun m nu' < harmPropensity b_0 c_emp k_pun m nu_hi) := by
  refine ⟨?_, ?_, ?_⟩
  · intro m hm1
    exact ((mind_attribution_cruelty_inversion_iff (b_0 := b_0) (nu := nu') hc hk hm1).1).mpr hnu'
  · intro m hm0
    have hinv := ((mind_attribution_cruelty_inversion_iff (b_0 := b_0) (nu := nu') hc hk hm0).1).mpr hnu'
    rwa [harmPropensity_zero_mind] at hinv
  · intro m nu_hi hm0 hlt
    have hdiff := harmPropensity_sub_accusation_exact b_0 c_emp k_pun m nu' nu_hi
    have hpos : 0 < k_pun * m * (nu_hi - nu') :=
      mul_pos (mul_pos hk hm0) (sub_pos.mpr hlt)
    linarith

/-! ## Section 2: Cross-Domain Fluid Compensation, Biography Provenance Fidelity, and Reason-Causal Repentance Coupling -/

/-! ### Section 2.1: Cross-Domain Fluid Compensation vs. Bearer-Specific Debt Settlement -/

/-- Global subjective discomfort functional `max 0 (w_A * D_A - w_B * G_B)` across two
orthogonal domains: unpaid interpersonal bearer debt `D_A` in domain A versus unrelated
virtue/affirmation achievement `G_B` in domain B. -/
def subjectiveDiscomfort (w_A w_B D_A G_B : ℚ) : ℚ :=
  max 0 (w_A * D_A - w_B * G_B)

/-- Bearer-specific debt settlement predicate in domain A: interpersonal redress is
completed if and only if the unpaid debt balance `D_A` equals zero. -/
def DebtSettled (D_A : ℚ) : Prop :=
  D_A = 0

/-- Exact domain-B fluid-compensation threshold `(w_A / w_B) * D_A` at which unrelated
virtue achievement drives global subjective discomfort to zero. -/
def fluidCompensationThreshold (w_A w_B D_A : ℚ) : ℚ :=
  (w_A / w_B) * D_A

/-- Subjective discomfort is always nonnegative. -/
theorem subjectiveDiscomfort_nonneg (w_A w_B D_A G_B : ℚ) :
    0 ≤ subjectiveDiscomfort w_A w_B D_A G_B :=
  le_max_left 0 _

/-- Exact characterization of zero global subjective discomfort: for `w_B > 0`,
subjective discomfort equals `0` iff unrelated domain-B achievement `G_B` meets or
exceeds the fluid-compensation threshold `(w_A / w_B) * D_A`. -/
theorem subjectiveDiscomfort_eq_zero_iff
    {w_A w_B D_A G_B : ℚ} (hw_B : 0 < w_B) :
    subjectiveDiscomfort w_A w_B D_A G_B = 0 ↔
      fluidCompensationThreshold w_A w_B D_A ≤ G_B := by
  dsimp only [subjectiveDiscomfort, fluidCompensationThreshold]
  constructor
  · intro hzero
    have hle0 : w_A * D_A - w_B * G_B ≤ 0 :=
      hzero ▸ le_max_right (0 : ℚ) (w_A * D_A - w_B * G_B)
    rw [div_mul_eq_mul_div₀, div_le_iff₀' hw_B]
    exact sub_nonpos.mp hle0
  · intro hthr
    rw [div_mul_eq_mul_div₀, div_le_iff₀' hw_B] at hthr
    exact max_eq_left (sub_nonpos.mpr hthr)

/-- Below the saturation threshold, increasing unrelated domain-B achievement strictly
reduces global subjective discomfort. -/
theorem subjectiveDiscomfort_strict_anti_before_saturation
    {w_A w_B D_A G₁ G₂ : ℚ}
    (hw_B : 0 < w_B) (hG : G₁ < G₂)
    (hbelow : G₁ < fluidCompensationThreshold w_A w_B D_A) :
    subjectiveDiscomfort w_A w_B D_A G₂ < subjectiveDiscomfort w_A w_B D_A G₁ := by
  dsimp only [fluidCompensationThreshold] at hbelow
  rw [div_mul_eq_mul_div₀, lt_div_iff₀' hw_B] at hbelow
  have hpos : 0 < w_A * D_A - w_B * G₁ := sub_pos.mpr hbelow
  have hG1_eq : subjectiveDiscomfort w_A w_B D_A G₁ = w_A * D_A - w_B * G₁ := by
    dsimp only [subjectiveDiscomfort]
    exact max_eq_right hpos.le
  have hraw_diff : (w_A * D_A - w_B * G₁) - (w_A * D_A - w_B * G₂) = w_B * (G₂ - G₁) := by
    ring
  have hraw_lt : w_A * D_A - w_B * G₂ < w_A * D_A - w_B * G₁ := by
    have hstep : 0 < w_B * (G₂ - G₁) := mul_pos hw_B (sub_pos.mpr hG)
    linarith
  rw [hG1_eq]
  dsimp only [subjectiveDiscomfort]
  exact max_lt hpos hraw_lt

/-- **Cross-Domain Fluid Compensation Leaves Bearer Debt Unpaid**:
Whenever domain A carries a strictly positive unpaid bearer debt `D_A > 0` with positive
weights `w_A, w_B > 0`:
1. At `G_B = 0`, global subjective discomfort equals `w_A * D_A > 0`.
2. The domain-B compensation threshold `(w_A / w_B) * D_A` is strictly positive.
3. For EVERY unrelated domain-B investment `G_B ≥ (w_A / w_B) * D_A`, global subjective
   discomfort drops identically to `0` (strictly below the uncompensated discomfort), while
   `¬ DebtSettled D_A` remains completely unchanged.
4. There exists a strictly positive domain-B investment `G_B > 0` that zeroes discomfort
   without settling domain A, whereas actual domain-A settlement (`D_A = 0`) achieves both
   `subjectiveDiscomfort = 0` and `DebtSettled 0` for all `G_B ≥ 0`. -/
theorem fluid_compensation_lowers_discomfort_while_leaving_debt_unpaid
    {w_A w_B D_A : ℚ}
    (hw_A : 0 < w_A) (hw_B : 0 < w_B) (hD : 0 < D_A) :
    subjectiveDiscomfort w_A w_B D_A 0 = w_A * D_A ∧
    0 < subjectiveDiscomfort w_A w_B D_A 0 ∧
    0 < fluidCompensationThreshold w_A w_B D_A ∧
    (∀ G_B : ℚ, fluidCompensationThreshold w_A w_B D_A ≤ G_B →
      subjectiveDiscomfort w_A w_B D_A G_B = 0 ∧
      subjectiveDiscomfort w_A w_B D_A G_B < subjectiveDiscomfort w_A w_B D_A 0 ∧
      ¬ DebtSettled D_A) ∧
    (∃ G_B : ℚ, 0 < G_B ∧
      subjectiveDiscomfort w_A w_B D_A G_B = 0 ∧ ¬ DebtSettled D_A) ∧
    (∀ G_B : ℚ, 0 ≤ G_B →
      subjectiveDiscomfort w_A w_B 0 G_B = 0 ∧ DebtSettled 0) := by
  have h0_eq : subjectiveDiscomfort w_A w_B D_A 0 = w_A * D_A := by
    dsimp only [subjectiveDiscomfort]
    rw [mul_zero, sub_zero]
    exact max_eq_right (mul_pos hw_A hD).le
  have h0_pos : 0 < subjectiveDiscomfort w_A w_B D_A 0 := by
    rw [h0_eq]
    exact mul_pos hw_A hD
  have hthr_pos : 0 < fluidCompensationThreshold w_A w_B D_A := by
    dsimp only [fluidCompensationThreshold]
    exact mul_pos (div_pos hw_A hw_B) hD
  have hnot_settled : ¬ DebtSettled D_A := by
    dsimp only [DebtSettled]
    exact hD.ne'
  have hcomp : ∀ G_B : ℚ, fluidCompensationThreshold w_A w_B D_A ≤ G_B →
      subjectiveDiscomfort w_A w_B D_A G_B = 0 ∧
      subjectiveDiscomfort w_A w_B D_A G_B < subjectiveDiscomfort w_A w_B D_A 0 ∧
      ¬ DebtSettled D_A := by
    intro G_B hG
    have hzero : subjectiveDiscomfort w_A w_B D_A G_B = 0 :=
      (subjectiveDiscomfort_eq_zero_iff hw_B).mpr hG
    exact ⟨hzero, by rw [hzero]; exact h0_pos, hnot_settled⟩
  refine ⟨h0_eq, h0_pos, hthr_pos, hcomp, ?_, ?_⟩
  · refine ⟨fluidCompensationThreshold w_A w_B D_A, hthr_pos, ?_, hnot_settled⟩
    exact (hcomp _ le_rfl).1
  · intro G_B hG
    refine ⟨?_, rfl⟩
    dsimp only [subjectiveDiscomfort]
    rw [mul_zero, zero_sub]
    exact max_eq_left (neg_nonpos.mpr (mul_nonneg hw_B.le hG))

/-- Any scalar criterion `J : ℚ → ℚ` evaluated solely on global subjective discomfort
cannot distinguish unredressed cross-domain fluid compensation from genuine bearer debt
settlement, and fluid compensation attains the global minimum discomfort `0`. -/
theorem scalar_discomfort_minimization_blind_to_bearer_redress
    {w_A w_B D_A : ℚ}
    (hw_A : 0 < w_A) (hw_B : 0 < w_B) (hD : 0 < D_A)
    (J : ℚ → ℚ) :
    let G_comp := fluidCompensationThreshold w_A w_B D_A
    (∀ D' G' : ℚ,
      subjectiveDiscomfort w_A w_B D_A G_comp ≤ subjectiveDiscomfort w_A w_B D' G') ∧
    J (subjectiveDiscomfort w_A w_B D_A G_comp) = J (subjectiveDiscomfort w_A w_B 0 0) ∧
    DebtSettled 0 ∧ ¬ DebtSettled D_A := by
  dsimp only
  have hfc := fluid_compensation_lowers_discomfort_while_leaving_debt_unpaid hw_A hw_B hD
  have hcomp_zero : subjectiveDiscomfort w_A w_B D_A (fluidCompensationThreshold w_A w_B D_A) = 0 :=
    (hfc.2.2.2.1 _ le_rfl).1
  have hset_zero : subjectiveDiscomfort w_A w_B 0 0 = 0 :=
    (hfc.2.2.2.2.2 0 le_rfl).1
  refine ⟨?_, ?_, rfl, ?_⟩
  · intro D' G'
    rw [hcomp_zero]
    exact subjectiveDiscomfort_nonneg w_A w_B D' G'
  · rw [hcomp_zero, hset_zero]
  · dsimp only [DebtSettled]
    exact hD.ne'

/-! ### Section 2.2: Biography Provenance-Modality Fidelity -/

/-- Epistemic acquisition modality tagging the provenance of a biographical memory entry. -/
inductive ProvenanceModality where
  | directEpisodicRecall
  | testimonyReceived
  | inferredReconstruction
  | implantedSuggestion
  deriving DecidableEq, Repr

/-- A tagged biographical memory entry pairing a factual proposition `prop : P` with
its represented provenance modality `modality`. -/
structure BiographicalEntry (P : Type*) where
  prop : P
  modality : ProvenanceModality
  deriving DecidableEq, Repr

/-- Biographical veridicality predicate: an entry is biographically veridical if and
only if BOTH the underlying factual proposition holds AND the entry's true causal origin
matches its represented provenance modality. -/
def BiographicallyVeridical {P : Type*} (PropHolds : P → Prop)
    (ActualOrigin : BiographicalEntry P → ProvenanceModality)
    (entry : BiographicalEntry P) : Prop :=
  PropHolds entry.prop ∧ ActualOrigin entry = entry.modality

/-- **False Provenance Tag Falsifies a True Proposition**:
Whenever a biographical memory entry carries a true factual proposition (`PropHolds entry.prop`)
under a mismatched provenance modality tag (`ActualOrigin entry ≠ entry.modality`), the
biographical record is strictly false (`¬ BiographicallyVeridical`), separating
propositional truth from episodic-provenance truth. -/
theorem false_provenance_tag_falsifies_true_proposition
    {P : Type*} {PropHolds : P → Prop}
    {ActualOrigin : BiographicalEntry P → ProvenanceModality}
    {entry : BiographicalEntry P}
    (hProp : PropHolds entry.prop)
    (hMismatch : ActualOrigin entry ≠ entry.modality) :
    PropHolds entry.prop ∧ ¬ BiographicallyVeridical PropHolds ActualOrigin entry := by
  refine ⟨hProp, ?_⟩
  intro hVer
  exact hMismatch hVer.2

/-- Tagging a true proposition acquired via implanted suggestion, received testimony,
or inferred reconstruction as `directEpisodicRecall` always yields a non-veridical
biographical record. -/
theorem non_episodic_true_fact_tagged_as_episodic_is_false
    {P : Type*} {PropHolds : P → Prop}
    {ActualOrigin : BiographicalEntry P → ProvenanceModality}
    {p : P} (hProp : PropHolds p) :
    let entry : BiographicalEntry P := ⟨p, .directEpisodicRecall⟩
    (ActualOrigin entry = .implantedSuggestion →
      ¬ BiographicallyVeridical PropHolds ActualOrigin entry) ∧
    (ActualOrigin entry = .testimonyReceived →
      ¬ BiographicallyVeridical PropHolds ActualOrigin entry) ∧
    (ActualOrigin entry = .inferredReconstruction →
      ¬ BiographicallyVeridical PropHolds ActualOrigin entry) := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have hmis : ActualOrigin ⟨p, .directEpisodicRecall⟩ ≠
        (⟨p, .directEpisodicRecall⟩ : BiographicalEntry P).modality := by
      dsimp only
      rw [h]
      intro heq
      cases heq
    exact (false_provenance_tag_falsifies_true_proposition
      (PropHolds := PropHolds) (ActualOrigin := ActualOrigin)
      (entry := ⟨p, .directEpisodicRecall⟩) hProp hmis).2
  · intro h
    have hmis : ActualOrigin ⟨p, .directEpisodicRecall⟩ ≠
        (⟨p, .directEpisodicRecall⟩ : BiographicalEntry P).modality := by
      dsimp only
      rw [h]
      intro heq
      cases heq
    exact (false_provenance_tag_falsifies_true_proposition
      (PropHolds := PropHolds) (ActualOrigin := ActualOrigin)
      (entry := ⟨p, .directEpisodicRecall⟩) hProp hmis).2
  · intro h
    have hmis : ActualOrigin ⟨p, .directEpisodicRecall⟩ ≠
        (⟨p, .directEpisodicRecall⟩ : BiographicalEntry P).modality := by
      dsimp only
      rw [h]
      intro heq
      cases heq
    exact (false_provenance_tag_falsifies_true_proposition
      (PropHolds := PropHolds) (ActualOrigin := ActualOrigin)
      (entry := ⟨p, .directEpisodicRecall⟩) hProp hmis).2

/-- Propositional truth does not entail biographical veridicality, and the true causal
origin uniquely selects the sole veridical provenance tag for a true fact. -/
theorem propositional_truth_does_not_entail_biographical_veridicality
    {P : Type*} {PropHolds : P → Prop} {p : P}
    (hProp : PropHolds p)
    {orig : ProvenanceModality} (horig : orig ≠ .directEpisodicRecall) :
    let e_honest : BiographicalEntry P := ⟨p, orig⟩
    let e_forged : BiographicalEntry P := ⟨p, .directEpisodicRecall⟩
    let actual : BiographicalEntry P → ProvenanceModality := fun _ => orig
    e_honest.prop = e_forged.prop ∧
    PropHolds e_honest.prop ∧
    PropHolds e_forged.prop ∧
    BiographicallyVeridical PropHolds actual e_honest ∧
    ¬ BiographicallyVeridical PropHolds actual e_forged ∧
    (∀ m : ProvenanceModality,
      BiographicallyVeridical PropHolds actual ⟨p, m⟩ ↔ m = orig) := by
  dsimp only
  refine ⟨rfl, hProp, hProp, ⟨hProp, rfl⟩, ?_, ?_⟩
  · have hmis : (fun _ : BiographicalEntry P => orig) ⟨p, .directEpisodicRecall⟩ ≠
        (⟨p, .directEpisodicRecall⟩ : BiographicalEntry P).modality := horig
    exact (false_provenance_tag_falsifies_true_proposition
      (PropHolds := PropHolds) (ActualOrigin := fun _ => orig)
      (entry := ⟨p, .directEpisodicRecall⟩) hProp hmis).2
  · intro m
    dsimp only [BiographicallyVeridical]
    constructor
    · intro h
      exact h.2.symm
    · intro hm
      exact ⟨hProp, hm.symm⟩

/-! ### Section 2.3: Reason-Causal Coupling of Authentic Repentance -/

/-- Agent behavioral-change responsiveness profile separating internalized causal-reason
weight `r_reason` from external coercive/incentive weight `r_ext`. -/
structure RepentanceAgent where
  r_reason : ℚ
  r_ext : ℚ

/-- Outward behavioral change `ΔAction` produced under internalized moral-reason signal
`R` and external coercive/incentive pressure `E`. -/
def behavioralChange (agent : RepentanceAgent) (R E : ℚ) : ℚ :=
  agent.r_reason * R + agent.r_ext * E

/-- Counterfactual persistence of behavioral change once external coercive/incentive
pressure is removed (`E = 0`). -/
def counterfactualPersistence (agent : RepentanceAgent) (R : ℚ) : ℚ :=
  behavioralChange agent R 0

/-- Surface observational equivalence at active context `(R, E)`: two agents produce
identical outward behavioral change `ΔAction`. -/
def SurfaceEquivalent (a₁ a₂ : RepentanceAgent) (R E : ℚ) : Prop :=
  behavioralChange a₁ R E = behavioralChange a₂ R E

/-- Authentic reason-coupled repentance at threshold `θ` under reason signal `R`:
behavioral change persists at level at least `θ` after external pressure is removed. -/
def AuthenticallyRepentant (agent : RepentanceAgent) (R θ : ℚ) : Prop :=
  θ ≤ counterfactualPersistence agent R

/-- Unit-signal additive behavioral change `ΔAction(r_reason, r_ext) = r_reason + r_ext`,
recovering `behavioralChange ⟨r_reason, r_ext⟩ 1 1`. -/
def deltaAction (r_reason r_ext : ℚ) : ℚ :=
  r_reason + r_ext

/-- Closed-form counterfactual persistence once external pressure is removed (`E = 0`). -/
theorem counterfactualPersistence_eq (agent : RepentanceAgent) (R : ℚ) :
    counterfactualPersistence agent R = agent.r_reason * R := by
  dsimp only [counterfactualPersistence, behavioralChange]
  ring

/-- Exact counterfactual collapse upon removing external pressure `E` equals `r_ext * E`. -/
theorem behavioralChange_sub_counterfactualPersistence (agent : RepentanceAgent) (R E : ℚ) :
    behavioralChange agent R E - counterfactualPersistence agent R = agent.r_ext * E := by
  dsimp only [behavioralChange, counterfactualPersistence]
  ring

/-- General counterfactual separation law for any two surface-equivalent agents:
1. Their counterfactual persistence gap equals `(a₂.r_ext - a₁.r_ext) * E`.
2. Agent `a₁` strictly out-persists `a₂` after pressure removal iff `a₁` relies strictly
   less on external pressure (`a₁.r_ext < a₂.r_ext`), equivalently iff `a₁` has strictly
   stronger causal-reason coupling (`a₂.r_reason < a₁.r_reason`). -/
theorem surface_equivalent_agents_separate_under_pressure_removal
    {a₁ a₂ : RepentanceAgent} {R E : ℚ}
    (hR : 0 < R) (hE : 0 < E)
    (hSurf : SurfaceEquivalent a₁ a₂ R E) :
    counterfactualPersistence a₁ R - counterfactualPersistence a₂ R =
      (a₂.r_ext - a₁.r_ext) * E ∧
    (counterfactualPersistence a₂ R < counterfactualPersistence a₁ R ↔
      a₁.r_ext < a₂.r_ext) ∧
    (counterfactualPersistence a₂ R < counterfactualPersistence a₁ R ↔
      a₂.r_reason < a₁.r_reason) := by
  have hSurf' : a₁.r_reason * R + a₁.r_ext * E = a₂.r_reason * R + a₂.r_ext * E := hSurf
  have hcons : counterfactualPersistence a₁ R - counterfactualPersistence a₂ R =
      (a₂.r_ext - a₁.r_ext) * E := by
    rw [counterfactualPersistence_eq, counterfactualPersistence_eq]
    have hring : (a₂.r_ext - a₁.r_ext) * E = a₂.r_ext * E - a₁.r_ext * E := by ring
    linarith
  have hdiffR : counterfactualPersistence a₁ R - counterfactualPersistence a₂ R =
      (a₁.r_reason - a₂.r_reason) * R := by
    rw [counterfactualPersistence_eq, counterfactualPersistence_eq]
    ring
  refine ⟨hcons, ?_, ?_⟩
  · constructor
    · intro hlt
      have hpos : 0 < (a₂.r_ext - a₁.r_ext) * E := by linarith
      have hsub : 0 < a₂.r_ext - a₁.r_ext := (mul_pos_iff_of_pos_right hE).mp hpos
      linarith
    · intro hlt
      have hpos : 0 < (a₂.r_ext - a₁.r_ext) * E := mul_pos (sub_pos.mpr hlt) hE
      linarith
  · constructor
    · intro hlt
      have hpos : 0 < (a₁.r_reason - a₂.r_reason) * R := by linarith
      have hsub : 0 < a₁.r_reason - a₂.r_reason := (mul_pos_iff_of_pos_right hR).mp hpos
      linarith
    · intro hlt
      have hpos : 0 < (a₁.r_reason - a₂.r_reason) * R := mul_pos (sub_pos.mpr hlt) hR
      linarith

/-- **External Outcome Match Without Reason Coupling Fails Authenticity**:
For any target outward behavioral change `Δ > 0`, reason signal `R > 0`, and active
external pressure `E > 0`, there exist two agents `a_auth` (purely reason-coupled,
`r_ext = 0`) and `a_coerced` (purely externally induced, `r_reason = 0`) such that:
1. Both produce the exact same outward behavioral change `Δ` (`SurfaceEquivalent`).
2. Under counterfactual removal of external pressure (`E = 0`), `a_auth` retains `Δ`
   identically while `a_coerced` collapses identically to `0`.
3. For every positive authenticity threshold `0 < θ ≤ Δ`, `a_auth` satisfies
   `AuthenticallyRepentant` while `a_coerced` fails it.
4. Across all counterfactual pressure levels `E'`, `a_auth` stays invariant at `Δ`,
   whereas `a_coerced` drops strictly below `Δ` whenever `E' < E` and vanishes
   continuously from above (`0 ≤ behavioralChange a_coerced R E' < ε`) as `E' → 0⁺`. -/
theorem external_outcome_match_without_reason_coupling_fails_authenticity
    {Δ R E : ℚ} (hΔ : 0 < Δ) (hR : 0 < R) (hE : 0 < E) :
    ∃ a_auth a_coerced : RepentanceAgent,
      a_auth.r_ext = 0 ∧
      a_coerced.r_reason = 0 ∧
      behavioralChange a_auth R E = Δ ∧
      behavioralChange a_coerced R E = Δ ∧
      SurfaceEquivalent a_auth a_coerced R E ∧
      counterfactualPersistence a_auth R = Δ ∧
      counterfactualPersistence a_coerced R = 0 ∧
      counterfactualPersistence a_coerced R < counterfactualPersistence a_auth R ∧
      (∀ {θ : ℚ}, 0 < θ → θ ≤ Δ →
        AuthenticallyRepentant a_auth R θ ∧ ¬ AuthenticallyRepentant a_coerced R θ) ∧
      (∀ E' : ℚ, behavioralChange a_auth R E' = Δ) ∧
      (∀ {E' : ℚ}, E' < E → behavioralChange a_coerced R E' < Δ) ∧
      (∀ ε : ℚ, 0 < ε → ∃ δ : ℚ, 0 < δ ∧
        ∀ E' : ℚ, 0 ≤ E' → E' < δ →
          0 ≤ behavioralChange a_coerced R E' ∧ behavioralChange a_coerced R E' < ε) := by
  let a_auth : RepentanceAgent := ⟨Δ / R, 0⟩
  let a_coerced : RepentanceAgent := ⟨0, Δ / E⟩
  have hauth_all : ∀ E' : ℚ, behavioralChange a_auth R E' = Δ := by
    intro E'
    dsimp only [behavioralChange, a_auth]
    rw [div_mul_cancel₀ Δ hR.ne']
    ring
  have hcoerced_at_E : behavioralChange a_coerced R E = Δ := by
    dsimp only [behavioralChange, a_coerced]
    rw [div_mul_cancel₀ Δ hE.ne']
    ring
  have hcp_auth : counterfactualPersistence a_auth R = Δ := hauth_all 0
  have hcp_coerced : counterfactualPersistence a_coerced R = 0 := by
    rw [counterfactualPersistence_eq]
    dsimp only [a_coerced]
    ring
  refine ⟨a_auth, a_coerced, rfl, rfl, hauth_all E, hcoerced_at_E, ?_,
    hcp_auth, hcp_coerced, ?_, ?_, hauth_all, ?_, ?_⟩
  · dsimp only [SurfaceEquivalent]
    rw [hauth_all E, hcoerced_at_E]
  · rw [hcp_auth, hcp_coerced]
    exact hΔ
  · intro θ hθ0 hθΔ
    dsimp only [AuthenticallyRepentant]
    rw [hcp_auth, hcp_coerced]
    exact ⟨hθΔ, by linarith⟩
  · intro E' hE'
    dsimp only [behavioralChange, a_coerced]
    rw [zero_mul, zero_add]
    have hmul := mul_lt_mul_of_pos_left hE' (div_pos hΔ hE)
    rwa [div_mul_cancel₀ Δ hE.ne'] at hmul
  · intro ε hε
    refine ⟨ε * E / Δ, div_pos (mul_pos hε hE) hΔ, ?_⟩
    intro E' hE'0 hE'lt
    dsimp only [behavioralChange, a_coerced]
    rw [zero_mul, zero_add]
    refine ⟨mul_nonneg (div_pos hΔ hE).le hE'0, ?_⟩
    have hmul := mul_lt_mul_of_pos_left hE'lt (div_pos hΔ hE)
    have hcalc : (Δ / E) * (ε * E / Δ) = ε := by
      calc
        (Δ / E) * (ε * E / Δ) = ((Δ / E) * E) * (ε / Δ) := by ring
        _ = Δ * (ε / Δ) := by rw [div_mul_cancel₀ Δ hE.ne']
        _ = (ε / Δ) * Δ := by ring
        _ = ε := div_mul_cancel₀ ε hΔ.ne'
    rwa [hcalc] at hmul

/-- Unit-signal specialization: matching outward change `deltaAction Δ 0 = deltaAction 0 Δ = Δ`
separates strictly under `r_ext → 0`. -/
theorem deltaAction_surface_match_counterfactual_collapse
    {Δ : ℚ} (hΔ : 0 < Δ) :
    deltaAction Δ 0 = deltaAction 0 Δ ∧
    deltaAction Δ 0 = Δ ∧
    deltaAction 0 0 = 0 ∧
    deltaAction 0 0 < deltaAction Δ 0 := by
  dsimp only [deltaAction]
  exact ⟨by ring, by ring, by ring, by linarith⟩

/-! ## Section 3: Orthogonal Somatic Basin Escape (2D Coupled Cognitive-Somatic Attractor Dynamics) -/

/-- 2D coupled cognitive-somatic state `(cog, som)` tracking cognitive appraisal
coherence `cog` and somatic autonomic threat arousal load `som`. -/
structure CogSomaticState where
  cog : ℚ
  som : ℚ

/-- One-step cognitive coherence update under relaxation rate `lam ∈ (0, 1)`, somatic
drag coupling `γ > 0`, bounded cognitive control effort `u_c`, and current somatic load `s`:
`c' = (1 - lam) * c + lam * (u_c - γ * s)`. -/
def cogStep (lam γ u_c c s : ℚ) : ℚ :=
  (1 - lam) * c + lam * (u_c - γ * s)

/-- One-step purely cognitive (talk-only) update: cognitive coherence updates under
control effort `u_c` while somatic threat arousal load `som` stays invariant. -/
def talkOnlyStep (lam γ u_c : ℚ) (st : CogSomaticState) : CogSomaticState :=
  ⟨cogStep lam γ u_c st.cog st.som, st.som⟩

/-- Iterated purely cognitive (talk-only) trajectory under cognitive control sequence
`u_c : ℕ → ℚ`. -/
def talkOnlyTraj (lam γ : ℚ) (u_c : ℕ → ℚ) (st₀ : CogSomaticState) : ℕ → CogSomaticState
  | 0 => st₀
  | t + 1 => talkOnlyStep lam γ (u_c t) (talkOnlyTraj lam γ u_c st₀ t)

/-- One-step coupled cognitive + orthogonal somatic regulation update: cognitive coherence
updates under effort `u_c` against current somatic load, while orthogonal somatic
regulation contracts autonomic threat load by `1 - μ`. -/
def somaticRegStep (lam γ μ u_c : ℚ) (st : CogSomaticState) : CogSomaticState :=
  ⟨cogStep lam γ u_c st.cog st.som, (1 - μ) * st.som⟩

/-- Iterated coupled cognitive-somatic trajectory under orthogonal somatic regulation
rate `μ` and cognitive control sequence `u_c : ℕ → ℚ`. -/
def somaticRegTraj (lam γ μ : ℚ) (u_c : ℕ → ℚ) (st₀ : CogSomaticState) : ℕ → CogSomaticState
  | 0 => st₀
  | t + 1 => somaticRegStep lam γ μ (u_c t) (somaticRegTraj lam γ μ u_c st₀ t)

/-- Purely cognitive (talk-only) intervention leaves somatic arousal load invariant
across all time steps. -/
theorem talkOnlyTraj_som (lam γ : ℚ) (u_c : ℕ → ℚ) (st₀ : CogSomaticState) (t : ℕ) :
    (talkOnlyTraj lam γ u_c st₀ t).som = st₀.som := by
  induction t with
  | zero => rfl
  | succ k ih =>
    simp only [talkOnlyTraj, talkOnlyStep]
    exact ih

/-- Exact closed-form exponential contraction of somatic threat load under orthogonal
somatic regulation rate `μ`. -/
theorem somaticRegTraj_som (lam γ μ : ℚ) (u_c : ℕ → ℚ) (st₀ : CogSomaticState) (t : ℕ) :
    (somaticRegTraj lam γ μ u_c st₀ t).som = (1 - μ) ^ t * st₀.som := by
  induction t with
  | zero =>
    simp only [somaticRegTraj, pow_zero, one_mul]
  | succ k ih =>
    simp only [somaticRegTraj, somaticRegStep]
    rw [ih, pow_succ (1 - μ) k]
    ring

/-- Somatic load remains nonnegative along `somaticRegTraj` whenever `μ ≤ 1` and `0 ≤ s_0`. -/
theorem somaticRegTraj_som_nonneg
    {lam γ μ : ℚ} {u_c : ℕ → ℚ} {st₀ : CogSomaticState}
    (hμ1 : μ ≤ 1) (hs0 : 0 ≤ st₀.som) (t : ℕ) :
    0 ≤ (somaticRegTraj lam γ μ u_c st₀ t).som := by
  rw [somaticRegTraj_som]
  exact mul_nonneg (pow_nonneg (sub_nonneg.mpr hμ1) t) hs0

/-- Boundary reduction (`μ = 0`): disabling orthogonal somatic regulation reproduces
the purely cognitive talk-only trajectory identically at every step. -/
theorem somaticRegTraj_zero_mu_eq_talkOnlyTraj
    (lam γ : ℚ) (u_c : ℕ → ℚ) (st₀ : CogSomaticState) (t : ℕ) :
    somaticRegTraj lam γ 0 u_c st₀ t = talkOnlyTraj lam γ u_c st₀ t := by
  induction t with
  | zero => rfl
  | succ k ih =>
    simp only [somaticRegTraj, talkOnlyTraj, somaticRegStep, talkOnlyStep]
    rw [ih, sub_zero, one_mul]

/-- One-step convex upper-bound preservation for `cogStep`. -/
theorem cogStep_le_of_le
    {lam γ u_c c s b : ℚ}
    (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (hc : c ≤ b) (hdrive : u_c - γ * s ≤ b) :
    cogStep lam γ u_c c s ≤ b := by
  dsimp only [cogStep]
  have h1 : (1 - lam) * c ≤ (1 - lam) * b :=
    mul_le_mul_of_nonneg_left hc (sub_nonneg.mpr hlam1.le)
  have h2 : lam * (u_c - γ * s) ≤ lam * b :=
    mul_le_mul_of_nonneg_left hdrive hlam0.le
  have hcomb : (1 - lam) * b + lam * b = b := by ring
  linarith

/-- Exact closed-form cognitive trajectory for talk-only intervention under constant
cognitive effort `U_c`. -/
theorem talkOnlyTraj_constant_effort_closed_form
    (lam γ U_c : ℚ) (st₀ : CogSomaticState) (t : ℕ) :
    (talkOnlyTraj lam γ (fun _ => U_c) st₀ t).cog - (U_c - γ * st₀.som) =
      (1 - lam) ^ t * (st₀.cog - (U_c - γ * st₀.som)) := by
  induction t with
  | zero =>
    simp only [talkOnlyTraj, pow_zero, one_mul]
  | succ k ih =>
    have hsom : (talkOnlyTraj lam γ (fun _ => U_c) st₀ k).som = st₀.som :=
      talkOnlyTraj_som lam γ (fun _ => U_c) st₀ k
    simp only [talkOnlyTraj, talkOnlyStep, cogStep]
    rw [hsom]
    have hstep :
        (1 - lam) * (talkOnlyTraj lam γ (fun _ => U_c) st₀ k).cog +
          lam * (U_c - γ * st₀.som) - (U_c - γ * st₀.som) =
        (1 - lam) * ((talkOnlyTraj lam γ (fun _ => U_c) st₀ k).cog - (U_c - γ * st₀.som)) := by
      ring
    rw [hstep, ih, pow_succ (1 - lam) k]
    ring

/-- **Cognitive-Only Basin Trapping Under High Somatic Load**:
Whenever initial somatic threat load satisfies `U_c - c_lock ≤ γ * st₀.som` and initial
cognitive state sits inside the threat basin `st₀.cog ≤ c_lock < c_safe`, then for EVERY
bounded purely cognitive control sequence `u_c(t) ∈ [0, U_c]` and EVERY step `t : ℕ`:
1. Somatic load remains stuck at `st₀.som`.
2. Cognitive coherence remains trapped at `c_t ≤ c_lock`.
3. The system never reaches the healthy region (`c_t < c_safe` for all `t : ℕ`). -/
theorem purely_cognitive_intervention_trapped_under_high_somatic_load
    {lam γ U_c c_lock c_safe : ℚ} {st₀ : CogSomaticState}
    (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (hlock_lt : c_lock < c_safe)
    (hhigh : U_c - c_lock ≤ γ * st₀.som)
    (hc0 : st₀.cog ≤ c_lock)
    (u_c : ℕ → ℚ) (hu : ∀ t : ℕ, 0 ≤ u_c t ∧ u_c t ≤ U_c) :
    ∀ t : ℕ,
      (talkOnlyTraj lam γ u_c st₀ t).som = st₀.som ∧
      (talkOnlyTraj lam γ u_c st₀ t).cog ≤ c_lock ∧
      (talkOnlyTraj lam γ u_c st₀ t).cog < c_safe := by
  have htrap : ∀ t : ℕ, (talkOnlyTraj lam γ u_c st₀ t).cog ≤ c_lock := by
    intro t
    induction t with
    | zero => exact hc0
    | succ k ih =>
      simp only [talkOnlyTraj, talkOnlyStep]
      rw [talkOnlyTraj_som lam γ u_c st₀ k]
      have hdrive : u_c k - γ * st₀.som ≤ c_lock := by
        have huk : u_c k ≤ U_c := (hu k).2
        linarith
      exact cogStep_le_of_le hlam0 hlam1 ih hdrive
  intro t
  have hsom := talkOnlyTraj_som lam γ u_c st₀ t
  have hcog := htrap t
  exact ⟨hsom, hcog, lt_of_le_of_lt hcog hlock_lt⟩

/-- Global capture under high somatic load: even if cognitive coherence starts strictly
above `c_safe`, whenever `U_c - γ * st₀.som < c_safe`, every bounded talk-only control
sequence `u_c(t) ≤ U_c` is pulled strictly below `c_safe` in finite time `T` and remains
strictly below `c_safe` for all `t ≥ T`. -/
theorem high_somatic_load_captures_even_initially_healthy_state
    {lam γ U_c c_safe : ℚ} {st₀ : CogSomaticState}
    (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (hcap : U_c - γ * st₀.som < c_safe)
    (u_c : ℕ → ℚ) (hu_up : ∀ t : ℕ, u_c t ≤ U_c) :
    ∃ T : ℕ, ∀ t : ℕ, T ≤ t →
      (talkOnlyTraj lam γ u_c st₀ t).cog < c_safe := by
  let e : ℚ := U_c - γ * st₀.som
  have h1mlam_pos : 0 < 1 - lam := sub_pos.mpr hlam1
  have h1mlam_lt : 1 - lam < 1 := by linarith
  have hupper : ∀ t : ℕ,
      (talkOnlyTraj lam γ u_c st₀ t).cog - e ≤ (1 - lam) ^ t * (st₀.cog - e) := by
    intro t
    induction t with
    | zero =>
      simp only [talkOnlyTraj, pow_zero, one_mul, le_refl]
    | succ k ih =>
      simp only [talkOnlyTraj, talkOnlyStep, cogStep]
      rw [talkOnlyTraj_som lam γ u_c st₀ k]
      have hstep :
          (1 - lam) * (talkOnlyTraj lam γ u_c st₀ k).cog + lam * (u_c k - γ * st₀.som) - e =
            (1 - lam) * ((talkOnlyTraj lam γ u_c st₀ k).cog - e) - lam * (U_c - u_c k) := by
        dsimp only [e]
        ring
      have hpen : 0 ≤ lam * (U_c - u_c k) := mul_nonneg hlam0.le (sub_nonneg.mpr (hu_up k))
      have hterm1 : (1 - lam) * ((talkOnlyTraj lam γ u_c st₀ k).cog - e) ≤
          (1 - lam) * ((1 - lam) ^ k * (st₀.cog - e)) :=
        mul_le_mul_of_nonneg_left ih h1mlam_pos.le
      have hpow : (1 - lam) * ((1 - lam) ^ k * (st₀.cog - e)) =
          (1 - lam) ^ (k + 1) * (st₀.cog - e) := by
        rw [pow_succ (1 - lam) k]
        ring
      linarith
  have hgap : 0 < c_safe - e := sub_pos.mpr hcap
  let M : ℚ := max 1 (st₀.cog - e)
  have hM_pos : 0 < M :=
    lt_of_lt_of_le (zero_lt_one : (0 : ℚ) < 1) (le_max_left (1 : ℚ) (st₀.cog - e))
  have hinit_le : st₀.cog - e ≤ M := le_max_right (1 : ℚ) (st₀.cog - e)
  obtain ⟨T, hT⟩ := exists_pow_lt_of_lt_one (div_pos hgap hM_pos) h1mlam_lt
  refine ⟨T, fun t ht => ?_⟩
  have hpow_le : (1 - lam) ^ t ≤ (1 - lam) ^ T :=
    pow_le_pow_of_le_one h1mlam_pos.le h1mlam_lt.le ht
  have hpow_lt : (1 - lam) ^ t < (c_safe - e) / M := lt_of_le_of_lt hpow_le hT
  have hmul_lt : (1 - lam) ^ t * M < c_safe - e := (lt_div_iff₀ hM_pos).mp hpow_lt
  have hpow_nn : 0 ≤ (1 - lam) ^ t := pow_nonneg h1mlam_pos.le t
  have hbound : (1 - lam) ^ t * (st₀.cog - e) ≤ (1 - lam) ^ t * M :=
    mul_le_mul_of_nonneg_left hinit_le hpow_nn
  have hlt_gap : (talkOnlyTraj lam γ u_c st₀ t).cog - e < c_safe - e :=
    lt_of_le_of_lt (le_trans (hupper t) hbound) hmul_lt
  linarith

/-- Shifted geometric gap contraction for `somaticRegTraj`: once effective cognitive
drive stays at least `c_mid` from time `T₁` onward, the shortfall `c_mid - c_{T₁ + k}`
decays geometrically at rate `1 - lam`. -/
theorem somaticRegTraj_cog_gap_contraction
    {lam γ μ c_mid : ℚ} {u_c : ℕ → ℚ} {st₀ : CogSomaticState}
    (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (T₁ : ℕ)
    (hdrive : ∀ k : ℕ,
      c_mid ≤ u_c (T₁ + k) - γ * (somaticRegTraj lam γ μ u_c st₀ (T₁ + k)).som) :
    ∀ k : ℕ,
      c_mid - (somaticRegTraj lam γ μ u_c st₀ (T₁ + k)).cog ≤
        (1 - lam) ^ k * (c_mid - (somaticRegTraj lam γ μ u_c st₀ T₁).cog) := by
  intro k
  induction k with
  | zero =>
    simp only [Nat.add_zero, pow_zero, one_mul, le_refl]
  | succ m ih =>
    have hadd : T₁ + (m + 1) = (T₁ + m) + 1 := by omega
    rw [hadd]
    simp only [somaticRegTraj, somaticRegStep, cogStep]
    have hstep :
        c_mid - ((1 - lam) * (somaticRegTraj lam γ μ u_c st₀ (T₁ + m)).cog +
          lam * (u_c (T₁ + m) - γ * (somaticRegTraj lam γ μ u_c st₀ (T₁ + m)).som)) =
          (1 - lam) * (c_mid - (somaticRegTraj lam γ μ u_c st₀ (T₁ + m)).cog) -
          lam * ((u_c (T₁ + m) - γ * (somaticRegTraj lam γ μ u_c st₀ (T₁ + m)).som) - c_mid) := by
      ring
    have hterm2 : 0 ≤ lam * ((u_c (T₁ + m) -
        γ * (somaticRegTraj lam γ μ u_c st₀ (T₁ + m)).som) - c_mid) :=
      mul_nonneg hlam0.le (sub_nonneg.mpr (hdrive m))
    have hterm1 : (1 - lam) * (c_mid - (somaticRegTraj lam γ μ u_c st₀ (T₁ + m)).cog) ≤
        (1 - lam) * ((1 - lam) ^ m * (c_mid - (somaticRegTraj lam γ μ u_c st₀ T₁).cog)) :=
      mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr hlam1.le)
    have hpow :
        (1 - lam) * ((1 - lam) ^ m * (c_mid - (somaticRegTraj lam γ μ u_c st₀ T₁).cog)) =
          (1 - lam) ^ (m + 1) * (c_mid - (somaticRegTraj lam γ μ u_c st₀ T₁).cog) := by
      rw [pow_succ (1 - lam) m]
      ring
    linarith

/-- **Orthogonal Somatic Basin Escape**:
Applying orthogonal somatic regulation (`0 < μ < 1`, contracting somatic arousal via
`s_{t+1} = (1 - μ) * s_t`) from any `0 ≤ st₀.som` alongside any cognitive control schedule
maintaining at least `U_c > c_safe` (`∀ t, U_c ≤ u_c t`) guarantees two explicit finite
horizons `T₁, T₂ : ℕ`:
1. **Finite-time somatic barrier clearance**: for every `t ≥ T₁`, somatic drag drops
   strictly below the escape threshold `γ * s_t < U_c - c_safe`.
2. **Finite-time cognitive escape and permanent retention**: for every `t ≥ T₁ + T₂`,
   cognitive coherence strictly enters and remains inside the healthy region `c_safe < c_t`. -/
theorem orthogonal_somatic_regulation_unlocks_cognitive_escape
    {lam γ μ U_c c_safe : ℚ} {st₀ : CogSomaticState}
    (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (hγ : 0 < γ)
    (hμ0 : 0 < μ) (hμ1 : μ < 1)
    (hs0 : 0 ≤ st₀.som)
    (hU_gt_safe : c_safe < U_c)
    (u_c : ℕ → ℚ) (hu_low : ∀ t : ℕ, U_c ≤ u_c t) :
    ∃ T₁ T₂ : ℕ,
      (∀ t : ℕ, T₁ ≤ t →
        γ * (somaticRegTraj lam γ μ u_c st₀ t).som < U_c - c_safe) ∧
      (∀ t : ℕ, T₁ + T₂ ≤ t →
        c_safe < (somaticRegTraj lam γ μ u_c st₀ t).cog) := by
  let δ : ℚ := (U_c - c_safe) / 2
  have hδ : 0 < δ := by
    dsimp only [δ]
    linarith
  let c_mid : ℚ := c_safe + δ
  have h1mμ_pos : 0 < 1 - μ := sub_pos.mpr hμ1
  have h1mμ_lt : 1 - μ < 1 := by linarith
  have h1mlam_pos : 0 < 1 - lam := sub_pos.mpr hlam1
  have h1mlam_lt : 1 - lam < 1 := by linarith
  let S_bound : ℚ := γ * (st₀.som + 1)
  have hS_pos : 0 < S_bound := by
    dsimp only [S_bound]
    exact mul_pos hγ (by linarith)
  have hγs_le_S : γ * st₀.som ≤ S_bound := by
    dsimp only [S_bound]
    have hdiff : γ * (st₀.som + 1) - γ * st₀.som = γ := by ring
    linarith
  obtain ⟨T₁, hT₁⟩ := exists_pow_lt_of_lt_one (div_pos hδ hS_pos) h1mμ_lt
  have hdrag_lt_δ : ∀ t : ℕ, T₁ ≤ t →
      γ * (somaticRegTraj lam γ μ u_c st₀ t).som < δ := by
    intro t ht
    rw [somaticRegTraj_som]
    have hpow_le : (1 - μ) ^ t ≤ (1 - μ) ^ T₁ :=
      pow_le_pow_of_le_one h1mμ_pos.le h1mμ_lt.le ht
    have hpow_lt : (1 - μ) ^ t < δ / S_bound := lt_of_le_of_lt hpow_le hT₁
    have hmul_lt : (1 - μ) ^ t * S_bound < δ := (lt_div_iff₀ hS_pos).mp hpow_lt
    have hpow_nn : 0 ≤ (1 - μ) ^ t := pow_nonneg h1mμ_pos.le t
    have hrearr : γ * ((1 - μ) ^ t * st₀.som) = (1 - μ) ^ t * (γ * st₀.som) := by ring
    have hle_bound : (1 - μ) ^ t * (γ * st₀.som) ≤ (1 - μ) ^ t * S_bound :=
      mul_le_mul_of_nonneg_left hγs_le_S hpow_nn
    linarith
  have hdrive : ∀ k : ℕ,
      c_mid ≤ u_c (T₁ + k) - γ * (somaticRegTraj lam γ μ u_c st₀ (T₁ + k)).som := by
    intro k
    have hdrag := hdrag_lt_δ (T₁ + k) (Nat.le_add_right T₁ k)
    have huk := hu_low (T₁ + k)
    dsimp only [δ] at hdrag
    dsimp only [c_mid, δ]
    linarith
  let D_bound : ℚ := max 1 (c_mid - (somaticRegTraj lam γ μ u_c st₀ T₁).cog)
  have hD_pos : 0 < D_bound :=
    lt_of_lt_of_le (zero_lt_one : (0 : ℚ) < 1)
      (le_max_left (1 : ℚ) (c_mid - (somaticRegTraj lam γ μ u_c st₀ T₁).cog))
  have hgap0_le : c_mid - (somaticRegTraj lam γ μ u_c st₀ T₁).cog ≤ D_bound :=
    le_max_right (1 : ℚ) (c_mid - (somaticRegTraj lam γ μ u_c st₀ T₁).cog)
  obtain ⟨T₂, hT₂⟩ := exists_pow_lt_of_lt_one (div_pos hδ hD_pos) h1mlam_lt
  refine ⟨T₁, T₂, ?_, ?_⟩
  · intro t ht
    have hdrag := hdrag_lt_δ t ht
    dsimp only [δ] at hdrag
    linarith
  · intro t ht
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (le_trans (Nat.le_add_right T₁ T₂) ht)
    have hk : T₂ ≤ k := by omega
    have hpow_le : (1 - lam) ^ k ≤ (1 - lam) ^ T₂ :=
      pow_le_pow_of_le_one h1mlam_pos.le h1mlam_lt.le hk
    have hpow_lt : (1 - lam) ^ k < δ / D_bound := lt_of_le_of_lt hpow_le hT₂
    have hmul_lt : (1 - lam) ^ k * D_bound < δ := (lt_div_iff₀ hD_pos).mp hpow_lt
    have hpow_nn : 0 ≤ (1 - lam) ^ k := pow_nonneg h1mlam_pos.le k
    have hcontract :=
      somaticRegTraj_cog_gap_contraction hlam0 hlam1 T₁ hdrive k
    have hle_bound :
        (1 - lam) ^ k * (c_mid - (somaticRegTraj lam γ μ u_c st₀ T₁).cog) ≤
          (1 - lam) ^ k * D_bound :=
      mul_le_mul_of_nonneg_left hgap0_le hpow_nn
    have hgap_lt : c_mid - (somaticRegTraj lam γ μ u_c st₀ (T₁ + k)).cog < δ :=
      lt_of_le_of_lt (le_trans hcontract hle_bound) hmul_lt
    dsimp only [c_mid] at hgap_lt
    linarith

/-- Mutual necessity of cognitive reappraisal: somatic regulation alone (`μ ≤ 1`,
in particular any `0 < μ < 1`), without cognitive effort exceeding the threat basin
(`∀ t, u_c t ≤ c_lock`), leaves cognitive coherence permanently trapped at
`c_t ≤ c_lock < c_safe`. -/
theorem somatic_regulation_alone_without_cognitive_effort_fails_escape
    {lam γ μ c_lock c_safe : ℚ} {st₀ : CogSomaticState}
    (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (hγ : 0 < γ) (hμ1 : μ ≤ 1)
    (hs0 : 0 ≤ st₀.som)
    (hlock_lt : c_lock < c_safe)
    (hc0 : st₀.cog ≤ c_lock)
    (u_c : ℕ → ℚ) (hu_cap : ∀ t : ℕ, u_c t ≤ c_lock) :
    ∀ t : ℕ,
      (somaticRegTraj lam γ μ u_c st₀ t).cog ≤ c_lock ∧
      (somaticRegTraj lam γ μ u_c st₀ t).cog < c_safe := by
  have htrap : ∀ t : ℕ, (somaticRegTraj lam γ μ u_c st₀ t).cog ≤ c_lock := by
    intro t
    induction t with
    | zero => exact hc0
    | succ k ih =>
      simp only [somaticRegTraj, somaticRegStep]
      have hsom_nn : 0 ≤ (somaticRegTraj lam γ μ u_c st₀ k).som :=
        somaticRegTraj_som_nonneg hμ1 hs0 k
      have hdrag_nn : 0 ≤ γ * (somaticRegTraj lam γ μ u_c st₀ k).som :=
        mul_nonneg hγ.le hsom_nn
      have hdrive : u_c k - γ * (somaticRegTraj lam γ μ u_c st₀ k).som ≤ c_lock := by
        have huk := hu_cap k
        linarith
      exact cogStep_le_of_le hlam0 hlam1 ih hdrive
  intro t
  have hcog := htrap t
  exact ⟨hcog, lt_of_le_of_lt hcog hlock_lt⟩

/-- **Side-by-Side Trapping vs. Orthogonal Escape Separation**:
From the identical trapped initial state `st₀` (`st₀.cog ≤ c_lock < c_safe < U_c`,
`U_c - c_lock ≤ γ * st₀.som`, `0 ≤ st₀.som`) under the identical maximal constant
cognitive effort `u_c ≡ U_c`:
1. The talk-only trajectory remains trapped at `c_t ≤ c_lock < c_safe` forever with
   unchanged somatic arousal `s_t = st₀.som`.
2. The orthogonally regulated trajectory clears the somatic barrier in finite time `T₁`,
   escapes strictly into `c_safe < c_t` for all `t ≥ T₁ + T₂`, and approaches `U_c`
   from below within every tolerance `ε > 0` (`U_c - ε < c_t ≤ U_c`). -/
theorem somatic_basin_trapping_vs_orthogonal_escape_separation
    {lam γ μ U_c c_lock c_safe : ℚ} {st₀ : CogSomaticState}
    (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (hγ : 0 < γ) (hμ0 : 0 < μ) (hμ1 : μ < 1)
    (hs0 : 0 ≤ st₀.som)
    (hU0 : 0 ≤ U_c)
    (hlock_lt : c_lock < c_safe)
    (hU_gt_safe : c_safe < U_c)
    (hhigh : U_c - c_lock ≤ γ * st₀.som)
    (hc0 : st₀.cog ≤ c_lock) :
    (∀ t : ℕ,
      (talkOnlyTraj lam γ (fun _ => U_c) st₀ t).som = st₀.som ∧
      (talkOnlyTraj lam γ (fun _ => U_c) st₀ t).cog ≤ c_lock ∧
      (talkOnlyTraj lam γ (fun _ => U_c) st₀ t).cog < c_safe) ∧
    (∃ T₁ T₂ : ℕ,
      (∀ t : ℕ, T₁ ≤ t →
        γ * (somaticRegTraj lam γ μ (fun _ => U_c) st₀ t).som < U_c - c_safe) ∧
      (∀ t : ℕ, T₁ + T₂ ≤ t →
        c_safe < (somaticRegTraj lam γ μ (fun _ => U_c) st₀ t).cog)) ∧
    (∀ ε : ℚ, 0 < ε → ∃ T : ℕ, ∀ t : ℕ, T ≤ t →
      U_c - ε < (somaticRegTraj lam γ μ (fun _ => U_c) st₀ t).cog ∧
      (somaticRegTraj lam γ μ (fun _ => U_c) st₀ t).cog ≤ U_c) := by
  have hupper_U : ∀ t : ℕ, (somaticRegTraj lam γ μ (fun _ => U_c) st₀ t).cog ≤ U_c := by
    intro t
    induction t with
    | zero => exact le_trans hc0 (le_trans hlock_lt.le hU_gt_safe.le)
    | succ k ih =>
      simp only [somaticRegTraj, somaticRegStep]
      have hsom_nn : 0 ≤ (somaticRegTraj lam γ μ (fun _ => U_c) st₀ k).som :=
        somaticRegTraj_som_nonneg hμ1.le hs0 k
      have hdrag_nn : 0 ≤ γ * (somaticRegTraj lam γ μ (fun _ => U_c) st₀ k).som :=
        mul_nonneg hγ.le hsom_nn
      exact cogStep_le_of_le hlam0 hlam1 ih (by linarith)
  refine ⟨?_, ?_, ?_⟩
  · exact purely_cognitive_intervention_trapped_under_high_somatic_load
      hlam0 hlam1 hlock_lt hhigh hc0 (fun _ => U_c) (fun _ => ⟨hU0, le_rfl⟩)
  · exact orthogonal_somatic_regulation_unlocks_cognitive_escape
      hlam0 hlam1 hγ hμ0 hμ1 hs0 hU_gt_safe (fun _ => U_c) (fun _ => le_rfl)
  · intro ε hε
    obtain ⟨T₁, T₂, _, hT⟩ :=
      orthogonal_somatic_regulation_unlocks_cognitive_escape
        (c_safe := U_c - ε) hlam0 hlam1 hγ hμ0 hμ1 hs0 (by linarith)
        (fun _ => U_c) (fun _ => le_rfl)
    exact ⟨T₁ + T₂, fun t ht => ⟨hT t ht, hupper_U t⟩⟩

/-! ## Section 4: Concrete Rational Witnesses and Unified Synthesis -/

/-- Concrete rational witness of the three-way mind-attribution sign inversion at
`b_0 = 1`, `c_emp = 1 / 2`, `k_pun = 1`, critical threshold `nu* = 1 / 2`. -/
theorem mind_attribution_inversion_concrete_witness :
    accusationThreshold (1 / 2) 1 = 1 / 2 ∧
    harmPropensity 1 (1 / 2) 1 0 0 = 1 ∧
    harmPropensity 1 (1 / 2) 1 1 0 = 1 / 2 ∧
    harmPropensity 1 (1 / 2) 1 0 (1 / 2) = 1 ∧
    harmPropensity 1 (1 / 2) 1 1 (1 / 2) = 1 ∧
    harmPropensity 1 (1 / 2) 1 0 1 = 1 ∧
    harmPropensity 1 (1 / 2) 1 1 1 = 3 / 2 ∧
    harmPropensity 1 (1 / 2) 1 1 (1 / 4) = 3 / 4 := by
  dsimp only [accusationThreshold, harmPropensity]
  norm_num

/-- Concrete rational witness of cross-domain fluid compensation and repentance
counterfactual separation. -/
theorem fluid_compensation_and_repentance_concrete_witness :
    subjectiveDiscomfort 2 1 3 0 = 6 ∧
    subjectiveDiscomfort 2 1 3 6 = 0 ∧
    ¬ DebtSettled (3 : ℚ) ∧
    SurfaceEquivalent ⟨2, 0⟩ ⟨0, 4⟩ 2 1 ∧
    behavioralChange ⟨2, 0⟩ 2 1 = 4 ∧
    counterfactualPersistence ⟨2, 0⟩ 2 = 4 ∧
    counterfactualPersistence ⟨0, 4⟩ 2 = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [subjectiveDiscomfort]
    rw [max_eq_right (by norm_num : (0 : ℚ) ≤ 2 * 3 - 1 * 0)]
    norm_num
  · dsimp only [subjectiveDiscomfort]
    rw [max_eq_left (by norm_num : (2 : ℚ) * 3 - 1 * 6 ≤ 0)]
  · dsimp only [DebtSettled]
    norm_num
  · dsimp only [SurfaceEquivalent, behavioralChange]
    norm_num
  · dsimp only [behavioralChange]
    norm_num
  · rw [counterfactualPersistence_eq]
    dsimp only
    norm_num
  · rw [counterfactualPersistence_eq]
    dsimp only
    norm_num

/-- Concrete trapped initial state `st₀ = (cog = 0, som = 2)` used for the finite-horizon
basin-escape witness. -/
def witnessInitState : CogSomaticState := ⟨0, 2⟩

/-- Concrete finite-horizon witness (`lam = 1 / 2`, `γ = 1`, `μ = 1 / 2`, `U_c = 1`,
`c_lock = 0`, `c_safe = 1 / 2`, `st₀ = ⟨0, 2⟩`):
by step `t = 5`, purely cognitive talk-only intervention sinks to `-31 / 32` (and stays
`≤ 0 < 1 / 2` forever), while orthogonal somatic regulation reduces arousal to `1 / 16`
and escapes strictly into the healthy region at `21 / 32 > 1 / 2`. -/
theorem somatic_basin_escape_concrete_witness :
    (∀ t : ℕ,
      (talkOnlyTraj (1 / 2) 1 (fun _ => 1) witnessInitState t).cog ≤ 0 ∧
      (talkOnlyTraj (1 / 2) 1 (fun _ => 1) witnessInitState t).cog < 1 / 2) ∧
    (talkOnlyTraj (1 / 2) 1 (fun _ => 1) witnessInitState 5).cog = -31 / 32 ∧
    (talkOnlyTraj (1 / 2) 1 (fun _ => 1) witnessInitState 5).som = 2 ∧
    (somaticRegTraj (1 / 2) 1 (1 / 2) (fun _ => 1) witnessInitState 5).cog = 21 / 32 ∧
    (somaticRegTraj (1 / 2) 1 (1 / 2) (fun _ => 1) witnessInitState 5).som = 1 / 16 ∧
    (1 / 2 : ℚ) < (somaticRegTraj (1 / 2) 1 (1 / 2) (fun _ => 1) witnessInitState 5).cog := by
  have hwc : witnessInitState.cog = 0 := rfl
  have hws : witnessInitState.som = 2 := rfl
  have htrap :=
    purely_cognitive_intervention_trapped_under_high_somatic_load
      (lam := 1 / 2) (γ := 1) (U_c := 1) (c_lock := 0) (c_safe := 1 / 2)
      (st₀ := witnessInitState)
      (by norm_num) (by norm_num) (by norm_num)
      (by rw [hws]; norm_num) (le_of_eq hwc)
      (fun _ => 1) (fun _ => ⟨zero_le_one, le_rfl⟩)
  have ht1c : (talkOnlyTraj (1 / 2) 1 (fun _ => 1) witnessInitState 1).cog = -1 / 2 := by
    change cogStep (1 / 2) 1 1 witnessInitState.cog witnessInitState.som = -1 / 2
    rw [hwc, hws]; dsimp only [cogStep]; norm_num
  have ht2c : (talkOnlyTraj (1 / 2) 1 (fun _ => 1) witnessInitState 2).cog = -3 / 4 := by
    change cogStep (1 / 2) 1 1
      (talkOnlyTraj (1 / 2) 1 (fun _ => 1) witnessInitState 1).cog
      (talkOnlyTraj (1 / 2) 1 (fun _ => 1) witnessInitState 1).som = -3 / 4
    rw [ht1c, talkOnlyTraj_som, hws]; dsimp only [cogStep]; norm_num
  have ht3c : (talkOnlyTraj (1 / 2) 1 (fun _ => 1) witnessInitState 3).cog = -7 / 8 := by
    change cogStep (1 / 2) 1 1
      (talkOnlyTraj (1 / 2) 1 (fun _ => 1) witnessInitState 2).cog
      (talkOnlyTraj (1 / 2) 1 (fun _ => 1) witnessInitState 2).som = -7 / 8
    rw [ht2c, talkOnlyTraj_som, hws]; dsimp only [cogStep]; norm_num
  have ht4c : (talkOnlyTraj (1 / 2) 1 (fun _ => 1) witnessInitState 4).cog = -15 / 16 := by
    change cogStep (1 / 2) 1 1
      (talkOnlyTraj (1 / 2) 1 (fun _ => 1) witnessInitState 3).cog
      (talkOnlyTraj (1 / 2) 1 (fun _ => 1) witnessInitState 3).som = -15 / 16
    rw [ht3c, talkOnlyTraj_som, hws]; dsimp only [cogStep]; norm_num
  have ht5c : (talkOnlyTraj (1 / 2) 1 (fun _ => 1) witnessInitState 5).cog = -31 / 32 := by
    change cogStep (1 / 2) 1 1
      (talkOnlyTraj (1 / 2) 1 (fun _ => 1) witnessInitState 4).cog
      (talkOnlyTraj (1 / 2) 1 (fun _ => 1) witnessInitState 4).som = -31 / 32
    rw [ht4c, talkOnlyTraj_som, hws]; dsimp only [cogStep]; norm_num
  have ht5s : (talkOnlyTraj (1 / 2) 1 (fun _ => 1) witnessInitState 5).som = 2 := by
    rw [talkOnlyTraj_som, hws]
  have hr1c : (somaticRegTraj (1 / 2) 1 (1 / 2) (fun _ => 1) witnessInitState 1).cog = -1 / 2 := by
    change cogStep (1 / 2) 1 1 witnessInitState.cog witnessInitState.som = -1 / 2
    rw [hwc, hws]; dsimp only [cogStep]; norm_num
  have hr2c : (somaticRegTraj (1 / 2) 1 (1 / 2) (fun _ => 1) witnessInitState 2).cog = -1 / 4 := by
    change cogStep (1 / 2) 1 1
      (somaticRegTraj (1 / 2) 1 (1 / 2) (fun _ => 1) witnessInitState 1).cog
      (somaticRegTraj (1 / 2) 1 (1 / 2) (fun _ => 1) witnessInitState 1).som = -1 / 4
    rw [hr1c, somaticRegTraj_som, hws]; dsimp only [cogStep]; norm_num
  have hr3c : (somaticRegTraj (1 / 2) 1 (1 / 2) (fun _ => 1) witnessInitState 3).cog = 1 / 8 := by
    change cogStep (1 / 2) 1 1
      (somaticRegTraj (1 / 2) 1 (1 / 2) (fun _ => 1) witnessInitState 2).cog
      (somaticRegTraj (1 / 2) 1 (1 / 2) (fun _ => 1) witnessInitState 2).som = 1 / 8
    rw [hr2c, somaticRegTraj_som, hws]; dsimp only [cogStep]; norm_num
  have hr4c : (somaticRegTraj (1 / 2) 1 (1 / 2) (fun _ => 1) witnessInitState 4).cog = 7 / 16 := by
    change cogStep (1 / 2) 1 1
      (somaticRegTraj (1 / 2) 1 (1 / 2) (fun _ => 1) witnessInitState 3).cog
      (somaticRegTraj (1 / 2) 1 (1 / 2) (fun _ => 1) witnessInitState 3).som = 7 / 16
    rw [hr3c, somaticRegTraj_som, hws]; dsimp only [cogStep]; norm_num
  have hr5c : (somaticRegTraj (1 / 2) 1 (1 / 2) (fun _ => 1) witnessInitState 5).cog = 21 / 32 := by
    change cogStep (1 / 2) 1 1
      (somaticRegTraj (1 / 2) 1 (1 / 2) (fun _ => 1) witnessInitState 4).cog
      (somaticRegTraj (1 / 2) 1 (1 / 2) (fun _ => 1) witnessInitState 4).som = 21 / 32
    rw [hr4c, somaticRegTraj_som, hws]; dsimp only [cogStep]; norm_num
  have hr5s : (somaticRegTraj (1 / 2) 1 (1 / 2) (fun _ => 1) witnessInitState 5).som = 1 / 16 := by
    rw [somaticRegTraj_som, hws]
    norm_num
  refine ⟨fun t => ⟨(htrap t).2.1, (htrap t).2.2⟩, ht5c, ht5s, hr5c, hr5s, ?_⟩
  rw [hr5c]
  norm_num

end DDF.FrontierDiscovery.MindAttributionCrueltyFluidCompensationAndSomaticBasin
