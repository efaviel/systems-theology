import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Order.Interval.Set.Basic
import Mathlib.Tactic
import DDF.Foundations.DiscreteAffineDynamics

/-!
# Accessibility CBA Inversion, Selection-Truncation Illusions, Dual-Horizon Pedagogical Inversions, and Construct-Irrelevant Accommodation Factorization

Standalone formalization of six structural measurement-inversion and phase-boundary
theorems spanning transport appraisal, administrative reporting, geographic cohort
evaluation, human memory retention, instructional sequencing, and assessment validity.

## Part I: Travel-Time CBA Inversion, Complaint-Usability Paradox, and District Boundary-Truncation Illusion

1. **Martens-Di Ciommo Travel-Time CBA Inversion Under Discouraged Trips**
   (`travel_time_cba_inversion_iff`,
   `travel_time_cba_inverts_accessibility_under_trip_suppression`,
   `travel_time_cba_inverts_for_arbitrarily_large_access_gain`,
   `barrier_suppression_triggers_cba_inversion_iff`):
   For two populations (`Group A` with realized trips `n_A > 0` and access-deprived
   `Group B` with barrier-suppressed realized trips `n_B`) comparing a small time-trim
   project `P_fast` for Group A against an accessibility-unlocking project `P_access`
   for Group B, realized-trip travel-time CBA
   `CBA(P) = n_A * Δt_A(P) + n_B * Δt_B(P)` exhibits a sharp phase boundary at
   `n_B = n_A * Δt_A / Δt_B`. Whenever trip suppression pushes `n_B` below this
   threshold (and identically to `0` at complete suppression `n_B = 0`), CBA strictly
   prefers `P_fast` over `P_access` even for arbitrarily large unlocked accessibility
   gain `G_B`, inverting the accessibility ranking. Under exponential barrier
   suppression `n_B(b) = n_B0 * exp (-κ * b)`, the inversion triggers iff the barrier
   exceeds the explicit logarithmic threshold `log (n_B0 / (n_A * Δt_A / Δt_B)) / κ`.

2. **Complaint-Usability Paradox (Discouraged-User Selection Collapse)**
   (`recordedComplaints_increase_iff`,
   `lowering_reporting_barrier_raises_recorded_complaints_while_reducing_true_defects`,
   `exists_lower_barrier_raising_complaints_despite_fewer_defects`,
   `constant_reporting_propensity_preserves_defect_order`,
   `propensity_normalized_complaints_recover_true_defects`):
   Under `C = p * D` (recorded complaints as the product of reporting propensity `p`
   and true service defects `D`), whenever reliability improves (`0 < D_2 < D_1`) while
   reporting usability improves (`0 < p_1 < p_2`) by a larger ratio
   (`p_2 / p_1 > D_1 / D_2`), recorded complaints strictly increase (`C_2 > C_1`)
   even though true defects strictly fell. Raw complaint volume is therefore
   non-monotone in service quality across reporting-friction changes, whereas holding
   reporting propensity constant or normalizing by audited propensity (`C / p = D`)
   restores exact order preservation.

3. **District Boundary-Truncation Displacement Illusion**
   (`cohortMean_disjUnion`,
   `staying_minus_cohortMean_exact`,
   `below_cohortMean_iff_below_stayingMean`,
   `district_mean_rises_iff_displaced_below_staying`,
   `fixed_cohort_mean_change_exact`,
   `district_average_rises_while_every_displaced_resident_worsens`,
   `district_average_rises_while_every_displaced_resident_worsens_union`):
   For any finite initial cohort `Pop = Staying ⊔ Displaced` with both strata
   nonempty, if staying residents have unchanged welfare (`∀ x ∈ Staying, w_1 x = w_0 x`)
   and every displaced resident strictly worsens (`∀ x ∈ Displaced, w_1 x < w_0 x`),
   then the fixed-geography post-policy district average `mean(Staying, w_1)` exceeds
   the pre-policy district average `mean(Pop, w_0)` if and only if displaced residents
   had below-average pre-policy welfare (`mean(Displaced, w_0) < mean(Staying, w_0)`,
   equivalently `mean(Displaced, w_0) < mean(Pop, w_0)`), while the fixed initial-cohort
   average `mean(Pop, w_1)` strictly declines. Fixed initial-cohort tracking avoids
   this boundary-truncation reversal and registers the strict decline in
   `mean(Pop, w_1)`.

## Part II: Dual-Horizon Pedagogical Inversions and Construct-Irrelevant Accommodation Factorization

4. **Roediger-Karpicke Two-Horizon Forgetting-Curve Rank Reversal**
   (`horizonCrossover_pos`,
   `roediger_karpicke_horizon_reversal_iff`,
   `roediger_karpicke_two_horizon_decay_and_reversal`):
   Modeling passive rereading retention `R(t) = R_0 * exp (-λ_R * t)` against active
   retrieval practice `T(t) = T_0 * exp (-λ_T * t)` with immediate rereading advantage
   (`0 < T_0 < R_0`) and faster rereading decay (`0 < λ_T < λ_R`), the exact positive
   crossover horizon `t* = log (R_0 / T_0) / (λ_R - λ_T)` partitions all retention
   horizons `t : ℝ` sharply: `t < t* ↔ T(t) < R(t)`, `t = t* ↔ T(t) = R(t)`, and
   `t* < t ↔ R(t) < T(t)`. Short-horizon optimization strictly selects passive
   rereading while long-horizon retention strictly selects active retrieval.

5. **Klahr-Nigam / Kapur Prior-Schema Crossover**
   (`schemaCrossover_pos`,
   `prior_schema_threshold_flips_instruction_vs_productive_failure`,
   `uniform_pedagogy_strictly_suboptimal_across_schema_threshold`):
   For affine transfer curves `DI(θ) = a_DI + b_DI * θ` (direct instruction) and
   `PF(θ) = a_PF + b_PF * θ` (productive failure / discovery) satisfying novice
   cognitive overload (`a_PF < a_DI`) and higher schema-transfer slope under
   productive failure (`b_DI < b_PF`), the exact positive schema crossover
   `θ* = (a_DI - a_PF) / (b_PF - b_DI)` gives the exact phase boundary:
   `θ < θ* ↔ PF(θ) < DI(θ)`, `θ = θ* ↔ PF(θ) = DI(θ)`, and
   `θ* < θ ↔ DI(θ) < PF(θ)`. Either uniform pedagogy (direct instruction alone or
   productive failure alone) is strictly suboptimal in total transfer on any
   learner pair spanning `θ*`.

6. **Construct-Irrelevant Accommodation vs. Tool-Substitution Identifiability Factorization**
   (`consistentMastery_iff_mem_masteryInterval`,
   `masteryInterval_width_exact`,
   `exact_identification_iff_zero_noise_and_substitution`,
   `noise_removal_narrows_identifiability_tool_substitution_widens_it`):
   Under the additive score decomposition `Y = M + A - N` with true target mastery `M`,
   construct-substituting tool aid `A ∈ [0, A_max]`, and construct-irrelevant channel
   noise `N ∈ [0, N_max]`, the set of true masteries consistent with observed score `Y`
   is identically the closed interval `[Y - A_max, Y + N_max]` of exact width
   `A_max + N_max`. Point identification (`M = Y`) holds iff `A_max = 0 ∧ N_max = 0`.
   Removing construct-irrelevant noise strictly narrows the identifiability set
   (collapsing to exact identification at `N_max = 0, A_max = 0`), whereas expanding
   construct-substituting tool aid strictly widens the unidentifiable interval and
   produces pairs of learners with identical observed score `Y` whose true mastery
   differs by `A_max'`.

## Explicit Modeling Boundaries

- **Two-group linear CBA and exponential barrier suppression**: Part I.1 treats
  travel-time CBA as a linear realized-trip sum `n_A * Δt_A + n_B * Δt_B` without
  general-equilibrium induced-demand re-equilibration; the inversion threshold is
  exact for any static or suppressed realized-trip count `n_B`, and the barrier
  threshold assumes exponential demand attenuation `n_B0 * exp (-κ * b)`.
- **Multiplicative complaint recording**: Part I.2 models observed complaint counts
  as deterministic expectations `C = p * D` without false-positive reports (`p_fp = 0`)
  or sampling variance; introducing false positives adds a further non-monotone term.
- **Exact finite-cohort means**: Part I.3 formalizes finite unweighted cohort averages
  with zero in-migration; new higher-welfare entrants into the district would add
  further upward boundary-truncation bias beyond the pure displacement effect proved here.
- **Mono-exponential forgetting and affine schema transfer**: Parts II.1 and II.2
  formalize mono-exponential retention curves and affine transfer functions of a
  scalar prior-schema index `θ`. Power-law forgetting or nonlinear transfer curves
  may shift the exact crossover formulas while preserving the qualitative rank reversal
  whenever initial advantage and asymptotic decay or slope oppose.
- **Bounded additive assessment factorization**: Part II.3 models score formation as
  `Y = M + A - N` over box-constrained `A ∈ [0, A_max]` and `N ∈ [0, N_max]` without
  floor/ceiling clipping or random measurement variance.
-/

namespace DDF.FrontierDiscovery.AccessibilityCBAInversionAndDualHorizonPedagogy

open Finset Set
open DDF.Foundations.DiscreteAffineDynamics
open scoped BigOperators

noncomputable section

/-! ## Part I, Section 1: Martens-Di Ciommo Travel-Time CBA Inversion Under Discouraged Trips -/

section TravelTimeCBAInversion

/-- A two-group transport infrastructure project characterized by per-trip travel-time
savings and unlocked accessibility gains for Group A (frequent commuters) and Group B
(access-deprived commuters). -/
structure TransportProject where
  timeSavingA : ℝ
  timeSavingB : ℝ
  accessGainA : ℝ
  accessGainB : ℝ

/-- Candidate project `P_fast`: trims travel time `Δt_A` and delivers accessibility
gain `G_A` for Group A, with zero gain for Group B. -/
def projectFast (Δt_A G_A : ℝ) : TransportProject :=
  ⟨Δt_A, 0, G_A, 0⟩

/-- Candidate project `P_access`: delivers per-trip time saving `Δt_B` and unlocks
accessibility gain `G_B` for Group B, with zero gain for Group A. -/
def projectAccess (Δt_B G_B : ℝ) : TransportProject :=
  ⟨0, Δt_B, 0, G_B⟩

/-- Realized-trip travel-time CBA score `CBA(P) = n_A * Δt_A(P) + n_B * Δt_B(P)`. -/
def travelTimeCBA (n_A n_B : ℝ) (P : TransportProject) : ℝ :=
  n_A * P.timeSavingA + n_B * P.timeSavingB

/-- Total unlocked accessibility gain `Access(P) = accessGainA(P) + accessGainB(P)`. -/
def accessibilityGain (P : TransportProject) : ℝ :=
  P.accessGainA + P.accessGainB

/-- Critical Group B realized trip count `n_A * Δt_A / Δt_B` below which realized-trip
travel-time CBA strictly prefers `P_fast` over `P_access`. -/
def tripSuppressionThreshold (n_A Δt_A Δt_B : ℝ) : ℝ :=
  n_A * Δt_A / Δt_B

/-- Exponential barrier trip-suppression demand law `n_B(b) = n_B0 * exp (-κ * b)`. -/
def suppressedTripDemand (n_B0 κ b : ℝ) : ℝ :=
  n_B0 * Real.exp (-κ * b)

/-- Critical access barrier `log (n_B0 / (n_A * Δt_A / Δt_B)) / κ` above which
exponential trip suppression triggers travel-time CBA inversion. -/
def barrierInversionThreshold (n_A Δt_A Δt_B n_B0 κ : ℝ) : ℝ :=
  Real.log (n_B0 / tripSuppressionThreshold n_A Δt_A Δt_B) / κ

theorem travelTimeCBA_projectFast (n_A n_B Δt_A G_A : ℝ) :
    travelTimeCBA n_A n_B (projectFast Δt_A G_A) = n_A * Δt_A := by
  simp only [travelTimeCBA, projectFast, mul_zero, add_zero]

theorem travelTimeCBA_projectAccess (n_A n_B Δt_B G_B : ℝ) :
    travelTimeCBA n_A n_B (projectAccess Δt_B G_B) = n_B * Δt_B := by
  simp only [travelTimeCBA, projectAccess, mul_zero, zero_add]

theorem accessibilityGain_projectFast (Δt_A G_A : ℝ) :
    accessibilityGain (projectFast Δt_A G_A) = G_A := by
  simp only [accessibilityGain, projectFast, add_zero]

theorem accessibilityGain_projectAccess (Δt_B G_B : ℝ) :
    accessibilityGain (projectAccess Δt_B G_B) = G_B := by
  simp only [accessibilityGain, projectAccess, zero_add]

/-- Exact three-way phase boundary for realized-trip travel-time CBA comparing
`P_fast` against `P_access` as a function of Group B realized trips `n_B`. -/
theorem travel_time_cba_inversion_iff
    {n_A n_B Δt_A Δt_B G_A G_B : ℝ} (hΔtB : 0 < Δt_B) :
    (n_B < tripSuppressionThreshold n_A Δt_A Δt_B ↔
      travelTimeCBA n_A n_B (projectAccess Δt_B G_B) <
        travelTimeCBA n_A n_B (projectFast Δt_A G_A)) ∧
    (n_B = tripSuppressionThreshold n_A Δt_A Δt_B ↔
      travelTimeCBA n_A n_B (projectAccess Δt_B G_B) =
        travelTimeCBA n_A n_B (projectFast Δt_A G_A)) ∧
    (tripSuppressionThreshold n_A Δt_A Δt_B < n_B ↔
      travelTimeCBA n_A n_B (projectFast Δt_A G_A) <
        travelTimeCBA n_A n_B (projectAccess Δt_B G_B)) := by
  simp only [travelTimeCBA_projectFast, travelTimeCBA_projectAccess, tripSuppressionThreshold]
  exact ⟨lt_div_iff₀ hΔtB, eq_div_iff hΔtB.ne', div_lt_iff₀ hΔtB⟩

/-- Martens-Di Ciommo travel-time CBA inversion under discouraged trips: whenever
access deprivation suppresses Group B's realized trip count `n_B` below
`n_A * Δt_A / Δt_B`, realized-trip CBA strictly prefers `P_fast` over `P_access`
even when `P_access` delivers strictly larger (and arbitrarily large) accessibility
gain `G_B > G_A`. At complete trip suppression (`n_B = 0`), `CBA(P_access) = 0`
identically while `CBA(P_fast) = n_A * Δt_A > 0`. -/
theorem travel_time_cba_inverts_accessibility_under_trip_suppression
    {n_A n_B Δt_A Δt_B G_A G_B : ℝ}
    (hnA : 0 < n_A) (hΔtA : 0 < Δt_A) (hΔtB : 0 < Δt_B)
    (hG : G_A < G_B)
    (hsupp : n_B < tripSuppressionThreshold n_A Δt_A Δt_B) :
    travelTimeCBA n_A n_B (projectAccess Δt_B G_B) <
      travelTimeCBA n_A n_B (projectFast Δt_A G_A) ∧
    accessibilityGain (projectFast Δt_A G_A) <
      accessibilityGain (projectAccess Δt_B G_B) ∧
    travelTimeCBA n_A 0 (projectAccess Δt_B G_B) = 0 ∧
    0 < travelTimeCBA n_A 0 (projectFast Δt_A G_A) := by
  refine ⟨(travel_time_cba_inversion_iff (G_A := G_A) (G_B := G_B) hΔtB).1.mp hsupp, ?_, ?_, ?_⟩
  · simp only [accessibilityGain_projectFast, accessibilityGain_projectAccess]
    exact hG
  · simp only [travelTimeCBA_projectAccess, zero_mul]
  · simp only [travelTimeCBA_projectFast]
    exact mul_pos hnA hΔtA

/-- Under trip suppression below `n_A * Δt_A / Δt_B`, travel-time CBA still strictly
favors `P_fast` even for arbitrarily large deprivation severity and unlocked
accessibility gain `G_B > M`. -/
theorem travel_time_cba_inverts_for_arbitrarily_large_access_gain
    {n_A n_B Δt_A Δt_B G_A : ℝ}
    (hnA : 0 < n_A) (hΔtA : 0 < Δt_A) (hΔtB : 0 < Δt_B)
    (hsupp : n_B < tripSuppressionThreshold n_A Δt_A Δt_B) (M : ℝ) :
    ∃ G_B : ℝ, M < G_B ∧
      accessibilityGain (projectFast Δt_A G_A) <
        accessibilityGain (projectAccess Δt_B G_B) ∧
      travelTimeCBA n_A n_B (projectAccess Δt_B G_B) <
        travelTimeCBA n_A n_B (projectFast Δt_A G_A) := by
  have hG : G_A < max M G_A + 1 := by linarith [le_max_right M G_A]
  refine ⟨max M G_A + 1, ?_, ?_, ?_⟩
  · linarith [le_max_left M G_A]
  · simp only [accessibilityGain_projectFast, accessibilityGain_projectAccess]
    exact hG
  · exact (travel_time_cba_inverts_accessibility_under_trip_suppression
      hnA hΔtA hΔtB hG hsupp).1

/-- Exact exponential-barrier threshold for CBA inversion: under
`n_B(b) = n_B0 * exp (-κ * b)`, realized-trip CBA strictly prefers `P_fast` over
`P_access` if and only if the access barrier `b` exceeds
`barrierInversionThreshold n_A Δt_A Δt_B n_B0 κ`. -/
theorem barrier_suppression_triggers_cba_inversion_iff
    {n_A Δt_A Δt_B G_A G_B n_B0 κ b : ℝ}
    (hnA : 0 < n_A) (hΔtA : 0 < Δt_A) (hΔtB : 0 < Δt_B)
    (hnB0 : 0 < n_B0) (hκ : 0 < κ) :
    barrierInversionThreshold n_A Δt_A Δt_B n_B0 κ < b ↔
      travelTimeCBA n_A (suppressedTripDemand n_B0 κ b) (projectAccess Δt_B G_B) <
        travelTimeCBA n_A (suppressedTripDemand n_B0 κ b) (projectFast Δt_A G_A) := by
  rw [← (travel_time_cba_inversion_iff (G_A := G_A) (G_B := G_B) hΔtB).1]
  set θ := tripSuppressionThreshold n_A Δt_A Δt_B
  have hθ : 0 < θ := div_pos (mul_pos hnA hΔtA) hΔtB
  dsimp only [barrierInversionThreshold, suppressedTripDemand]
  change Real.log (n_B0 / θ) / κ < b ↔ n_B0 * Real.exp (-κ * b) < θ
  have hlog : Real.log (θ / n_B0) = -Real.log (n_B0 / θ) := by
    rw [Real.log_div hθ.ne' hnB0.ne', Real.log_div hnB0.ne' hθ.ne']
    ring
  calc
    Real.log (n_B0 / θ) / κ < b
        ↔ Real.log (n_B0 / θ) < b * κ := div_lt_iff₀ hκ
    _ ↔ -κ * b < -Real.log (n_B0 / θ) := by
        rw [mul_comm b κ, neg_mul]
        constructor <;> intro h <;> linarith
    _ ↔ -κ * b < Real.log (θ / n_B0) := by
        rw [hlog]
    _ ↔ Real.exp (-κ * b) < θ / n_B0 :=
        Real.lt_log_iff_exp_lt (div_pos hθ hnB0)
    _ ↔ Real.exp (-κ * b) * n_B0 < θ :=
        lt_div_iff₀ hnB0
    _ ↔ n_B0 * Real.exp (-κ * b) < θ := by
        rw [mul_comm]

/-- Concrete numerical witness of travel-time CBA inversion: `1000` frequent commuters
saving `1` minute (`CBA = 1000`, `Access = 1`) beat `10` suppressed commuters saving
`50` minutes per trip with unlocked accessibility `10000` (`CBA = 500`, `Access = 10000`),
and at complete suppression (`n_B = 0`), `CBA(P_access) = 0 < 1000 = CBA(P_fast)`. -/
theorem travel_time_cba_inversion_concrete_witness :
    travelTimeCBA 1000 10 (projectAccess 50 10000) <
      travelTimeCBA 1000 10 (projectFast 1 1) ∧
    accessibilityGain (projectFast 1 1) <
      accessibilityGain (projectAccess 50 10000) ∧
    travelTimeCBA 1000 0 (projectAccess 50 10000) = 0 ∧
    0 < travelTimeCBA 1000 0 (projectFast 1 1) := by
  exact travel_time_cba_inverts_accessibility_under_trip_suppression
    (n_A := 1000) (n_B := 10) (Δt_A := 1) (Δt_B := 50) (G_A := 1) (G_B := 10000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by dsimp only [tripSuppressionThreshold]; norm_num)

end TravelTimeCBAInversion

/-! ## Part I, Section 2: Complaint-Usability Paradox (Discouraged-User Selection Collapse) -/

section ComplaintUsabilityParadox

/-- Recorded complaint volume `C = p * D` from reporting propensity `p` and true
service defect count `D`. -/
def recordedComplaints (p D : ℝ) : ℝ :=
  p * D

/-- Exact threshold characterization for recorded complaint volume to strictly increase
between regimes `(p₁, D₁)` and `(p₂, D₂)`. -/
theorem recordedComplaints_increase_iff
    {D₁ D₂ p₁ p₂ : ℝ} (hD₂ : 0 < D₂) (hp₁ : 0 < p₁) :
    recordedComplaints p₁ D₁ < recordedComplaints p₂ D₂ ↔ D₁ / D₂ < p₂ / p₁ := by
  dsimp only [recordedComplaints]
  rw [div_lt_div_iff₀ hD₂ hp₁, mul_comm p₁ D₁]

/-- Complaint-usability paradox: when service reliability strictly improves
(`0 < D₂ < D₁`) while lowering reporting friction increases reporting propensity
(`0 < p₁ < p₂`) by a ratio exceeding the defect reduction (`p₂ / p₁ > D₁ / D₂`),
recorded complaints strictly increase (`C₂ > C₁`) even though true defects strictly
decreased (`D₂ < D₁`). -/
theorem lowering_reporting_barrier_raises_recorded_complaints_while_reducing_true_defects
    {D₁ D₂ p₁ p₂ : ℝ}
    (hD₂ : 0 < D₂) (hD_drop : D₂ < D₁)
    (hp₁ : 0 < p₁) (hp_rise : p₁ < p₂)
    (hratio : D₁ / D₂ < p₂ / p₁) :
    D₂ < D₁ ∧ p₁ < p₂ ∧
      recordedComplaints p₁ D₁ < recordedComplaints p₂ D₂ :=
  ⟨hD_drop, hp_rise, (recordedComplaints_increase_iff hD₂ hp₁).mpr hratio⟩

/-- Constructive existence of a probability-bounded usability improvement `p₂ ∈ (p₁, 1]`
that raises recorded complaints despite strictly fewer true defects, for every defect
reduction `0 < D₂ < D₁` and initial reporting propensity `p₁ > 0` with `p₁ * (D₁ / D₂) < 1`. -/
theorem exists_lower_barrier_raising_complaints_despite_fewer_defects
    {D₁ D₂ p₁ : ℝ}
    (hD₂ : 0 < D₂) (hD_drop : D₂ < D₁) (hp₁ : 0 < p₁)
    (hheadroom : p₁ * (D₁ / D₂) < 1) :
    ∃ p₂ : ℝ, p₁ < p₂ ∧ p₂ ≤ 1 ∧ D₂ < D₁ ∧
      recordedComplaints p₁ D₁ < recordedComplaints p₂ D₂ := by
  have hD_ratio : 1 < D₁ / D₂ := (one_lt_div hD₂).mpr hD_drop
  have hp1_lt_prod : p₁ < p₁ * (D₁ / D₂) := by
    simpa only [mul_one] using mul_lt_mul_of_pos_left hD_ratio hp₁
  have hp_rise : p₁ < (p₁ * (D₁ / D₂) + 1) / 2 := by linarith
  refine ⟨(p₁ * (D₁ / D₂) + 1) / 2, hp_rise, by linarith, hD_drop, ?_⟩
  have hratio : D₁ / D₂ < ((p₁ * (D₁ / D₂) + 1) / 2) / p₁ := by
    rw [lt_div_iff₀ hp₁, mul_comm (D₁ / D₂) p₁]
    linarith
  exact (lowering_reporting_barrier_raises_recorded_complaints_while_reducing_true_defects
    hD₂ hD_drop hp₁ hp_rise hratio).2.2

/-- Holding reporting propensity constant (`p > 0`) restores strict monotonicity of
recorded complaints with respect to true defects. -/
theorem constant_reporting_propensity_preserves_defect_order
    {p D₁ D₂ : ℝ} (hp : 0 < p) :
    recordedComplaints p D₂ < recordedComplaints p D₁ ↔ D₂ < D₁ := by
  dsimp only [recordedComplaints]
  exact mul_lt_mul_iff_right₀ hp

/-- Normalizing recorded complaints by audited reporting propensity `p ≠ 0` recovers
true service defects exactly (`C / p = D`). -/
theorem propensity_normalized_complaints_recover_true_defects
    {p D : ℝ} (hp : p ≠ 0) :
    recordedComplaints p D / p = D := by
  dsimp only [recordedComplaints]
  exact mul_div_cancel_left₀ D hp

/-- Concrete probability-bounded witness (`D₁ = 100` down to `D₂ = 60`, `p₁ = 1/10`
up to `p₂ = 1/2`): true defects drop by 40%, yet recorded complaints triple from
`10` to `30`. -/
theorem complaint_usability_paradox_concrete_witness :
    (60 : ℝ) < 100 ∧
    (1 / 10 : ℝ) < 1 / 2 ∧
    (1 / 2 : ℝ) ≤ 1 ∧
    recordedComplaints (1 / 10) 100 = 10 ∧
    recordedComplaints (1 / 2) 60 = 30 ∧
    recordedComplaints (1 / 10) 100 < recordedComplaints (1 / 2) 60 := by
  have h := lowering_reporting_barrier_raises_recorded_complaints_while_reducing_true_defects
    (D₁ := 100) (D₂ := 60) (p₁ := 1 / 10) (p₂ := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨h.1, h.2.1, by norm_num, by dsimp only [recordedComplaints]; norm_num,
    by dsimp only [recordedComplaints]; norm_num, h.2.2⟩

end ComplaintUsabilityParadox

/-! ## Part I, Section 3: District Boundary-Truncation Displacement Illusion -/

section DistrictBoundaryTruncationIllusion

/-- Arithmetic mean of a welfare function `w` over a finite cohort `S`. -/
def cohortMean {α : Type*} (S : Finset α) (w : α → ℝ) : ℝ :=
  (∑ x ∈ S, w x) / (S.card : ℝ)

theorem cohortMean_congr {α : Type*} {S : Finset α} {w₁ w₀ : α → ℝ}
    (h : ∀ x ∈ S, w₁ x = w₀ x) :
    cohortMean S w₁ = cohortMean S w₀ := by
  dsimp only [cohortMean]
  rw [Finset.sum_congr rfl h]

/-- Exact weighted-average decomposition of `cohortMean` over a disjoint partition
`Pop = Staying ⊔ Displaced` into two nonempty strata. -/
theorem cohortMean_disjUnion {α : Type*}
    (Staying Displaced : Finset α) (hdisj : Disjoint Staying Displaced)
    (hStay : Staying.Nonempty) (hDisp : Displaced.Nonempty) (w : α → ℝ) :
    cohortMean (Staying.disjUnion Displaced hdisj) w =
      ((Staying.card : ℝ) * cohortMean Staying w +
        (Displaced.card : ℝ) * cohortMean Displaced w) /
        ((Staying.card : ℝ) + (Displaced.card : ℝ)) := by
  have hnS : (0 : ℝ) < (Staying.card : ℝ) := Nat.cast_pos.mpr hStay.card_pos
  have hnD : (0 : ℝ) < (Displaced.card : ℝ) := Nat.cast_pos.mpr hDisp.card_pos
  dsimp only [cohortMean]
  rw [Finset.sum_disjUnion hdisj, Finset.card_disjUnion, Nat.cast_add,
    mul_div_cancel₀ _ hnS.ne', mul_div_cancel₀ _ hnD.ne']

/-- Exact closed-form gap between the staying-stratum mean and the full initial-cohort mean. -/
theorem staying_minus_cohortMean_exact {α : Type*}
    (Staying Displaced : Finset α) (hdisj : Disjoint Staying Displaced)
    (hStay : Staying.Nonempty) (hDisp : Displaced.Nonempty) (w : α → ℝ) :
    cohortMean Staying w - cohortMean (Staying.disjUnion Displaced hdisj) w =
      ((Displaced.card : ℝ) / ((Staying.card : ℝ) + (Displaced.card : ℝ))) *
        (cohortMean Staying w - cohortMean Displaced w) := by
  have hnS : (0 : ℝ) < (Staying.card : ℝ) := Nat.cast_pos.mpr hStay.card_pos
  have hnD : (0 : ℝ) < (Displaced.card : ℝ) := Nat.cast_pos.mpr hDisp.card_pos
  have hsum : (Staying.card : ℝ) + (Displaced.card : ℝ) ≠ 0 := (add_pos hnS hnD).ne'
  rw [cohortMean_disjUnion Staying Displaced hdisj hStay hDisp w]
  apply mul_right_cancel₀ hsum
  rw [sub_mul, div_mul_cancel₀ _ hsum,
    mul_right_comm ((Displaced.card : ℝ) / ((Staying.card : ℝ) + (Displaced.card : ℝ))),
    div_mul_cancel₀ _ hsum]
  ring

/-- Exact closed-form gap between the full initial-cohort mean and the displaced-stratum mean. -/
theorem cohortMean_minus_displaced_exact {α : Type*}
    (Staying Displaced : Finset α) (hdisj : Disjoint Staying Displaced)
    (hStay : Staying.Nonempty) (hDisp : Displaced.Nonempty) (w : α → ℝ) :
    cohortMean (Staying.disjUnion Displaced hdisj) w - cohortMean Displaced w =
      ((Staying.card : ℝ) / ((Staying.card : ℝ) + (Displaced.card : ℝ))) *
        (cohortMean Staying w - cohortMean Displaced w) := by
  have hnS : (0 : ℝ) < (Staying.card : ℝ) := Nat.cast_pos.mpr hStay.card_pos
  have hnD : (0 : ℝ) < (Displaced.card : ℝ) := Nat.cast_pos.mpr hDisp.card_pos
  have hsum : (Staying.card : ℝ) + (Displaced.card : ℝ) ≠ 0 := (add_pos hnS hnD).ne'
  rw [cohortMean_disjUnion Staying Displaced hdisj hStay hDisp w]
  apply mul_right_cancel₀ hsum
  rw [sub_mul, div_mul_cancel₀ _ hsum,
    mul_right_comm ((Staying.card : ℝ) / ((Staying.card : ℝ) + (Displaced.card : ℝ))),
    div_mul_cancel₀ _ hsum]
  ring

/-- The displaced stratum has below-average pre-policy welfare relative to the full
initial cohort if and only if its mean is strictly below the staying stratum's mean. -/
theorem below_cohortMean_iff_below_stayingMean {α : Type*}
    (Staying Displaced : Finset α) (hdisj : Disjoint Staying Displaced)
    (hStay : Staying.Nonempty) (hDisp : Displaced.Nonempty) (w : α → ℝ) :
    cohortMean Displaced w < cohortMean (Staying.disjUnion Displaced hdisj) w ↔
      cohortMean Displaced w < cohortMean Staying w := by
  have hnS : (0 : ℝ) < (Staying.card : ℝ) := Nat.cast_pos.mpr hStay.card_pos
  have hnD : (0 : ℝ) < (Displaced.card : ℝ) := Nat.cast_pos.mpr hDisp.card_pos
  have hshare : 0 < (Staying.card : ℝ) / ((Staying.card : ℝ) + (Displaced.card : ℝ)) :=
    div_pos hnS (add_pos hnS hnD)
  have hdiff := cohortMean_minus_displaced_exact Staying Displaced hdisj hStay hDisp w
  constructor
  · intro hlt
    have hpos :
        0 < ((Staying.card : ℝ) / ((Staying.card : ℝ) + (Displaced.card : ℝ))) *
          (cohortMean Staying w - cohortMean Displaced w) := by linarith
    by_contra hnot
    have hle : cohortMean Staying w - cohortMean Displaced w ≤ 0 := by
      have : cohortMean Staying w ≤ cohortMean Displaced w := le_of_not_gt hnot
      linarith
    have hnonpos := mul_nonpos_of_nonneg_of_nonpos hshare.le hle
    linarith
  · intro hlt
    have hpos := mul_pos hshare (sub_pos.mpr hlt)
    linarith

/-- When staying residents' welfare stays flat (`w₁ = w₀` on `Staying`), the
fixed-geography post-policy district average strictly increases if and only if
displaced residents had strictly lower pre-policy mean welfare than staying residents. -/
theorem district_mean_rises_iff_displaced_below_staying {α : Type*}
    (Staying Displaced : Finset α) (hdisj : Disjoint Staying Displaced)
    (hStay : Staying.Nonempty) (hDisp : Displaced.Nonempty)
    {w₀ w₁ : α → ℝ} (hFlat : ∀ x ∈ Staying, w₁ x = w₀ x) :
    cohortMean (Staying.disjUnion Displaced hdisj) w₀ < cohortMean Staying w₁ ↔
      cohortMean Displaced w₀ < cohortMean Staying w₀ := by
  have hnS : (0 : ℝ) < (Staying.card : ℝ) := Nat.cast_pos.mpr hStay.card_pos
  have hnD : (0 : ℝ) < (Displaced.card : ℝ) := Nat.cast_pos.mpr hDisp.card_pos
  have hshare : 0 < (Displaced.card : ℝ) / ((Staying.card : ℝ) + (Displaced.card : ℝ)) :=
    div_pos hnD (add_pos hnS hnD)
  have hdiff := staying_minus_cohortMean_exact Staying Displaced hdisj hStay hDisp w₀
  rw [cohortMean_congr hFlat]
  constructor
  · intro hlt
    have hpos :
        0 < ((Displaced.card : ℝ) / ((Staying.card : ℝ) + (Displaced.card : ℝ))) *
          (cohortMean Staying w₀ - cohortMean Displaced w₀) := by linarith
    by_contra hnot
    have hle : cohortMean Staying w₀ - cohortMean Displaced w₀ ≤ 0 := by
      have : cohortMean Staying w₀ ≤ cohortMean Displaced w₀ := le_of_not_gt hnot
      linarith
    have hnonpos := mul_nonpos_of_nonneg_of_nonpos hshare.le hle
    linarith
  · intro hlt
    have hpos := mul_pos hshare (sub_pos.mpr hlt)
    linarith

/-- Exact fixed initial-cohort welfare change when staying residents remain flat. -/
theorem fixed_cohort_mean_change_exact {α : Type*}
    (Staying Displaced : Finset α) (hdisj : Disjoint Staying Displaced)
    (hStay : Staying.Nonempty) (hDisp : Displaced.Nonempty)
    {w₀ w₁ : α → ℝ} (hFlat : ∀ x ∈ Staying, w₁ x = w₀ x) :
    cohortMean (Staying.disjUnion Displaced hdisj) w₁ -
      cohortMean (Staying.disjUnion Displaced hdisj) w₀ =
      ((Displaced.card : ℝ) / ((Staying.card : ℝ) + (Displaced.card : ℝ))) *
        (cohortMean Displaced w₁ - cohortMean Displaced w₀) := by
  have hnS : (0 : ℝ) < (Staying.card : ℝ) := Nat.cast_pos.mpr hStay.card_pos
  have hnD : (0 : ℝ) < (Displaced.card : ℝ) := Nat.cast_pos.mpr hDisp.card_pos
  have hsum : (Staying.card : ℝ) + (Displaced.card : ℝ) ≠ 0 := (add_pos hnS hnD).ne'
  rw [cohortMean_disjUnion Staying Displaced hdisj hStay hDisp w₁,
    cohortMean_disjUnion Staying Displaced hdisj hStay hDisp w₀,
    cohortMean_congr hFlat]
  apply mul_right_cancel₀ hsum
  rw [sub_mul, div_mul_cancel₀ _ hsum, div_mul_cancel₀ _ hsum,
    mul_right_comm ((Displaced.card : ℝ) / ((Staying.card : ℝ) + (Displaced.card : ℝ))),
    div_mul_cancel₀ _ hsum]
  ring

/-- When staying residents remain flat and every displaced resident strictly worsens,
the fixed initial-cohort mean strictly decreases. -/
theorem fixed_cohort_mean_strictly_drops {α : Type*}
    (Staying Displaced : Finset α) (hdisj : Disjoint Staying Displaced)
    (hStay : Staying.Nonempty) (hDisp : Displaced.Nonempty)
    {w₀ w₁ : α → ℝ}
    (hFlat : ∀ x ∈ Staying, w₁ x = w₀ x)
    (hDrop : ∀ x ∈ Displaced, w₁ x < w₀ x) :
    cohortMean (Staying.disjUnion Displaced hdisj) w₁ <
      cohortMean (Staying.disjUnion Displaced hdisj) w₀ := by
  have hsum_eq : ∑ x ∈ Staying, w₁ x = ∑ x ∈ Staying, w₀ x := Finset.sum_congr rfl hFlat
  have hsum_drop : ∑ x ∈ Displaced, w₁ x < ∑ x ∈ Displaced, w₀ x :=
    Finset.sum_lt_sum_of_nonempty hDisp hDrop
  have htot_drop :
      ∑ x ∈ Staying.disjUnion Displaced hdisj, w₁ x <
        ∑ x ∈ Staying.disjUnion Displaced hdisj, w₀ x := by
    rw [Finset.sum_disjUnion hdisj, Finset.sum_disjUnion hdisj, hsum_eq]
    linarith
  have hcard_pos : (0 : ℝ) < ((Staying.disjUnion Displaced hdisj).card : ℝ) := by
    rw [Finset.card_disjUnion, Nat.cast_add]
    exact add_pos (Nat.cast_pos.mpr hStay.card_pos) (Nat.cast_pos.mpr hDisp.card_pos)
  exact div_lt_div_of_pos_right htot_drop hcard_pos

/-- District boundary-truncation displacement illusion: for any finite initial cohort
`Pop = Staying ⊔ Displaced` (`Staying.Nonempty`, `Displaced.Nonempty`) where staying
residents stay flat (`∀ x ∈ Staying, w₁ x = w₀ x`), every displaced resident strictly
worsens (`∀ x ∈ Displaced, w₁ x < w₀ x`), and displaced residents had below-average
pre-policy welfare (`cohortMean Displaced w₀ < cohortMean Staying w₀`), the
fixed-geography district average strictly increases (`cohortMean Pop w₀ < cohortMean Staying w₁`)
while the fixed initial-cohort average strictly decreases (`cohortMean Pop w₁ < cohortMean Pop w₀`). -/
theorem district_average_rises_while_every_displaced_resident_worsens {α : Type*}
    (Staying Displaced : Finset α) (hdisj : Disjoint Staying Displaced)
    (hStay : Staying.Nonempty) (hDisp : Displaced.Nonempty)
    (w₀ w₁ : α → ℝ)
    (hFlat : ∀ x ∈ Staying, w₁ x = w₀ x)
    (hDrop : ∀ x ∈ Displaced, w₁ x < w₀ x)
    (hBelow : cohortMean Displaced w₀ < cohortMean Staying w₀) :
    cohortMean (Staying.disjUnion Displaced hdisj) w₀ < cohortMean Staying w₁ ∧
    cohortMean (Staying.disjUnion Displaced hdisj) w₁ <
      cohortMean (Staying.disjUnion Displaced hdisj) w₀ ∧
    cohortMean (Staying.disjUnion Displaced hdisj) w₁ < cohortMean Staying w₁ := by
  have hRise : cohortMean (Staying.disjUnion Displaced hdisj) w₀ < cohortMean Staying w₁ :=
    (district_mean_rises_iff_displaced_below_staying
      Staying Displaced hdisj hStay hDisp hFlat).mpr hBelow
  have hFall :
      cohortMean (Staying.disjUnion Displaced hdisj) w₁ <
        cohortMean (Staying.disjUnion Displaced hdisj) w₀ :=
    fixed_cohort_mean_strictly_drops Staying Displaced hdisj hStay hDisp hFlat hDrop
  exact ⟨hRise, hFall, lt_trans hFall hRise⟩

/-- Equivalent formulation over `Staying ∪ Displaced` for types with decidable equality. -/
theorem district_average_rises_while_every_displaced_resident_worsens_union
    {α : Type*} [DecidableEq α]
    (Staying Displaced : Finset α) (hdisj : Disjoint Staying Displaced)
    (hStay : Staying.Nonempty) (hDisp : Displaced.Nonempty)
    (w₀ w₁ : α → ℝ)
    (hFlat : ∀ x ∈ Staying, w₁ x = w₀ x)
    (hDrop : ∀ x ∈ Displaced, w₁ x < w₀ x)
    (hBelow : cohortMean Displaced w₀ < cohortMean Staying w₀) :
    cohortMean (Staying ∪ Displaced) w₀ < cohortMean Staying w₁ ∧
    cohortMean (Staying ∪ Displaced) w₁ < cohortMean (Staying ∪ Displaced) w₀ ∧
    cohortMean (Staying ∪ Displaced) w₁ < cohortMean Staying w₁ := by
  rw [← Finset.disjUnion_eq_union Staying Displaced hdisj]
  exact district_average_rises_while_every_displaced_resident_worsens
    Staying Displaced hdisj hStay hDisp w₀ w₁ hFlat hDrop hBelow

/-- Three-resident witness cohort type for the boundary-truncation displacement illusion. -/
inductive WitnessResident
  | stayA
  | stayB
  | displaced
  deriving DecidableEq

/-- Pre-policy welfare on a 3-resident district witness: two staying residents at `10`
and one displaced resident at `4`. -/
def witnessPreWelfare : WitnessResident → ℝ
  | .stayA => 10
  | .stayB => 10
  | .displaced => 4

/-- Post-policy welfare on the 3-resident district witness: both staying residents
remain at `10` while the displaced resident falls from `4` to `1`. -/
def witnessPostWelfare : WitnessResident → ℝ
  | .stayA => 10
  | .stayB => 10
  | .displaced => 1

private lemma witness_disjoint :
    Disjoint ({WitnessResident.stayA, WitnessResident.stayB} : Finset WitnessResident)
      ({WitnessResident.displaced} : Finset WitnessResident) := by
  rw [Finset.disjoint_left]
  intro x hx₁ hx₂
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx₁ hx₂
  rcases hx₁ with rfl | rfl <;> cases hx₂

/-- Concrete 3-resident witness of the boundary-truncation displacement illusion:
pre-policy district average is `8`, post-policy fixed-geography average rises to `10`,
and fixed initial-cohort average drops to `7`. -/
theorem district_truncation_illusion_concrete_witness :
    cohortMean (({WitnessResident.stayA, WitnessResident.stayB} : Finset WitnessResident) ∪
        {WitnessResident.displaced}) witnessPreWelfare = 8 ∧
    cohortMean ({WitnessResident.stayA, WitnessResident.stayB} : Finset WitnessResident)
        witnessPostWelfare = 10 ∧
    cohortMean (({WitnessResident.stayA, WitnessResident.stayB} : Finset WitnessResident) ∪
        {WitnessResident.displaced}) witnessPostWelfare = 7 ∧
    cohortMean (({WitnessResident.stayA, WitnessResident.stayB} : Finset WitnessResident) ∪
        {WitnessResident.displaced}) witnessPreWelfare <
      cohortMean ({WitnessResident.stayA, WitnessResident.stayB} : Finset WitnessResident)
        witnessPostWelfare ∧
    cohortMean (({WitnessResident.stayA, WitnessResident.stayB} : Finset WitnessResident) ∪
        {WitnessResident.displaced}) witnessPostWelfare <
      cohortMean (({WitnessResident.stayA, WitnessResident.stayB} : Finset WitnessResident) ∪
        {WitnessResident.displaced}) witnessPreWelfare := by
  have hAB : WitnessResident.stayA ≠ WitnessResident.stayB := by
    intro h
    cases h
  have hpre :
      cohortMean (({WitnessResident.stayA, WitnessResident.stayB} : Finset WitnessResident) ∪
          {WitnessResident.displaced}) witnessPreWelfare = 8 := by
    rw [← Finset.disjUnion_eq_union
      ({WitnessResident.stayA, WitnessResident.stayB} : Finset WitnessResident)
      {WitnessResident.displaced} witness_disjoint]
    dsimp only [cohortMean]
    rw [Finset.sum_disjUnion witness_disjoint, Finset.sum_pair hAB, Finset.sum_singleton,
      Finset.card_disjUnion, Finset.card_pair hAB, Finset.card_singleton]
    simp only [witnessPreWelfare]
    norm_num
  have hstay :
      cohortMean ({WitnessResident.stayA, WitnessResident.stayB} : Finset WitnessResident)
        witnessPostWelfare = 10 := by
    dsimp only [cohortMean]
    rw [Finset.sum_pair hAB, Finset.card_pair hAB]
    simp only [witnessPostWelfare]
    norm_num
  have hpost :
      cohortMean (({WitnessResident.stayA, WitnessResident.stayB} : Finset WitnessResident) ∪
          {WitnessResident.displaced}) witnessPostWelfare = 7 := by
    rw [← Finset.disjUnion_eq_union
      ({WitnessResident.stayA, WitnessResident.stayB} : Finset WitnessResident)
      {WitnessResident.displaced} witness_disjoint]
    dsimp only [cohortMean]
    rw [Finset.sum_disjUnion witness_disjoint, Finset.sum_pair hAB, Finset.sum_singleton,
      Finset.card_disjUnion, Finset.card_pair hAB, Finset.card_singleton]
    simp only [witnessPostWelfare]
    norm_num
  exact ⟨hpre, hstay, hpost, by linarith, by linarith⟩

end DistrictBoundaryTruncationIllusion

/-! ## Part II, Section 4: Roediger-Karpicke Two-Horizon Forgetting-Curve Rank Reversal -/

section RoedigerKarpickeHorizonReversal

/-- Passive rereading retention curve `R(t) = R₀ * exp (-lamR * t)`. -/
def rereadingRetention (R₀ lamR t : ℝ) : ℝ :=
  R₀ * Real.exp (-lamR * t)

/-- Active retrieval practice retention curve `T(t) = T₀ * exp (-lamT * t)`. -/
def retrievalRetention (T₀ lamT t : ℝ) : ℝ :=
  T₀ * Real.exp (-lamT * t)

/-- Exact Roediger-Karpicke crossover horizon `t* = log (R₀ / T₀) / (lamR - lamT)`. -/
def horizonCrossover (R₀ T₀ lamR lamT : ℝ) : ℝ :=
  Real.log (R₀ / T₀) / (lamR - lamT)

/-- Whenever passive rereading starts ahead (`0 < T₀ < R₀`) and decays faster
(`lamT < lamR`), the crossover horizon `t*` is strictly positive. -/
theorem horizonCrossover_pos {R₀ T₀ lamR lamT : ℝ}
    (hT₀ : 0 < T₀) (hTR : T₀ < R₀) (hlam : lamT < lamR) :
    0 < horizonCrossover R₀ T₀ lamR lamT := by
  dsimp only [horizonCrossover]
  have hratio : 1 < R₀ / T₀ := (one_lt_div hT₀).mpr hTR
  exact div_pos (Real.log_pos hratio) (sub_pos.mpr hlam)

theorem rereadingRetention_eq_exp {R₀ : ℝ} (hR₀ : 0 < R₀) (lamR t : ℝ) :
    rereadingRetention R₀ lamR t = Real.exp (Real.log R₀ + -lamR * t) := by
  dsimp only [rereadingRetention]
  rw [Real.exp_add, Real.exp_log hR₀]

theorem retrievalRetention_eq_exp {T₀ : ℝ} (hT₀ : 0 < T₀) (lamT t : ℝ) :
    retrievalRetention T₀ lamT t = Real.exp (Real.log T₀ + -lamT * t) := by
  dsimp only [retrievalRetention]
  rw [Real.exp_add, Real.exp_log hT₀]

/-- Roediger-Karpicke exact two-horizon forgetting-curve rank reversal: with
`0 < T₀ < R₀` and `lamT < lamR`, the crossover horizon `t* = log (R₀ / T₀) / (lamR - lamT)`
is strictly positive and gives an exact three-way iff phase boundary for every `t : ℝ`:
short-horizon testing (`t < t*`) strictly selects passive rereading, `t = t*` is an
exact tie, and long-horizon testing (`t* < t`) strictly selects active retrieval. -/
theorem roediger_karpicke_horizon_reversal_iff
    {R₀ T₀ lamR lamT : ℝ}
    (hT₀ : 0 < T₀) (hTR : T₀ < R₀) (hlam : lamT < lamR) (t : ℝ) :
    0 < horizonCrossover R₀ T₀ lamR lamT ∧
    (t < horizonCrossover R₀ T₀ lamR lamT ↔
      retrievalRetention T₀ lamT t < rereadingRetention R₀ lamR t) ∧
    (t = horizonCrossover R₀ T₀ lamR lamT ↔
      retrievalRetention T₀ lamT t = rereadingRetention R₀ lamR t) ∧
    (horizonCrossover R₀ T₀ lamR lamT < t ↔
      rereadingRetention R₀ lamR t < retrievalRetention T₀ lamT t) := by
  have hR₀ : 0 < R₀ := lt_trans hT₀ hTR
  have hcross :
      horizonCrossover R₀ T₀ lamR lamT =
        crossoverPoint (Real.log R₀) (-lamR) (Real.log T₀) (-lamT) := by
    dsimp only [horizonCrossover, crossoverPoint]
    rw [Real.log_div hR₀.ne' hT₀.ne', show -lamT - -lamR = lamR - lamT by ring]
  rw [hcross, retrievalRetention_eq_exp hT₀, rereadingRetention_eq_exp hR₀]
  exact exp_crossover_trichotomy (Real.log_lt_log hT₀ hTR) (neg_lt_neg hlam) t

/-- Under strictly positive decay rates `0 < lamT < lamR` and `0 < T₀ < R₀`, both
retention curves decay strictly over time while reversing their strict rank order
across any short horizon `t_short < t*` and long horizon `t* < t_long`. -/
theorem roediger_karpicke_two_horizon_decay_and_reversal
    {R₀ T₀ lamR lamT t_short t_long : ℝ}
    (hT₀ : 0 < T₀) (hTR : T₀ < R₀) (hlamT : 0 < lamT) (hlam : lamT < lamR)
    (ht_short : t_short < horizonCrossover R₀ T₀ lamR lamT)
    (ht_long : horizonCrossover R₀ T₀ lamR lamT < t_long) :
    retrievalRetention T₀ lamT 0 < rereadingRetention R₀ lamR 0 ∧
    retrievalRetention T₀ lamT t_short < rereadingRetention R₀ lamR t_short ∧
    rereadingRetention R₀ lamR t_long < retrievalRetention T₀ lamT t_long ∧
    rereadingRetention R₀ lamR t_long < rereadingRetention R₀ lamR t_short ∧
    retrievalRetention T₀ lamT t_long < retrievalRetention T₀ lamT t_short := by
  have hR₀ : 0 < R₀ := lt_trans hT₀ hTR
  have hlamR : 0 < lamR := lt_trans hlamT hlam
  have ht_lt : t_short < t_long := lt_trans ht_short ht_long
  have h0 := roediger_karpicke_horizon_reversal_iff hT₀ hTR hlam 0
  have hs := roediger_karpicke_horizon_reversal_iff hT₀ hTR hlam t_short
  have hl := roediger_karpicke_horizon_reversal_iff hT₀ hTR hlam t_long
  refine ⟨h0.2.1.mp h0.1, hs.2.1.mp ht_short, hl.2.2.2.mp ht_long, ?_, ?_⟩
  · dsimp only [rereadingRetention]
    have hexp : -lamR * t_long < -lamR * t_short := by
      rw [neg_mul, neg_mul]
      exact neg_lt_neg (mul_lt_mul_of_pos_left ht_lt hlamR)
    exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr hexp) hR₀
  · dsimp only [retrievalRetention]
    have hexp : -lamT * t_long < -lamT * t_short := by
      rw [neg_mul, neg_mul]
      exact neg_lt_neg (mul_lt_mul_of_pos_left ht_lt hlamT)
    exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr hexp) hT₀

/-- Concrete forgetting-curve witness (`R₀ = 4/5`, `T₀ = 2/5`, `lamR = 1/2`, `lamT = 1/10`):
passive rereading strictly beats retrieval immediately at `t = 0`, while active retrieval
strictly beats passive rereading at delayed horizon `t = 3`. -/
theorem roediger_karpicke_concrete_witness :
    0 < horizonCrossover (4 / 5) (2 / 5) (1 / 2) (1 / 10) ∧
    horizonCrossover (4 / 5) (2 / 5) (1 / 2) (1 / 10) < 3 ∧
    retrievalRetention (2 / 5) (1 / 10) 0 < rereadingRetention (4 / 5) (1 / 2) 0 ∧
    rereadingRetention (4 / 5) (1 / 2) 3 < retrievalRetention (2 / 5) (1 / 10) 3 := by
  have hpos : 0 < horizonCrossover (4 / 5) (2 / 5) (1 / 2) (1 / 10) :=
    horizonCrossover_pos (R₀ := 4 / 5) (T₀ := 2 / 5) (lamR := 1 / 2) (lamT := 1 / 10)
      (by norm_num) (by norm_num) (by norm_num)
  have hlt3 : horizonCrossover (4 / 5) (2 / 5) (1 / 2) (1 / 10) < 3 := by
    have hlog2 : Real.log 2 < 1 := by
      have h := Real.log_lt_sub_one_of_pos
        (show (0 : ℝ) < 2 by norm_num) (show (2 : ℝ) ≠ 1 by norm_num)
      linarith
    have hratio : ((4 / 5 : ℝ) / (2 / 5)) = 2 := by norm_num
    have hdiff : ((1 / 2 : ℝ) - 1 / 10) = 2 / 5 := by norm_num
    dsimp only [horizonCrossover]
    rw [hratio, hdiff, div_lt_iff₀ (by norm_num : (0 : ℝ) < 2 / 5)]
    linarith
  have hrev := roediger_karpicke_two_horizon_decay_and_reversal
    (R₀ := 4 / 5) (T₀ := 2 / 5) (lamR := 1 / 2) (lamT := 1 / 10)
    (t_short := 0) (t_long := 3)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hpos hlt3
  exact ⟨hpos, hlt3, hrev.1, hrev.2.2.1⟩

end RoedigerKarpickeHorizonReversal

/-! ## Part II, Section 5: Klahr-Nigam / Kapur Prior-Schema Crossover -/

section PriorSchemaCrossover

/-- Transfer performance under direct instruction as an affine function of prior schema `θ`. -/
def directInstructionTransfer (a_DI b_DI θ : ℝ) : ℝ :=
  a_DI + b_DI * θ

/-- Transfer performance under productive failure / discovery as an affine function of
prior schema `θ`. -/
def productiveFailureTransfer (a_PF b_PF θ : ℝ) : ℝ :=
  a_PF + b_PF * θ

/-- Exact prior-schema crossover `θ* = (a_DI - a_PF) / (b_PF - b_DI)`. -/
def schemaCrossover (a_DI b_DI a_PF b_PF : ℝ) : ℝ :=
  crossoverPoint a_DI b_DI a_PF b_PF

/-- Schema-adaptive instructional transfer selecting the higher-performing method for
each learner's prior schema `θ`. -/
def adaptiveInstructionTransfer (a_DI b_DI a_PF b_PF θ : ℝ) : ℝ :=
  max (directInstructionTransfer a_DI b_DI θ) (productiveFailureTransfer a_PF b_PF θ)

/-- Under novice cognitive overload (`a_PF < a_DI`) and steeper schema-transfer gain
under productive failure (`b_DI < b_PF`), the schema crossover `θ*` is strictly positive. -/
theorem schemaCrossover_pos {a_DI b_DI a_PF b_PF : ℝ}
    (ha : a_PF < a_DI) (hb : b_DI < b_PF) :
    0 < schemaCrossover a_DI b_DI a_PF b_PF :=
  crossoverPoint_pos ha hb

/-- Klahr-Nigam / Kapur prior-schema crossover theorem: with `a_PF < a_DI` and
`b_DI < b_PF`, the exact schema threshold `θ* = (a_DI - a_PF) / (b_PF - b_DI) > 0`
flips optimal pedagogy across learner prior schema `θ`:
below `θ*` direct instruction strictly dominates (`PF(θ) < DI(θ)`), at `θ*` they tie,
and above `θ*` productive failure strictly dominates (`DI(θ) < PF(θ)`). -/
theorem prior_schema_threshold_flips_instruction_vs_productive_failure
    {a_DI b_DI a_PF b_PF : ℝ}
    (ha : a_PF < a_DI) (hb : b_DI < b_PF) (θ : ℝ) :
    0 < schemaCrossover a_DI b_DI a_PF b_PF ∧
    (θ < schemaCrossover a_DI b_DI a_PF b_PF ↔
      productiveFailureTransfer a_PF b_PF θ < directInstructionTransfer a_DI b_DI θ) ∧
    (θ = schemaCrossover a_DI b_DI a_PF b_PF ↔
      productiveFailureTransfer a_PF b_PF θ = directInstructionTransfer a_DI b_DI θ) ∧
    (schemaCrossover a_DI b_DI a_PF b_PF < θ ↔
      directInstructionTransfer a_DI b_DI θ < productiveFailureTransfer a_PF b_PF θ) :=
  affine_crossover_trichotomy ha hb θ

/-- Zero-schema novices (`θ = 0`) sit strictly below `θ*` and strictly benefit from
direct instruction over unguided discovery / productive failure. -/
theorem zero_schema_novice_favors_direct_instruction
    {a_DI b_DI a_PF b_PF : ℝ}
    (ha : a_PF < a_DI) (hb : b_DI < b_PF) :
    0 < schemaCrossover a_DI b_DI a_PF b_PF ∧
    productiveFailureTransfer a_PF b_PF 0 < directInstructionTransfer a_DI b_DI 0 := by
  have h := prior_schema_threshold_flips_instruction_vs_productive_failure ha hb 0
  exact ⟨h.1, h.2.1.mp h.1⟩

/-- Across any heterogeneous learner pair spanning the schema crossover
(`θ_novice < θ* < θ_adv`), both uniform direct instruction and uniform productive
failure are strictly dominated in total transfer by schema-adaptive instruction. -/
theorem uniform_pedagogy_strictly_suboptimal_across_schema_threshold
    {a_DI b_DI a_PF b_PF θ_novice θ_adv : ℝ}
    (ha : a_PF < a_DI) (hb : b_DI < b_PF)
    (hnov : θ_novice < schemaCrossover a_DI b_DI a_PF b_PF)
    (hadv : schemaCrossover a_DI b_DI a_PF b_PF < θ_adv) :
    productiveFailureTransfer a_PF b_PF θ_novice <
      directInstructionTransfer a_DI b_DI θ_novice ∧
    directInstructionTransfer a_DI b_DI θ_adv <
      productiveFailureTransfer a_PF b_PF θ_adv ∧
    directInstructionTransfer a_DI b_DI θ_novice +
      directInstructionTransfer a_DI b_DI θ_adv <
      adaptiveInstructionTransfer a_DI b_DI a_PF b_PF θ_novice +
        adaptiveInstructionTransfer a_DI b_DI a_PF b_PF θ_adv ∧
    productiveFailureTransfer a_PF b_PF θ_novice +
      productiveFailureTransfer a_PF b_PF θ_adv <
      adaptiveInstructionTransfer a_DI b_DI a_PF b_PF θ_novice +
        adaptiveInstructionTransfer a_DI b_DI a_PF b_PF θ_adv := by
  have h1 :=
    (prior_schema_threshold_flips_instruction_vs_productive_failure ha hb θ_novice).2.1.mp hnov
  have h2 :=
    (prior_schema_threshold_flips_instruction_vs_productive_failure ha hb θ_adv).2.2.2.mp hadv
  refine ⟨h1, h2, ?_, ?_⟩
  · dsimp only [adaptiveInstructionTransfer]
    rw [max_eq_left h1.le, max_eq_right h2.le]
    linarith
  · dsimp only [adaptiveInstructionTransfer]
    rw [max_eq_left h1.le, max_eq_right h2.le]
    linarith

end PriorSchemaCrossover

/-! ## Part II, Section 6: Construct-Irrelevant Accommodation vs. Tool-Substitution Identifiability Factorization -/

section AccommodationVsSubstitutionIdentifiability

/-- Observed assessment score `Y = M + A - N`, where `M` is true target mastery,
`A` is construct-substituting tool aid, and `N` is construct-irrelevant channel noise. -/
def observedScore (M A N : ℝ) : ℝ :=
  M + A - N

/-- True target mastery `M` is observationally consistent with observed score `Y`
under tool-substitution bound `A_max` and channel-noise bound `N_max`. -/
def ConsistentMastery (Y A_max N_max M : ℝ) : Prop :=
  ∃ A N : ℝ, 0 ≤ A ∧ A ≤ A_max ∧ 0 ≤ N ∧ N ≤ N_max ∧ observedScore M A N = Y

/-- Closed identifiability interval `[Y - A_max, Y + N_max]` for true target mastery `M`. -/
def masteryInterval (Y A_max N_max : ℝ) : Set ℝ :=
  Set.Icc (Y - A_max) (Y + N_max)

/-- Exact width `A_max + N_max` of the identifiable mastery interval `[Y - A_max, Y + N_max]`. -/
def identifiabilityWidth (A_max N_max : ℝ) : ℝ :=
  A_max + N_max

/-- Exact identifiability factorization: for any `A_max ≥ 0` and `N_max ≥ 0`, a true
mastery `M` can generate observed score `Y` under `Y = M + A - N` (`A ∈ [0, A_max]`,
`N ∈ [0, N_max]`) if and only if `M ∈ [Y - A_max, Y + N_max]`. -/
theorem consistentMastery_iff_mem_masteryInterval
    {Y A_max N_max M : ℝ} (hA_max : 0 ≤ A_max) (hN_max : 0 ≤ N_max) :
    ConsistentMastery Y A_max N_max M ↔ M ∈ masteryInterval Y A_max N_max := by
  dsimp only [ConsistentMastery, masteryInterval, observedScore]
  rw [Set.mem_Icc]
  constructor
  · rintro ⟨A, N, hA0, hA1, hN0, hN1, hY⟩
    constructor <;> linarith
  · rintro ⟨hlo, hhi⟩
    refine ⟨max (Y - M) 0, max (M - Y) 0,
      le_max_right _ _, max_le (show Y - M ≤ A_max by linarith) hA_max,
      le_max_right _ _, max_le (show M - Y ≤ N_max by linarith) hN_max, ?_⟩
    rcases le_total M Y with hMY | hYM
    · rw [max_eq_left (by linarith : (0 : ℝ) ≤ Y - M),
        max_eq_right (by linarith : M - Y ≤ 0)]
      ring
    · rw [max_eq_right (by linarith : Y - M ≤ 0),
        max_eq_left (by linarith : (0 : ℝ) ≤ M - Y)]
      ring

/-- Set equality form of the identifiability factorization: the consistent mastery set
equals `[Y - A_max, Y + N_max]`. -/
theorem consistentMastery_set_eq_masteryInterval
    {Y A_max N_max : ℝ} (hA_max : 0 ≤ A_max) (hN_max : 0 ≤ N_max) :
    {M : ℝ | ConsistentMastery Y A_max N_max M} = masteryInterval Y A_max N_max := by
  ext M
  exact consistentMastery_iff_mem_masteryInterval hA_max hN_max

/-- Exact diameter theorem: every pair of consistent masteries differs by at most
`A_max + N_max`, and the endpoints `Y + N_max` and `Y - A_max` are both consistent
and attain the exact separation `A_max + N_max`. -/
theorem masteryInterval_width_exact
    {Y A_max N_max : ℝ} (hA_max : 0 ≤ A_max) (hN_max : 0 ≤ N_max) :
    (Y + N_max) - (Y - A_max) = identifiabilityWidth A_max N_max ∧
    (∀ M₁ M₂ : ℝ, ConsistentMastery Y A_max N_max M₁ → ConsistentMastery Y A_max N_max M₂ →
      |M₁ - M₂| ≤ identifiabilityWidth A_max N_max) ∧
    (ConsistentMastery Y A_max N_max (Y + N_max) ∧
      ConsistentMastery Y A_max N_max (Y - A_max)) := by
  refine ⟨by dsimp only [identifiabilityWidth]; ring, ?_, ?_, ?_⟩
  · intro M₁ M₂ hM₁ hM₂
    have h1 := (consistentMastery_iff_mem_masteryInterval hA_max hN_max).mp hM₁
    have h2 := (consistentMastery_iff_mem_masteryInterval hA_max hN_max).mp hM₂
    dsimp only [masteryInterval] at h1 h2
    rw [Set.mem_Icc] at h1 h2
    dsimp only [identifiabilityWidth]
    rw [abs_le]
    constructor <;> linarith
  · rw [consistentMastery_iff_mem_masteryInterval hA_max hN_max]
    dsimp only [masteryInterval]
    rw [Set.mem_Icc]
    constructor <;> linarith
  · rw [consistentMastery_iff_mem_masteryInterval hA_max hN_max]
    dsimp only [masteryInterval]
    rw [Set.mem_Icc]
    constructor <;> linarith

/-- Point identification (`M = Y` is the unique consistent mastery) holds if and only if
both construct-substituting tool aid and construct-irrelevant noise vanish
(`A_max = 0 ∧ N_max = 0`). -/
theorem exact_identification_iff_zero_noise_and_substitution
    {Y A_max N_max : ℝ} (hA_max : 0 ≤ A_max) (hN_max : 0 ≤ N_max) :
    (∀ M : ℝ, ConsistentMastery Y A_max N_max M ↔ M = Y) ↔
      A_max = 0 ∧ N_max = 0 := by
  constructor
  · intro h
    have hlo : Y - A_max = Y := by
      apply (h (Y - A_max)).mp
      rw [consistentMastery_iff_mem_masteryInterval hA_max hN_max]
      dsimp only [masteryInterval]
      rw [Set.mem_Icc]
      constructor <;> linarith
    have hhi : Y + N_max = Y := by
      apply (h (Y + N_max)).mp
      rw [consistentMastery_iff_mem_masteryInterval hA_max hN_max]
      dsimp only [masteryInterval]
      rw [Set.mem_Icc]
      constructor <;> linarith
    constructor <;> linarith
  · rintro ⟨rfl, rfl⟩ M
    rw [consistentMastery_iff_mem_masteryInterval hA_max hN_max, masteryInterval, Set.mem_Icc]
    constructor
    · intro h
      linarith
    · intro h
      constructor <;> linarith

/-- Construct-irrelevant accommodation vs. tool-substitution identifiability theorem:
1. Removing construct-irrelevant channel noise (`0 ≤ N_max' < N_max` at `A_max = 0`)
   strictly narrows both the identifiability width and consistent mastery interval,
   collapsing to exact point identification `M = Y` (width `0`) at `N_max = 0, A_max = 0`.
2. Expanding construct-substituting tool aid (`0 ≤ A_max < A_max'` at the same positive
   noise bound `N_max > N_max' ≥ 0`) strictly widens both the identifiability width and
   unidentifiable mastery interval, and constructs two students with identical observed
   score `Y` whose true target mastery differs by exactly `A_max'`. -/
theorem noise_removal_narrows_identifiability_tool_substitution_widens_it
    {Y N_max N_max' A_max A_max' : ℝ}
    (hN'_nonneg : 0 ≤ N_max') (hN_drop : N_max' < N_max)
    (hA_nonneg : 0 ≤ A_max) (hA_rise : A_max < A_max') :
    identifiabilityWidth 0 N_max' < identifiabilityWidth 0 N_max ∧
    masteryInterval Y 0 N_max' ⊂ masteryInterval Y 0 N_max ∧
    ((∀ M : ℝ, ConsistentMastery Y 0 0 M ↔ M = Y) ∧ identifiabilityWidth 0 0 = 0) ∧
    identifiabilityWidth A_max N_max < identifiabilityWidth A_max' N_max ∧
    masteryInterval Y A_max N_max ⊂ masteryInterval Y A_max' N_max ∧
    (∃ M₁ A₁ N₁ M₂ A₂ N₂ : ℝ,
      0 ≤ A₁ ∧ A₁ ≤ A_max' ∧ 0 ≤ N₁ ∧ N₁ ≤ N_max ∧
      0 ≤ A₂ ∧ A₂ ≤ A_max' ∧ 0 ≤ N₂ ∧ N₂ ≤ N_max ∧
      observedScore M₁ A₁ N₁ = Y ∧
      observedScore M₂ A₂ N₂ = Y ∧
      M₁ - M₂ = A_max') := by
  have hN_nonneg : 0 ≤ N_max := le_trans hN'_nonneg hN_drop.le
  have hA'_nonneg : 0 ≤ A_max' := le_trans hA_nonneg hA_rise.le
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [identifiabilityWidth]
    linarith
  · rw [Set.ssubset_iff_subset_ne]
    refine ⟨?_, ?_⟩
    · dsimp only [masteryInterval]
      exact Set.Icc_subset_Icc le_rfl (show Y + N_max' ≤ Y + N_max by linarith)
    · intro heq
      have hmem : Y + N_max ∈ masteryInterval Y 0 N_max := by
        dsimp only [masteryInterval]
        rw [Set.mem_Icc]
        constructor <;> linarith
      rw [← heq] at hmem
      dsimp only [masteryInterval] at hmem
      rw [Set.mem_Icc] at hmem
      linarith
  · refine ⟨(exact_identification_iff_zero_noise_and_substitution (Y := Y) le_rfl le_rfl).mpr
      ⟨rfl, rfl⟩, by dsimp only [identifiabilityWidth]; ring⟩
  · dsimp only [identifiabilityWidth]
    linarith
  · rw [Set.ssubset_iff_subset_ne]
    refine ⟨?_, ?_⟩
    · dsimp only [masteryInterval]
      exact Set.Icc_subset_Icc (show Y - A_max' ≤ Y - A_max by linarith) le_rfl
    · intro heq
      have hmem : Y - A_max' ∈ masteryInterval Y A_max' N_max := by
        dsimp only [masteryInterval]
        rw [Set.mem_Icc]
        constructor <;> linarith
      rw [← heq] at hmem
      dsimp only [masteryInterval] at hmem
      rw [Set.mem_Icc] at hmem
      linarith
  · refine ⟨Y, 0, 0, Y - A_max', A_max', 0,
      le_rfl, hA'_nonneg, le_rfl, hN_nonneg,
      hA'_nonneg, le_rfl, le_rfl, hN_nonneg, ?_, ?_, ?_⟩
    · dsimp only [observedScore]
      ring
    · dsimp only [observedScore]
      ring
    · ring

end AccommodationVsSubstitutionIdentifiability

/-! ## Section 7: Unified Synthesis Theorem -/

section UnifiedSynthesis

/-- Unified synthesis combining all six measurement-inversion and phase-boundary results:
1. Travel-time CBA inversion under discouraged trips,
2. Complaint-usability paradox under lowered reporting barriers,
3. District boundary-truncation displacement illusion vs. fixed initial-cohort tracking,
4. Roediger-Karpicke two-horizon forgetting-curve rank reversal,
5. Klahr-Nigam / Kapur prior-schema crossover between direct instruction and productive failure,
6. Construct-irrelevant accommodation narrowing vs. tool-substitution widening of mastery identifiability. -/
theorem accessibility_cba_and_dual_horizon_pedagogy_synthesis
    {α : Type*}
    {n_A n_B Δt_A Δt_B G_A G_B : ℝ}
    (hnA : 0 < n_A) (hΔtA : 0 < Δt_A) (hΔtB : 0 < Δt_B)
    (hG : G_A < G_B) (hsupp : n_B < tripSuppressionThreshold n_A Δt_A Δt_B)
    {D₁ D₂ p₁ p₂ : ℝ}
    (hD₂ : 0 < D₂) (hD_drop : D₂ < D₁) (hp₁ : 0 < p₁) (hp_rise : p₁ < p₂)
    (hratio : D₁ / D₂ < p₂ / p₁)
    (Staying Displaced : Finset α) (hdisj : Disjoint Staying Displaced)
    (hStay : Staying.Nonempty) (hDisp : Displaced.Nonempty)
    (w₀ w₁ : α → ℝ)
    (hFlat : ∀ x ∈ Staying, w₁ x = w₀ x)
    (hDrop : ∀ x ∈ Displaced, w₁ x < w₀ x)
    (hBelow : cohortMean Displaced w₀ < cohortMean Staying w₀)
    {R₀ T₀ lamR lamT t_short t_long : ℝ}
    (hT₀ : 0 < T₀) (hTR : T₀ < R₀) (hlam : lamT < lamR)
    (ht_short : t_short < horizonCrossover R₀ T₀ lamR lamT)
    (ht_long : horizonCrossover R₀ T₀ lamR lamT < t_long)
    {a_DI b_DI a_PF b_PF θ_novice θ_adv : ℝ}
    (ha : a_PF < a_DI) (hb : b_DI < b_PF)
    (hθ_nov : θ_novice < schemaCrossover a_DI b_DI a_PF b_PF)
    (hθ_adv : schemaCrossover a_DI b_DI a_PF b_PF < θ_adv)
    {Y N_max N_max' A_max A_max' : ℝ}
    (hN'_nonneg : 0 ≤ N_max') (hN_drop : N_max' < N_max)
    (hA_nonneg : 0 ≤ A_max) (hA_rise : A_max < A_max') :
    (travelTimeCBA n_A n_B (projectAccess Δt_B G_B) <
        travelTimeCBA n_A n_B (projectFast Δt_A G_A) ∧
      accessibilityGain (projectFast Δt_A G_A) <
        accessibilityGain (projectAccess Δt_B G_B)) ∧
    (D₂ < D₁ ∧ recordedComplaints p₁ D₁ < recordedComplaints p₂ D₂) ∧
    (cohortMean (Staying.disjUnion Displaced hdisj) w₀ < cohortMean Staying w₁ ∧
      cohortMean (Staying.disjUnion Displaced hdisj) w₁ <
        cohortMean (Staying.disjUnion Displaced hdisj) w₀) ∧
    (retrievalRetention T₀ lamT t_short < rereadingRetention R₀ lamR t_short ∧
      rereadingRetention R₀ lamR t_long < retrievalRetention T₀ lamT t_long) ∧
    (productiveFailureTransfer a_PF b_PF θ_novice <
        directInstructionTransfer a_DI b_DI θ_novice ∧
      directInstructionTransfer a_DI b_DI θ_adv <
        productiveFailureTransfer a_PF b_PF θ_adv) ∧
    (identifiabilityWidth 0 N_max' < identifiabilityWidth 0 N_max ∧
      identifiabilityWidth A_max N_max < identifiabilityWidth A_max' N_max ∧
      (∀ M : ℝ, ConsistentMastery Y 0 0 M ↔ M = Y)) := by
  have h1 := travel_time_cba_inverts_accessibility_under_trip_suppression
    hnA hΔtA hΔtB hG hsupp
  have h2 := lowering_reporting_barrier_raises_recorded_complaints_while_reducing_true_defects
    hD₂ hD_drop hp₁ hp_rise hratio
  have h3 := district_average_rises_while_every_displaced_resident_worsens
    Staying Displaced hdisj hStay hDisp w₀ w₁ hFlat hDrop hBelow
  have h4s := (roediger_karpicke_horizon_reversal_iff hT₀ hTR hlam t_short).2.1.mp ht_short
  have h4l := (roediger_karpicke_horizon_reversal_iff hT₀ hTR hlam t_long).2.2.2.mp ht_long
  have h5s := (prior_schema_threshold_flips_instruction_vs_productive_failure ha hb θ_novice).2.1.mp hθ_nov
  have h5l := (prior_schema_threshold_flips_instruction_vs_productive_failure ha hb θ_adv).2.2.2.mp hθ_adv
  have h6 := noise_removal_narrows_identifiability_tool_substitution_widens_it
    (Y := Y) hN'_nonneg hN_drop hA_nonneg hA_rise
  exact ⟨⟨h1.1, h1.2.1⟩, ⟨h2.1, h2.2.2⟩, ⟨h3.1, h3.2.1⟩, ⟨h4s, h4l⟩, ⟨h5s, h5l⟩,
    ⟨h6.1, h6.2.2.2.1, h6.2.2.1.1⟩⟩

end UnifiedSynthesis

end

end DDF.FrontierDiscovery.AccessibilityCBAInversionAndDualHorizonPedagogy
