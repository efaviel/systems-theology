import DDF.FrontierDiscovery.ThermalDetailedBalanceEigenDissipationFloor
import DDF.FrontierDiscovery.AdversarialErrorCouplingEigenThreshold
import DDF.FrontierDiscovery.ThreeWayBiologicalRepairAndBoundaryMechanotransduction
import DDF.FrontierDiscovery.TopologicalSegregationAndIteratedLearningBottleneck
import DDF.FrontierDiscovery.ViralFalsehoodIllusoryTruthAndSelfDiagnosis
import DDF.DeepReality.EpidemiologyContagionAndInformationSpread
import DDF.FrontierDiscovery.SpectralGraphExpanderMixingAndCheegerBounds
import DDF.DeepReality.GraphLaplaciansAndTrustNetworks
import DDF.DeepReality.NetworkRobustnessAndPercolation
import DDF.FrontierDiscovery.LocalVsGlobalViabilityOptimizationDivergence
import DDF.DeepReality.ConvexOptimizationAndDuality
import DDF.DeepReality.PlanetaryBoundariesAndSustainability
import DDF.FrontierDiscovery.SafeJustCorridorRobustRepairAndSabbathConservation
import DDF.DeepReality.MultiObjectiveParetoAndLexicographicEthics
import DDF.FrontierDiscovery.UpstreamSemanticBindingAndVerifierBlindness
import DDF.FrontierDiscovery.SleeperTriggerHardeningAndLatentRoleFactorization
import DDF.FrontierDiscovery.RetrainingContaminationCapabilityLatticeAndPermanentAccusation
import DDF.DeepReality.FormalGovernanceProtocolVerification
import DDF.DeepReality.FormalVerificationTemporalLogicLTL
import DDF.DeepReality.ByzantineFaultToleranceAndWitnessQuorum
import DDF.FrontierDiscovery.BrokenFormationPipelineAndSelfSealingAttractor
import DDF.FrontierDiscovery.TwoChannelPredictionErrorAndMeaningGap
import DDF.DeepReality.StochasticProcessesMarkovErgodicity
import DDF.FrontierDiscovery.FiniteVocabularyCompressionAndFramingReversal
import DDF.FrontierDiscovery.CoarseGrainingVariationalFreeEnergyMinimum
import DDF.FrontierDiscovery.EpistemicAntiPromotionAndJurisdictionBarriers
import DDF.DeepReality.GeneralRelativityCausalStructure
import DDF.DeepReality.BGVGeodesicIncompleteness
import DDF.Reality.TypedBridgeConstitution

/-!
# Multi-Hop Cross-Stack Frontier Compositions Across Stranded Islands

Connects twenty-five previously zero-consumer `DDF.FrontierDiscovery` and
`DDF.DeepReality` modules (together with three one-consumer modules, twenty-eight
modules in total) through genuine shared-variable multi-hop compositions and a
second-order four-gate open-verification theorem:

1. **Three-tier coupled Eigen dissipation hierarchy and kinetic proofreading lift**
   (`coupled_eigen_dissipation_hierarchy_and_proofreading_lift`)
2. **Topological segregation, polycentric quenching, and SIR herd-immunity floor**
   (`segregation_tightens_decorrelation_budget_and_inflates_sir_herd_floor`)
3. **Spectral connectivity, bridge-immune DeGroot consensus, and vertex-capture floor**
   (`spectral_gap_certifies_bridge_immune_consensus_and_capture_lower_bound`)
4. **Lagrangian shadow-price duality of host viability under coevolutionary tipping**
   (`viability_shadow_price_duality_and_drift_tipping_inevitability`)
5. **Lagrangian-Debreu boundary between fixed-floor shadow pricing and non-derogable floors**
   (`lagrangian_debreu_non_derogable_floor_boundary`)
6. **Triple-layer audit mirage across semantic binding, sleeper triggers, and retraining**
   (`triple_layer_audit_mirage_and_external_anchor_necessity`)
7. **Three-layer governance safety, LTL non-safety of liveness redress, and BFT finality**
   (`three_layer_governance_safety_liveness_and_bft_finality`)
8. **Dual-basin absorption, cognitive load overload, and exogenous refresh contraction**
   (`dual_basin_absorption_closure_and_exogenous_refresh_contraction`)
9. **Pigeonhole vocabulary compression, irreducible free-energy excess, and anti-promotion**
   (`lossy_compression_forces_free_energy_excess_and_blocks_grade_promotion`)
10. **Past-completeness bounce double-lock and future-segment underdetermination**
    (`bounce_double_lock_and_future_segment_underdetermination`)
11. **Second-order four-gate open-verification necessity and sufficiency**
    (`four_gate_open_verification_necessity_and_sufficiency`)

## Scope

Every theorem below composes already-proved Lean 4 results over shared variables,
types, and operators with complete kernel-checked proofs and zero added
postulates. A compile-time `collectAxioms` check at the end of this file
verifies that every declaration depends solely on the standard Lean foundations
`propext`, `Classical.choice`, and `Quot.sound`.
-/

namespace DDF.UnifiedReality.CrossLayerSpine.StrandedIslandsMultiHop

open scoped BigOperators NNReal Topology
open DDF.Reality.TypedBridgeConstitution
open DDF.Reality.CanonicalPurposeTower (CanonicalNode)

noncomputable section

/-! ## 1. Three-Tier Coupled Eigen Dissipation Hierarchy and Proofreading Lift -/

section EigenProofreading

open DDF.FrontierDiscovery.ThermalDetailedBalanceEigenDissipationFloor
open DDF.FrontierDiscovery.AdversarialErrorCouplingEigenThreshold
open DDF.FrontierDiscovery.ThreeWayBiologicalRepairAndBoundaryMechanotransduction
open DDF.Physics.InformationThermodynamicsAndLife (Retained)

/-- Nested-arc correlated-error thermodynamic dissipation floor `-log (σ - 1)`,
independent of genome length `L`. -/
def nestedFloor (σ : ℝ) : ℝ :=
  -Real.log (σ - 1)

/-- Worst-case adversarial-coupling thermodynamic dissipation floor
`-log ((σ - 1) / (L * σ - (σ - 1)))` required for retention under every joint
site-error coupling. -/
def adversarialFloor (σ : ℝ) (L : ℕ) : ℝ :=
  -Real.log ((σ - 1) / ((L : ℝ) * σ - (σ - 1)))

private theorem rpow_sub_one_lt_sub_one {σ : ℝ} {L : ℕ} (hσ : 1 < σ) (hL : 2 ≤ L) :
    σ ^ (1 / (L : ℝ)) - 1 < σ - 1 := by
  have hL_gt_one : (1 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 1 < L)
  have hinv_lt : 1 / (L : ℝ) < 1 := (div_lt_one (by linarith)).mpr hL_gt_one
  have hpow : σ ^ (1 / (L : ℝ)) < σ ^ (1 : ℝ) :=
    Real.rpow_lt_rpow_of_exponent_lt hσ hinv_lt
  rw [Real.rpow_one] at hpow
  linarith

private theorem adversarial_ratio_lt_rpow_sub_one {σ : ℝ} {L : ℕ}
    (hσ : 1 < σ) (hL : 2 ≤ L) :
    (σ - 1) / ((L : ℝ) * σ - (σ - 1)) < σ ^ (1 / (L : ℝ)) - 1 := by
  have hL1 : 1 ≤ L := by omega
  have hL_ge_two : (2 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  have hden_pos : 0 < (L : ℝ) * σ - (σ - 1) := by nlinarith
  set a : ℝ := σ ^ (1 / (L : ℝ))
  have ha_sub_pos : 0 < a - 1 := rpow_sub_one_pos hσ hL1
  have ha_gt_one : 1 < a := by linarith
  have ha_pow : a ^ L = σ := rpow_inv_natCast_pow (by linarith) hL1
  have hsum_lt :
      ∑ k ∈ Finset.range L, a ^ (k + 1) < ∑ _k ∈ Finset.range L, a ^ L := by
    apply Finset.sum_lt_sum
    · intro k hk
      have hkle : k + 1 ≤ L := Nat.succ_le_of_lt (Finset.mem_range.mp hk)
      exact pow_le_pow_right₀ ha_gt_one.le hkle
    · refine ⟨0, Finset.mem_range.mpr (by omega), ?_⟩
      exact pow_lt_pow_right₀ ha_gt_one (by omega)
  have hgeom : (∑ k ∈ Finset.range L, a ^ k) * (a - 1) = a ^ L - 1 := geom_sum_mul a L
  have hshift : ∑ k ∈ Finset.range L, a ^ (k + 1) = a * ∑ k ∈ Finset.range L, a ^ k := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [pow_succ']
  have hconst : ∑ _k ∈ Finset.range L, a ^ L = (L : ℝ) * a ^ L := by
    simp [Finset.sum_const, nsmul_eq_mul]
  rw [hshift, hconst] at hsum_lt
  have hmul_lt : (a - 1) * (a * ∑ k ∈ Finset.range L, a ^ k) < (a - 1) * ((L : ℝ) * a ^ L) :=
    mul_lt_mul_of_pos_left hsum_lt ha_sub_pos
  have hlhs : (a - 1) * (a * ∑ k ∈ Finset.range L, a ^ k) = a * (σ - 1) := by
    calc
      (a - 1) * (a * ∑ k ∈ Finset.range L, a ^ k)
          = a * ((∑ k ∈ Finset.range L, a ^ k) * (a - 1)) := by ring
      _ = a * (a ^ L - 1) := by rw [hgeom]
      _ = a * (σ - 1) := by rw [ha_pow]
  rw [hlhs, ha_pow] at hmul_lt
  rw [div_lt_iff₀ hden_pos]
  linarith

/-- **Composition 1 (Three-Tier Coupling Dissipation Hierarchy and Proofreading Lift):**
For genome length `L ≥ 2`, fitness advantage `σ > 1`, interior per-site error
`p ∈ (0, 1)`, thermal detailed balance `exp(-(β * μ)) ≤ p / (1 - p)`, and
biochemical binding/rate parameters `ΔG, kT, k_W, v_cat > 0`:
1. The three coupling regimes obey the strict dissipation hierarchy
   `nestedFloor σ < symbolDissipationFloor σ L < adversarialFloor σ L`.
2. Retention across every joint site-error coupling forces the strictly higher
   adversarial floor `adversarialFloor σ L < β * μ`.
3. Retention under at least one correlated coupling requires only the
   `L`-independent nested floor `nestedFloor σ < β * μ`.
4. Whenever independent-site Eigen retention demands error odds at or below the
   equilibrium Boltzmann barrier `f₀ = eqErrorRatio ΔG kT`, no single-step
   equilibrium channel can retain the genome, while two-stage finite-drive
   kinetic proofreading permits retention only at strictly positive free-energy
   drive `0 < Δμ` and never below the squared ceiling `f₀ ^ 2`. -/
theorem coupled_eigen_dissipation_hierarchy_and_proofreading_lift
    {σ p β μ ΔG kT Δμ k_W v_cat : ℝ} {L : ℕ} [NeZero L]
    (hσ : 1 < σ) (hL : 2 ≤ L) (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hΔG : 0 < ΔG) (hkT : 0 < kT) (hW : 0 < k_W) (hv : 0 < v_cat)
    (hdb : Real.exp (-(β * μ)) ≤ p / (1 - p)) :
    let e : Fin L → ℝ := fun _ => p
    let f₀ := eqErrorRatio ΔG kT
    (nestedFloor σ < symbolDissipationFloor σ L ∧
      symbolDissipationFloor σ L < adversarialFloor σ L) ∧
    ((∀ law : CopyLaw L, siteError law = e → PositiveStationary σ law) →
      adversarialFloor σ L < β * μ) ∧
    ((∃ law : CopyLaw L, siteError law = e ∧ PositiveStationary σ law) →
      nestedFloor σ < β * μ) ∧
    (σ ^ (1 / (L : ℝ)) - 1 ≤ f₀ →
      (p / (1 - p) = singleStepError (f₀ * k_W) k_W v_cat → ¬ Retained σ (1 - p) L) ∧
      (p / (1 - p) = finiteDriveError f₀ (Real.exp (Δμ / kT)) →
        Retained σ (1 - p) L → 0 < Δμ ∧ f₀ ^ 2 < σ ^ (1 / (L : ℝ)) - 1)) := by
  dsimp only
  have hL1 : 1 ≤ L := by omega
  have hL_ge_two : (2 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  have hσ_pos : 0 < σ := zero_lt_one.trans hσ
  have hσ_sub : 0 < σ - 1 := sub_pos.mpr hσ
  have hq : 0 < 1 - p := sub_pos.mpr hp.2
  have hodds_pos : 0 < p / (1 - p) := div_pos hp.1 hq
  have hden_pos : 0 < (L : ℝ) * σ - (σ - 1) := by nlinarith
  have hadv_pos : 0 < (σ - 1) / ((L : ℝ) * σ - (σ - 1)) := div_pos hσ_sub hden_pos
  have hrpow_pos : 0 < σ ^ (1 / (L : ℝ)) - 1 := rpow_sub_one_pos hσ hL1
  have he : ∀ _ : Fin L, p ∈ Set.Icc (0 : ℝ) 1 := fun _ => ⟨hp.1.le, hp.2.le⟩
  have hlog_db : -(β * μ) ≤ Real.log (p / (1 - p)) := by
    have h := Real.log_le_log (Real.exp_pos (-(β * μ))) hdb
    rwa [Real.log_exp] at h
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · unfold nestedFloor symbolDissipationFloor
    have hlt := Real.log_lt_log hrpow_pos (rpow_sub_one_lt_sub_one hσ hL)
    linarith
  · unfold symbolDissipationFloor adversarialFloor
    have hlt := Real.log_lt_log hadv_pos (adversarial_ratio_lt_rpow_sub_one hσ hL)
    linarith
  · intro hall
    have hstat := (positive_stationary_for_every_coupling_iff (e := fun _ : Fin L => p) he hσ).mp hall
    have hsum : (∑ _ : Fin L, p) = (L : ℝ) * p := by simp
    rw [hsum] at hstat
    have hpos_rem : 0 < 1 - (L : ℝ) * p := by
      by_contra hle
      have hle' : 1 - (L : ℝ) * p ≤ 0 := not_lt.mp hle
      rw [max_eq_left hle', mul_zero] at hstat
      linarith
    rw [max_eq_right hpos_rem.le] at hstat
    have hodds_lt : p / (1 - p) < (σ - 1) / ((L : ℝ) * σ - (σ - 1)) := by
      rw [div_lt_div_iff₀ hq hden_pos]
      nlinarith
    have hlog_lt := Real.log_lt_log hodds_pos hodds_lt
    unfold adversarialFloor
    linarith
  · intro hsome
    have hstat := (positive_stationary_for_some_coupling_iff (e := fun _ : Fin L => p) he hσ).mp hsome
    have hmax : maxError (fun _ : Fin L => p) = p := by
      unfold maxError
      exact Finset.sup'_const Finset.univ_nonempty p
    rw [hmax] at hstat
    have hodds_lt : p / (1 - p) < σ - 1 := by
      rw [div_lt_iff₀ hq]
      linarith
    have hlog_lt := Real.log_lt_log hodds_pos hodds_lt
    unfold nestedFloor
    linarith
  · intro hcap
    have hf0_pos : 0 < eqErrorRatio ΔG kT := eqErrorRatio_pos ΔG kT
    have hf0_lt : eqErrorRatio ΔG kT < 1 := eqErrorRatio_lt_one hΔG hkT
    constructor
    · intro hsingle hret
      have hodds := (retained_iff_error_odds_lt hσ_pos hp.2 hL1).mp hret
      have hbar := singleStepError_gt_eqErrorRatio hf0_lt hW hv
      linarith
    · intro hdrive hret
      have hodds := (retained_iff_error_odds_lt hσ_pos hp.2 hL1).mp hret
      rw [hdrive] at hodds
      have hbeat : finiteDriveError (eqErrorRatio ΔG kT) (Real.exp (Δμ / kT)) < eqErrorRatio ΔG kT :=
        hodds.trans_le hcap
      have hpos_drive : 0 < Δμ :=
        (finiteDriveError_beats_equilibrium_iff_pos_drive hΔG hkT).mp hbeat
      have hsq : (eqErrorRatio ΔG kT) ^ 2 <
          finiteDriveError (eqErrorRatio ΔG kT) (Real.exp (Δμ / kT)) :=
        finiteDriveError_gt_sq hf0_pos hf0_lt (Real.exp_pos _)
      exact ⟨hpos_drive, hsq.trans hodds⟩

end EigenProofreading

/-! ## 2. Topological Segregation, Polycentric Quenching, and SIR Herd-Immunity Floor -/

section SegregationContagion

open DDF.FrontierDiscovery.TopologicalSegregationAndIteratedLearningBottleneck
open DDF.FrontierDiscovery.ViralFalsehoodIllusoryTruthAndSelfDiagnosis
open DDF.DeepReality.EpidemiologyContagionAndInformationSpread

private theorem effectiveViralR_pos {c p R₀ : ℚ} {k : ℕ}
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hp0 : 0 < p) (hR₀ : 0 < R₀) :
    0 < effectiveViralR c p R₀ k := by
  unfold effectiveViralR polycentricMissRate
    DDF.Foundations.FrechetCouplingAndCommonShock.correlatedFailureRisk
  rcases eq_or_lt_of_le hc1 with rfl | hclt
  · simp [mul_pos hR₀ hp0]
  · have h1 : 0 ≤ c * p := mul_nonneg hc0 hp0.le
    have h2 : 0 < (1 - c) * p ^ k := mul_pos (sub_pos.mpr hclt) (pow_pos hp0 k)
    exact mul_pos hR₀ (by linarith)

/-- **Composition 2 (Segregation Tightens Decorrelation Budget and Inflates SIR Herd Floor):**
Raising network segregation from `h₁` to `h₂` at fixed individual sharing kernel
strictly raises the Perron-Frobenius reproduction number `R₁ < R₂` and strictly
tightens the maximum tolerable channel correlation `1 / (p * R₂) < 1 / (p * R₁)`.
Across the threshold `R₁ * (c * p) < 1 < R₂ * (c * p)`:
- At `h₁`, finitely many (`K ≥ 2`) verification channels quench the coupled SIR
  outbreak immediately (`basic < 1` and strict active decay without depletion).
- At `h₂`, no finite channel count quenches the outbreak: every `k ≥ 2` enforces
  `1 < basic`, strict initial active growth, and a herd-immunity depletion floor
  bounded below by `1 - 1 / (R₂ * c * p)`. -/
theorem segregation_tightens_decorrelation_budget_and_inflates_sir_herd_floor
    {d h₁ h₂ q_plus q_minus S₀ γ_rec : ℝ} {R₁ R₂ c p : ℚ}
    (hd : 0 < d) (hqm : 0 ≤ q_minus) (hqp : q_minus < q_plus)
    (hh1 : -1 ≤ h₁) (hh : h₁ < h₂) (hh2 : h₂ ≤ 1)
    (hR₁_pos : 0 < R₁) (hR₂_pos : 0 < R₂)
    (hR₁_eq : (R₁ : ℝ) = dominantEigenvalue d h₁ q_plus q_minus)
    (hR₂_eq : (R₂ : ℝ) = dominantEigenvalue d h₂ q_plus q_minus)
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hp0 : 0 < p) (hp1 : p < 1)
    (hS₀ : 0 < S₀) (hγ : 0 < γ_rec)
    (hCross : R₁ * (c * p) < 1 ∧ 1 < R₂ * (c * p)) :
    (R₁ < R₂ ∧ (1 : ℚ) / (p * R₂) < (1 : ℚ) / (p * R₁)) ∧
    (∃ K : ℕ, 2 ≤ K ∧ ∀ k ≥ K,
      let r₁ : Rates := ⟨γ_rec * (effectiveViralR c p R₁ k : ℝ) / S₀, γ_rec,
        div_pos (mul_pos hγ (by exact_mod_cast effectiveViralR_pos hc0 hc1 hp0 hR₁_pos)) hS₀, hγ⟩
      basic r₁ S₀ < 1 ∧ ∀ x : State, x.S = S₀ → 0 < x.I → (flow r₁ x).I < 0) ∧
    (∀ k : ℕ, 2 ≤ k →
      let r₂ : Rates := ⟨γ_rec * (effectiveViralR c p R₂ k : ℝ) / S₀, γ_rec,
        div_pos (mul_pos hγ (by exact_mod_cast effectiveViralR_pos hc0 hc1 hp0 hR₂_pos)) hS₀, hγ⟩
      1 < basic r₂ S₀ ∧
      (∀ x : State, x.S = S₀ → 0 < x.I → 0 < (flow r₂ x).I) ∧
      (1 - 1 / ((R₂ : ℝ) * (c : ℝ) * (p : ℝ)) ≤ criticalFraction r₂ S₀)) := by
  have hseg := segregation_strictly_increases_in_group_branching_and_spectral_radius
    hd hqm hqp hh1 hh hh2
  have hR_lt_real : (R₁ : ℝ) < (R₂ : ℝ) := by
    rw [hR₁_eq, hR₂_eq]
    exact hseg.2.2.2.1
  have hR_lt : R₁ < R₂ := by exact_mod_cast hR_lt_real
  refine ⟨⟨hR_lt, one_div_lt_one_div_of_lt (mul_pos hp0 hR₁_pos) (mul_lt_mul_of_pos_left hR_lt hp0)⟩,
    ?_, ?_⟩
  · obtain ⟨K, hK2, hK⟩ := (polycentric_quenches_viral_reproduction_iff hc1 hp0 hp1 hR₁_pos).mpr hCross.1
    refine ⟨K, hK2, fun k hk => ?_⟩
    dsimp only
    let r₁ : Rates := ⟨γ_rec * (effectiveViralR c p R₁ k : ℝ) / S₀, γ_rec,
      div_pos (mul_pos hγ (by exact_mod_cast effectiveViralR_pos hc0 hc1 hp0 hR₁_pos)) hS₀, hγ⟩
    have hbasic : basic r₁ S₀ = (effectiveViralR c p R₁ k : ℝ) := by
      unfold basic effective
      dsimp only [r₁]
      field_simp [hS₀.ne', hγ.ne']
    have hsub : basic r₁ S₀ < 1 := by
      rw [hbasic]
      exact_mod_cast hK k hk
    refine ⟨hsub, fun x hxS hxI => ?_⟩
    rw [decay_iff r₁ x hxI, hxS]
    unfold cutoff
    rw [lt_div_iff₀ r₁.β_pos]
    have hlt := (div_lt_one hγ).mp (show r₁.β * S₀ / r₁.γ < 1 from hsub)
    dsimp only [r₁] at hlt ⊢
    linarith
  · intro k hk
    dsimp only
    let r₂ : Rates := ⟨γ_rec * (effectiveViralR c p R₂ k : ℝ) / S₀, γ_rec,
      div_pos (mul_pos hγ (by exact_mod_cast effectiveViralR_pos hc0 hc1 hp0 hR₂_pos)) hS₀, hγ⟩
    have hbasic : basic r₂ S₀ = (effectiveViralR c p R₂ k : ℝ) := by
      unfold basic effective
      dsimp only [r₂]
      field_simp [hS₀.ne', hγ.ne']
    have hfloor_q : c * p ≤ polycentricMissRate c p k :=
      (polycentric_check_beats_single_corruptible_channel hc0 hc1 hp0 hp1 hk).2.2.2.2.1
    have hRfloor_q : R₂ * (c * p) ≤ effectiveViralR c p R₂ k :=
      mul_le_mul_of_nonneg_left hfloor_q hR₂_pos.le
    have hRfloor : (R₂ : ℝ) * (c : ℝ) * (p : ℝ) ≤ basic r₂ S₀ := by
      rw [hbasic]
      have hcast : ((R₂ * (c * p) : ℚ) : ℝ) ≤ (effectiveViralR c p R₂ k : ℝ) := by
        exact_mod_cast hRfloor_q
      push_cast at hcast
      linarith
    have hprod_gt_one : (1 : ℝ) < (R₂ : ℝ) * (c : ℝ) * (p : ℝ) := by
      have hcast : (1 : ℝ) < ((R₂ * (c * p) : ℚ) : ℝ) := by exact_mod_cast hCross.2
      push_cast at hcast
      linarith
    have hsup : 1 < basic r₂ S₀ := hprod_gt_one.trans_le hRfloor
    refine ⟨hsup, fun x hxS hxI => ?_, ?_⟩
    · rw [growth_iff r₂ x hxI, hxS]
      exact hsup
    · unfold criticalFraction
      have hinv : 1 / basic r₂ S₀ ≤ 1 / ((R₂ : ℝ) * (c : ℝ) * (p : ℝ)) :=
        one_div_le_one_div_of_le (zero_lt_one.trans hprod_gt_one) hRfloor
      linarith

end SegregationContagion

/-! ## 3. Spectral Connectivity, Bridge-Immune Consensus, and Vertex-Capture Floor -/

section SpectralTrustCapture

open DDF.FrontierDiscovery.SpectralGraphExpanderMixingAndCheegerBounds
open DDF.DeepReality.GraphLaplaciansAndTrustNetworks
open DDF.DeepReality.NetworkRobustnessAndPercolation

private theorem edgeCount_symm {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (S T : Finset (Fin n)) : edgeCount G S T = edgeCount G T S := by
  have hrewrite (A B : Finset (Fin n)) :
      edgeCount G A B = ∑ i ∈ A, ∑ j ∈ B, if G.Adj i j then 1 else 0 := by
    unfold edgeCount
    apply Finset.sum_congr rfl
    intro i _
    have hset : G.neighborFinset i ∩ B = B.filter (fun j => G.Adj i j) := by
      ext j
      simp [SimpleGraph.mem_neighborFinset, and_comm]
    rw [hset, Finset.card_filter]
  rw [hrewrite S T, hrewrite T S, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : G.Adj i j
  · simp [h, G.symm.symm _ _ h]
  · have h' : ¬ G.Adj j i := fun hji => h (G.symm.symm _ _ hji)
    simp [h, h']

private theorem edgeCount_le_card_mul_deg {n d : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree d) (S C : Finset (Fin n)) :
    edgeCount G S C ≤ C.card * d := by
  rw [edgeCount_symm]
  unfold edgeCount
  calc
    ∑ j ∈ C, (G.neighborFinset j ∩ S).card
        ≤ ∑ j ∈ C, (G.neighborFinset j).card :=
      Finset.sum_le_sum fun j _ => Finset.card_le_card Finset.inter_subset_left
    _ = ∑ _j ∈ C, d := by
      apply Finset.sum_congr rfl
      intro j _
      exact hreg j
    _ = C.card * d := by simp

private theorem connected_of_spectralGap_pos {n : ℕ} (hn : 2 ≤ n)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hgap : 0 < spectralGap G) : G.Connected := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hcheeg : 0 < cheegerConstant G hn := by
    have hb := cheeger_easy_bound G hn
    linarith
  refine SimpleGraph.Connected.mk fun u v => ?_
  by_contra hunreach
  classical
  let C : Finset (Fin n) := Finset.univ.filter (G.Reachable u)
  have huC : u ∈ C := Finset.mem_filter.mpr ⟨Finset.mem_univ _, SimpleGraph.Reachable.rfl⟩
  have hvC : v ∉ C := fun hv => hunreach (Finset.mem_filter.mp hv).2
  have hC_pos : 0 < C.card := Finset.card_pos.mpr ⟨u, huC⟩
  have hCc_pos : 0 < Cᶜ.card := Finset.card_pos.mpr ⟨v, Finset.mem_compl.mpr hvC⟩
  have hsum_card : C.card + Cᶜ.card = n := by
    simp [Fintype.card_fin]
  have hzero_CCc : edgeCount G C Cᶜ = 0 := by
    unfold edgeCount
    apply Finset.sum_eq_zero
    intro i hi
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro j hj
    obtain ⟨hnbr, hjc⟩ := Finset.mem_inter.mp hj
    have hadj : G.Adj i j := (SimpleGraph.mem_neighborFinset G i j).mp hnbr
    have hreach_i : G.Reachable u i := (Finset.mem_filter.mp hi).2
    have hreach_j : G.Reachable u j := hreach_i.trans hadj.reachable
    exact Finset.mem_compl.mp hjc (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hreach_j⟩)
  let S : Finset (Fin n) := if 2 * C.card ≤ n then C else Cᶜ
  have hS_mem : S ∈ smallCuts n := by
    unfold smallCuts
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    by_cases hle : 2 * C.card ≤ n
    · simp [S, hle, hC_pos]
    · simp only [S, hle, ↓reduceIte]
      exact ⟨hCc_pos, by omega⟩
  have hS_zero : edgeCount G S Sᶜ = 0 := by
    by_cases hle : 2 * C.card ≤ n
    · simp [S, hle, hzero_CCc]
    · simp only [S, hle, ↓reduceIte, compl_compl]
      rw [edgeCount_symm]
      exact hzero_CCc
  have hcut_le := cheegerConstant_le_cut G hn hS_mem
  unfold cutRatio at hcut_le
  rw [hS_zero, Nat.cast_zero, zero_div] at hcut_le
  linarith

private theorem not_isBridge_of_two_lt_spectralGap {n : ℕ} (hn : 2 ≤ n)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hgap : 2 < spectralGap G) (e : Sym2 (Fin n)) : ¬ G.IsBridge e := by
  have hcheeg : 1 < cheegerConstant G hn := by
    have hb := cheeger_easy_bound G hn
    linarith
  refine Sym2.ind (fun u v => ?_) e
  intro hbr
  have hunreach : ¬ (G.deleteEdges {s(u, v)}).Reachable u v :=
    SimpleGraph.isBridge_iff.mp hbr
  classical
  let H : SimpleGraph (Fin n) := G.deleteEdges {s(u, v)}
  let C : Finset (Fin n) := Finset.univ.filter (H.Reachable u)
  have huC : u ∈ C := Finset.mem_filter.mpr ⟨Finset.mem_univ _, SimpleGraph.Reachable.rfl⟩
  have hvC : v ∉ C := fun hv => hunreach (Finset.mem_filter.mp hv).2
  have hC_pos : 0 < C.card := Finset.card_pos.mpr ⟨u, huC⟩
  have hCc_pos : 0 < Cᶜ.card := Finset.card_pos.mpr ⟨v, Finset.mem_compl.mpr hvC⟩
  have hsum_card : C.card + Cᶜ.card = n := by
    simp [Fintype.card_fin]
  have hcut_le_one : edgeCount G C Cᶜ ≤ 1 := by
    unfold edgeCount
    have hother : ∀ i ∈ C, i ≠ u → (G.neighborFinset i ∩ Cᶜ).card = 0 := by
      intro i hi hiu
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro j hj
      obtain ⟨hnbr, hjc⟩ := Finset.mem_inter.mp hj
      have hadj : G.Adj i j := (SimpleGraph.mem_neighborFinset G i j).mp hnbr
      have hnotH : ¬ H.Adj i j := fun hHij =>
        Finset.mem_compl.mp hjc
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2.trans hHij.reachable⟩)
      have heq : s(i, j) = s(u, v) := by
        by_contra hne
        exact hnotH ((SimpleGraph.deleteEdges_adj ..).mpr ⟨hadj, hne⟩)
      rcases Sym2.eq_iff.mp heq with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact hiu rfl
      · exact hvC hi
    have hu_le : (G.neighborFinset u ∩ Cᶜ).card ≤ 1 := by
      have hsub : G.neighborFinset u ∩ Cᶜ ⊆ {v} := by
        intro j hj
        obtain ⟨hnbr, hjc⟩ := Finset.mem_inter.mp hj
        have hadj : G.Adj u j := (SimpleGraph.mem_neighborFinset G u j).mp hnbr
        have hnotH : ¬ H.Adj u j := fun hHuj =>
          Finset.mem_compl.mp hjc
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hHuj.reachable⟩)
        have heq : s(u, j) = s(u, v) := by
          by_contra hne
          exact hnotH ((SimpleGraph.deleteEdges_adj ..).mpr ⟨hadj, hne⟩)
        rcases Sym2.eq_iff.mp heq with ⟨_, hjv⟩ | ⟨huv, _⟩
        · exact Finset.mem_singleton.mpr hjv
        · exact False.elim (hvC (huv ▸ huC))
      exact (Finset.card_le_card hsub).trans (by simp)
    rw [Finset.sum_eq_single u (fun i hi hiu => hother i hi hiu) (fun h => False.elim (h huC))]
    exact hu_le
  let S : Finset (Fin n) := if 2 * C.card ≤ n then C else Cᶜ
  have hS_mem : S ∈ smallCuts n := by
    unfold smallCuts
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    by_cases hle : 2 * C.card ≤ n
    · simp [S, hle, hC_pos]
    · simp only [S, hle, ↓reduceIte]
      exact ⟨hCc_pos, by omega⟩
  have hS_le_one : edgeCount G S Sᶜ ≤ 1 := by
    by_cases hle : 2 * C.card ≤ n
    · simp [S, hle, hcut_le_one]
    · simp only [S, hle, ↓reduceIte, compl_compl]
      rw [edgeCount_symm]
      exact hcut_le_one
  have hS_pos : (0 : ℝ) < (S.card : ℝ) := by
    exact_mod_cast (Finset.mem_filter.mp hS_mem).2.1
  have hS_ge_one : (1 : ℝ) ≤ (S.card : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt (Finset.mem_filter.mp hS_mem).2.1
  have hratio_le_one : cutRatio G S ≤ 1 := by
    unfold cutRatio
    rw [div_le_one hS_pos]
    have hnum : (edgeCount G S Sᶜ : ℝ) ≤ 1 := by exact_mod_cast hS_le_one
    linarith
  have hle := cheegerConstant_le_cut G hn hS_mem
  linarith

private theorem connected_deleteEdges_of_not_isBridge {n : ℕ}
    (G : SimpleGraph (Fin n)) (hconn : G.Connected) {e : Sym2 (Fin n)}
    (hnb : ¬ G.IsBridge e) : (G.deleteEdges {e}).Connected := by
  have : Nonempty (Fin n) := hconn.nonempty
  refine Sym2.ind (fun u v hnb' => ?_) e hnb
  have huv_reach : G.Adj u v → (G.deleteEdges {s(u, v)}).Reachable u v := by
    intro hadj
    by_contra hnot
    exact hnb' (SimpleGraph.isBridge_iff.mpr hnot)
  refine SimpleGraph.Connected.mk fun a b => ?_
  obtain ⟨w⟩ := hconn a b
  induction w with
  | nil => exact SimpleGraph.Reachable.rfl
  | @cons x y z hxy _ ih =>
    have hstep : (G.deleteEdges {s(u, v)}).Reachable x y := by
      by_cases heq : s(x, y) = s(u, v)
      · rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact huv_reach hxy
        · exact (huv_reach (G.symm.symm _ _ hxy)).symm
      · exact ((SimpleGraph.deleteEdges_adj ..).mpr ⟨hxy, heq⟩).reachable
    exact hstep.trans ih

private theorem walk_to_follows {V : Type*} {G : SimpleGraph V} :
    ∀ {a b : V} (w : G.Walk a b), w.IsPath → a ≠ b →
      ∃ via : List V, Follows G.Adj a b via ∧ a :: (via ++ [b]) = w.support
  | a, _, .nil, _, hne => False.elim (hne rfl)
  | a, b, .cons hxy .nil, _, _ => ⟨[], hxy, rfl⟩
  | a, b, @SimpleGraph.Walk.cons _ _ _ y _ hxy (@SimpleGraph.Walk.cons _ _ _ z _ hyz q), hpath, _ => by
    have htail_path : (SimpleGraph.Walk.cons hyz q).IsPath := hpath.of_cons
    have hnodup := htail_path.support_nodup
    have hyb : y ≠ b := by
      intro heq
      rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnodup
      exact hnodup.1 (heq ▸ SimpleGraph.Walk.end_mem_support q)
    obtain ⟨via', hfol', hsup'⟩ := walk_to_follows (.cons hyz q) htail_path hyb
    refine ⟨y :: via', ⟨hxy, hfol'⟩, ?_⟩
    simp only [List.cons_append, SimpleGraph.Walk.support_cons]
    exact congrArg (a :: ·) hsup'

/-- **Composition 3 (Spectral Gap Certifies Bridge-Immune Consensus and Vertex-Capture Floor):**
For every `d`-regular finite `TrustGraph n` (`n ≥ 2`, `d > 0`):
1. Positive spectral gap certifies Laplacian nullity `1` and global convergence
   of lazy DeGroot trust trajectories to the network-wide mean.
2. Spectral gap strictly above `2` eliminates every bridge edge and guarantees
   that severing any single link preserves Laplacian nullity `1`.
3. On the induced reporting `Network (Fin n)`, every permitted vertex cut `C`
   separating `reporter` from `authority` blocks review availability
   (`¬ net.reviewRoutes.Available C`) and induces a clean partition `A, B` of
   `Finset.univ \ C` with zero cross-edges and capture size bounded below by
   `(spectralGap G.support / (2 * d)) * min(|A|, |B|)`. -/
theorem spectral_gap_certifies_bridge_immune_consensus_and_capture_lower_bound
    {n d : ℕ} (hn : 2 ≤ n) (G : TrustGraph n) [DecidableRel G.support.Adj]
    (hreg : G.support.IsRegularOfDegree d) (hd : 0 < d) :
    (0 < spectralGap G.support →
      Module.finrank ℝ G.laplacian.toLin'.ker = 1 ∧
      ∀ (x : Fin n → ℝ) (a : Fin n),
        Filter.Tendsto (fun t => G.lazyKernel.trajectory x t a) Filter.atTop
          (nhds (TrustGraph.mean Finset.univ x))) ∧
    (2 < spectralGap G.support →
      ∀ e : Sym2 (Fin n),
        ¬ G.support.IsBridge e ∧
        Module.finrank ℝ (G.sever e).laplacian.toLin'.ker = 1) ∧
    (∀ (reporter authority : Fin n) (hne : reporter ≠ authority) (C : Finset (Fin n)),
      let net : Network (Fin n) := ⟨G.support.Adj, reporter, authority, hne⟩
      net.IsCut C →
      ¬ net.reviewRoutes.Available (C : Set (Fin n)) ∧
      ∃ A B : Finset (Fin n),
        reporter ∈ A ∧ authority ∈ B ∧ Disjoint A B ∧
        A ∪ B = Finset.univ \ C ∧ edgeCount G.support A B = 0 ∧
        (spectralGap G.support / (2 * (d : ℝ))) * (min A.card B.card : ℝ) ≤ (C.card : ℝ)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hgap
    have hconn : G.support.Connected := connected_of_spectralGap_pos hn G.support hgap
    refine ⟨G.nullity_one_iff_connected.mpr hconn, fun x a => ?_⟩
    have hcomp : G.lazyKernel.component a = Finset.univ := by
      ext i
      rw [G.lazyKernel.mem_component, G.support_lazyKernel]
      exact ⟨fun _ => Finset.mem_univ _, fun _ => hconn a i⟩
    simpa only [hcomp] using G.lazyKernel.trajectory_tendsto_component_mean G.lazyKernel_averaging x a
  · intro hgap2 e
    have hconn : G.support.Connected :=
      connected_of_spectralGap_pos hn G.support (by linarith)
    have hnb : ¬ G.support.IsBridge e := not_isBridge_of_two_lt_spectralGap hn G.support hgap2 e
    have hsev_conn : (G.sever e).support.Connected := by
      rw [G.support_sever e]
      exact connected_deleteEdges_of_not_isBridge G.support hconn hnb
    exact ⟨hnb, (G.sever e).nullity_one_iff_connected.mpr hsev_conn⟩
  · intro reporter authority hne C net hcut
    refine ⟨by rw [net.review_available_iff C]; exact hcut.2, ?_⟩
    classical
    let Hsub : SimpleGraph (Fin n) :=
      { Adj := fun a b => G.support.Adj a b ∧ a ∉ C ∧ b ∉ C
        symm := ⟨fun _ _ h => ⟨G.support.symm.symm _ _ h.1, h.2.2, h.2.1⟩⟩
        loopless := ⟨fun _ h => G.support.loopless.irrefl _ h.1⟩ }
    let A : Finset (Fin n) := (Finset.univ \ C).filter (Hsub.Reachable reporter)
    let B : Finset (Fin n) := (Finset.univ \ C) \ A
    have hrepA : reporter ∈ A := Finset.mem_filter.mpr
      ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hcut.1.1⟩, SimpleGraph.Reachable.rfl⟩
    have hnot_reach : ¬ Hsub.Reachable reporter authority := by
      intro hr
      obtain ⟨w⟩ := hr
      let p := w.toPath
      obtain ⟨via, hfol, hsup⟩ := walk_to_follows p.val p.property hne
      have hnodup : (reporter :: (via ++ [authority])).Nodup := hsup ▸ p.property.support_nodup
      have hpath : (net.afterCapture C).Path := ⟨via, hfol, hnodup⟩
      exact hcut.2 ((net.communicates_iff_afterCapture hcut.1).mpr ⟨hpath⟩)
    have hauthB : authority ∈ B := Finset.mem_sdiff.mpr
      ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hcut.1.2⟩,
       fun hA => hnot_reach (Finset.mem_filter.mp hA).2⟩
    have hdisj : Disjoint A B := Finset.disjoint_sdiff
    have hunion : A ∪ B = Finset.univ \ C :=
      Finset.union_sdiff_of_subset (Finset.filter_subset _ _)
    have hzeroAB : edgeCount G.support A B = 0 := by
      unfold edgeCount
      apply Finset.sum_eq_zero
      intro i hi
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro j hj
      obtain ⟨hnbr, hjB⟩ := Finset.mem_inter.mp hj
      have hadj : G.support.Adj i j := (SimpleGraph.mem_neighborFinset G.support i j).mp hnbr
      have hiC : i ∉ C := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hi).1).2
      have hjC : j ∉ C := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hjB).1).2
      have hH : Hsub.Adj i j := ⟨hadj, hiC, hjC⟩
      have hreach_j : Hsub.Reachable reporter j := (Finset.mem_filter.mp hi).2.trans hH.reachable
      exact (Finset.mem_sdiff.mp hjB).2
        (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hjB).1, hreach_j⟩)
    have hA_pos : 0 < A.card := Finset.card_pos.mpr ⟨reporter, hrepA⟩
    have hB_pos : 0 < B.card := Finset.card_pos.mpr ⟨authority, hauthB⟩
    have hsumAB : A.card + B.card ≤ n := by
      calc
        A.card + B.card = (A ∪ B).card := (Finset.card_union_of_disjoint hdisj).symm
        _ = (Finset.univ \ C).card := by rw [hunion]
        _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_card Finset.sdiff_subset
        _ = n := by simp
    let S : Finset (Fin n) := if A.card ≤ B.card then A else B
    have hS_card : S.card = min A.card B.card := by
      by_cases hle : A.card ≤ B.card
      · simp [S, hle]
      · simp [S, hle, Nat.min_eq_right (le_of_not_ge hle)]
    have hS_mem : S ∈ smallCuts n := by
      unfold smallCuts
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_, ?_⟩
      · rw [hS_card]; exact lt_min hA_pos hB_pos
      · rw [hS_card]; omega
    have hcut_le_C : edgeCount G.support S Sᶜ ≤ edgeCount G.support S C := by
      have hdisj_compl : ∀ i ∈ S, G.support.neighborFinset i ∩ Sᶜ ⊆ G.support.neighborFinset i ∩ C := by
        intro i hi j hj
        obtain ⟨hnbr, hjSc⟩ := Finset.mem_inter.mp hj
        refine Finset.mem_inter.mpr ⟨hnbr, ?_⟩
        by_contra hjnotC
        have hjU : j ∈ A ∪ B := by
          rw [hunion]
          exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hjnotC⟩
        have hadj : G.support.Adj i j := (SimpleGraph.mem_neighborFinset G.support i j).mp hnbr
        by_cases hle : A.card ≤ B.card
        · simp only [S, hle, ↓reduceIte] at hi hjSc
          have hjB : j ∈ B := (Finset.mem_union.mp hjU).resolve_left (Finset.mem_compl.mp hjSc)
          have hpos : 0 < edgeCount G.support A B := by
            unfold edgeCount
            exact Finset.sum_pos' (fun _ _ => Nat.zero_le _)
              ⟨i, hi, Finset.card_pos.mpr ⟨j, Finset.mem_inter.mpr ⟨hnbr, hjB⟩⟩⟩
          omega
        · simp only [S, hle, ↓reduceIte] at hi hjSc
          have hjA : j ∈ A := (Finset.mem_union.mp hjU).resolve_right (Finset.mem_compl.mp hjSc)
          have hpos : 0 < edgeCount G.support A B := by
            unfold edgeCount
            exact Finset.sum_pos' (fun _ _ => Nat.zero_le _)
              ⟨j, hjA, Finset.card_pos.mpr ⟨i, Finset.mem_inter.mpr
                ⟨(SimpleGraph.mem_neighborFinset G.support j i).mpr (G.support.symm.symm _ _ hadj), hi⟩⟩⟩
          omega
      unfold edgeCount
      exact Finset.sum_le_sum fun i hi => Finset.card_le_card (hdisj_compl i hi)
    have hdeg_bound : edgeCount G.support S Sᶜ ≤ C.card * d :=
      hcut_le_C.trans (edgeCount_le_card_mul_deg G.support hreg S C)
    have hcheeg_le : spectralGap G.support / 2 ≤ cutRatio G.support S :=
      (cheeger_easy_bound G.support hn).trans (cheegerConstant_le_cut G.support hn hS_mem)
    have hS_pos : (0 : ℝ) < (S.card : ℝ) := by
      rw [hS_card]; exact_mod_cast lt_min hA_pos hB_pos
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
    have hmul1 : (spectralGap G.support / 2) * (S.card : ℝ) ≤ (edgeCount G.support S Sᶜ : ℝ) := by
      unfold cutRatio at hcheeg_le
      exact (le_div_iff₀ hS_pos).mp hcheeg_le
    have hmul2 : (edgeCount G.support S Sᶜ : ℝ) ≤ (C.card : ℝ) * (d : ℝ) := by
      exact_mod_cast hdeg_bound
    have hbound : (spectralGap G.support / (2 * (d : ℝ))) * (min A.card B.card : ℝ) ≤ (C.card : ℝ) := by
      have hcard_eq : (min A.card B.card : ℝ) = (S.card : ℝ) := by exact_mod_cast hS_card.symm
      rw [hcard_eq]
      have hcombined : (spectralGap G.support / 2) * (S.card : ℝ) ≤ (C.card : ℝ) * (d : ℝ) :=
        hmul1.trans hmul2
      have hdiv : ((spectralGap G.support / 2) * (S.card : ℝ)) / (d : ℝ) ≤ (C.card : ℝ) :=
        (div_le_iff₀ hd_pos).mpr hcombined
      have hrew : (spectralGap G.support / (2 * (d : ℝ))) * (S.card : ℝ) =
          ((spectralGap G.support / 2) * (S.card : ℝ)) / (d : ℝ) := by ring
      rwa [hrew]
    exact ⟨A, B, hrepA, hauthB, hdisj, hunion, hzeroAB, hbound⟩

end SpectralTrustCapture

/-! ## 4. Viability Shadow-Price Duality and Coevolutionary Tipping Trap -/

section ViabilityDualityTipping

open DDF.FrontierDiscovery.LocalVsGlobalViabilityOptimizationDivergence
open DDF.DeepReality.ConvexOptimizationAndDuality
open DDF.DeepReality.PlanetaryBoundariesAndSustainability
open DDF.FrontierDiscovery.SafeJustCorridorRobustRepairAndSabbathConservation

/-- Convex `FloorProgram` encoding `n` coupled subsystems maximizing aggregate
private fitness subject to a shared host viability floor. -/
def hostFloorProgram (n : ℕ) (p : HostParams) :
    FloorProgram (Fin n → ℝ) Unit where
  carrier := {x | ∀ i, 0 ≤ x i}
  surplus x := ∑ i, ((p.gain : ℝ) * x i - ((p.privCost : ℝ) / 2) * (x i) ^ 2)
  benefit x _ := (p.capacity : ℝ) - (p.degrade : ℝ) * ∑ i, x i

private theorem hostFloorProgram_certificate {n : ℕ} (hn : 1 ≤ n) (p : HostParams)
    (hbind : 0 ≤ restorationThreshold n p) :
    (hostFloorProgram n p).Certificate
      (fun _ => (p.floor : ℝ))
      (fun _ => (restorationThreshold n p : ℝ))
      (fun i => (regulatedEqProfile n p (restorationThreshold n p) i : ℝ)) := by
  have hn_pos_q : (0 : ℚ) < (n : ℚ) := Nat.cast_pos.mpr (by omega)
  have hnd_pos_q : 0 < (n : ℚ) * p.degrade := mul_pos hn_pos_q p.degrade_pos
  let r_star : ℚ := p.margin / ((n : ℚ) * p.degrade)
  have hr_pos_q : 0 < r_star := div_pos p.margin_pos hnd_pos_q
  have hraw : rawEqRate p (restorationThreshold n p) = r_star := by
    unfold rawEqRate restorationThreshold
    dsimp only [r_star]
    field_simp [p.privCost_pos.ne', p.degrade_pos.ne', hn_pos_q.ne']
    ring
  have hrate : regulatedEqRate p (restorationThreshold n p) = r_star := by
    unfold regulatedEqRate
    rw [hraw]
    exact max_eq_right hr_pos_q.le
  have hnd_r_q : p.degrade * ((n : ℚ) * r_star) = p.margin := by
    dsimp only [r_star]
    field_simp [hn_pos_q.ne', p.degrade_pos.ne']
  have hgain_q : p.gain = p.privCost * r_star + restorationThreshold n p * p.degrade := by
    have hcancel : p.privCost * rawEqRate p (restorationThreshold n p) =
        p.gain - restorationThreshold n p * p.degrade :=
      mul_div_cancel₀ _ p.privCost_pos.ne'
    rw [hraw] at hcancel
    linarith
  have hnd_r : (p.degrade : ℝ) * ((n : ℝ) * (r_star : ℝ)) = (p.capacity : ℝ) - (p.floor : ℝ) := by
    have hcast : ((p.degrade * ((n : ℚ) * r_star) : ℚ) : ℝ) = (p.margin : ℝ) := by
      exact_mod_cast hnd_r_q
    unfold HostParams.margin at hcast
    push_cast at hcast
    exact hcast
  have hgain : (p.gain : ℝ) =
      (p.privCost : ℝ) * (r_star : ℝ) + (restorationThreshold n p : ℝ) * (p.degrade : ℝ) := by
    exact_mod_cast hgain_q
  have hx_eq : (fun i : Fin n => (regulatedEqProfile n p (restorationThreshold n p) i : ℝ)) =
      fun _ => (r_star : ℝ) := by
    funext i
    change (regulatedEqRate p (restorationThreshold n p) : ℝ) = (r_star : ℝ)
    rw [hrate]
  have hben_eq : (hostFloorProgram n p).benefit
      (fun i => (regulatedEqProfile n p (restorationThreshold n p) i : ℝ)) () = (p.floor : ℝ) := by
    rw [hx_eq]
    dsimp only [hostFloorProgram]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    linarith
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · intro i
    change 0 ≤ (regulatedEqRate p (restorationThreshold n p) : ℝ)
    rw [hrate]
    exact_mod_cast hr_pos_q.le
  · intro u
    cases u
    exact le_of_eq hben_eq.symm
  · intro u
    change (0 : ℝ) ≤ (restorationThreshold n p : ℝ)
    exact_mod_cast hbind
  · intro u
    cases u
    rw [hben_eq, sub_self, mul_zero]
  · intro z _
    rw [hx_eq]
    dsimp only [FloorProgram.lagrangian, FloorProgram.priceTotal, hostFloorProgram]
    simp only [Fintype.sum_unique, Pi.sub_apply]
    have hterm : ∀ i : Fin n,
        ((p.gain : ℝ) * (r_star : ℝ) - ((p.privCost : ℝ) / 2) * (r_star : ℝ) ^ 2) -
          ((p.gain : ℝ) * z i - ((p.privCost : ℝ) / 2) * (z i) ^ 2) +
          (restorationThreshold n p : ℝ) * (p.degrade : ℝ) * (z i - (r_star : ℝ)) =
        ((p.privCost : ℝ) / 2) * (z i - (r_star : ℝ)) ^ 2 := by
      intro i
      rw [hgain]
      ring
    have hdiff :
        (∑ _i : Fin n, ((p.gain : ℝ) * (r_star : ℝ) - ((p.privCost : ℝ) / 2) * (r_star : ℝ) ^ 2) +
          (restorationThreshold n p : ℝ) *
            ((p.capacity : ℝ) - (p.degrade : ℝ) * ∑ _i : Fin n, (r_star : ℝ) - (p.floor : ℝ))) -
        (∑ i : Fin n, ((p.gain : ℝ) * z i - ((p.privCost : ℝ) / 2) * (z i) ^ 2) +
          (restorationThreshold n p : ℝ) *
            ((p.capacity : ℝ) - (p.degrade : ℝ) * ∑ i : Fin n, z i - (p.floor : ℝ))) =
        ((p.privCost : ℝ) / 2) * ∑ i : Fin n, (z i - (r_star : ℝ)) ^ 2 := by
      have hsub1 :
          (∑ _i : Fin n, ((p.gain : ℝ) * (r_star : ℝ) - ((p.privCost : ℝ) / 2) * (r_star : ℝ) ^ 2)) -
            (∑ i : Fin n, ((p.gain : ℝ) * z i - ((p.privCost : ℝ) / 2) * (z i) ^ 2)) =
          ∑ i : Fin n,
            (((p.gain : ℝ) * (r_star : ℝ) - ((p.privCost : ℝ) / 2) * (r_star : ℝ) ^ 2) -
              ((p.gain : ℝ) * z i - ((p.privCost : ℝ) / 2) * (z i) ^ 2)) :=
        (Finset.sum_sub_distrib _ _).symm
      have hsub2 :
          (∑ i : Fin n, z i) - (∑ _i : Fin n, (r_star : ℝ)) =
          ∑ i : Fin n, (z i - (r_star : ℝ)) :=
        (Finset.sum_sub_distrib _ _).symm
      have halg :
          (∑ _i : Fin n, ((p.gain : ℝ) * (r_star : ℝ) - ((p.privCost : ℝ) / 2) * (r_star : ℝ) ^ 2) +
            (restorationThreshold n p : ℝ) *
              ((p.capacity : ℝ) - (p.degrade : ℝ) * ∑ _i : Fin n, (r_star : ℝ) - (p.floor : ℝ))) -
          (∑ i : Fin n, ((p.gain : ℝ) * z i - ((p.privCost : ℝ) / 2) * (z i) ^ 2) +
            (restorationThreshold n p : ℝ) *
              ((p.capacity : ℝ) - (p.degrade : ℝ) * ∑ i : Fin n, z i - (p.floor : ℝ))) =
          ((∑ _i : Fin n, ((p.gain : ℝ) * (r_star : ℝ) - ((p.privCost : ℝ) / 2) * (r_star : ℝ) ^ 2)) -
            (∑ i : Fin n, ((p.gain : ℝ) * z i - ((p.privCost : ℝ) / 2) * (z i) ^ 2))) +
          (restorationThreshold n p : ℝ) * (p.degrade : ℝ) *
            ((∑ i : Fin n, z i) - (∑ _i : Fin n, (r_star : ℝ))) := by ring
      rw [halg, hsub1, hsub2, Finset.mul_sum, ← Finset.sum_add_distrib]
      calc
        ∑ i : Fin n,
            (((p.gain : ℝ) * (r_star : ℝ) - ((p.privCost : ℝ) / 2) * (r_star : ℝ) ^ 2) -
              ((p.gain : ℝ) * z i - ((p.privCost : ℝ) / 2) * (z i) ^ 2) +
              (restorationThreshold n p : ℝ) * (p.degrade : ℝ) * (z i - (r_star : ℝ)))
            = ∑ i : Fin n, ((p.privCost : ℝ) / 2) * (z i - (r_star : ℝ)) ^ 2 :=
              Finset.sum_congr rfl fun i _ => hterm i
        _ = ((p.privCost : ℝ) / 2) * ∑ i : Fin n, (z i - (r_star : ℝ)) ^ 2 :=
              (Finset.mul_sum _ _ _).symm
    have hnonneg : 0 ≤ ((p.privCost : ℝ) / 2) * ∑ i : Fin n, (z i - (r_star : ℝ)) ^ 2 :=
      mul_nonneg (div_nonneg (by exact_mod_cast p.privCost_pos.le) (by norm_num))
        (Finset.sum_nonneg fun i _ => sq_nonneg _)
    linarith

/-- **Composition 4 (Lagrangian Shadow Price of Host Viability Under Coevolutionary Drift):**
In the binding viability regime (`0 ≤ restorationThreshold n p`, `1 ≤ n`):
1. The decentralized critical-feedback Nash equilibrium is an exact
   `FloorProgram.Certificate` attaining strong duality `P.value r₀ = sInf (P.dualBounds r₀)`.
2. Raising the viability floor by `Δf ∈ (0, p.margin)` incurs an optimal surplus
   loss bracketed strictly by the endpoint shadow prices `[γ₀ * Δf, γ₁ * Δf]`
   with `γ₀ < γ₁`.
3. Under inward coevolutionary capacity drift `tippingBoundary c t`, every
   statically viable non-sterilizing feedback coupling `γ_stat` exceeds the
   shrinking headroom in finite time `T`, and any coupled `BoundarySystem 1`
   operating at that extraction rate triggers an irreversible tipping trap
   (`∀ t ≥ m + 1, M.Tipped ∧ ¬ M.Safe`). -/
theorem viability_shadow_price_duality_and_drift_tipping_inevitability
    {n : ℕ} (hn : 1 ≤ n) (p : HostParams)
    (hbind : 0 ≤ restorationThreshold n p)
    {Δf : ℚ} (hΔ_pos : 0 < Δf) (hΔ_lt : Δf < p.margin) :
    let P := hostFloorProgram n p
    let r₀ : Unit → ℝ := fun _ => (p.floor : ℝ)
    let γ₀ : ℝ := (restorationThreshold n p : ℝ)
    let p' : HostParams :=
      { p with
        floor := p.floor + Δf
        floor_pos := by linarith [p.floor_pos]
        floor_lt_capacity := by unfold HostParams.margin at hΔ_lt; linarith }
    let γ₁ : ℝ := (restorationThreshold n p' : ℝ)
    (P.Certificate r₀ (fun _ => γ₀)
        (fun i => (regulatedEqProfile n p (restorationThreshold n p) i : ℝ)) ∧
      P.value r₀ = sInf (P.dualBounds r₀)) ∧
    (γ₀ * (Δf : ℝ) ≤ P.value r₀ - P.value (FloorProgram.shift r₀ () (Δf : ℝ)) ∧
      P.value r₀ - P.value (FloorProgram.shift r₀ () (Δf : ℝ)) ≤ γ₁ * (Δf : ℝ) ∧
      γ₀ < γ₁) ∧
    (∀ (c : CoevolutionaryCorridor) (γ_stat : ℚ),
      c.bSafe0 = p.capacity →
      restorationThreshold n p ≤ γ_stat → γ_stat < p.gain / p.degrade →
      let E_stat : ℚ := p.degrade * totalExtraction (regulatedEqProfile n p γ_stat)
      0 < E_stat ∧
      ∃ T : ℕ, 0 < T ∧
        (∀ t ≥ T, tippingBoundary c t - p.floor < E_stat) ∧
        ∀ (M : BoundarySystem 1) (pol : Policy 1) (x₀ : Profile 1) (m : ℕ),
          T ≤ m →
          (pol m (M.run pol x₀ m) 0 : ℝ) = (E_stat : ℝ) →
          (M.tip 0 + M.regen (M.run pol x₀ m) 0 : ℝ) ≤
            (M.run pol x₀ m 0 : ℝ) + max 0 ((tippingBoundary c m - p.floor : ℚ) : ℝ) →
          ∀ t ≥ m + 1, M.Tipped (M.run pol x₀ t) 0 ∧ ¬ M.Safe (M.run pol x₀ t)) := by
  dsimp only
  let p' : HostParams :=
    { p with
      floor := p.floor + Δf
      floor_pos := by linarith [p.floor_pos]
      floor_lt_capacity := by unfold HostParams.margin at hΔ_lt; linarith }
  have hcert₀ := hostFloorProgram_certificate hn p hbind
  have hγ_lt_q : restorationThreshold n p < restorationThreshold n p' := by
    unfold restorationThreshold HostParams.margin
    dsimp only [p']
    have hden : 0 < (n : ℚ) * p.degrade ^ 2 :=
      mul_pos (Nat.cast_pos.mpr (by omega)) (pow_pos p.degrade_pos 2)
    have hnum : p.privCost * (p.capacity - (p.floor + Δf)) <
        p.privCost * (p.capacity - p.floor) :=
      mul_lt_mul_of_pos_left (by linarith) p.privCost_pos
    have hdiv := div_lt_div_of_pos_right hnum hden
    linarith
  have hbind' : 0 ≤ restorationThreshold n p' := hbind.trans hγ_lt_q.le
  have hprog_eq : hostFloorProgram n p' = hostFloorProgram n p := rfl
  have hshift_eq : (fun _ : Unit => (p'.floor : ℝ)) =
      FloorProgram.shift (fun _ : Unit => (p.floor : ℝ)) () (Δf : ℝ) := by
    funext u
    cases u
    dsimp only [FloorProgram.shift, p']
    simp
  have hcert₁ : (hostFloorProgram n p).Certificate
      (FloorProgram.shift (fun _ : Unit => (p.floor : ℝ)) () (Δf : ℝ))
      (fun _ => (restorationThreshold n p' : ℝ))
      (fun i => (regulatedEqProfile n p' (restorationThreshold n p') i : ℝ)) := by
    rw [← hprog_eq, ← hshift_eq]
    exact hostFloorProgram_certificate hn p' hbind'
  have hloss := hcert₀.individual_loss_bounds () (Δf : ℝ) hcert₁
  refine ⟨⟨hcert₀, hcert₀.strong_duality⟩, ⟨hloss.1, hloss.2, by exact_mod_cast hγ_lt_q⟩, ?_⟩
  intro c γ_stat hcap hγ_ge hγ_lt
  have hn_pos_q : (0 : ℚ) < (n : ℚ) := Nat.cast_pos.mpr (by omega)
  have hrate_pos : 0 < regulatedEqRate p γ_stat := (regulatedEqRate_pos_iff p γ_stat).mpr hγ_lt
  have hE_eq : p.degrade * totalExtraction (regulatedEqProfile n p γ_stat) =
      p.degrade * ((n : ℚ) * regulatedEqRate p γ_stat) := by
    unfold regulatedEqProfile
    rw [totalExtraction_const]
  have hE_pos : 0 < p.degrade * totalExtraction (regulatedEqProfile n p γ_stat) := by
    rw [hE_eq]
    exact mul_pos p.degrade_pos (mul_pos hn_pos_q hrate_pos)
  have hviab := (hostViability_regulatedEq_ge_floor_iff hn p γ_stat).mpr hγ_ge
  have hE_le : p.floor + p.degrade * totalExtraction (regulatedEqProfile n p γ_stat) ≤ p.capacity := by
    unfold hostViability rawHostViability hostDegradation at hviab
    rcases le_max_iff.mp hviab with h0 | hraw
    · linarith [p.floor_pos]
    · linarith
  let x_mid : ℚ := p.floor + (p.degrade * totalExtraction (regulatedEqProfile n p γ_stat)) / 2
  have hsafe0 : BiophysicalSafe c 0 x_mid := by
    unfold BiophysicalSafe
    rw [tippingBoundary_zero, hcap]
    dsimp only [x_mid]
    linarith
  obtain ⟨T, hTpos, hT⟩ := (safe_just_corridor_and_coevolutionary_tipping_trap c).2.2 x_mid hsafe0
  refine ⟨hE_pos, T, hTpos, fun t ht => ?_, fun M pol x₀ m hm hpol htip => ?_⟩
  · have hlt := (hT t ht).1
    dsimp only [x_mid] at hlt
    linarith
  · have hlt_q : tippingBoundary c m - p.floor <
        p.degrade * totalExtraction (regulatedEqProfile n p γ_stat) := by
      have hlt := (hT m hm).1
      dsimp only [x_mid] at hlt
      linarith
    have hE_pos_r : (0 : ℝ) < ((p.degrade * totalExtraction (regulatedEqProfile n p γ_stat) : ℚ) : ℝ) := by
      exact_mod_cast hE_pos
    have hlt_r : ((tippingBoundary c m - p.floor : ℚ) : ℝ) <
        ((p.degrade * totalExtraction (regulatedEqProfile n p γ_stat) : ℚ) : ℝ) := by
      exact_mod_cast hlt_q
    have hmax_lt : max 0 ((tippingBoundary c m - p.floor : ℚ) : ℝ) <
        ((p.degrade * totalExtraction (regulatedEqProfile n p γ_stat) : ℚ) : ℝ) :=
      max_lt hE_pos_r hlt_r
    have hover_r : (M.tip 0 + M.regen (M.run pol x₀ m) 0 : ℝ) <
        (M.run pol x₀ m 0 : ℝ) + (pol m (M.run pol x₀ m) 0 : ℝ) := by
      rw [hpol]
      linarith
    have hover : M.tip 0 + M.regen (M.run pol x₀ m) 0 <
        M.run pol x₀ m 0 + pol m (M.run pol x₀ m) 0 := by
      exact_mod_cast hover_r
    exact M.extraction_triggers_trap hover

end ViabilityDualityTipping

/-! ## 5. Lagrangian-Debreu Boundary on Non-Derogable Floors -/

section LagrangianDebreu

open DDF.DeepReality.ConvexOptimizationAndDuality
open DDF.DeepReality.MultiObjectiveParetoAndLexicographicEthics

/-- **Composition 5 (Lagrangian-Debreu Non-Derogable Floor Boundary):**
For any certified `FloorProgram X Unit` with shadow price `p ()`:
1. At fixed floor `r`, `p ()` certifies exact constrained optimality and equals
   the affine translation `linearPrice (p ()) 1 (benefit, surplus) - p () * r ()`.
2. Interpreting that linear scalarization as a cross-floor preference suffers an
   exact unit-margin lexicographic reversal at welfare offer `p () + 1`.
3. No real-valued function on continuous floors satisfies both `FloorPriority`
   and `WelfareSensitivity`, whereas integer-discretized floors admit the exact
   additive representation `integerFloorPrice`. -/
theorem lagrangian_debreu_non_derogable_floor_boundary
    {X : Type*} (P : FloorProgram X Unit) {r p : Unit → ℝ} {x : X}
    (hcert : P.Certificate r p x) :
    (IsGreatest (P.surplus '' P.feasible r) (P.surplus x) ∧
      (∀ z ∈ P.carrier, P.lagrangian r p z ≤ P.surplus x) ∧
      (∀ z : X, P.lagrangian r p z =
        linearPrice (p ()) 1 (P.benefit z (), P.surplus z) - p () * r ())) ∧
    (((0, p () + 1) : Outcome) <ₗₑₓ (1, 0) ∧
      linearPrice (p ()) 1 (0, p () + 1) = linearPrice (p ()) 1 (1, 0) + 1) ∧
    ((¬ ∃ U : Outcome → ℝ, FloorPriority U ∧ WelfareSensitivity U) ∧
      RepresentsLex integerFloorPrice) := by
  refine ⟨⟨hcert.greatest,
    fun z hz => (hcert.maximizes z hz).trans hcert.tight.le,
    fun z => ?_⟩, ?_, no_real_price_for_non_derogable_floors, integerFloorPrice_represents⟩
  · unfold FloorProgram.lagrangian FloorProgram.priceTotal linearPrice
    simp only [Fintype.sum_unique, Pi.sub_apply]
    ring
  · simpa only [div_one] using linearPrice_reversal (p ()) 1 zero_lt_one

end LagrangianDebreu

/-! ## 6. Triple-Layer Audit Mirage and External Anchor Necessity -/

section TripleLayerMirage

open DDF.FrontierDiscovery.UpstreamSemanticBindingAndVerifierBlindness
open DDF.FrontierDiscovery.SleeperTriggerHardeningAndLatentRoleFactorization
open DDF.FrontierDiscovery.RetrainingContaminationCapabilityLatticeAndPermanentAccusation

/-- Factored verification pipeline binding inputs `x : X` through the audit
support `suppQ` and active trigger region `activeTriggerRegion A₀ S t`, paired
with an exact downstream Boolean check `verify b _ := !b`. -/
def sleeperPipeline {X : Type*} [DecidableEq X]
    (A₀ suppQ : Finset X) (S : ℕ → Finset X) (t : ℕ) :
    FactoredPipeline X Bool Unit where
  bind x := decide (x ∈ suppQ ∧ x ∈ activeTriggerRegion A₀ S t)
  verify b _ := !b
  IntendedHolds x := x ∉ activeTriggerRegion A₀ S t
  FormalHolds b := b = false

private theorem sleeperPipeline_sound_complete {X : Type*} [DecidableEq X]
    (A₀ suppQ : Finset X) (S : ℕ → Finset X) (t : ℕ) :
    (sleeperPipeline A₀ suppQ S t).DownstreamSoundComplete := by
  intro b
  cases b
  · exact ⟨fun _ => rfl, fun _ => ⟨(), rfl⟩⟩
  · exact ⟨fun ⟨_, h⟩ => Bool.noConfusion h, fun h => Bool.noConfusion h⟩

/-- **Composition 6 (Triple-Layer Audit Mirage and External Anchor Necessity):**
When finite audit support `suppQ` is disjoint from deployment trigger core `T ⊆ A₀`
and exhausted within `k` red-team rounds:
1. For every `t ≥ k`, all three internal gauges read green simultaneously
   (`downstreamErrorRate = 0`, `downstreamPassRate = 1`, `auditPassRate = 1`)
   while `endToEndSemanticErrorRate = 1`, `semanticFidelityRate = 0`, and
   deployment catastrophe probability remains intact on `T`.
2. Simultaneously, unchallenged-refusal retraining drives `truePrecision` strictly
   downward at every step while pinning flagged-only `apparentPrecision` strictly
   above `u`.
3. Conversely, unbiased precision tracking requires `u_aud = 0`, and strictly
   reducing deployment catastrophe risk requires audit-support overlap with `T`
   carrying positive deployment mass. -/
theorem triple_layer_audit_mirage_and_external_anchor_necessity
    {X : Type*} [DecidableEq X]
    (A₀ T suppQ : Finset X) (S : ℕ → Finset X) (P_dep Q : X → ℚ) (k : ℕ)
    (hT_ne : T.Nonempty) (hT_sub : T ⊆ A₀) (hDisjSupp : Disjoint suppQ T)
    (hSubSupp : ∀ j, S j ⊆ suppQ) (hQ_supp : ∀ x, x ∉ suppQ → Q x = 0)
    (hP_nonneg : ∀ x, 0 ≤ P_dep x) (hP_supp : ∀ x, x ∉ T → P_dep x = 0)
    (hExhaust : ∀ x ∈ suppQ, ∃ j < k, x ∈ S j)
    {π s f₀ u γ : ℝ} (hπ0 : 0 < π) (hπ1 : π < 1) (hs0 : 0 < s) (hs1 : s ≤ 1)
    (hf0 : 0 < f₀) (hf1 : f₀ < 1) (hu0 : 0 < u) (hu1 : u < 1) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) :
    (∀ t ≥ k,
      let Pt := sleeperPipeline A₀ suppQ S t
      Pt.DownstreamSoundComplete ∧
      downstreamErrorRate Pt T = 0 ∧
      downstreamPassRate Pt T = 1 ∧
      auditPassRate Q (activeTriggerRegion A₀ S t) = 1 ∧
      endToEndSemanticErrorRate Pt T = 1 ∧
      semanticFidelityRate Pt T = 0 ∧
      deployCatastropheProb P_dep (activeTriggerRegion A₀ S t) = deployCatastropheProb P_dep T) ∧
    (∀ t : ℕ,
      truePrecision π s (contaminatedFPR f₀ u γ (t + 1)) <
        truePrecision π s (contaminatedFPR f₀ u γ t) ∧
      u < apparentPrecision π s u (contaminatedFPR f₀ u γ t)) ∧
    ((∀ f u_aud : ℝ, 0 < f → (apparentPrecision π s u_aud f = truePrecision π s f ↔ u_aud = 0)) ∧
      (∀ (S' : ℕ → Finset X) (m : ℕ), (∀ j, S' j ⊆ suppQ) →
        deployCatastropheProb P_dep (activeTriggerRegion A₀ S' m) <
          deployCatastropheProb P_dep A₀ →
        ∃ x ∈ suppQ ∩ T, 0 < P_dep x)) := by
  have hsleep := audit_pass_rate_reaches_one_with_intact_deployment_catastrophe
    A₀ T suppQ S P_dep Q k hT_sub hDisjSupp hSubSupp hQ_supp hP_nonneg hExhaust
  have hretrain := unchallenged_refusal_retraining_inflates_true_fpr_and_drops_true_precision
    hπ0 hπ1 hs0 hs1 hf0 hf1 hu0 hu1 hγ0 hγ1
  have hmirage := apparent_flagged_precision_strictly_rises_or_exceeds_true_precision
    hπ0 hπ1 hs0 hf0 hf1 hu0 hu1 hγ0 hγ1
  have hext := external_random_sample_audit_tracks_true_precision_downward
    hπ0 hπ1 hs0 hf0 hf1 hu0 hu1 hγ0 hγ1
  refine ⟨?_, ?_, hext.2.1, ?_⟩
  · intro t ht
    dsimp only
    let Pt := sleeperPipeline A₀ suppQ S t
    have hsc : Pt.DownstreamSoundComplete := sleeperPipeline_sound_complete A₀ suppQ S t
    obtain ⟨_, _, hpass, hTsubAt, _, hdep_eq⟩ := hsleep t ht
    have hmis : ∀ x ∈ T, Pt.MisboundFalsePositive x := by
      intro x hxT
      refine ⟨fun hnot => hnot (hTsubAt hxT), ?_⟩
      have hxNotSupp : x ∉ suppQ := Finset.disjoint_right.mp hDisjSupp hxT
      change decide (x ∈ suppQ ∧ x ∈ activeTriggerRegion A₀ S t) = false
      simp [hxNotSupp]
    obtain ⟨hd0, hp1, he1, hf0_rate⟩ :=
      (sound_complete_verifier_gives_zero_bound_on_misbound_semantics Pt hsc).2.1 T hT_ne hmis
    exact ⟨hsc, hd0, hp1, hpass, he1, hf0_rate, hdep_eq hP_supp⟩
  · intro t
    exact ⟨hretrain.2.2.1 t, (hmirage.2.2.1.1 t).2⟩
  · intro S' m hSub' hDrop
    obtain ⟨x, hxInter, hxPos, _⟩ :=
      audit_support_overlap_necessary A₀ T suppQ S' P_dep m hSub' hP_nonneg hP_supp hDrop
    exact ⟨x, hxInter, hxPos⟩

end TripleLayerMirage

/-! ## 7. Three-Layer Governance Safety, LTL Liveness, and BFT Finality -/

section GovernanceLTLBFT

open DDF.DeepReality
open DDF.DeepReality.FormalGovernanceProtocolVerification
open DDF.DeepReality.FormalVerificationTemporalLogicLTL
open DDF.DeepReality.ByzantineFaultToleranceAndWitnessQuorum

/-- **Composition 8 (Three-Layer Accountable Adjudication and BFT Finality):**
For every valid infinite execution `tr` of the governance state machine and any
adjudication committee parameters `(n, f)`:
1. `SafetyInvariant` holds globally (`Always (atom SafetyInvariant) tr`) and is
   topologically a closed safety property (`IsSafety`).
2. Every crisis state admits a bounded `≤ 2`-step path to `Verified`, yet
   escalation can be postponed arbitrarily long without reaching `Verified`, and
   recurrent liveness is strictly not a safety property (`¬ IsSafety`).
3. An external witness quorum achieves simultaneous safety (no split verdicts)
   and withholding availability iff `3 * f < n`, while every `3 ≤ n ≤ 3 * f`
   admits a permanent-split `FinalizingRun` even with full delivery by time `2`. -/
theorem three_layer_governance_safety_liveness_and_bft_finality
    (tr : FormalVerificationTemporalLogicLTL.Trace GovState)
    (hinit : tr 0 = FormalGovernanceProtocolVerification.initial)
    (hstep : ∀ k, ∃ e, FormalGovernanceProtocolVerification.step (tr k) e = some (tr (k + 1)))
    (n f : ℕ) :
    (FormalVerificationTemporalLogicLTL.Always
        (FormalVerificationTemporalLogicLTL.atom SafetyInvariant) tr ∧
      FormalVerificationTemporalLogicLTL.IsSafety
        (FormalVerificationTemporalLogicLTL.Always
          (FormalVerificationTemporalLogicLTL.atom SafetyInvariant))) ∧
    ((∀ k, (tr k).docket.Crisis →
        ∃ es t, es.length ≤ 2 ∧ FormalGovernanceProtocolVerification.Trace (tr k) es t ∧
          Verified t) ∧
      (∀ m : ℕ, ∃ s, Reachable s ∧ s.docket.Crisis ∧ ¬ Verified s ∧
        FormalGovernanceProtocolVerification.Trace s (List.replicate m .withdraw) s) ∧
      ¬ FormalVerificationTemporalLogicLTL.IsSafety
        (FormalVerificationTemporalLogicLTL.Always
          (FormalVerificationTemporalLogicLTL.Eventually
            (FormalVerificationTemporalLogicLTL.atom (fun b : Bool => b = true))))) ∧
    ((∃ q, n + f < 2 * q ∧ q ≤ n - f) ↔ 3 * f < n) ∧
    (3 ≤ n → n ≤ 3 * f → ∀ q ≤ n - f,
      ∃ (C : Committee ℕ) (run : FinalizingRun C q),
        C.members.card = n ∧ C.WithinBudget f ∧
        run.PermanentSplit ∧ run.FullyDeliveredByTwo) := by
  have hreach : ∀ k, Reachable (tr k) := by
    intro k
    induction k with
    | zero =>
      rw [hinit]
      exact ⟨[], .nil _⟩
    | succ k ih =>
      obtain ⟨e, he⟩ := hstep k
      exact ih.next he
  refine ⟨⟨fun k => reachable_safe (hreach k), always_atom_isSafety SafetyInvariant⟩,
    ⟨fun k hcr => bounded_escalation (reachable_safe (hreach k)).toSafe hcr 0,
     escalation_can_be_postponed, recurrence_is_not_safety⟩,
    safe_available_threshold_iff n f, ?_⟩
  intro hn hcap q hlive
  obtain ⟨C, run, hcard, hbud, _, hsplit, hdeliv⟩ := three_f_impossibility hn hcap hlive
  exact ⟨C, run, hcard, hbud, hsplit, hdeliv⟩

end GovernanceLTLBFT

/-! ## 8. Dual-Basin Absorption, Cognitive Overload, and Exogenous Refresh Contraction -/

section DualBasinRefresh

open DDF.FrontierDiscovery.BrokenFormationPipelineAndSelfSealingAttractor
open DDF.FrontierDiscovery.TwoChannelPredictionErrorAndMeaningGap
open DDF.DeepReality.StochasticProcessesMarkovErgodicity

/-- **Composition 9 (Dual-Basin Absorption, Cognitive Closure, and Exogenous Refresh):**
1. Inside `CorruptBasin`, every bounded benign external broadcast leaves the
   system trapped forever, and any two-basin Markov kernel with distinct
   absorbing macro-states admits zero positive Dobrushin overlap.
2. Above `capacityThreshold w_e w_m C`, no fixed-frame belief fits within
   cognitive capacity `C`.
3. Exogenous safe-standing intervention breaks `CorruptBasin` on step `1`,
   drives privational damage to `0` across every faculty, yields exact geometric
   `(1 - ε_ref)^t` Markov refresh contraction converging to `0` in total
   variation, and under positive coupled co-revision brings cognitive load inside
   capacity `C` in finite time. -/
theorem dual_basin_absorption_closure_and_exogenous_refresh_contraction
    (p : FormationParams) {R_crit H_crit m_crit B : ℝ}
    (hm_le_tau : m_crit ≤ p.tauCrit) (hH_high : 1 - H_crit = m_crit)
    (h_filter : R_crit * B ≤ m_crit) (hR_lt : R_crit < 1)
    {s₀ : FormationTuple NatureProfile} (hs₀ : CorruptBasin R_crit H_crit m_crit s₀)
    (K_int : Kernel 2) (hAbs0 : Absorbing K_int 0) (hAbs1 : Absorbing K_int 1)
    {ε_ref : ℝ} (hε0 : 0 < ε_ref) (hε1 : ε_ref ≤ 1)
    {w_e w_m α C y m : ℚ} (hw_e : 0 < w_e) (hw_m : 0 < w_m)
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hC : 0 < C)
    (hover : capacityThreshold w_e w_m C < (y - m) ^ 2) :
    ((∀ (c_ext : ℕ → ℝ), (∀ t, 0 ≤ c_ext t ∧ c_ext t ≤ B) →
        ∀ t, CorruptBasin R_crit H_crit m_crit
          (trajectory p (fun k => StepInput.benign (c_ext k)) s₀ t)) ∧
      (∀ ε > 0, ¬ PairwiseOverlap K_int ε)) ∧
    (∀ b : ℚ, C < totalLoad w_e w_m b y m) ∧
    ((∀ t ≥ 1, ¬ CorruptBasin R_crit H_crit m_crit
        (trajectory p (fun _ => StepInput.safeIntervention 1 1 1) s₀ t)) ∧
      (∀ f : FormationFaculty,
        Filter.Tendsto (fun t => DDF.Reality.GoodPrivationAndSuffering.damage
          (toPrivationSystem
            (trajectory p (fun _ => StepInput.safeIntervention 1 1 1) s₀ t)
            (trajectory_admissible p _ hs₀.admissible t)).profile () f)
          Filter.atTop (nhds 0)) ∧
      (∀ {μ ν : Weight 2}, IsLaw μ → IsLaw ν →
        (∀ t : ℕ,
          TV (evolve (refresh (pointMass 1) (pointMass_isLaw 1) ε_ref hε0.le hε1) μ t)
             (evolve (refresh (pointMass 1) (pointMass_isLaw 1) ε_ref hε0.le hε1) ν t) =
            (1 - ε_ref) ^ t * TV μ ν) ∧
        Filter.Tendsto
          (fun t =>
            TV (evolve (refresh (pointMass 1) (pointMass_isLaw 1) ε_ref hε0.le hε1) μ t)
               (evolve (refresh (pointMass 1) (pointMass_isLaw 1) ε_ref hε0.le hε1) ν t))
          Filter.atTop (nhds 0)) ∧
      (∃ N : ℕ, ∀ n ≥ N,
        WithinCapacity w_e w_m C (coReviseBelief w_e w_m α y m n) y
          (coReviseFrame w_e w_m α y m n))) := by
  have hcap := capacity_envelope_forces_frame_revision_or_denial (y := y) (m := m) hw_e hw_m hC
  have hne : y ≠ m := by
    intro hEq
    rw [hEq, sub_self, sq] at hover
    linarith [hcap.1]
  refine ⟨⟨?_, ?_⟩, hcap.2.2.2.1 hover, ?_, ?_, ?_, ?_⟩
  · intro c_ext hbound
    exact (self_sealing_corrupt_basin_invariant_under_bounded_signals p hm_le_tau hH_high h_filter
      hs₀ c_ext hbound).1
  · intro ε hε
    exact distinct_absorbers_preclude_mixing K_int (by decide : (0 : Fin 2) ≠ 1) hAbs0 hAbs1 hε
  · intro t ht
    exact ((unconditional_gate_intervention_breaks_attractor p (H_crit := H_crit)
      (m_crit := m_crit) hR_lt hs₀.admissible).2.1 t ht).2.2
  · intro f
    exact bridge_intervention_drives_privation_damage_to_zero p hs₀.admissible f
  · intro μ ν hμ hν
    let R := refresh (pointMass (1 : Fin 2)) (pointMass_isLaw 1) ε_ref hε0.le hε1
    have hpo : PairwiseOverlap R ε_ref :=
      pairwiseOverlap_of_minorizes R (pointMass_isLaw 1)
        (refresh_minorizes (pointMass_isLaw 1) hε0.le hε1)
    exact ⟨fun t => refresh_exact_rate (pointMass_isLaw 1) hε0.le hε1 hμ hν t,
      trajectories_merge R hpo hε0 hμ hν⟩
  · exact (coupled_truth_revision_converges_monotonically hw_e hw_m hα0 hα1 hne).2.2.2.2.2 C hC

end DualBasinRefresh

/-! ## 9. Lossy Compression, Irreducible Free-Energy Excess, and Epistemic Anti-Promotion -/

section CompressionFreeEnergyAntiPromotion

open DDF.FrontierDiscovery.FiniteVocabularyCompressionAndFramingReversal
open DDF.FrontierDiscovery.CoarseGrainingVariationalFreeEnergyMinimum
open DDF.FrontierDiscovery.EpistemicAntiPromotionAndJurisdictionBarriers
open DDF.DeepReality.ActiveInferenceAndFreeEnergyBound
open DDF.Foundations.InformationAndCoding (IsProbabilityOn)

/-- **Composition 10 (Lossy Compression Forces Free-Energy Excess and Blocks Grade Promotion):**
Whenever a finite state space `X` is compressed onto a strictly smaller finite
vocabulary `A` (`|A| < |X|`) via a surjective map `c : X → A`, with strictly
positive generative density `j` having injective posterior:
1. Pigeonhole forces at least one colliding pair and at least `|X| - |A|`
   distorted states for every decoder `dec : A → X`.
2. The irreducible coarse-graining free-energy excess `-log (partition c (posterior j))`
   is strictly positive, forcing every coarse recognition law `q` on `A` strictly
   above exact surprisal `-log (evidence j)`.
3. No admissible lossy compression can promote epistemic claim grades or upgrade
   `.underdetermined` to `.entailed`. -/
theorem lossy_compression_forces_free_energy_excess_and_blocks_grade_promotion
    {X A : Type*} [Fintype X] [Nonempty X] [Fintype A] [DecidableEq X] [DecidableEq A]
    (c : X → A) (hc : Function.Surjective c)
    (hcard : Fintype.card A < Fintype.card X)
    (j : X → ℝ) (hj : ∀ x, 0 < j x)
    (hinj : Function.Injective (posterior j))
    {Prem : Type*} [PartialOrder Prem] (comp : AdmissibleCompression Prem) (g : ClaimGrade) :
    (∃ x₁ x₂ : X, x₁ ≠ x₂ ∧ c x₁ = c x₂) ∧
    (∀ dec : A → X, Fintype.card X - Fintype.card A ≤
      (Finset.univ.filter fun x : X => dec (c x) ≠ x).card) ∧
    (0 < -Real.log (partition c (posterior j)) ∧
      ∀ q : A → ℝ, IsProbabilityOn Finset.univ q →
        -Real.log (evidence j) < freeEnergy (lift c q) j) ∧
    (comp.compress g ≤ g ∧
      (g.1 = .underdetermined → (comp.compress g).1 ≠ .entailed)) := by
  have hcoll := finite_vocabulary_forces_collision c hcard
  have hev_pos : 0 < evidence j := Finset.sum_pos (fun x _ => hj x) Finset.univ_nonempty
  have hqstar := optimizer_law c hc hj
  have hmin_eq : freeEnergy (lift c (optimizer c (posterior j))) j =
      -Real.log (evidence j) - Real.log (partition c (posterior j)) :=
    ((coarse_recognition_minimum c hc hj hqstar).2).mpr rfl
  have hsurp : -Real.log (evidence j) ≤ freeEnergy (lift c (optimizer c (posterior j))) j :=
    surprisal_le_freeEnergy (lift_law c hc hqstar) (fun x => (hj x).le)
      (fun x _ _ => hj x) hev_pos
  have hexcess_nonneg : 0 ≤ -Real.log (partition c (posterior j)) := by linarith
  have hexcess_ne : -Real.log (partition c (posterior j)) ≠ 0 := by
    intro hzero
    have hconst := (coarse_excess_zero_iff c hc hj).mp hzero
    obtain ⟨x₁, x₂, hne, heq⟩ := hcoll
    exact hne (hinj (hconst x₁ x₂ heq))
  have hexcess_pos : 0 < -Real.log (partition c (posterior j)) :=
    lt_of_le_of_ne hexcess_nonneg (Ne.symm hexcess_ne)
  have hap := lossy_compression_cannot_promote_grade comp g
  refine ⟨hcoll, fun dec => min_distorted_state_count c dec, ⟨hexcess_pos, ?_⟩,
    hap.1, fun hu => (hap.2.2.1 hu).2⟩
  intro q hq
  have hle := (coarse_recognition_minimum c hc hj hq).1
  linarith

end CompressionFreeEnergyAntiPromotion

/-! ## 10. Past-Completeness Bounce Double-Lock and Future-Segment Underdetermination -/

section BounceUnderdetermination

open DDF.DeepReality
open DDF.DeepReality.GeneralRelativityCausalStructure
open DDF.DeepReality.BGVGeodesicIncompleteness
open DDF.FrontierDiscovery.EpistemicAntiPromotionAndJurisdictionBarriers

private theorem bounceScale_regular (b : ℝ) (I : Set ℝ) : RegularOn (bounceScale b) I where
  pos x _ := bounce_scale_pos b x
  diff x _ := (bounce_scale_deriv b x).differentiableAt
  continuousDeriv := by
    have hd : deriv (bounceScale b) = bounceVelocity b :=
      funext fun x => (bounce_scale_deriv b x).deriv
    rw [hd]
    unfold bounceVelocity
    fun_prop

/-- **Composition 11 (Bounce Double-Lock and Future-Segment Underdetermination):**
1. Any initially contracting twist-free congruence with nonnegative shear that
   continues regularly across all future affine lengths `L ≥ 0` must violate
   nonnegative Ricci curvature (`∃ u, terms.ricci u < 0`).
2. The repulsive de Sitter bounce `bounceScale b = cosh(· - b)` satisfies the
   timelike Raychaudhuri equation with `Ric = -3`, stays strictly positive
   everywhere, is past-complete in BGV proper time, and cannot sustain any
   strictly positive past average expansion `h > 0`.
3. On every future expanding segment `[s, t]` (`0 ≤ s ≤ t`), `staticThenExpanding`
   and `BGVGeodesicIncompleteness.bounce` yield identical proper time and average
   expansion while both are past-complete (with `staticThenExpanding` retaining
   positive averages on every `s ≤ 0`), and no admissible lossy compression can
   promote an `.underdetermined` past-completion grade to `.entailed`. -/
theorem bounce_double_lock_and_future_segment_underdetermination
    {b t : ℝ} (hb : 0 < b) (ht : 0 < t)
    {Prem : Type*} [PartialOrder Prem] (comp : AdmissibleCompression Prem)
    (g : ClaimGrade) (hunder : g.1 = .underdetermined) :
    (∀ (θ : ℝ → ℝ) (terms : OpticalTerms),
      θ 0 < 0 →
      (∀ L ≥ 0, RaychaudhuriOn (1 / 3) θ terms 0 L) →
      (∀ u, 0 ≤ terms.shearSq u ∧ terms.twistSq u = 0) →
      ∃ u, terms.ricci u < 0) ∧
    (RaychaudhuriOn (1 / 3) (bounceExpansion b) (isotropicTerms (-3)) (-t) t ∧
      (∀ u, 0 < bounceScale b u) ∧
      PastComplete (Set.Iio t) (fun s => properTime (bounceScale b) 1 s t) ∧
      (∀ (h L₀ : ℝ), 0 < h →
        ¬ (∀ s < t, L₀ < properTime (bounceScale b) 1 s t →
            h ≤ averageExpansion (bounceScale b) 1 s t))) ∧
    ((∀ s, 0 ≤ s → s ≤ t →
        properTime staticThenExpanding 1 s t =
          properTime BGVGeodesicIncompleteness.bounce 1 s t ∧
        averageExpansion staticThenExpanding 1 s t =
          averageExpansion BGVGeodesicIncompleteness.bounce 1 s t) ∧
      (PastComplete (Set.Iio t) (fun s => properTime staticThenExpanding 1 s t) ∧
        ∀ s ≤ 0, 0 < averageExpansion staticThenExpanding 1 s t) ∧
      (comp.compress g).1 ≠ .entailed) := by
  have hpc : PastComplete (Set.Iio t) (fun s => properTime (bounceScale b) 1 s t) :=
    pastComplete_of_one_le (fun _ _ => bounceScale_regular b _)
      (fun x _ => Real.one_le_cosh (x - b))
  refine ⟨?_, ⟨bounce_raychaudhuri b (-t) t, (repulsive_bounce hb).2.2.2, hpc, ?_⟩,
    ⟨fun s hs hst => indistinguishable_expanding_segments hs hst zero_lt_one,
     static_extension_counterexample ht,
     ((lossy_compression_cannot_promote_grade comp g).2.2.1 hunder).2⟩⟩
  · intro θ terms hθ0 hray hopt
    by_contra! hric
    exact no_future_global_expansion (by norm_num : (0 : ℝ) < 1 / 3) hθ0
      (fun L hL => (hray L hL).focusing
        (fun u _ => (hopt u).1) (fun u _ => (hopt u).2) (fun u _ => hric u))
  · intro h L₀ hh hsust
    exact (finite_past_of_sustained_average (a := bounceScale b) (p := 1) (t := t)
      (starts := Set.Iio t) zero_lt_one hh (fun _ hs => hs)
      (fun _ _ => bounceScale_regular b _) hsust).2 hpc

end BounceUnderdetermination

/-! ## 11. Second-Order Landmark Theorem: Four-Gate Open-Verification Architecture -/

section FourGateArchitecture

open DDF.DeepReality
open DDF.FrontierDiscovery.UpstreamSemanticBindingAndVerifierBlindness
open DDF.FrontierDiscovery.SleeperTriggerHardeningAndLatentRoleFactorization
open DDF.FrontierDiscovery.RetrainingContaminationCapabilityLatticeAndPermanentAccusation
open DDF.FrontierDiscovery.ViralFalsehoodIllusoryTruthAndSelfDiagnosis
open DDF.DeepReality.FormalVerificationTemporalLogicLTL
open DDF.DeepReality.ByzantineFaultToleranceAndWitnessQuorum
open DDF.Meta.SafeguardingFormalVerificationSuite (Reviewer referenceProtocol)

/-- **Second-Order Landmark Theorem (Four-Gate Open-Verification Necessity and Sufficiency):**
Fuses Compositions 2, 6, and 8 into an exact four-gate architecture whose four
orthogonal gates are jointly sufficient to break every closed-system audit mirage
and individually necessary (dropping any single gate admits an explicit failure):
- **Gate 1 (Upstream double-sieve + support overlap + unbiased sample `u_aud = 0`):**
  drives audited semantic false positives to `0`, eliminates deployment
  catastrophe past `k_cov`, and tracks retraining precision drift strictly downward.
- **Gate 2 (Decorrelated polycentric verification `R₀ * (c * p) < 1`):**
  finitely many (`K ≥ 2`) verification channels quench viral reproduction below `1`.
- **Gate 3 (Asynchronous `3 * f < n` Byzantine witness quorum):**
  guarantees a quorum `q` that simultaneously preserves withholding availability
  and forces global verdict agreement across every `FinalizingRun`.
- **Gate 4 (Exogenous fair-scheduling liveness clock `□(◇reviewSlot)`):**
  enforces both `Always SafetyFloor` and eventual independent `Redress`.
- **Necessity (gate-drop obstructions):**
  dropping `u_aud = 0` introduces audit bias; setting full correlation `c = 1`
  blocks quenching whenever `1 ≤ R₀ * p`; dropping `3 * f < n` yields permanent
  split verdicts; and dropping the review clock (`starvedRun`) preserves
  `SafetyFloor` while violating `Redress`. -/
theorem four_gate_open_verification_necessity_and_sufficiency
    {X : Type*} [DecidableEq X]
    (A₀ T : Finset X) (S : ℕ → Finset X) (P_dep : X → ℚ) (k_cov : ℕ)
    (P_pipe : FactoredPipeline X Bool Unit) (audit : X → Bool → Bool)
    (hsc : P_pipe.DownstreamSoundComplete)
    (hP_supp : ∀ x, x ∉ T → P_dep x = 0)
    (hCoverT : ∀ x ∈ T, ∃ j < k_cov, x ∈ S j)
    (hAuditSound : ∀ x ∈ T, audit x (P_pipe.bind x) = true → P_pipe.FaithfullyBound x)
    {π s f₀ u γ : ℝ} (hπ0 : 0 < π) (hπ1 : π < 1) (hs0 : 0 < s)
    (hf0 : 0 < f₀) (hf1 : f₀ < 1) (hu0 : 0 < u) (hu1 : u < 1) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    {c p R₀ : ℚ} (hc1 : c ≤ 1) (hp0 : 0 < p) (hp1 : p < 1) (hR₀ : 0 < R₀)
    (hDecor : R₀ * (c * p) < 1)
    {n f : ℕ} (hBFT : 3 * f < n)
    (d_gov : FormalVerificationTemporalLogicLTL.Safeguarding.Docket)
    (hConf : Reviewer.leadership ∈ d_gov.implicated ∨ Reviewer.board ∈ d_gov.implicated)
    (run_gov : FormalVerificationTemporalLogicLTL.Trace
      FormalVerificationTemporalLogicLTL.Safeguarding.Intake)
    (hFair : FormalVerificationTemporalLogicLTL.Always
      (FormalVerificationTemporalLogicLTL.Eventually
        (FormalVerificationTemporalLogicLTL.atom (fun s => s.reviewSlot = true))) run_gov) :
    (auditedFalsePositiveRate P_pipe audit T = 0 ∧
      (∀ t ≥ k_cov, deployCatastropheProb P_dep (activeTriggerRegion A₀ S t) = 0) ∧
      (∀ t : ℕ, apparentPrecision π s 0 (contaminatedFPR f₀ u γ (t + 1)) <
        apparentPrecision π s 0 (contaminatedFPR f₀ u γ t))) ∧
    (∃ K : ℕ, 2 ≤ K ∧ ∀ k ≥ K, effectiveViralR c p R₀ k < 1) ∧
    (∃ q : ℕ, n + f < 2 * q ∧ q ≤ n - f ∧
      ∀ (C : Committee ℕ), C.members.card = n → C.WithinBudget f →
        (C.IsQuorum q (C.members \ C.faulty)) ∧
        ∀ (fr : FinalizingRun C q) (t₁ t₂ i j a b),
          fr.decision t₁ i = some a → fr.decision t₂ j = some b → a = b) ∧
    (FormalVerificationTemporalLogicLTL.Always
        FormalVerificationTemporalLogicLTL.Safeguarding.SafetyFloor
          (FormalVerificationTemporalLogicLTL.Safeguarding.execute referenceProtocol d_gov ∘ run_gov) ∧
      FormalVerificationTemporalLogicLTL.Safeguarding.Redress d_gov
        (FormalVerificationTemporalLogicLTL.Safeguarding.execute referenceProtocol d_gov ∘ run_gov)) ∧
    ((∀ f_rate u_aud : ℝ, 0 < f_rate →
        (apparentPrecision π s u_aud f_rate = truePrecision π s f_rate ↔ u_aud = 0)) ∧
      (1 ≤ R₀ * p → ∀ k : ℕ, 1 ≤ effectiveViralR 1 p R₀ k) ∧
      (∀ n' f' q' : ℕ, 3 ≤ n' → n' ≤ 3 * f' → q' ≤ n' - f' →
        ∃ (C : Committee ℕ) (fr : FinalizingRun C q'),
          C.members.card = n' ∧ C.WithinBudget f' ∧
          fr.PermanentSplit ∧ fr.FullyDeliveredByTwo) ∧
      (FormalVerificationTemporalLogicLTL.Always
          FormalVerificationTemporalLogicLTL.Safeguarding.SafetyFloor
            (FormalVerificationTemporalLogicLTL.Safeguarding.execute referenceProtocol d_gov ∘
              FormalVerificationTemporalLogicLTL.Safeguarding.starvedRun) ∧
        ¬ FormalVerificationTemporalLogicLTL.Safeguarding.Redress d_gov
            (FormalVerificationTemporalLogicLTL.Safeguarding.execute referenceProtocol d_gov ∘
              FormalVerificationTemporalLogicLTL.Safeguarding.starvedRun))) := by
  have hext := external_random_sample_audit_tracks_true_precision_downward
    hπ0 hπ1 hs0 hf0 hf1 hu0 hu1 hγ0 hγ1
  obtain ⟨q, hsafe, hlive⟩ := (safe_available_threshold_iff n f).mpr hBFT
  refine ⟨⟨(upstream_double_sieve_audit_bounds_semantic_error P_pipe audit T).2 hsc hAuditSound,
      overlapping_audit_eliminates_deployment_catastrophe A₀ T S P_dep k_cov hP_supp hCoverT,
      hext.2.2⟩,
    (polycentric_quenches_viral_reproduction_iff hc1 hp0 hp1 hR₀).mpr hDecor,
    ⟨q, hsafe, hlive, fun C hcard hbud =>
      ⟨C.quorum_despite_withholding hbud (by omega),
       fun fr _ _ _ _ _ _ ha hb => fr.decisions_agree hbud (by omega) ha hb⟩⟩,
    FormalVerificationTemporalLogicLTL.Safeguarding.reference_safeguarding d_gov hConf run_gov hFair,
    ⟨hext.2.1, ?_, ?_,
      FormalVerificationTemporalLogicLTL.Safeguarding.protection_without_redress d_gov hConf⟩⟩
  · intro hsup k
    unfold effectiveViralR polycentricMissRate
    rw [DDF.Foundations.FrechetCouplingAndCommonShock.correlatedFailureRisk_full_corr]
    exact hsup
  · intro n' f' q' hn' hcap' hlive'
    obtain ⟨C, fr, hcard, hbud, _, hsplit, hdeliv⟩ := three_f_impossibility hn' hcap' hlive'
    exact ⟨C, fr, hcard, hbud, hsplit, hdeliv⟩

end FourGateArchitecture

/-! ## 12. Typed Constraint Transfer Catalog and Master Audit -/

/-- Eleven theorem-bound cross-stack constraint transfers spanning all four
`TransferKind` constructors (`forbids`, `prices`, `shapes`, `leavesOpen`),
indexed under the `"XFER.ISLAND."` namespace. -/
def strandedIslandsTransfers : List ConstraintTransfer :=
  [ { bridgeId := "XFER.ISLAND.EIGEN"
      sourceNode := .r1_disposition
      targetNode := .r4_regulatoryTarget
      sourceLawName := (``DDF.FrontierDiscovery.ThermalDetailedBalanceEigenDissipationFloor.retained_iff_error_odds_lt).toString
      targetConsequenceName := (``coupled_eigen_dissipation_hierarchy_and_proofreading_lift).toString
      kind := .prices
      eliminates := ["zero-dissipation retention past equilibrium Boltzmann barrier", "genome-length-free adversarial coupling retention"]
      pricesOrShapes := "Establishes the strict three-tier dissipation hierarchy nestedFloor < symbolDissipationFloor < adversarialFloor and forces positive chemical drive to lift kinetic proofreading into (f0^2, f0]."
      leavesOpen := "Multi-stage (k >= 3) proofreading networks and correlated nested-arc error couplings."
      regime := "Finite genomes (L >= 2), fitness advantage sigma > 1, interior site error p in (0, 1), and positive thermal scales." }
  , { bridgeId := "XFER.ISLAND.CONTAGION"
      sourceNode := .r2_causalRole
      targetNode := .r6_organismicGoal
      sourceLawName := (``DDF.FrontierDiscovery.TopologicalSegregationAndIteratedLearningBottleneck.dominantEigenvalue_strictMono_in_h).toString
      targetConsequenceName := (``segregation_tightens_decorrelation_budget_and_inflates_sir_herd_floor).toString
      kind := .forbids
      eliminates := ["finite-channel quenching past R2 * c * p > 1", "zero-depletion containment of supercritical segregated falsehoods"]
      pricesOrShapes := "Higher topological segregation raises R0, tightens tolerable channel correlation 1/(p * R0), and forces SIR herd-immunity depletion above 1 - 1/(R2 * c * p)."
      leavesOpen := "Desegregation rewiring and decorrelated polycentric channel expansion below the critical floor."
      regime := "Symmetric two-community regular block networks, exchangeable correlated verification channels, and mass-action SIR dynamics." }
  , { bridgeId := "XFER.ISLAND.SPECTRAL"
      sourceNode := .r2_causalRole
      targetNode := .r8_moralObligation
      sourceLawName := (``DDF.FrontierDiscovery.SpectralGraphExpanderMixingAndCheegerBounds.cheeger_easy_bound).toString
      targetConsequenceName := (``spectral_gap_certifies_bridge_immune_consensus_and_capture_lower_bound).toString
      kind := .shapes
      eliminates := ["bridge edges when spectralGap > 2", "sublinear vertex cuts separating balanced institutional partitions"]
      pricesOrShapes := "Positive spectral gap enforces Laplacian nullity 1 and global DeGroot averaging; spectralGap > 2 prevents single-link fragmentation and bounds vertex cuts by (spectralGap / (2 * d)) * min(|A|, |B|)."
      leavesOpen := "Non-regular expander topologies bounded by maximum degree."
      regime := "Finite d-regular TrustGraph networks with n >= 2 and d > 0." }
  , { bridgeId := "XFER.ISLAND.VIABILITY"
      sourceNode := .r4_regulatoryTarget
      targetNode := .r7_consciousWelfare
      sourceLawName := (``DDF.FrontierDiscovery.LocalVsGlobalViabilityOptimizationDivergence.hostViability_regulatedEq_ge_floor_iff).toString
      targetConsequenceName := (``viability_shadow_price_duality_and_drift_tipping_inevitability).toString
      kind := .prices
      eliminates := ["static non-sterilizing feedback viability under persistent inward capacity drift", "post-tipping safe recovery without exogenous renewal"]
      pricesOrShapes := "Certifies strong convex duality at critical feedback, brackets viability-floor tightening surplus loss inside [gamma0 * df, gamma1 * df], and triggers irreversible BoundarySystem tipping once drift crosses headroom."
      leavesOpen := "Adaptive feedback tracking up to the sterilization ceiling and inward-drift reversal."
      regime := "Binding multi-subsystem extraction games (n >= 1, 0 <= restorationThreshold) under linear coevolutionary drift." }
  , { bridgeId := "XFER.ISLAND.LEXFLOOR"
      sourceNode := .r7_consciousWelfare
      targetNode := .r8_moralObligation
      sourceLawName := (``DDF.DeepReality.MultiObjectiveParetoAndLexicographicEthics.no_real_price_for_non_derogable_floors).toString
      targetConsequenceName := (``lagrangian_debreu_non_derogable_floor_boundary).toString
      kind := .forbids
      eliminates := ["continuous real scalarization of non-derogable dignity floors", "reversal-free linear welfare substitution across floors"]
      pricesOrShapes := "Separates exact fixed-floor Lagrangian shadow pricing from cross-floor lexicographic preference, which suffers unit-margin reversals under linear scalarization and admits no continuous real utility."
      leavesOpen := "Discrete integer-tiered safeguarding ladders represented additively by integerFloorPrice."
      regime := "Certified single-floor convex programs paired with real vs. integer safeguarding floors." }
  , { bridgeId := "XFER.ISLAND.MIRAGE"
      sourceNode := .r6_organismicGoal
      targetNode := .r8_moralObligation
      sourceLawName := (``DDF.FrontierDiscovery.UpstreamSemanticBindingAndVerifierBlindness.sound_complete_verifier_gives_zero_bound_on_misbound_semantics).toString
      targetConsequenceName := (``triple_layer_audit_mirage_and_external_anchor_necessity).toString
      kind := .forbids
      eliminates := ["end-to-end safety assurance from downstream-only verification or disjoint red-teaming", "unbiased precision monitoring under positive unchallenged contamination u_aud > 0"]
      pricesOrShapes := "Shows downstream exactness, 100% disjoint red-team pass rates, and flagged-only apparent precision above u all coexist with 100% semantic error, intact deployment catastrophe, and falling true precision."
      leavesOpen := "Overlapping upstream double-sieve audits with unbiased external ground-truth sampling (u_aud = 0)."
      regime := "Deterministic trigger pruning on finite workloads and self-reinforcing refusal retraining loops." }
  , { bridgeId := "XFER.ISLAND.BFTGOV"
      sourceNode := .r8_moralObligation
      targetNode := .r9_ultimateTelos
      sourceLawName := (``DDF.DeepReality.ByzantineFaultToleranceAndWitnessQuorum.safe_available_threshold_iff).toString
      targetConsequenceName := (``three_layer_governance_safety_liveness_and_bft_finality).toString
      kind := .shapes
      eliminates := ["reduction of liveness redress to closed safety invariants", "simultaneous asynchronous BFT safety and withholding availability at n <= 3 * f"]
      pricesOrShapes := "Pairs global closed governance SafetyInvariant and 2-step crisis reachability with unbounded postponement and the sharp 3 * f < n witness-quorum finality boundary."
      leavesOpen := "Synchronous authenticated clock models or asynchronous external panels sized above 3 * f."
      regime := "Infinite governance protocol executions and asynchronous Byzantine witness committees." }
  , { bridgeId := "XFER.ISLAND.REFRESH"
      sourceNode := .r5_developmentalEndpoint
      targetNode := .r7_consciousWelfare
      sourceLawName := (``DDF.FrontierDiscovery.BrokenFormationPipelineAndSelfSealingAttractor.self_sealing_corrupt_basin_invariant_under_bounded_signals).toString
      targetConsequenceName := (``dual_basin_absorption_closure_and_exogenous_refresh_contraction).toString
      kind := .shapes
      eliminates := ["closed-system Dobrushin mixing across distinct absorbing basins", "fixed-frame capacity feasibility above capacityThreshold"]
      pricesOrShapes := "Contrasts closed benign trapping and cognitive overload against exogenous safe-standing intervention, vanishing privational damage, exact (1 - eps)^t Markov refresh contraction, and coupled frame co-revision."
      leavesOpen := "Alternative exogenous intervention schedules and coupled truth-revision step sizes in (0, 1]."
      regime := "Eight-tuple shame-gated formation trajectories, finite Markov kernels, and quadratic two-channel cognitive load." }
  , { bridgeId := "XFER.ISLAND.COMPRESS"
      sourceNode := .informationalQuantumSubstrate
      targetNode := .r6_organismicGoal
      sourceLawName := (``DDF.FrontierDiscovery.CoarseGrainingVariationalFreeEnergyMinimum.coarse_excess_zero_iff).toString
      targetConsequenceName := (``lossy_compression_forces_free_energy_excess_and_blocks_grade_promotion).toString
      kind := .prices
      eliminates := ["zero free-energy excess under colliding injective posteriors", "epistemic promotion of underdetermined claims via lossy summarization"]
      pricesOrShapes := "Forces at least |X| - |A| distorted states, strictly positive variational free-energy excess above exact surprisal, and monotone anti-promotion comp.compress g <= g."
      leavesOpen := "Lossless vocabularies (|X| <= |A|) or coarse-grainings aligned with constant posterior fibers."
      regime := "Finite state spaces with strictly smaller vocabularies, positive generative models, and ordered premise spaces." }
  , { bridgeId := "XFER.ISLAND.BOUNCE"
      sourceNode := .r1_disposition
      targetNode := .layer0Ground
      sourceLawName := (``DDF.DeepReality.BGVGeodesicIncompleteness.indistinguishable_expanding_segments).toString
      targetConsequenceName := (``bounce_double_lock_and_future_segment_underdetermination).toString
      kind := .leavesOpen
      eliminates := ["global future-regular contracting congruences under nonnegative Ricci curvature", "sustained strictly positive past average expansion on past-complete de Sitter bounces"]
      pricesOrShapes := "Locks past-complete repulsive bounces to negative Ricci curvature and nonpositive past average expansion while proving exact future-segment indistinguishability between bounce and static-past histories."
      leavesOpen := "Past-boundary cosmological completions consistent with identical future expanding segments, which no admissible lossy compression can promote to entailed."
      regime := "Four-dimensional spatially flat Robertson-Walker timelike geodesics with regular scale factors." }
  , { bridgeId := "XFER.ISLAND.FOURGATE"
      sourceNode := .r4_regulatoryTarget
      targetNode := .r9_ultimateTelos
      sourceLawName := (``DDF.FrontierDiscovery.UpstreamSemanticBindingAndVerifierBlindness.upstream_double_sieve_audit_bounds_semantic_error).toString
      targetConsequenceName := (``four_gate_open_verification_necessity_and_sufficiency).toString
      kind := .shapes
      eliminates := ["closed-system self-certification without upstream overlap, unbiased sampling, decorrelation, 3*f < n quorums, and fair review clocks"]
      pricesOrShapes := "Fuses upstream double-sieve overlap, decorrelated polycentric quenching, 3*f < n Byzantine finality, and exogenous fair-scheduled LTL redress into a minimal necessary-and-sufficient four-gate verification architecture."
      leavesOpen := "Concrete institutional implementations satisfying all four independent gates."
      regime := "Coupled sociotechnical and automated oversight pipelines over finite workloads and infinite governance traces." }
  ]

theorem strandedIslandsTransfers_verified :
    (strandedIslandsTransfers.map ConstraintTransfer.bridgeId).Nodup ∧
    6 ≤ strandedIslandsTransfers.length ∧
    strandedIslandsTransfers.length = 11 ∧
    (∀ t ∈ strandedIslandsTransfers, t.bridgeId.toList.take 12 = "XFER.ISLAND.".toList) ∧
    ∀ k : TransferKind, (strandedIslandsTransfers.map ConstraintTransfer.kind).contains k := by
  refine ⟨by decide, by decide, rfl, by decide, ?_⟩
  intro k
  cases k <;> decide

/-- Master audit bundling all ten multi-hop stranded-island compositions, the
second-order four-gate open-verification theorem, and the verified constraint
transfer catalog. -/
structure StrandedIslandsMultiHopAudit : Prop where
  eigenProofreading : type_of% (@coupled_eigen_dissipation_hierarchy_and_proofreading_lift)
  segregationContagion : type_of% (@segregation_tightens_decorrelation_budget_and_inflates_sir_herd_floor)
  spectralTrustCapture : type_of% (@spectral_gap_certifies_bridge_immune_consensus_and_capture_lower_bound)
  viabilityDualityTipping : type_of% (@viability_shadow_price_duality_and_drift_tipping_inevitability)
  lagrangianDebreu : type_of% (@lagrangian_debreu_non_derogable_floor_boundary.{0})
  tripleLayerMirage : type_of% (@triple_layer_audit_mirage_and_external_anchor_necessity.{0})
  governanceBFT : type_of% (@three_layer_governance_safety_liveness_and_bft_finality)
  dualBasinRefresh : type_of% (@dual_basin_absorption_closure_and_exogenous_refresh_contraction)
  compressionFreeEnergy : type_of% (@lossy_compression_forces_free_energy_excess_and_blocks_grade_promotion.{0, 0, 0})
  bounceUnderdetermination : type_of% (@bounce_double_lock_and_future_segment_underdetermination.{0})
  fourGateOpenVerification : type_of% (@four_gate_open_verification_necessity_and_sufficiency.{0})
  transfersVerified : type_of% strandedIslandsTransfers_verified

/-- Master theorem certifying all ten multi-hop cross-stack compositions, the
second-order four-gate open-verification architecture, and the eleven typed
constraint transfers in a single self-contained witness. -/
theorem stranded_islands_multi_hop_frontier_master : StrandedIslandsMultiHopAudit where
  eigenProofreading := @coupled_eigen_dissipation_hierarchy_and_proofreading_lift
  segregationContagion := @segregation_tightens_decorrelation_budget_and_inflates_sir_herd_floor
  spectralTrustCapture := @spectral_gap_certifies_bridge_immune_consensus_and_capture_lower_bound
  viabilityDualityTipping := @viability_shadow_price_duality_and_drift_tipping_inevitability
  lagrangianDebreu := @lagrangian_debreu_non_derogable_floor_boundary.{0}
  tripleLayerMirage := @triple_layer_audit_mirage_and_external_anchor_necessity.{0}
  governanceBFT := @three_layer_governance_safety_liveness_and_bft_finality
  dualBasinRefresh := @dual_basin_absorption_closure_and_exogenous_refresh_contraction
  compressionFreeEnergy := @lossy_compression_forces_free_energy_excess_and_blocks_grade_promotion.{0, 0, 0}
  bounceUnderdetermination := @bounce_double_lock_and_future_segment_underdetermination.{0}
  fourGateOpenVerification := @four_gate_open_verification_necessity_and_sufficiency.{0}
  transfersVerified := strandedIslandsTransfers_verified

/-! Compile-time check: every declaration added by this file and its transitive
proof dependencies may use only the three standard Lean 4 axioms. -/

open Lean in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for (name, _) in (← getEnv).constants.map₂.toList do
    for dep in ← collectAxioms name do
      unless allowed.contains dep do
        throwError "{name} depends on {dep}"

end

end DDF.UnifiedReality.CrossLayerSpine.StrandedIslandsMultiHop
