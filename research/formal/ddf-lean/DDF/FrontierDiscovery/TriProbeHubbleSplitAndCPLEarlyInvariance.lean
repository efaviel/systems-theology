import Mathlib.Tactic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Order.Filter.Tendsto
import Mathlib.Topology.Algebra.Group.ContinuousDiv
import Mathlib.Topology.Algebra.Monoid.Defs
import Mathlib.Topology.ContinuousOn
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Neighborhoods
import Mathlib.Topology.NhdsWithin
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Order.DenselyOrdered
import DDF.Kernel.EmpiricalCalibrationFoundations

/-!
# Tri-Probe Hubble Local Split and CPL Dark-Energy Early-Time Invariance

Standalone mathematical formalization connecting registered primary-source
cosmological distance-ladder and BAO/CMB bounds in `DDF.Sources.Empirical` and
`DDF.Sources.EmpiricalExtended` to exact analytical properties of the
Chevallier-Polarski-Linder (CPL) dynamical dark-energy parameterization:

1. **Tri-Probe Hubble Local Split (`tri_probe_hubble_local_split_verified`,
   `sound_horizon_shift_cannot_reconcile_local_split`)**:
   Reading directly from `SRC.EMP.PLANCK.2018` and `SRC.EMPX.DESI.BAO.2025` via
   `boundLower` and `boundUpper`:
   - Freedman JWST TRGB (`[67.02, 70.60] km/s/Mpc`, registered 1-sigma
     statistical-only interval) overlaps BOTH Planck 2018 (`[66.82, 67.90]`,
     witness `H0 = 679/10`) AND DESI DR2 + CMB (`[67.89, 68.45]`, witness
     `H0 = 68`), and all three share the common 1-sigma witness `H0 = 679/10`.
   - Yet the JWST TRGB statistical 1-sigma upper bound (`70.60`) lies strictly
     `209/100 = 2.09 km/s/Mpc` below the H0DN local consensus 1-sigma lower
     bound (`72.69`), so no single `H0 : ℚ` lies in both registered
     late-universe 1-sigma intervals simultaneously.
   - Consequently, no single-valued `H0 : ℚ` prediction, and in particular no
     pure early-universe sound-horizon (`r_d`) rescaling
     `H0_fid * (r_d_fid / r_d_new)`, can reconcile both registered local probes
     at once; every candidate `H0` violates at least one registered local
     1-sigma bound by at least `209/200 = 1.045 km/s/Mpc`.

2. **CPL Dark-Energy Conservation ODE (`cpl_conservation_ode`)**:
   For equation of state `cplW w₀ wₐ a = w₀ + wₐ * (1 - a)` and normalized
   energy density `cplDensity w₀ wₐ a = a ^ (-3 * (1 + w₀ + wₐ)) * exp (-3 * wₐ * (1 - a))`,
   proves the exact FLRW covariant conservation differential equation
   `HasDerivAt (cplDensity w₀ wₐ) (-3 * (1 + cplW w₀ wₐ a) / a * cplDensity w₀ wₐ a) a`
   for every `0 < a`.

3. **Unique Phantom-Crossing Peak (`cpl_phantom_crossing_unique_max`)**:
   In the phantom-crossing dynamical quadrant (`-1 < w₀` and `w₀ + wₐ < -1`,
   which forces `wₐ < 0`, motivated by DESI DR2 + CMB + DESY5 dynamical
   dark-energy fits), the phantom-crossing scale factor
   `aStar = 1 + (1 + w₀) / wₐ` lies strictly inside `(0, 1)`, satisfies
   `cplW w₀ wₐ aStar = -1`, separates strict monotonic growth of `cplDensity` on
   `(0, aStar]` from strict monotonic decay on `[aStar, 1]` (proved via
   `strictMonoOn_of_deriv_pos` and `strictAntiOn_of_deriv_neg` on
   `Real.log (cplDensity w₀ wₐ ·)`), strictly exceeds today's normalized
   density `1`, and is the unique strict global maximizer on `(0, 1]`.

4. **Early-Universe Matter and Radiation Dominance
   (`cpl_early_universe_power_decoupling`, `cpl_early_universe_decoupling`,
   `cpl_early_universe_matter_radiation_decoupling`,
   `desi2025_calibrated_cpl_quadrant_and_decoupling`)**:
   Whenever `w₀ + wₐ < -1`, `0 < Ω_m`, and `0 < Ω_r`, the CPL background
   dark-energy density vanishes asymptotically as `a → 0+` both absolutely
   (strictly faster than a constant cosmological constant `ρ_Λ = 1`) and
   relative to early-universe matter (`Ω_m * a ^ (-3)`, decay exponent `> 3`),
   radiation (`Ω_r * a ^ (-4)`, decay exponent `> 4`), and their sum
   (`Ω_m * a ^ (-3) + Ω_r * a ^ (-4)`).

## Explicit Modeling Boundaries

- **Registered 1-sigma and statistical-only intervals**: Part 1 operates
  strictly on the rational intervals registered in `SRC.EMP.PLANCK.2018` and
  `SRC.EMPX.DESI.BAO.2025`, where `freedman_jwst_trgb_h0_stat_km_s_mpc`
  records the statistical-only 1-sigma interval (`68.81 ± 1.79 stat`)
  without Freedman et al.'s separate systematic uncertainty budget. Adding
  systematic error bars or widening intervals to `2`-sigma or `3`-sigma
  confidence levels changes interval overlap geometry and can close the
  1-sigma statistical gap against H0DN. Moreover,
  `sound_horizon_shift_cannot_reconcile_local_split` is an obstruction to any
  single-valued `H0` prediction (and a fortiori any pure `r_d` rescaling
  `H0_fid * (r_d_fid / r_d_new)`), not a claim about joint multi-probe
  systematic error modeling.
- **Marginalized DESI DR2 coordinate box vs. joint posterior covariance**:
  `desi2025_calibrated_cpl_quadrant_and_decoupling` reads two separate
  marginalized 1-sigma intervals registered in `SRC.EMPX.DESI.BAO.2025`:
  `desi_dr2_cmb_desy5_w0` (`[-0.809, -0.695]`, DESI DR2 + CMB + DESY5
  `w₀wₐCDM`) and `desi_dr2_bao_omega_m` (`[0.2889, 0.3061]`, DESI DR2 BAO flat
  `ΛCDM`). Their Cartesian product is a marginalized coordinate box spanning
  distinct registered dataset/model combinations rather than a joint correlated
  `w₀wₐCDM` posterior ellipse; because `wₐ` is not separately registered in
  `SRC.EMPX.DESI.BAO.2025`, the phantom-crossing condition `w₀ + wₐ < -1` is
  retained as an explicit hypothesis.
- **Homogeneous CPL background and asymptotic `a → 0+` decoupling scope**:
  Sections 3 to 6 model a spatially flat, smooth background CPL dark-energy
  fluid obeying `dρ/da = -3 (1 + w(a)) ρ / a` for `a > 0`. The decoupling
  theorems prove asymptotic `a → 0+` vanishing of the CPL background density
  ratios at fixed `(Ω_m, Ω_r)`, not exact zero dark-energy contribution at
  finite recombination scale factor `a_* ≈ 1/1100` (where finite-`a` residuals
  depend quantitatively on `exp(-3 * wₐ)` and `(w₀, wₐ)`), and do not preclude
  indirect late-time geometric degeneracies between `(w₀, wₐ)` and inferred
  `(H₀, Ω_m)` in cosmological likelihood fits. Dark-energy perturbations,
  non-CPL early dark energy spikes near matter-radiation equality, and
  interacting dark-sector energy transfer lie outside the CPL conservation ODE.
-/

namespace DDF.FrontierDiscovery.TriProbeHubbleSplitAndCPLEarlyInvariance

open DDF.Kernel.EmpiricalCalibrationFoundations (boundLower boundUpper)

/-! ## Section 1: Exact Registered Empirical Lookups -/

private theorem planck_h0_lower_exact :
    boundLower "SRC.EMP.PLANCK.2018" "hubble_constant_km_s_mpc" = (3341 / 50 : ℚ) := by
  decide +kernel

private theorem planck_h0_upper_exact :
    boundUpper "SRC.EMP.PLANCK.2018" "hubble_constant_km_s_mpc" = (679 / 10 : ℚ) := by
  decide +kernel

private theorem desi_h0_lower_exact :
    boundLower "SRC.EMPX.DESI.BAO.2025" "desi_dr2_cmb_h0_km_s_mpc" = (6789 / 100 : ℚ) := by
  decide +kernel

private theorem desi_h0_upper_exact :
    boundUpper "SRC.EMPX.DESI.BAO.2025" "desi_dr2_cmb_h0_km_s_mpc" = (1369 / 20 : ℚ) := by
  decide +kernel

private theorem trgb_h0_lower_exact :
    boundLower "SRC.EMPX.DESI.BAO.2025" "freedman_jwst_trgb_h0_stat_km_s_mpc" =
      (3351 / 50 : ℚ) := by
  decide +kernel

private theorem trgb_h0_upper_exact :
    boundUpper "SRC.EMPX.DESI.BAO.2025" "freedman_jwst_trgb_h0_stat_km_s_mpc" =
      (353 / 5 : ℚ) := by
  decide +kernel

private theorem h0dn_h0_lower_exact :
    boundLower "SRC.EMPX.DESI.BAO.2025" "h0dn_local_consensus_h0_km_s_mpc" =
      (7269 / 100 : ℚ) := by
  decide +kernel

private theorem h0dn_h0_upper_exact :
    boundUpper "SRC.EMPX.DESI.BAO.2025" "h0dn_local_consensus_h0_km_s_mpc" =
      (7431 / 100 : ℚ) := by
  decide +kernel

private theorem desi_desy5_w0_lower_exact :
    boundLower "SRC.EMPX.DESI.BAO.2025" "desi_dr2_cmb_desy5_w0" = (-809 / 1000 : ℚ) := by
  decide +kernel

private theorem desi_desy5_w0_upper_exact :
    boundUpper "SRC.EMPX.DESI.BAO.2025" "desi_dr2_cmb_desy5_w0" = (-139 / 200 : ℚ) := by
  decide +kernel

private theorem desi_bao_omega_m_lower_exact :
    boundLower "SRC.EMPX.DESI.BAO.2025" "desi_dr2_bao_omega_m" = (2889 / 10000 : ℚ) := by
  decide +kernel

private theorem desi_bao_omega_m_upper_exact :
    boundUpper "SRC.EMPX.DESI.BAO.2025" "desi_dr2_bao_omega_m" = (3061 / 10000 : ℚ) := by
  decide +kernel

/-! ## Section 2: Tri-Probe Hubble Local Split and Sound-Horizon Obstruction -/

/-- Early-universe sound-horizon rescaling map: modifying the baryon-drag sound
horizon from fiducial `r_d_fid` to `r_d_new` at fixed BAO angular scale rescales
the inferred Hubble constant to `H0_fid * (r_d_fid / r_d_new)`. -/
def soundHorizonRescaledH0 (H0_fid r_d_fid r_d_new : ℚ) : ℚ :=
  H0_fid * (r_d_fid / r_d_new)

/-- Theorem 1 (Tri-Probe Hubble Local Split Verified Against Registered Records):
Reading directly from `SRC.EMP.PLANCK.2018` and `SRC.EMPX.DESI.BAO.2025`:
1. Freedman JWST TRGB (`[67.02, 70.60]`, statistical 1-sigma interval) overlaps
   Planck 2018 (`[66.82, 67.90]`), witnessed by `H0 = 679/10`.
2. Freedman JWST TRGB (`[67.02, 70.60]`, statistical 1-sigma interval) overlaps
   DESI DR2 + CMB (`[67.89, 68.45]`), witnessed by `H0 = 68`.
3. All three probes (Planck 2018, DESI DR2 + CMB, and JWST TRGB statistical
   1-sigma) share a common 1-sigma witness `H0 = 679/10`.
4. The JWST TRGB statistical 1-sigma upper bound (`70.60`) sits strictly below
   the H0DN local consensus 1-sigma lower bound (`72.69`) by an exact gap of
   `209/100 = 2.09 km/s/Mpc`.
5. No single `H0 : ℚ` lies in both registered late-universe 1-sigma intervals
   simultaneously. -/
theorem tri_probe_hubble_local_split_verified :
    let planck_lo := boundLower "SRC.EMP.PLANCK.2018" "hubble_constant_km_s_mpc"
    let planck_hi := boundUpper "SRC.EMP.PLANCK.2018" "hubble_constant_km_s_mpc"
    let desi_lo := boundLower "SRC.EMPX.DESI.BAO.2025" "desi_dr2_cmb_h0_km_s_mpc"
    let desi_hi := boundUpper "SRC.EMPX.DESI.BAO.2025" "desi_dr2_cmb_h0_km_s_mpc"
    let trgb_lo := boundLower "SRC.EMPX.DESI.BAO.2025" "freedman_jwst_trgb_h0_stat_km_s_mpc"
    let trgb_hi := boundUpper "SRC.EMPX.DESI.BAO.2025" "freedman_jwst_trgb_h0_stat_km_s_mpc"
    let h0dn_lo := boundLower "SRC.EMPX.DESI.BAO.2025" "h0dn_local_consensus_h0_km_s_mpc"
    let h0dn_hi := boundUpper "SRC.EMPX.DESI.BAO.2025" "h0dn_local_consensus_h0_km_s_mpc"
    (∃ H0 : ℚ, (planck_lo ≤ H0 ∧ H0 ≤ planck_hi) ∧ (trgb_lo ≤ H0 ∧ H0 ≤ trgb_hi)) ∧
    (∃ H0 : ℚ, (desi_lo ≤ H0 ∧ H0 ≤ desi_hi) ∧ (trgb_lo ≤ H0 ∧ H0 ≤ trgb_hi)) ∧
    (∃ H0 : ℚ, (planck_lo ≤ H0 ∧ H0 ≤ planck_hi) ∧ (desi_lo ≤ H0 ∧ H0 ≤ desi_hi) ∧
      (trgb_lo ≤ H0 ∧ H0 ≤ trgb_hi)) ∧
    trgb_hi < h0dn_lo ∧
    h0dn_lo - trgb_hi = 209 / 100 ∧
    (¬ ∃ H0 : ℚ, (trgb_lo ≤ H0 ∧ H0 ≤ trgb_hi) ∧ (h0dn_lo ≤ H0 ∧ H0 ≤ h0dn_hi)) := by
  dsimp only
  rw [planck_h0_lower_exact, planck_h0_upper_exact,
      desi_h0_lower_exact, desi_h0_upper_exact,
      trgb_h0_lower_exact, trgb_h0_upper_exact,
      h0dn_h0_lower_exact, h0dn_h0_upper_exact]
  refine ⟨⟨679 / 10, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩,
    ⟨68, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩,
    ⟨679 / 10, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩,
      ⟨by norm_num, by norm_num⟩⟩,
    by norm_num, by norm_num, ?_⟩
  rintro ⟨H0, ⟨_, hHi⟩, ⟨hLo, _⟩⟩
  linarith

/-- Corollary (Early-Universe Sound-Horizon Shift Obstruction):
Because Freedman JWST TRGB (`[67.02, 70.60]`, statistical 1-sigma interval) and
H0DN local consensus (`[72.69, 74.31]`, 1-sigma interval) are disjoint
late-universe intervals separated by `209/100 = 2.09 km/s/Mpc`:
1. No single-valued early-universe sound-horizon rescaling
   `soundHorizonRescaledH0 H0_fid r_d_fid r_d_new` can place the inferred
   expansion rate inside both registered local 1-sigma intervals at once.
2. More generally, every single-valued candidate `H0 : ℚ` incurs a worst-case
   registered-interval miss of at least `209/200 = 1.045 km/s/Mpc`, and matching
   either registered local interval forces a residual gap of at least
   `209/100 = 2.09 km/s/Mpc` against the other. -/
theorem sound_horizon_shift_cannot_reconcile_local_split :
    let trgb_lo := boundLower "SRC.EMPX.DESI.BAO.2025" "freedman_jwst_trgb_h0_stat_km_s_mpc"
    let trgb_hi := boundUpper "SRC.EMPX.DESI.BAO.2025" "freedman_jwst_trgb_h0_stat_km_s_mpc"
    let h0dn_lo := boundLower "SRC.EMPX.DESI.BAO.2025" "h0dn_local_consensus_h0_km_s_mpc"
    let h0dn_hi := boundUpper "SRC.EMPX.DESI.BAO.2025" "h0dn_local_consensus_h0_km_s_mpc"
    (∀ H0_fid r_d_fid r_d_new : ℚ,
      let H0_shift := soundHorizonRescaledH0 H0_fid r_d_fid r_d_new
      ¬ ((trgb_lo ≤ H0_shift ∧ H0_shift ≤ trgb_hi) ∧
         (h0dn_lo ≤ H0_shift ∧ H0_shift ≤ h0dn_hi))) ∧
    (∀ H0 : ℚ,
      (209 / 200 : ℚ) ≤ max (H0 - trgb_hi) (h0dn_lo - H0) ∧
      (H0 ≤ trgb_hi → (209 / 100 : ℚ) ≤ h0dn_lo - H0) ∧
      (h0dn_lo ≤ H0 → (209 / 100 : ℚ) ≤ H0 - trgb_hi)) := by
  dsimp only
  have hSplit := tri_probe_hubble_local_split_verified
  dsimp only at hSplit
  obtain ⟨_, _, _, _, hGap, hDisj⟩ := hSplit
  refine ⟨?_, ?_⟩
  · intro H0_fid r_d_fid r_d_new hBoth
    exact hDisj ⟨soundHorizonRescaledH0 H0_fid r_d_fid r_d_new, hBoth⟩
  · intro H0
    refine ⟨?_, ?_, ?_⟩
    · have h1 := le_max_left
        (H0 - boundUpper "SRC.EMPX.DESI.BAO.2025" "freedman_jwst_trgb_h0_stat_km_s_mpc")
        (boundLower "SRC.EMPX.DESI.BAO.2025" "h0dn_local_consensus_h0_km_s_mpc" - H0)
      have h2 := le_max_right
        (H0 - boundUpper "SRC.EMPX.DESI.BAO.2025" "freedman_jwst_trgb_h0_stat_km_s_mpc")
        (boundLower "SRC.EMPX.DESI.BAO.2025" "h0dn_local_consensus_h0_km_s_mpc" - H0)
      linarith
    · intro hLe
      linarith
    · intro hGe
      linarith

/-! ## Section 3: CPL Dark-Energy Model and Conservation ODE -/

/-- Chevallier-Polarski-Linder (CPL) dark-energy equation of state
`w(a) = w₀ + wₐ (1 - a)` as a function of scale factor `a`. -/
def cplW (w₀ wₐ a : ℝ) : ℝ :=
  w₀ + wₐ * (1 - a)

/-- Normalized CPL dark-energy density `ρ_DE(a) / ρ_DE(1)` solving covariant
FLRW energy conservation with `ρ_DE(1) = 1`. -/
noncomputable def cplDensity (w₀ wₐ a : ℝ) : ℝ :=
  a ^ (-3 * (1 + w₀ + wₐ)) * Real.exp (-3 * wₐ * (1 - a))

/-- Phantom-crossing scale factor `a* = 1 + (1 + w₀) / wₐ` at which `cplW`
crosses the cosmological-constant divide `w(a*) = -1` when `wₐ ≠ 0`. -/
noncomputable def cplCrossingScale (w₀ wₐ : ℝ) : ℝ :=
  1 + (1 + w₀) / wₐ

/-- Strict positivity of `cplDensity w₀ wₐ a` for every positive scale factor
`a > 0`. -/
theorem cplDensity_pos {w₀ wₐ a : ℝ} (ha : 0 < a) :
    0 < cplDensity w₀ wₐ a :=
  mul_pos (Real.rpow_pos_of_pos ha _) (Real.exp_pos _)

/-- Present-day normalization: `cplDensity w₀ wₐ 1 = 1`. -/
theorem cplDensity_one (w₀ wₐ : ℝ) :
    cplDensity w₀ wₐ 1 = 1 := by
  unfold cplDensity
  rw [Real.one_rpow, sub_self, mul_zero, Real.exp_zero, mul_one]

/-- Present-day equation of state: `cplW w₀ wₐ 1 = w₀`. -/
theorem cplW_one (w₀ wₐ : ℝ) :
    cplW w₀ wₐ 1 = w₀ := by
  unfold cplW
  ring

/-- Cosmological-constant boundary check: at `(w₀, wₐ) = (-1, 0)`,
`cplDensity` is identically `1`. -/
theorem cplDensity_lcdm (a : ℝ) :
    cplDensity (-1) 0 a = 1 := by
  unfold cplDensity
  have h0 : (-3 : ℝ) * (1 + (-1) + 0) = 0 := by ring
  have h1 : (-3 : ℝ) * 0 * (1 - a) = 0 := by ring
  rw [h0, h1, Real.rpow_zero, Real.exp_zero, mul_one]

/-- Exact logarithmic representation of `cplDensity w₀ wₐ a` for `0 < a`. -/
theorem log_cplDensity_eq {w₀ wₐ a : ℝ} (ha : 0 < a) :
    Real.log (cplDensity w₀ wₐ a) =
      -3 * (1 + w₀ + wₐ) * Real.log a + -3 * wₐ * (1 - a) := by
  unfold cplDensity
  rw [Real.log_mul (Real.rpow_pos_of_pos ha _).ne' (Real.exp_pos _).ne',
      Real.log_rpow ha, Real.log_exp]

/-- Theorem 2 (CPL Dark-Energy Covariant Conservation ODE):
For every `w₀, wₐ : ℝ` and every positive scale factor `0 < a`, `cplDensity w₀ wₐ`
satisfies the exact FLRW fluid conservation differential equation
`dρ/da = (-3 * (1 + w(a)) / a) * ρ(a)`. -/
theorem cpl_conservation_ode (w₀ wₐ : ℝ) {a : ℝ} (ha : 0 < a) :
    HasDerivAt (cplDensity w₀ wₐ)
      (-3 * (1 + cplW w₀ wₐ a) / a * cplDensity w₀ wₐ a) a := by
  have ha_ne : a ≠ 0 := ne_of_gt ha
  have h_rpow :
      HasDerivAt (fun x : ℝ => x ^ (-3 * (1 + w₀ + wₐ)))
        ((-3 * (1 + w₀ + wₐ)) * a ^ (-3 * (1 + w₀ + wₐ) - 1)) a :=
    Real.hasDerivAt_rpow_const (Or.inl ha_ne)
  have h_exp :
      HasDerivAt (fun x : ℝ => Real.exp (-3 * wₐ * (1 - x)))
        (Real.exp (-3 * wₐ * (1 - a)) * (-3 * wₐ * -1)) a :=
    (((hasDerivAt_id' a).const_sub (1 : ℝ)).const_mul (-3 * wₐ)).exp
  refine (h_rpow.fun_mul h_exp).congr_deriv ?_
  unfold cplW cplDensity
  rw [Real.rpow_sub_one ha_ne]
  have hinv : a⁻¹ * a = 1 := inv_mul_cancel₀ ha_ne
  simp only [div_eq_mul_inv]
  linear_combination
    (-3 * wₐ * a ^ (-3 * (1 + w₀ + wₐ)) * Real.exp (-3 * wₐ * (1 - a))) * hinv

/-- Logarithmic derivative of `cplDensity w₀ wₐ` for `0 < a`:
`d/da [log (cplDensity w₀ wₐ a)] = -3 * (1 + cplW w₀ wₐ a) / a`. -/
theorem hasDerivAt_log_cplDensity (w₀ wₐ : ℝ) {a : ℝ} (ha : 0 < a) :
    HasDerivAt (fun x : ℝ => Real.log (cplDensity w₀ wₐ x))
      (-3 * (1 + cplW w₀ wₐ a) / a) a := by
  have hpos : cplDensity w₀ wₐ a ≠ 0 := (cplDensity_pos ha).ne'
  refine ((cpl_conservation_ode w₀ wₐ ha).log hpos).congr_deriv ?_
  exact mul_div_cancel_right₀ (-3 * (1 + cplW w₀ wₐ a) / a) hpos

/-! ## Section 4: Unique Phantom-Crossing Peak on `(0, 1]` -/

/-- Ratio form of the phantom-crossing scale factor:
`cplCrossingScale w₀ wₐ = (1 + w₀ + wₐ) / wₐ` for `wₐ ≠ 0`. -/
theorem cplCrossingScale_eq_ratio {w₀ wₐ : ℝ} (hwₐ : wₐ ≠ 0) :
    cplCrossingScale w₀ wₐ = (1 + w₀ + wₐ) / wₐ := by
  unfold cplCrossingScale
  apply mul_right_cancel₀ hwₐ
  rw [add_mul, one_mul, div_mul_cancel₀ _ hwₐ, div_mul_cancel₀ _ hwₐ]
  ring

/-- At `aStar = cplCrossingScale w₀ wₐ`, the CPL equation of state hits the exact
phantom divide `cplW w₀ wₐ aStar = -1`. -/
theorem cplW_at_crossingScale {w₀ wₐ : ℝ} (hwₐ : wₐ ≠ 0) :
    cplW w₀ wₐ (cplCrossingScale w₀ wₐ) = -1 := by
  unfold cplW cplCrossingScale
  have hdiv : wₐ * ((1 + w₀) / wₐ) = 1 + w₀ := mul_div_cancel₀ (1 + w₀) hwₐ
  have hexp :
      w₀ + wₐ * (1 - (1 + (1 + w₀) / wₐ)) = w₀ - wₐ * ((1 + w₀) / wₐ) := by
    ring
  rw [hexp, hdiv]
  ring

/-- Exact factorization `1 + cplW w₀ wₐ a = wₐ * (cplCrossingScale w₀ wₐ - a)`
controlling the sign of `d/da [log (cplDensity w₀ wₐ a)]`. -/
theorem one_add_cplW_eq {w₀ wₐ : ℝ} (hwₐ : wₐ ≠ 0) (a : ℝ) :
    1 + cplW w₀ wₐ a = wₐ * (cplCrossingScale w₀ wₐ - a) := by
  unfold cplW cplCrossingScale
  have hdiv : wₐ * ((1 + w₀) / wₐ) = 1 + w₀ := mul_div_cancel₀ (1 + w₀) hwₐ
  calc
    1 + (w₀ + wₐ * (1 - a)) = (1 + w₀) + wₐ * (1 - a) := by ring
    _ = wₐ * ((1 + w₀) / wₐ) + wₐ * (1 - a) := by rw [hdiv]
    _ = wₐ * (1 + (1 + w₀) / wₐ - a) := by ring

/-- Theorem 3 (Unique Phantom-Crossing Global Maximum):
Whenever `-1 < w₀` and `w₀ + wₐ < -1`:
1. `wₐ < 0` necessarily holds.
2. `aStar = 1 + (1 + w₀) / wₐ` lies strictly in `(0, 1)`.
3. `cplW w₀ wₐ aStar = -1` (phantom crossing at `aStar`).
4. `cplDensity w₀ wₐ` is strictly increasing on `(0, aStar]` and strictly
   decreasing on `[aStar, 1]`.
5. `aStar` is the unique strict global maximizer of `cplDensity w₀ wₐ` on
   `(0, 1]`, with peak density strictly exceeding today's normalized density `1`. -/
theorem cpl_phantom_crossing_unique_max
    {w₀ wₐ : ℝ} (hw₀ : -1 < w₀) (hsum : w₀ + wₐ < -1) :
    let aStar : ℝ := cplCrossingScale w₀ wₐ
    wₐ < 0 ∧
    aStar = 1 + (1 + w₀) / wₐ ∧
    aStar ∈ Set.Ioo (0 : ℝ) 1 ∧
    cplW w₀ wₐ aStar = -1 ∧
    StrictMonoOn (cplDensity w₀ wₐ) (Set.Ioc 0 aStar) ∧
    StrictAntiOn (cplDensity w₀ wₐ) (Set.Icc aStar 1) ∧
    (∀ a ∈ Set.Ioc (0 : ℝ) 1, cplDensity w₀ wₐ a ≤ cplDensity w₀ wₐ aStar) ∧
    (∀ a ∈ Set.Ioc (0 : ℝ) 1, a ≠ aStar → cplDensity w₀ wₐ a < cplDensity w₀ wₐ aStar) ∧
    1 < cplDensity w₀ wₐ aStar ∧
    (∀ b ∈ Set.Ioc (0 : ℝ) 1,
      (∀ a ∈ Set.Ioc (0 : ℝ) 1, cplDensity w₀ wₐ a ≤ cplDensity w₀ wₐ b) →
      b = aStar) := by
  dsimp only
  have hwₐ : wₐ < 0 := by linarith
  have hwₐ_ne : wₐ ≠ 0 := ne_of_lt hwₐ
  have haStar_pos : 0 < cplCrossingScale w₀ wₐ := by
    rw [cplCrossingScale_eq_ratio hwₐ_ne]
    exact div_pos_of_neg_of_neg (by linarith) hwₐ
  have haStar_lt_one : cplCrossingScale w₀ wₐ < 1 := by
    unfold cplCrossingScale
    have hfrac : (1 + w₀) / wₐ < 0 := div_neg_of_pos_of_neg (by linarith) hwₐ
    linarith
  have hMonoLog :
      StrictMonoOn (fun x : ℝ => Real.log (cplDensity w₀ wₐ x))
        (Set.Ioc 0 (cplCrossingScale w₀ wₐ)) := by
    apply strictMonoOn_of_deriv_pos (convex_Ioc 0 (cplCrossingScale w₀ wₐ))
    · intro x hx
      exact (hasDerivAt_log_cplDensity w₀ wₐ hx.1).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Ioc] at hx
      rw [(hasDerivAt_log_cplDensity w₀ wₐ hx.1).deriv, one_add_cplW_eq hwₐ_ne x]
      have hfactor :
          -3 * (wₐ * (cplCrossingScale w₀ wₐ - x)) / x =
            (-3 * wₐ) * (cplCrossingScale w₀ wₐ - x) / x := by
        simp only [div_eq_mul_inv]
        ring
      rw [hfactor]
      exact div_pos (mul_pos (by linarith) (sub_pos.mpr hx.2)) hx.1
  have hAntiLog :
      StrictAntiOn (fun x : ℝ => Real.log (cplDensity w₀ wₐ x))
        (Set.Icc (cplCrossingScale w₀ wₐ) 1) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc (cplCrossingScale w₀ wₐ) 1)
    · intro x hx
      have hx_pos : 0 < x := lt_of_lt_of_le haStar_pos hx.1
      exact (hasDerivAt_log_cplDensity w₀ wₐ hx_pos).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      have hx_pos : 0 < x := lt_trans haStar_pos hx.1
      rw [(hasDerivAt_log_cplDensity w₀ wₐ hx_pos).deriv, one_add_cplW_eq hwₐ_ne x]
      have hfactor :
          -3 * (wₐ * (cplCrossingScale w₀ wₐ - x)) / x =
            -((-3 * wₐ) * (x - cplCrossingScale w₀ wₐ) / x) := by
        simp only [div_eq_mul_inv]
        ring
      rw [hfactor]
      exact neg_lt_zero.mpr (div_pos (mul_pos (by linarith) (sub_pos.mpr hx.1)) hx_pos)
  have hMonoDens :
      StrictMonoOn (cplDensity w₀ wₐ) (Set.Ioc 0 (cplCrossingScale w₀ wₐ)) := by
    intro x hx y hy hxy
    exact (Real.log_lt_log_iff (cplDensity_pos hx.1) (cplDensity_pos hy.1)).mp
      (hMonoLog hx hy hxy)
  have hAntiDens :
      StrictAntiOn (cplDensity w₀ wₐ) (Set.Icc (cplCrossingScale w₀ wₐ) 1) := by
    intro x hx y hy hxy
    have hx_pos : 0 < x := lt_of_lt_of_le haStar_pos hx.1
    have hy_pos : 0 < y := lt_of_lt_of_le haStar_pos hy.1
    exact (Real.log_lt_log_iff (cplDensity_pos hy_pos) (cplDensity_pos hx_pos)).mp
      (hAntiLog hx hy hxy)
  have hStrictMax :
      ∀ a ∈ Set.Ioc (0 : ℝ) 1, a ≠ cplCrossingScale w₀ wₐ →
        cplDensity w₀ wₐ a < cplDensity w₀ wₐ (cplCrossingScale w₀ wₐ) := by
    intro a ha hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hMonoDens ⟨ha.1, le_of_lt hlt⟩ ⟨haStar_pos, le_rfl⟩ hlt
    · exact hAntiDens ⟨le_rfl, le_of_lt haStar_lt_one⟩ ⟨le_of_lt hgt, ha.2⟩ hgt
  have hMax :
      ∀ a ∈ Set.Ioc (0 : ℝ) 1,
        cplDensity w₀ wₐ a ≤ cplDensity w₀ wₐ (cplCrossingScale w₀ wₐ) := by
    intro a ha
    by_cases hEq : a = cplCrossingScale w₀ wₐ
    · rw [hEq]
    · exact le_of_lt (hStrictMax a ha hEq)
  have hGtOne : 1 < cplDensity w₀ wₐ (cplCrossingScale w₀ wₐ) := by
    have h1 : cplDensity w₀ wₐ 1 < cplDensity w₀ wₐ (cplCrossingScale w₀ wₐ) :=
      hStrictMax 1 ⟨zero_lt_one, le_rfl⟩ (ne_of_gt haStar_lt_one)
    rw [cplDensity_one] at h1
    exact h1
  have hUnique :
      ∀ b ∈ Set.Ioc (0 : ℝ) 1,
        (∀ a ∈ Set.Ioc (0 : ℝ) 1, cplDensity w₀ wₐ a ≤ cplDensity w₀ wₐ b) →
        b = cplCrossingScale w₀ wₐ := by
    intro b hb hbMax
    by_contra hne
    have hlt : cplDensity w₀ wₐ b < cplDensity w₀ wₐ (cplCrossingScale w₀ wₐ) :=
      hStrictMax b hb hne
    have hle : cplDensity w₀ wₐ (cplCrossingScale w₀ wₐ) ≤ cplDensity w₀ wₐ b :=
      hbMax (cplCrossingScale w₀ wₐ) ⟨haStar_pos, le_of_lt haStar_lt_one⟩
    linarith
  exact ⟨hwₐ, rfl, ⟨haStar_pos, haStar_lt_one⟩, cplW_at_crossingScale hwₐ_ne,
    hMonoDens, hAntiDens, hMax, hStrictMax, hGtOne, hUnique⟩

/-! ## Section 5: Early-Universe Matter and Radiation Dominance -/

/-- General early-universe power-law decoupling: whenever `0 < Ω` and
`β < -3 * (1 + w₀ + wₐ)`, the ratio `cplDensity w₀ wₐ a / (Ω * a ^ β)` vanishes
as `a → 0+`. -/
theorem cpl_early_universe_power_decoupling
    {w₀ wₐ Ω β : ℝ} (hΩ : 0 < Ω) (hexp : β < -3 * (1 + w₀ + wₐ)) :
    Filter.Tendsto (fun a : ℝ => cplDensity w₀ wₐ a / (Ω * a ^ β))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have hEq : ∀ a ∈ Set.Ioi (0 : ℝ),
      (1 / Ω) * a ^ (-3 * (1 + w₀ + wₐ) - β) * Real.exp (-3 * wₐ * (1 - a)) =
        cplDensity w₀ wₐ a / (Ω * a ^ β) := by
    intro a ha
    have hΩ_ne : Ω ≠ 0 := ne_of_gt hΩ
    have haβ_ne : a ^ β ≠ 0 := (Real.rpow_pos_of_pos ha β).ne'
    have hden_ne : Ω * a ^ β ≠ 0 := mul_ne_zero hΩ_ne haβ_ne
    unfold cplDensity
    rw [Real.rpow_sub ha]
    apply mul_right_cancel₀ hden_ne
    rw [div_mul_cancel₀ _ hden_ne]
    calc
      (1 / Ω) * (a ^ (-3 * (1 + w₀ + wₐ)) / a ^ β) * Real.exp (-3 * wₐ * (1 - a)) *
            (Ω * a ^ β)
          = (1 / Ω * Ω) * (a ^ (-3 * (1 + w₀ + wₐ)) / a ^ β * a ^ β) *
              Real.exp (-3 * wₐ * (1 - a)) := by ring
      _ = 1 * a ^ (-3 * (1 + w₀ + wₐ)) * Real.exp (-3 * wₐ * (1 - a)) := by
            rw [div_mul_cancel₀ 1 hΩ_ne, div_mul_cancel₀ _ haβ_ne]
      _ = a ^ (-3 * (1 + w₀ + wₐ)) * Real.exp (-3 * wₐ * (1 - a)) := by ring
  have h_id : Filter.Tendsto (fun a : ℝ => a) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds Filter.tendsto_id
  have h_pow :
      Filter.Tendsto (fun a : ℝ => a ^ (-3 * (1 + w₀ + wₐ) - β))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
    h_id.rpow_const_nhds_zero (sub_pos.mpr hexp)
  have h_scale :
      Filter.Tendsto (fun a : ℝ => (1 / Ω) * a ^ (-3 * (1 + w₀ + wₐ) - β))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds ((1 / Ω) * 0)) :=
    Filter.Tendsto.const_mul (1 / Ω) h_pow
  have h_exp :
      Filter.Tendsto (fun a : ℝ => Real.exp (-3 * wₐ * (1 - a)))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (Real.exp (-3 * wₐ * (1 - 0)))) :=
    (Filter.Tendsto.const_mul (-3 * wₐ) (Filter.Tendsto.const_sub (1 : ℝ) h_id)).rexp
  have h_prod :
      Filter.Tendsto
        (fun a : ℝ => (1 / Ω) * a ^ (-3 * (1 + w₀ + wₐ) - β) * Real.exp (-3 * wₐ * (1 - a)))
        (nhdsWithin 0 (Set.Ioi 0))
        (nhds (((1 / Ω) * 0) * Real.exp (-3 * wₐ * (1 - 0)))) :=
    h_scale.mul h_exp
  have h_zero : ((1 / Ω) * 0) * Real.exp (-3 * wₐ * (1 - 0)) = 0 := by ring
  rw [h_zero] at h_prod
  exact tendsto_nhdsWithin_congr hEq h_prod

/-- Theorem 4 (CPL Asymptotic Early-Universe Matter Dominance and Decoupling):
Whenever `w₀ + wₐ < -1` and `0 < Ω_m`, the dark-energy-to-matter background
density ratio `cplDensity w₀ wₐ a / (Ω_m * a ^ (-3))` tends to `0` as `a → 0+`
(with power-law decay exponent `-3 * (w₀ + wₐ) > 3`). -/
theorem cpl_early_universe_decoupling
    {w₀ wₐ Ω_m : ℝ} (hsum : w₀ + wₐ < -1) (hΩ : 0 < Ω_m) :
    Filter.Tendsto (fun a : ℝ => cplDensity w₀ wₐ a / (Ω_m * a ^ (-3 : ℝ)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
  cpl_early_universe_power_decoupling hΩ (by linarith : (-3 : ℝ) < -3 * (1 + w₀ + wₐ))

/-- Simultaneous asymptotic early-universe decoupling against absolute
normalization (exponent `-3 * (1 + w₀ + wₐ) > 0`, decaying strictly faster than
a constant cosmological constant `ρ_Λ = 1`), matter (`a ^ (-3)`, exponent `> 3`),
radiation (`a ^ (-4)`, exponent `> 4`), and combined matter plus radiation: for
`w₀ + wₐ < -1`, `0 < Ω_m`, and `0 < Ω_r`, all four tend to `0` as `a → 0+`. -/
theorem cpl_early_universe_matter_radiation_decoupling
    {w₀ wₐ Ω_m Ω_r : ℝ} (hsum : w₀ + wₐ < -1) (hΩm : 0 < Ω_m) (hΩr : 0 < Ω_r) :
    Filter.Tendsto (cplDensity w₀ wₐ) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) ∧
    Filter.Tendsto (fun a : ℝ => cplDensity w₀ wₐ a / (Ω_m * a ^ (-3 : ℝ)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) ∧
    Filter.Tendsto (fun a : ℝ => cplDensity w₀ wₐ a / (Ω_r * a ^ (-4 : ℝ)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) ∧
    Filter.Tendsto
      (fun a : ℝ => cplDensity w₀ wₐ a / (Ω_m * a ^ (-3 : ℝ) + Ω_r * a ^ (-4 : ℝ)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have hAbs : Filter.Tendsto (cplDensity w₀ wₐ) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have h0 :=
      cpl_early_universe_power_decoupling (w₀ := w₀) (wₐ := wₐ) (Ω := 1) (β := 0)
        zero_lt_one (by linarith)
    exact h0.congr fun a => by rw [Real.rpow_zero, mul_one, div_one]
  have hMatter :
      Filter.Tendsto (fun a : ℝ => cplDensity w₀ wₐ a / (Ω_m * a ^ (-3 : ℝ)))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
    cpl_early_universe_decoupling hsum hΩm
  have hRad :
      Filter.Tendsto (fun a : ℝ => cplDensity w₀ wₐ a / (Ω_r * a ^ (-4 : ℝ)))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
    cpl_early_universe_power_decoupling hΩr (by linarith : (-4 : ℝ) < -3 * (1 + w₀ + wₐ))
  have hCombined :
      Filter.Tendsto
        (fun a : ℝ => cplDensity w₀ wₐ a / (Ω_m * a ^ (-3 : ℝ) + Ω_r * a ^ (-4 : ℝ)))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (g := fun _ : ℝ => (0 : ℝ))
      (h := fun a : ℝ => cplDensity w₀ wₐ a / (Ω_m * a ^ (-3 : ℝ)))
      tendsto_const_nhds hMatter
    · exact eventually_nhdsWithin_of_forall fun a ha =>
        div_nonneg (cplDensity_pos ha).le
          (add_pos (mul_pos hΩm (Real.rpow_pos_of_pos ha _))
            (mul_pos hΩr (Real.rpow_pos_of_pos ha _))).le
    · exact eventually_nhdsWithin_of_forall fun a ha => by
        have hc : 0 < cplDensity w₀ wₐ a := cplDensity_pos ha
        have hm : 0 < Ω_m * a ^ (-3 : ℝ) := mul_pos hΩm (Real.rpow_pos_of_pos ha _)
        have hr : 0 < Ω_r * a ^ (-4 : ℝ) := mul_pos hΩr (Real.rpow_pos_of_pos ha _)
        rw [div_le_div_iff₀ (add_pos hm hr) hm, mul_add]
        have hcr : 0 < cplDensity w₀ wₐ a * (Ω_r * a ^ (-4 : ℝ)) := mul_pos hc hr
        linarith
  exact ⟨hAbs, hMatter, hRad, hCombined⟩

/-! ## Section 6: Empirical DESI DR2 Calibration Bridge -/

/-- Calibrated bridge connecting the two marginalized 1-sigma intervals
registered in `SRC.EMPX.DESI.BAO.2025` for `w₀` (`[-0.809, -0.695]`, DESI DR2 +
CMB + DESY5 `w₀wₐCDM`) and `Ω_m` (`[0.2889, 0.3061]`, DESI DR2 BAO flat `ΛCDM`)
directly to the CPL phantom-crossing peak and asymptotic early-universe
decoupling theorems. Their Cartesian product is a marginalized coordinate box
(not a joint `w₀wₐCDM` covariance ellipse), and because `wₐ` is not separately
registered, `w₀ + wₐ < -1` is retained as an explicit hypothesis:
- Every `(w₀, Ω_m)` in this non-empty coordinate box satisfies `-1 < w₀ < -1/3`
  (non-phantom yet accelerating dark energy today, `cplW w₀ wₐ 1 < -1/3`) and
  `0 < Ω_m < 1` (positive, strictly sub-critical matter density).
- For every `wₐ` with `w₀ + wₐ < -1`, `cplDensity w₀ wₐ` attains its unique
  strict global maximum on `(0, 1]` at `aStar ∈ (0, 1)` with
  `cplW w₀ wₐ aStar = -1` and asymptotically decouples from early-universe
  matter as `a → 0+`. -/
theorem desi2025_calibrated_cpl_quadrant_and_decoupling :
    let w0_lo := boundLower "SRC.EMPX.DESI.BAO.2025" "desi_dr2_cmb_desy5_w0"
    let w0_hi := boundUpper "SRC.EMPX.DESI.BAO.2025" "desi_dr2_cmb_desy5_w0"
    let om_lo := boundLower "SRC.EMPX.DESI.BAO.2025" "desi_dr2_bao_omega_m"
    let om_hi := boundUpper "SRC.EMPX.DESI.BAO.2025" "desi_dr2_bao_omega_m"
    (-1 : ℚ) < w0_lo ∧
    w0_lo < w0_hi ∧
    w0_hi < (-1 / 3 : ℚ) ∧
    (0 : ℚ) < om_lo ∧
    om_lo < om_hi ∧
    om_hi < (1 : ℚ) ∧
    (∀ (w₀ wₐ Ω_m : ℝ),
      (w0_lo : ℝ) ≤ w₀ → w₀ ≤ (w0_hi : ℝ) →
      (om_lo : ℝ) ≤ Ω_m → Ω_m ≤ (om_hi : ℝ) →
      w₀ + wₐ < -1 →
      cplW w₀ wₐ 1 < -1 / 3 ∧
      Ω_m < 1 ∧
      cplCrossingScale w₀ wₐ ∈ Set.Ioo (0 : ℝ) 1 ∧
      cplW w₀ wₐ (cplCrossingScale w₀ wₐ) = -1 ∧
      (∀ a ∈ Set.Ioc (0 : ℝ) 1, a ≠ cplCrossingScale w₀ wₐ →
        cplDensity w₀ wₐ a < cplDensity w₀ wₐ (cplCrossingScale w₀ wₐ)) ∧
      Filter.Tendsto (fun a : ℝ => cplDensity w₀ wₐ a / (Ω_m * a ^ (-3 : ℝ)))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)) := by
  dsimp only
  have hw0_q : (-1 : ℚ) < boundLower "SRC.EMPX.DESI.BAO.2025" "desi_dr2_cmb_desy5_w0" := by
    rw [desi_desy5_w0_lower_exact]
    norm_num
  have hw0_span :
      boundLower "SRC.EMPX.DESI.BAO.2025" "desi_dr2_cmb_desy5_w0" <
        boundUpper "SRC.EMPX.DESI.BAO.2025" "desi_dr2_cmb_desy5_w0" := by
    rw [desi_desy5_w0_lower_exact, desi_desy5_w0_upper_exact]
    norm_num
  have hw0_acc_q :
      boundUpper "SRC.EMPX.DESI.BAO.2025" "desi_dr2_cmb_desy5_w0" < (-1 / 3 : ℚ) := by
    rw [desi_desy5_w0_upper_exact]
    norm_num
  have hom_q : (0 : ℚ) < boundLower "SRC.EMPX.DESI.BAO.2025" "desi_dr2_bao_omega_m" := by
    rw [desi_bao_omega_m_lower_exact]
    norm_num
  have hom_span :
      boundLower "SRC.EMPX.DESI.BAO.2025" "desi_dr2_bao_omega_m" <
        boundUpper "SRC.EMPX.DESI.BAO.2025" "desi_dr2_bao_omega_m" := by
    rw [desi_bao_omega_m_lower_exact, desi_bao_omega_m_upper_exact]
    norm_num
  have hom_sub_q :
      boundUpper "SRC.EMPX.DESI.BAO.2025" "desi_dr2_bao_omega_m" < (1 : ℚ) := by
    rw [desi_bao_omega_m_upper_exact]
    norm_num
  refine ⟨hw0_q, hw0_span, hw0_acc_q, hom_q, hom_span, hom_sub_q, ?_⟩
  intro w₀ wₐ Ω_m hw0_ge hw0_le hom_ge hom_le hsum
  have hw0_lo_real :
      (-1 : ℝ) < (boundLower "SRC.EMPX.DESI.BAO.2025" "desi_dr2_cmb_desy5_w0" : ℝ) := by
    rw [desi_desy5_w0_lower_exact]
    norm_num
  have hw0_hi_real :
      (boundUpper "SRC.EMPX.DESI.BAO.2025" "desi_dr2_cmb_desy5_w0" : ℝ) < (-1 / 3 : ℝ) := by
    rw [desi_desy5_w0_upper_exact]
    norm_num
  have hom_lo_real :
      (0 : ℝ) < (boundLower "SRC.EMPX.DESI.BAO.2025" "desi_dr2_bao_omega_m" : ℝ) := by
    rw [desi_bao_omega_m_lower_exact]
    norm_num
  have hom_hi_real :
      (boundUpper "SRC.EMPX.DESI.BAO.2025" "desi_dr2_bao_omega_m" : ℝ) < (1 : ℝ) := by
    rw [desi_bao_omega_m_upper_exact]
    norm_num
  have hw0_gt : -1 < w₀ := lt_of_lt_of_le hw0_lo_real hw0_ge
  have hw0_acc : cplW w₀ wₐ 1 < -1 / 3 := by
    rw [cplW_one]
    exact lt_of_le_of_lt hw0_le hw0_hi_real
  have hom_pos : 0 < Ω_m := lt_of_lt_of_le hom_lo_real hom_ge
  have hom_lt_one : Ω_m < 1 := lt_of_le_of_lt hom_le hom_hi_real
  have hPeak := cpl_phantom_crossing_unique_max hw0_gt hsum
  dsimp only at hPeak
  obtain ⟨_, _, hMem, hW, _, _, _, hStrict, _, _⟩ := hPeak
  exact ⟨hw0_acc, hom_lt_one, hMem, hW, hStrict, cpl_early_universe_decoupling hsum hom_pos⟩

/-- The calibrated CPL crossing and the early matter and radiation limits hold alongside the
lower bound on the miss of any common Hubble rate for the two local ladders. -/
theorem calibrated_cpl_decoupling_and_local_ladder_obstruction :
    (type_of% desi2025_calibrated_cpl_quadrant_and_decoupling) ∧
    (type_of% (@cpl_early_universe_matter_radiation_decoupling)) ∧
    (type_of% sound_horizon_shift_cannot_reconcile_local_split) :=
  ⟨desi2025_calibrated_cpl_quadrant_and_decoupling,
   @cpl_early_universe_matter_radiation_decoupling,
   sound_horizon_shift_cannot_reconcile_local_split⟩

end DDF.FrontierDiscovery.TriProbeHubbleSplitAndCPLEarlyInvariance
