import DDF.Physics.InformationThermodynamicsAndLife
import DDF.UnifiedReality.CrossLayerSpine.PhysicsToLifeAndInformation
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-!
# Thermal detailed-balance Eigen complexity dissipation floor

Independent-site copying of a genome of length `L` with per-site error rate `p`
and relative fitness advantage `σ > 1` retains the master sequence under Eigen's
threshold exactly when `1 < σ * (1 - p) ^ L`. Under a thermal detailed-balance
discrimination bound `exp (-(β * μ)) ≤ p / (1 - p)` at inverse temperature `β`
and free-energy dissipation `μ` per copied symbol, retention for `L ≥ 1` and
`p ∈ (0, 1)` forces strict per-symbol and per-cycle dissipation floors:

* `symbolDissipationFloor σ L < β * μ`, where
  `symbolDissipationFloor σ L = -Real.log (σ ^ (1 / L) - 1)`,
* `(L : ℝ) * symbolDissipationFloor σ L < β * cycleDissipation L μ`.

At zero dissipation (`μ = 0`), detailed balance enforces `p ≥ 1 / 2` for `p < 1`,
capping retained genome length below `Real.log σ / Real.log 2` and excluding
every positive-length genome whenever `σ ≤ 2`. As `L → ∞`, the per-symbol floor
diverges logarithmically (`symbolDissipationFloor σ L = log L - log (log σ) + O(1)`),
so the total per-cycle dissipation floor `(L : ℝ) * symbolDissipationFloor σ L`
scales superlinearly as `Θ(L log L)` (forcing `Ω(L log L)` per-cycle dissipation
`β * cycleDissipation L μ`). At positive inverse temperature `β > 0`, any finite
single-cycle energy budget imposes a finite upper cutoff on retainable genome
length, and in the positive-floor complexity regime `σ < 2 ^ L`
(`σ ^ (1 / L) < 2`), any finite positive free-energy reservoir strictly caps the
number of viable replication cycles.
-/

namespace DDF.FrontierDiscovery.ThermalDetailedBalanceEigenDissipationFloor

open Filter
open DDF.Physics.InformationThermodynamicsAndLife
  (Retained eigen_error_threshold nextMasterShare positive_stationary_share_iff wordMass)
open DDF.UnifiedReality.CrossLayerSpine.PhysicsToLifeAndInformation
  (CompatibleWindow Drive homogeneous_copy_statistics no_window_without_drag)

noncomputable section

/-! ## Per-symbol and per-cycle detailed-balance dissipation floors -/

/-- Dimensionless per-symbol dissipation floor `-log (σ ^ (1 / L) - 1)` forced
by pairing Eigen retention at length `L` and fitness advantage `σ` with thermal
detailed balance. -/
def symbolDissipationFloor (σ : ℝ) (L : ℕ) : ℝ :=
  -Real.log (σ ^ (1 / (L : ℝ)) - 1)

/-- Total free-energy dissipation per full replication cycle of `L` copied
symbols at per-symbol dissipation `μ`. -/
def cycleDissipation (L : ℕ) (μ : ℝ) : ℝ :=
  (L : ℝ) * μ

/-- For `σ > 1` and `L ≥ 1`, the critical per-site error odds `σ ^ (1 / L) - 1`
is strictly positive. -/
theorem rpow_sub_one_pos {σ : ℝ} {L : ℕ} (hσ : 1 < σ) (hL : 1 ≤ L) :
    0 < σ ^ (1 / (L : ℝ)) - 1 := by
  have hLpos_nat : 0 < L := by omega
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hLpos_nat
  exact sub_pos.mpr (Real.one_lt_rpow hσ (one_div_pos.mpr hLpos))

/-- Raising the `L`-th real root `σ ^ (1 / L)` to the `L`-th natural power
recovers `σ` for nonnegative `σ` and positive `L`. -/
theorem rpow_inv_natCast_pow {σ : ℝ} {L : ℕ} (hσ : 0 ≤ σ) (hL : 1 ≤ L) :
    (σ ^ (1 / (L : ℝ))) ^ L = σ := by
  have hLne_nat : L ≠ 0 := by omega
  have hLne : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hLne_nat
  rw [← Real.rpow_mul_natCast hσ (1 / (L : ℝ)) L, one_div_mul_cancel hLne, Real.rpow_one]

/-- Exact error-odds characterization of Eigen retention: for `σ > 0`, `p < 1`,
and `L ≥ 1`, `Retained σ (1 - p) L` holds if and only if the per-site error odds
`p / (1 - p)` lie strictly below `σ ^ (1 / L) - 1`. -/
theorem retained_iff_error_odds_lt {σ p : ℝ} {L : ℕ}
    (hσ : 0 < σ) (hp : p < 1) (hL : 1 ≤ L) :
    Retained σ (1 - p) L ↔ p / (1 - p) < σ ^ (1 / (L : ℝ)) - 1 := by
  have hq : 0 < 1 - p := sub_pos.mpr hp
  have hLne : L ≠ 0 := by omega
  have hodd : p / (1 - p) + 1 = 1 / (1 - p) := by
    have hnum : p + (1 - p) = 1 := by ring
    calc
      p / (1 - p) + 1 = p / (1 - p) + (1 - p) / (1 - p) := by rw [div_self hq.ne']
      _ = (p + (1 - p)) / (1 - p) := (add_div p (1 - p) (1 - p)).symm
      _ = 1 / (1 - p) := by rw [hnum]
  calc
    Retained σ (1 - p) L ↔ 1 < σ * (1 - p) ^ L := Iff.rfl
    _ ↔ 1 / (1 - p) ^ L < σ := (div_lt_iff₀ (pow_pos hq L)).symm
    _ ↔ (1 / (1 - p)) ^ L < (σ ^ (1 / (L : ℝ))) ^ L := by
      rw [one_div_pow, rpow_inv_natCast_pow hσ.le hL]
    _ ↔ 1 / (1 - p) < σ ^ (1 / (L : ℝ)) :=
      pow_lt_pow_iff_left₀ (one_div_nonneg.mpr hq.le)
        (Real.rpow_nonneg hσ.le (1 / (L : ℝ))) hLne
    _ ↔ p / (1 - p) + 1 < σ ^ (1 / (L : ℝ)) := by rw [hodd]
    _ ↔ p / (1 - p) < σ ^ (1 / (L : ℝ)) - 1 := lt_sub_iff_add_lt.symm

/-- For `σ > 1` and `L ≥ 1`, the per-symbol dissipation floor is strictly positive
if and only if `σ ^ (1 / L) < 2`. -/
theorem symbolDissipationFloor_pos_iff {σ : ℝ} {L : ℕ} (hσ : 1 < σ) (hL : 1 ≤ L) :
    0 < symbolDissipationFloor σ L ↔ σ ^ (1 / (L : ℝ)) < 2 := by
  have hpos : 0 < σ ^ (1 / (L : ℝ)) - 1 := rpow_sub_one_pos hσ hL
  calc
    0 < symbolDissipationFloor σ L ↔ Real.log (σ ^ (1 / (L : ℝ)) - 1) < 0 := by
      unfold symbolDissipationFloor
      exact neg_pos
    _ ↔ σ ^ (1 / (L : ℝ)) - 1 < 1 := Real.log_neg_iff hpos
    _ ↔ σ ^ (1 / (L : ℝ)) < 2 := by
      constructor <;> intro h <;> linarith

/-- For `σ ≥ 0` and `L ≥ 1`, the complexity threshold `σ ^ (1 / L) < 2` is
equivalent to `σ < 2 ^ L`. -/
theorem rpow_inv_lt_two_iff {σ : ℝ} {L : ℕ} (hσ : 0 ≤ σ) (hL : 1 ≤ L) :
    σ ^ (1 / (L : ℝ)) < 2 ↔ σ < (2 : ℝ) ^ L := by
  have hLne : L ≠ 0 := by omega
  calc
    σ ^ (1 / (L : ℝ)) < 2 ↔ (σ ^ (1 / (L : ℝ))) ^ L < (2 : ℝ) ^ L :=
      (pow_lt_pow_iff_left₀ (Real.rpow_nonneg hσ (1 / (L : ℝ)))
        (by norm_num : (0 : ℝ) ≤ 2) hLne).symm
    _ ↔ σ < (2 : ℝ) ^ L := by rw [rpow_inv_natCast_pow hσ hL]

/-- Exact per-symbol and per-cycle detailed-balance complexity dissipation floor.
For `σ > 1`, `L ≥ 1`, and interior error rate `p ∈ (0, 1)`, pairing Eigen
retention `Retained σ (1 - p) L` with thermal detailed balance
`exp (-(β * μ)) ≤ p / (1 - p)` strictly bounds `β * μ` from below by
`symbolDissipationFloor σ L` and `β * cycleDissipation L μ` from below by
`L * symbolDissipationFloor σ L`. -/
theorem eigen_detailed_balance_dissipation_floor {σ p β μ : ℝ} {L : ℕ}
    (hσ : 1 < σ) (hL : 1 ≤ L) (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hdb : Real.exp (-(β * μ)) ≤ p / (1 - p)) (hret : Retained σ (1 - p) L) :
    symbolDissipationFloor σ L < β * μ ∧
      (L : ℝ) * symbolDissipationFloor σ L < β * cycleDissipation L μ := by
  have hσpos : 0 < σ := zero_lt_one.trans hσ
  have hq : 0 < 1 - p := sub_pos.mpr hp.2
  have hodds : p / (1 - p) < σ ^ (1 / (L : ℝ)) - 1 :=
    (retained_iff_error_odds_lt hσpos hp.2 hL).mp hret
  have hlog1 : -(β * μ) ≤ Real.log (p / (1 - p)) := by
    have h := Real.log_le_log (Real.exp_pos (-(β * μ))) hdb
    rwa [Real.log_exp] at h
  have hlog2 : Real.log (p / (1 - p)) < Real.log (σ ^ (1 / (L : ℝ)) - 1) :=
    Real.log_lt_log (div_pos hp.1 hq) hodds
  have hsym : symbolDissipationFloor σ L < β * μ := by
    unfold symbolDissipationFloor
    linarith
  have hLpos_nat : 0 < L := by omega
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hLpos_nat
  have hcyc : (L : ℝ) * symbolDissipationFloor σ L < β * cycleDissipation L μ := by
    have hmul : (L : ℝ) * symbolDissipationFloor σ L < (L : ℝ) * (β * μ) :=
      mul_lt_mul_of_pos_left hsym hLpos
    have hring : (L : ℝ) * (β * μ) = β * cycleDissipation L μ := by
      unfold cycleDissipation
      ring
    rwa [hring] at hmul
  exact ⟨hsym, hcyc⟩

/-- Energy-unit form of the per-symbol and per-cycle dissipation floors for
positive inverse temperature `β > 0`. -/
theorem eigen_detailed_balance_energy_floor {σ p β μ : ℝ} {L : ℕ}
    (hσ : 1 < σ) (hL : 1 ≤ L) (hp : p ∈ Set.Ioo (0 : ℝ) 1) (hβ : 0 < β)
    (hdb : Real.exp (-(β * μ)) ≤ p / (1 - p)) (hret : Retained σ (1 - p) L) :
    symbolDissipationFloor σ L / β < μ ∧
      (L : ℝ) * symbolDissipationFloor σ L / β < cycleDissipation L μ := by
  obtain ⟨hsym, hcyc⟩ := eigen_detailed_balance_dissipation_floor hσ hL hp hdb hret
  exact ⟨(div_lt_iff₀' hβ).mpr hsym, (div_lt_iff₀' hβ).mpr hcyc⟩

/-- In the positive-floor complexity regime `σ ^ (1 / L) < 2` (equivalently
`σ < 2 ^ L`), Eigen retention at `σ > 1`, `L ≥ 1`, and `p ∈ (0, 1)` under
thermal detailed balance at positive inverse temperature `β > 0` forces strictly
positive free-energy dissipation per copied symbol. -/
theorem eigen_detailed_balance_dissipation_pos {σ p β μ : ℝ} {L : ℕ}
    (hσ : 1 < σ) (hL : 1 ≤ L) (hp : p ∈ Set.Ioo (0 : ℝ) 1) (hβ : 0 < β)
    (hcomplex : σ ^ (1 / (L : ℝ)) < 2)
    (hdb : Real.exp (-(β * μ)) ≤ p / (1 - p)) (hret : Retained σ (1 - p) L) :
    0 < μ := by
  have hfloor : 0 < symbolDissipationFloor σ L :=
    (symbolDissipationFloor_pos_iff hσ hL).mpr hcomplex
  have henergy : symbolDissipationFloor σ L / β < μ :=
    (eigen_detailed_balance_energy_floor hσ hL hp hβ hdb hret).1
  exact (div_pos hfloor hβ).trans henergy

/-! ## Zero-dissipation equilibrium collapse -/

/-- At zero dissipation (`μ = 0`), thermal detailed balance with `p < 1` forces
`1 ≤ p / (1 - p)`, hence error rate `p ≥ 1 / 2` and copying fidelity
`1 - p ≤ 1 / 2`. -/
theorem zero_dissipation_error_ge_half {p β μ : ℝ} (hp : p < 1) (hμ : μ = 0)
    (hdb : Real.exp (-(β * μ)) ≤ p / (1 - p)) :
    1 / 2 ≤ p ∧ 1 - p ≤ 1 / 2 := by
  subst hμ
  have hq : 0 < 1 - p := sub_pos.mpr hp
  have hone : (1 : ℝ) ≤ p / (1 - p) := by
    rwa [mul_zero, neg_zero, Real.exp_zero] at hdb
  have hle : 1 - p ≤ p := (one_le_div hq).mp hone
  constructor <;> linarith

/-- Zero-dissipation equilibrium cap on retainable genome length: for `σ > 1`,
`p < 1`, and `μ = 0`, thermal detailed balance forces
`(L : ℝ) < Real.log σ / Real.log 2` for every retained genome. -/
theorem zero_dissipation_caps_genome_length {σ p β μ : ℝ} {L : ℕ}
    (hσ : 1 < σ) (hp : p < 1) (hμ : μ = 0)
    (hdb : Real.exp (-(β * μ)) ≤ p / (1 - p))
    (hret : Retained σ (1 - p) L) :
    (L : ℝ) < Real.log σ / Real.log 2 := by
  have hq : 0 < 1 - p := sub_pos.mpr hp
  have hhalf : 1 - p ≤ 1 / 2 := (zero_dissipation_error_ge_half hp hμ hdb).2
  have hpow : (1 - p) ^ L ≤ (1 / 2 : ℝ) ^ L := pow_le_pow_left₀ hq.le hhalf L
  have hret_half : Retained σ (1 / 2) L := by
    unfold Retained at hret ⊢
    exact lt_of_lt_of_le hret (mul_le_mul_of_nonneg_left hpow (zero_lt_one.trans hσ).le)
  have hthr : (L : ℝ) < Real.log σ / (-Real.log (1 / 2 : ℝ)) :=
    (eigen_error_threshold hσ (q := (1 / 2 : ℝ))
      (by constructor <;> norm_num) L).mp hret_half
  have hlog_half : -Real.log (1 / 2 : ℝ) = Real.log 2 := by
    rw [one_div, Real.log_inv, neg_neg]
  rwa [hlog_half] at hthr

/-- Under zero dissipation (`μ = 0`), `p < 1`, and fitness advantage `σ ≤ 2`,
no positive-length genome (`L ≥ 1`) can be retained under thermal detailed
balance. -/
theorem zero_dissipation_no_retention_of_le_two {σ p β μ : ℝ} {L : ℕ}
    (hσ : σ ≤ 2) (hL : 1 ≤ L) (hp : p < 1) (hμ : μ = 0)
    (hdb : Real.exp (-(β * μ)) ≤ p / (1 - p)) :
    ¬ Retained σ (1 - p) L := by
  intro hret
  have hq : 0 < 1 - p := sub_pos.mpr hp
  have hhalf : 1 - p ≤ 1 / 2 := (zero_dissipation_error_ge_half hp hμ hdb).2
  have hpow1 : (1 - p) ^ L ≤ (1 / 2 : ℝ) ^ L := pow_le_pow_left₀ hq.le hhalf L
  have hpow2 : (1 / 2 : ℝ) ^ L ≤ (1 / 2 : ℝ) ^ 1 :=
    pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1) hL
  have hpow : (1 - p) ^ L ≤ 1 / 2 := by
    have h := hpow1.trans hpow2
    rwa [pow_one] at h
  have hpow_nonneg : 0 ≤ (1 - p) ^ L := pow_nonneg hq.le L
  have hprod : σ * (1 - p) ^ L ≤ 1 := by
    calc
      σ * (1 - p) ^ L ≤ 2 * (1 - p) ^ L := mul_le_mul_of_nonneg_right hσ hpow_nonneg
      _ ≤ 2 * (1 / 2 : ℝ) := mul_le_mul_of_nonneg_left hpow (by norm_num : (0 : ℝ) ≤ 2)
      _ = 1 := by norm_num
  unfold Retained at hret
  linarith

/-! ## Unbounded complexity divergence, logarithmic scaling, and finite-budget ceiling -/

/-- For any fixed finite fitness advantage `σ > 1`, the required per-symbol
dissipation floor diverges to `+∞` as genome length `L → ∞`. -/
theorem symbol_dissipation_floor_tendsto_atTop {σ : ℝ} (hσ : 1 < σ) :
    Tendsto (fun L : ℕ => symbolDissipationFloor σ L) atTop atTop := by
  have hσpos : 0 < σ := zero_lt_one.trans hσ
  have hinv : Tendsto (fun L : ℕ => (1 : ℝ) / (L : ℝ)) atTop (nhds 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  have hcont : ContinuousAt (fun x : ℝ => σ ^ x) 0 :=
    Real.continuousAt_const_rpow hσpos.ne'
  have hrpow : Tendsto (fun L : ℕ => σ ^ (1 / (L : ℝ))) atTop (nhds 1) := by
    have hcomp : Tendsto (fun L : ℕ => σ ^ (1 / (L : ℝ))) atTop (nhds (σ ^ (0 : ℝ))) :=
      hcont.tendsto.comp hinv
    rwa [Real.rpow_zero] at hcomp
  have hsub : Tendsto (fun L : ℕ => σ ^ (1 / (L : ℝ)) - 1) atTop (nhds 0) := by
    have h := hrpow.sub_const (1 : ℝ)
    rwa [sub_self (1 : ℝ)] at h
  have hev : ∀ᶠ L : ℕ in atTop, σ ^ (1 / (L : ℝ)) - 1 ∈ Set.Ioi (0 : ℝ) :=
    eventually_atTop.mpr ⟨1, fun L hL => rpow_sub_one_pos hσ hL⟩
  have hwithin :
      Tendsto (fun L : ℕ => σ ^ (1 / (L : ℝ)) - 1) atTop (nhdsWithin 0 (Set.Ioi 0)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hsub hev
  have hlog : Tendsto (fun L : ℕ => Real.log (σ ^ (1 / (L : ℝ)) - 1)) atTop atBot :=
    Real.tendsto_log_nhdsGT_zero.comp hwithin
  unfold symbolDissipationFloor
  exact tendsto_neg_atTop_iff.mpr hlog

/-- For any fixed finite fitness advantage `σ > 1`, the total per-cycle
dissipation floor `(L : ℝ) * symbolDissipationFloor σ L` diverges to `+∞` as
genome length `L → ∞`. -/
theorem cycle_dissipation_floor_tendsto_atTop {σ : ℝ} (hσ : 1 < σ) :
    Tendsto (fun L : ℕ => (L : ℝ) * symbolDissipationFloor σ L) atTop atTop := by
  have hL : Tendsto (fun L : ℕ => (L : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  exact hL.atTop_mul_atTop₀ (symbol_dissipation_floor_tendsto_atTop hσ)

/-- Upper logarithmic envelope: for all `σ > 1` and `L ≥ 1`,
`symbolDissipationFloor σ L ≤ log L - log (log σ)`. -/
theorem symbol_dissipation_floor_le_log {σ : ℝ} {L : ℕ} (hσ : 1 < σ) (hL : 1 ≤ L) :
    symbolDissipationFloor σ L ≤ Real.log (L : ℝ) - Real.log (Real.log σ) := by
  have hσpos : 0 < σ := zero_lt_one.trans hσ
  have hlogσ : 0 < Real.log σ := Real.log_pos hσ
  have hLpos_nat : 0 < L := by omega
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hLpos_nat
  have hxpos : 0 < Real.log σ / (L : ℝ) := div_pos hlogσ hLpos
  have hrpow : σ ^ (1 / (L : ℝ)) = Real.exp (Real.log σ / (L : ℝ)) := by
    rw [Real.rpow_def_of_pos hσpos, mul_one_div]
  have hle : Real.log σ / (L : ℝ) ≤ σ ^ (1 / (L : ℝ)) - 1 := by
    have hexp := Real.add_one_le_exp (Real.log σ / (L : ℝ))
    rw [← hrpow] at hexp
    linarith
  have hlog : Real.log (Real.log σ / (L : ℝ)) ≤ Real.log (σ ^ (1 / (L : ℝ)) - 1) :=
    Real.log_le_log hxpos hle
  rw [Real.log_div hlogσ.ne' hLpos.ne'] at hlog
  unfold symbolDissipationFloor
  linarith

/-- Explicit logarithmic lower bound: for `σ > 1` and `2 * log σ ≤ L` (which
automatically enforces `L ≥ 1`), the per-symbol floor satisfies
`log L - log (2 * log σ) ≤ symbolDissipationFloor σ L`, pinning the per-symbol
floor within `log 2` of `log L - log (log σ)`. -/
theorem log_sub_le_symbol_dissipation_floor {σ : ℝ} {L : ℕ}
    (hσ : 1 < σ) (hlarge : 2 * Real.log σ ≤ (L : ℝ)) :
    Real.log (L : ℝ) - Real.log (2 * Real.log σ) ≤ symbolDissipationFloor σ L := by
  have hσpos : 0 < σ := zero_lt_one.trans hσ
  have hlogσ : 0 < Real.log σ := Real.log_pos hσ
  have hLpos : (0 : ℝ) < (L : ℝ) := by linarith
  have hLpos_nat : 0 < L := Nat.cast_pos.mp hLpos
  have hL : 1 ≤ L := by omega
  let x : ℝ := Real.log σ / (L : ℝ)
  have hxpos : 0 < x := div_pos hlogσ hLpos
  have hxle : x ≤ 1 / 2 := by
    dsimp only [x]
    rw [div_le_iff₀ hLpos]
    linarith
  have hexp_neg : 1 - x ≤ (Real.exp x)⁻¹ := by
    have h := Real.add_one_le_exp (-x)
    rw [Real.exp_neg] at h
    linarith
  have hexp_mul : (1 - x) * Real.exp x ≤ 1 := by
    have h := mul_le_mul_of_nonneg_right hexp_neg (Real.exp_pos x).le
    rwa [inv_mul_cancel₀ (Real.exp_pos x).ne'] at h
  have hsub_nonneg : 0 ≤ Real.exp x - 1 := by
    linarith [Real.add_one_le_exp x, hxpos]
  have hexp_sub : Real.exp x - 1 ≤ 2 * x := by
    have h1 : (1 - x) * (Real.exp x - 1) ≤ x := by
      have hid : (1 - x) * (Real.exp x - 1) = (1 - x) * Real.exp x - 1 + x := by ring
      linarith
    have hhalf_le : (1 / 2 : ℝ) ≤ 1 - x := by linarith
    have h2 : (1 / 2 : ℝ) * (Real.exp x - 1) ≤ (1 - x) * (Real.exp x - 1) :=
      mul_le_mul_of_nonneg_right hhalf_le hsub_nonneg
    linarith
  have hrpow : σ ^ (1 / (L : ℝ)) - 1 = Real.exp x - 1 := by
    dsimp only [x]
    rw [Real.rpow_def_of_pos hσpos, mul_one_div]
  have h2x : 2 * x = (2 * Real.log σ) / (L : ℝ) :=
    (mul_div_assoc (2 : ℝ) (Real.log σ) (L : ℝ)).symm
  have hle : σ ^ (1 / (L : ℝ)) - 1 ≤ (2 * Real.log σ) / (L : ℝ) := by
    rw [hrpow, ← h2x]
    exact hexp_sub
  have hlog : Real.log (σ ^ (1 / (L : ℝ)) - 1) ≤ Real.log ((2 * Real.log σ) / (L : ℝ)) :=
    Real.log_le_log (rpow_sub_one_pos hσ hL) hle
  have h2logσ_pos : 0 < 2 * Real.log σ := mul_pos (by norm_num : (0 : ℝ) < 2) hlogσ
  rw [Real.log_div h2logσ_pos.ne' hLpos.ne'] at hlog
  unfold symbolDissipationFloor
  linarith

/-- Superlinear `L log L` lower bound on the total per-cycle dissipation floor
for `σ > 1` and `2 * log σ ≤ L`. -/
theorem cycle_dissipation_floor_superlinear_lower_bound {σ : ℝ} {L : ℕ}
    (hσ : 1 < σ) (hlarge : 2 * Real.log σ ≤ (L : ℝ)) :
    (L : ℝ) * (Real.log (L : ℝ) - Real.log (2 * Real.log σ)) ≤
      (L : ℝ) * symbolDissipationFloor σ L :=
  mul_le_mul_of_nonneg_left
    (log_sub_le_symbol_dissipation_floor hσ hlarge)
    (Nat.cast_nonneg L)

/-- Finite-budget lifetime ceiling: any finite positive free-energy reservoir
`E_avail > 0` at inverse temperature `β > 0` supporting `N` viable replication
cycles at `σ > 1`, `L ≥ 1`, and `p ∈ (0, 1)` in the positive-floor complexity
regime `σ ^ (1 / L) < 2` (equivalently `σ < 2 ^ L`) strictly bounds `N` below
`β * E_avail / (L * symbolDissipationFloor σ L)`. -/
theorem finite_energy_budget_caps_viable_cycles {σ p β μ E_avail : ℝ} {L N : ℕ}
    (hσ : 1 < σ) (hL : 1 ≤ L) (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hβ : 0 < β) (hE : 0 < E_avail)
    (hcomplex : σ ^ (1 / (L : ℝ)) < 2)
    (hdb : Real.exp (-(β * μ)) ≤ p / (1 - p))
    (hret : Retained σ (1 - p) L)
    (hbudget : (N : ℝ) * cycleDissipation L μ ≤ E_avail) :
    (N : ℝ) < β * E_avail / ((L : ℝ) * symbolDissipationFloor σ L) := by
  have hLpos_nat : 0 < L := by omega
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hLpos_nat
  have hsym_pos : 0 < symbolDissipationFloor σ L :=
    (symbolDissipationFloor_pos_iff hσ hL).mpr hcomplex
  have hfloor_pos : 0 < (L : ℝ) * symbolDissipationFloor σ L :=
    mul_pos hLpos hsym_pos
  have hcyc : (L : ℝ) * symbolDissipationFloor σ L < β * cycleDissipation L μ :=
    (eigen_detailed_balance_dissipation_floor hσ hL hp hdb hret).2
  by_cases hN : N = 0
  · subst hN
    rw [Nat.cast_zero]
    exact div_pos (mul_pos hβ hE) hfloor_pos
  · have hNpos_nat : 0 < N := by omega
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hNpos_nat
    have h1 : (N : ℝ) * ((L : ℝ) * symbolDissipationFloor σ L) <
        (N : ℝ) * (β * cycleDissipation L μ) :=
      mul_lt_mul_of_pos_left hcyc hNpos
    have h2 : (N : ℝ) * (β * cycleDissipation L μ) ≤ β * E_avail := by
      have hmul : β * ((N : ℝ) * cycleDissipation L μ) ≤ β * E_avail :=
        mul_le_mul_of_nonneg_left hbudget hβ.le
      have hcomm : (N : ℝ) * (β * cycleDissipation L μ) =
          β * ((N : ℝ) * cycleDissipation L μ) := by ring
      rw [hcomm]
      exact hmul
    exact (lt_div_iff₀ hfloor_pos).mpr (lt_of_lt_of_le h1 h2)

/-- For any fixed `σ > 1`, reservoir `E_avail`, and inverse temperature `β`, the
viable cycle ceiling vanishes as genome length `L → ∞`. -/
theorem finite_budget_cycle_ceiling_tendsto_zero {σ : ℝ} (hσ : 1 < σ) (β E_avail : ℝ) :
    Tendsto (fun L : ℕ => β * E_avail / ((L : ℝ) * symbolDissipationFloor σ L))
      atTop (nhds 0) :=
  (cycle_dissipation_floor_tendsto_atTop hσ).const_div_atTop (β * E_avail)

/-- Any finite single-cycle energy budget `E_avail` at fixed fitness advantage
`σ > 1` and positive inverse temperature `β > 0` imposes a finite upper cutoff
on retainable genome length: beyond a threshold `L₀ ≥ 1`, no independent-site
copying mechanism with interior error rate `p ∈ (0, 1)` obeying thermal detailed
balance within that budget can retain its master sequence. -/
theorem finite_energy_budget_caps_viable_length {σ β E_avail : ℝ}
    (hσ : 1 < σ) (hβ : 0 < β) :
    ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ {L : ℕ} {p μ : ℝ}, L₀ ≤ L → p ∈ Set.Ioo (0 : ℝ) 1 →
      Real.exp (-(β * μ)) ≤ p / (1 - p) → cycleDissipation L μ ≤ E_avail →
      ¬ Retained σ (1 - p) L := by
  have hev : ∀ᶠ L : ℕ in atTop, β * E_avail ≤ (L : ℝ) * symbolDissipationFloor σ L :=
    (cycle_dissipation_floor_tendsto_atTop hσ).eventually_ge_atTop (β * E_avail)
  obtain ⟨L₁, hL₁⟩ := eventually_atTop.mp hev
  refine ⟨max L₁ 1, le_max_right L₁ 1, ?_⟩
  intro L p μ hL hp hdb hbudget hret
  have hL_ge_1 : 1 ≤ L := (le_max_right L₁ 1).trans hL
  have hL_ge_L1 : L₁ ≤ L := (le_max_left L₁ 1).trans hL
  have hfloor : β * E_avail ≤ (L : ℝ) * symbolDissipationFloor σ L := hL₁ L hL_ge_L1
  have hcyc : (L : ℝ) * symbolDissipationFloor σ L < β * cycleDissipation L μ :=
    (eigen_detailed_balance_dissipation_floor hσ hL_ge_1 hp hdb hret).2
  have hcap : β * cycleDissipation L μ ≤ β * E_avail :=
    mul_le_mul_of_nonneg_left hbudget hβ.le
  linarith

/-! ## Coupling to dissipative copying windows and non-vacuity witness -/

/-- Every `CompatibleWindow` with `σ > 1` and interior error rate `p ∈ (0, 1)`
certifies Eigen retention `Retained σ (1 - p) L`. -/
theorem compatibleWindow_retained {d : Drive} {S : ℝ → ℝ} {a b kB σ p demand : ℝ}
    {L : ℕ} {w : Fin L → Bool}
    (hσ : 1 < σ) (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hw : CompatibleWindow d S a b kB σ p demand w) :
    Retained σ (1 - p) L := by
  have hprob : p ∈ Set.Icc (0 : ℝ) 1 := ⟨hp.1.le, hp.2.le⟩
  have hq : 1 - p ∈ Set.Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr hp.2, sub_lt_self _ hp.1⟩
  have hstat : ∃ x ∈ Set.Ioc (0 : ℝ) 1, nextMasterShare σ ((1 - p) ^ L) x = x := by
    have hdiag : wordMass (fun _ => p) w w = (1 - p) ^ L :=
      (homogeneous_copy_statistics hprob w).1
    have hst := hw.stationary
    rwa [hdiag] at hst
  have hlen : (L : ℝ) < Real.log σ / (-Real.log (1 - p)) :=
    (positive_stationary_share_iff hσ hq L).mp hstat
  exact (eigen_error_threshold hσ hq L).mpr hlen

/-- In any `CompatibleWindow` with `σ > 1`, `L ≥ 1`, and interior error rate
`p ∈ (0, 1)` whose copying channel obeys thermal detailed balance at positive
inverse temperature `β > 0` and whose mechanical drive pays for the copying
dissipation (`cycleDissipation L μ ≤ d.released a b`), `β * μ` strictly exceeds
`symbolDissipationFloor σ L`, `β * d.released a b` strictly exceeds the
per-cycle Eigen dissipation floor `(L : ℝ) * symbolDissipationFloor σ L`, and
`d.drag` must be nonzero. -/
theorem compatibleWindow_detailed_balance_dissipation_floor
    {d : Drive} {S : ℝ → ℝ} {a b kB σ p demand β μ : ℝ}
    {L : ℕ} {w : Fin L → Bool}
    (hσ : 1 < σ) (hL : 1 ≤ L) (hp : p ∈ Set.Ioo (0 : ℝ) 1) (hβ : 0 < β)
    (hdb : Real.exp (-(β * μ)) ≤ p / (1 - p))
    (hpay : cycleDissipation L μ ≤ d.released a b)
    (hw : CompatibleWindow d S a b kB σ p demand w) :
    symbolDissipationFloor σ L < β * μ ∧
      (L : ℝ) * symbolDissipationFloor σ L < β * d.released a b ∧
      d.drag ≠ 0 := by
  have hret : Retained σ (1 - p) L := compatibleWindow_retained hσ hp hw
  obtain ⟨hsym, hcyc⟩ := eigen_detailed_balance_dissipation_floor hσ hL hp hdb hret
  have hrel : (L : ℝ) * symbolDissipationFloor σ L < β * d.released a b :=
    lt_of_lt_of_le hcyc (mul_le_mul_of_nonneg_left hpay hβ.le)
  have hdrag : d.drag ≠ 0 := fun h0 =>
    (no_window_without_drag d h0 S a b kB σ p demand w).2 hw
  exact ⟨hsym, hrel, hdrag⟩

/-- A `CompatibleWindow` of positive length `L ≥ 1` with `1 < σ ≤ 2` and
interior error rate `p ∈ (0, 1)` cannot exist at zero per-symbol dissipation
under thermal detailed balance. -/
theorem compatibleWindow_impossible_at_zero_dissipation
    {d : Drive} {S : ℝ → ℝ} {a b kB σ p demand β μ : ℝ}
    {L : ℕ} {w : Fin L → Bool}
    (hσ1 : 1 < σ) (hσ2 : σ ≤ 2) (hL : 1 ≤ L) (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hμ : μ = 0) (hdb : Real.exp (-(β * μ)) ≤ p / (1 - p)) :
    ¬ CompatibleWindow d S a b kB σ p demand w := by
  intro hw
  exact zero_dissipation_no_retention_of_le_two hσ2 hL hp.2 hμ hdb
    (compatibleWindow_retained hσ1 hp hw)

/-- Concrete non-vacuity witness showing that retention, thermal detailed
balance, and the positive-floor complexity regime are simultaneously satisfied
at `σ = 2`, `L = 2`, `p = 1 / 4`, `β = 1`, and `μ = log 3`. -/
theorem dissipation_floor_witness :
    (1 / 4 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 ∧
      Retained (2 : ℝ) (1 - 1 / 4) 2 ∧
      Real.exp (-(1 * Real.log 3)) ≤ (1 / 4 : ℝ) / (1 - 1 / 4) ∧
      (2 : ℝ) ^ (1 / ((2 : ℕ) : ℝ)) < 2 ∧
      0 < symbolDissipationFloor 2 2 ∧
      symbolDissipationFloor 2 2 < 1 * Real.log 3 := by
  have hσ : (1 : ℝ) < 2 := by norm_num
  have hL : (1 : ℕ) ≤ 2 := by decide
  have hp : (1 / 4 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by constructor <;> norm_num
  have hret : Retained (2 : ℝ) (1 - 1 / 4) 2 := by norm_num [Retained]
  have hdb : Real.exp (-(1 * Real.log 3)) ≤ (1 / 4 : ℝ) / (1 - 1 / 4) := by
    rw [one_mul, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 3)]
    norm_num
  have hcomplex : (2 : ℝ) ^ (1 / ((2 : ℕ) : ℝ)) < 2 := by
    rw [rpow_inv_lt_two_iff (by norm_num : (0 : ℝ) ≤ 2) hL]
    norm_num
  have hpos : 0 < symbolDissipationFloor 2 2 :=
    (symbolDissipationFloor_pos_iff hσ hL).mpr hcomplex
  have hfloor : symbolDissipationFloor 2 2 < 1 * Real.log 3 :=
    (eigen_detailed_balance_dissipation_floor hσ hL hp hdb hret).1
  exact ⟨hp, hret, hdb, hcomplex, hpos, hfloor⟩

end

end DDF.FrontierDiscovery.ThermalDetailedBalanceEigenDissipationFloor
