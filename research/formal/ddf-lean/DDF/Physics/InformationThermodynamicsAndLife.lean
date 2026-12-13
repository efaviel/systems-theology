import DDF.Foundations.InformationAndCoding
import DDF.Foundations.DynamicalSystemsAndControl
import DDF.Reality.TimeCausationAndPersistence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

/-!
# Entropy export, copying fidelity, and prebiotic coupling

The reservoir has a fixed positive temperature. The energy counted at its
boundary is the portion of free-energy throughput dissipated there as heat.
Copying uses independent symbol channels and selection relative to a background
of unit fitness. Stage yields are success probabilities under an independent
product law. These assumptions specify the models to which the bounds apply.
-/

namespace DDF.Physics.InformationThermodynamicsAndLife

open Finset MeasureTheory
open DDF.Foundations.InformationAndCoding
open DDF.Reality.TimeCausationAndPersistence (CausalHistory)
open scoped BigOperators

noncomputable section

/-! ## Entropy balance over a time interval -/

/-- Isothermal reservoir and the continuous rate of energy dissipation into it. -/
structure ReservoirFlux where
  temperature : ℝ
  temperature_pos : 0 < temperature
  power : ℝ → ℝ
  power_continuous : Continuous power
  power_nonneg : ∀ t, 0 ≤ power t

namespace ReservoirFlux

/-- The reservoir entropy gain is the time integral of the heat current divided
by absolute temperature. Time is oriented from `a` to `b`. -/
def entropyExport (F : ReservoirFlux) (a b : ℝ) : ℝ :=
  ∫ t in a..b, F.power t / F.temperature

/-- The internal entropy change can have either sign. -/
def totalChange (F : ReservoirFlux) (S : ℝ → ℝ) (a b : ℝ) : ℝ :=
  (S b - S a) + F.entropyExport a b

/-- Additivity permits the balance to be measured on adjacent windows. -/
theorem export_add_adjacent (F : ReservoirFlux) (a b c : ℝ) :
    F.entropyExport a b + F.entropyExport b c = F.entropyExport a c := by
  have hc := F.power_continuous.div_const F.temperature
  exact intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable a b) (hc.intervalIntegrable b c)

/-- On a nondegenerate interval, continuity makes even a positive endpoint
current detectable in the integrated export. -/
theorem export_pos_iff (F : ReservoirFlux) {a b : ℝ} (hab : a < b) :
    0 < F.entropyExport a b ↔ ∃ t ∈ Set.Icc a b, 0 < F.power t := by
  constructor
  · intro h
    by_contra! noPower
    have zeroCurrent : Set.EqOn (fun t => F.power t / F.temperature) (fun _ => 0)
        (Set.uIcc a b) := by
      rw [Set.uIcc_of_le hab.le]
      intro t ht
      simp [le_antisymm (noPower t ht) (F.power_nonneg t)]
    simp [entropyExport, intervalIntegral.integral_congr zeroCurrent] at h
  · rintro ⟨t, ht, hp⟩
    exact intervalIntegral.integral_pos hab
      (F.power_continuous.div_const F.temperature).continuousOn
      (fun x _ => div_nonneg (F.power_nonneg x) F.temperature_pos.le)
      ⟨t, ht, div_pos hp F.temperature_pos⟩

/-- Maintenance is included at equality of the two internal entropy readings. -/
theorem secondLaw_iff_export (F : ReservoirFlux) {S : ℝ → ℝ} {a b : ℝ}
    (hS : S b ≤ S a) :
    0 ≤ F.totalChange S a b ↔ |S b - S a| ≤ F.entropyExport a b := by
  rw [totalChange, abs_of_nonpos (sub_nonpos.mpr hS)]
  constructor <;> intro h <;> linarith

/-- In energy units, a decrease costs at least the bath temperature times the
magnitude of the entropy change. Equality allows zero total production. -/
theorem secondLaw_iff_dissipatedEnergy (F : ReservoirFlux) {S : ℝ → ℝ} {a b : ℝ}
    (hS : S b ≤ S a) :
    0 ≤ F.totalChange S a b ↔
      F.temperature * |S b - S a| ≤ ∫ t in a..b, F.power t := by
  rw [F.secondLaw_iff_export hS, entropyExport, intervalIntegral.integral_div,
    le_div_iff₀ F.temperature_pos, mul_comm]

/-- Strict internal decrease forces a strictly positive integrated supply of
dissipated energy on any compatible history. -/
theorem energy_pos_of_decrease (F : ReservoirFlux) {S : ℝ → ℝ} {a b : ℝ}
    (hS : S b < S a) (law : 0 ≤ F.totalChange S a b) :
    0 < ∫ t in a..b, F.power t :=
  (mul_pos F.temperature_pos (abs_pos.mpr (sub_ne_zero.mpr hS.ne))).trans_le
    ((F.secondLaw_iff_dissipatedEnergy hS.le).mp law)

/-- The differential open-system balance integrates to an exact identity.
Production is internal and the outward current is positive toward the bath. -/
theorem totalChange_eq_integral_production (F : ReservoirFlux) {S production : ℝ → ℝ}
    (hc : Continuous production)
    (balance : ∀ t, HasDerivAt S (production t - F.power t / F.temperature) t)
    (a b : ℝ) : F.totalChange S a b = ∫ t in a..b, production t := by
  have hexport := F.power_continuous.div_const F.temperature
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := a) (b := b) (fun t _ => balance t) ((hc.sub hexport).intervalIntegrable a b)
  rw [intervalIntegral.integral_sub (hc.intervalIntegrable a b)
    (hexport.intervalIntegrable a b)] at hFTC
  unfold totalChange entropyExport
  linarith

/-- Local nonnegative production gives the second law on every forward window,
including windows in which the internal entropy decreases strictly. -/
theorem secondLaw_of_production (F : ReservoirFlux) {S production : ℝ → ℝ}
    (hc : Continuous production)
    (balance : ∀ t, HasDerivAt S (production t - F.power t / F.temperature) t)
    {a b : ℝ} (hab : a ≤ b) (hp : ∀ t ∈ Set.Icc a b, 0 ≤ production t) :
    0 ≤ F.totalChange S a b := by
  rw [F.totalChange_eq_integral_production hc balance]
  exact intervalIntegral.integral_nonneg hab hp

/-- With continuous production the converse is local. A second-law inequality
on every forward window is equivalent to nonnegative production at every time. -/
theorem secondLaw_all_intervals_iff (F : ReservoirFlux) {S production : ℝ → ℝ}
    (hc : Continuous production)
    (balance : ∀ t, HasDerivAt S (production t - F.power t / F.temperature) t) :
    (∀ a b, a ≤ b → 0 ≤ F.totalChange S a b) ↔ ∀ t, 0 ≤ production t := by
  constructor
  · intro law t
    have mono : Monotone (fun b => ∫ u in (0 : ℝ)..b, production u) := by
      intro a b hab
      have h := law a b hab
      rw [F.totalChange_eq_integral_production hc balance] at h
      have add := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        (hc.intervalIntegrable 0 a) (hc.intervalIntegrable a b)
      dsimp only
      linarith
    have slope := intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
      hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
    rw [← slope.deriv]
    exact mono.deriv_nonneg
  · intro hp a b hab
    exact F.secondLaw_of_production hc balance hab (fun t _ => hp t)

/-- Constant dissipation into a bath of unit absolute temperature. -/
def unitBath (power : ℝ) (hp : 0 ≤ power) : ReservoirFlux :=
  ⟨1, zero_lt_one, fun _ => power, continuous_const, fun _ => hp⟩

/-- One unit of internal entropy is lost. The bath can compensate exactly,
overcompensate strictly, or export too little, all with continuous currents. -/
theorem linear_balance_witnesses :
    ∃ S : ℝ → ℝ, S 1 - S 0 = -1 ∧
      (unitBath 1 (by norm_num)).totalChange S 0 1 = 0 ∧
      0 < (unitBath 2 (by norm_num)).totalChange S 0 1 ∧
      (unitBath (1 / 2) (by norm_num)).totalChange S 0 1 < 0 := by
  refine ⟨fun t => 2 - t, ?_⟩
  norm_num [totalChange, entropyExport, unitBath, intervalIntegral.integral_const]

/-- A steady internal entropy permits strictly positive dissipation throughout
every interval of positive duration. -/
theorem steady_dissipative_witness (level : ℝ) {a b : ℝ} (hab : a < b) :
    0 < (unitBath 1 (by norm_num)).totalChange (fun _ => level) a b := by
  simpa [totalChange, entropyExport, unitBath, intervalIntegral.integral_const] using sub_pos.mpr hab

open DDF.Foundations.DynamicalSystemsAndControl in
/-- A bounded-below internal entropy can decrease indefinitely while throughput
stays above one unit of power and total entropy grows by one unit per unit time. -/
theorem driven_trajectory_witness :
    ∃ (F : ReservoirFlux) (S : ℝ → ℝ), StrictAnti S ∧
      (∀ t, 2 < S t ∧ 1 < F.power t) ∧ ∀ a b, F.totalChange S a b = b - a := by
  let d := decay 1 1
  have hd (t : ℝ) : HasDerivAt d (-(d t)) t := by simpa [d] using hasDerivAt_decay 1 1 t
  have hc : Continuous d := continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt
  have hp (t : ℝ) : 0 < d t := decay_pos zero_lt_one 1 t
  let F : ReservoirFlux := ⟨1, zero_lt_one, fun t => 1 + d t, continuous_const.add hc,
    fun t => by linarith [hp t]⟩
  let S := fun t => 2 + d t
  have balance (t : ℝ) : HasDerivAt S (1 - F.power t / F.temperature) t := by
    simpa [S, F] using (hd t).const_add 2
  refine ⟨F, S, fun _ _ hab => add_lt_add_right (strictAnti_decay zero_lt_one zero_lt_one hab) 2,
    fun t => ⟨lt_add_of_pos_right _ (hp t), lt_add_of_pos_right _ (hp t)⟩, ?_⟩
  intro a b
  rw [F.totalChange_eq_integral_production (production := fun _ => 1) continuous_const balance]
  simp

end ReservoirFlux

/-! ## Independent copying and selection -/

/-- Joint output mass of independent binary channels, allowing distinct error
rates at different sites. An input word is fixed throughout the experiment. -/
def wordMass {L : ℕ} (error : Fin L → ℝ) (input output : Fin L → Bool) : ℝ :=
  ∏ i, bscRow (error i) (input i) (output i)

/-- Distributing the product of the row sums normalizes the entire word law. -/
theorem wordMass_isProbabilityOn {L : ℕ} {error : Fin L → ℝ}
    (he : ∀ i, error i ∈ Set.Icc 0 1) (input : Fin L → Bool) :
    IsProbabilityOn univ (wordMass error input) := by
  have rows := fun i => bscRow_isProbabilityOn (he i) (input i)
  refine ⟨fun w _ => Finset.prod_nonneg (fun i _ => (rows i).1 (w i) (mem_univ _)), ?_⟩
  unfold wordMass
  rw [← Fintype.prod_sum (fun i y => bscRow (error i) (input i) y)]
  simp only [fun i => (rows i).2, Finset.prod_const_one]

/-- The law lives on the finite probability simplex used for information and coding. -/
def wordLaw {L : ℕ} {error : Fin L → ℝ} (he : ∀ i, error i ∈ Set.Icc 0 1)
    (input : Fin L → Bool) : Source (Fin L → Bool) :=
  Source.ofMass _ (wordMass_isProbabilityOn he input)

/-- Exact copying is the diagonal atom of the joint channel. -/
theorem wordLaw_exactCopy {L : ℕ} {error : Fin L → ℝ}
    (he : ∀ i, error i ∈ Set.Icc 0 1) (input : Fin L → Bool) :
    (wordLaw he input).mass input = ∏ i, (1 - error i) := by
  simp [wordLaw, Source.mass_ofMass, wordMass, bscRow]

/-- Equal per-site accuracy gives the familiar power even for the empty word. -/
theorem homogeneous_exactCopy {L : ℕ} {q : ℝ} (hq : q ∈ Set.Icc 0 1)
    (input : Fin L → Bool) :
    (wordLaw (error := fun _ => 1 - q)
      (fun _ => ⟨sub_nonneg.mpr hq.2, sub_le_self _ hq.1⟩) input).mass input = q ^ L := by
  simp [wordLaw_exactCopy]

/-- The master has growth factor strictly above the unit background. -/
def Retained (σ q : ℝ) (L : ℕ) : Prop := 1 < σ * q ^ L

/-- Eigen's threshold for strict retention in the independent-site model. -/
theorem eigen_error_threshold {σ q : ℝ} (hσ : 1 < σ) (hq : q ∈ Set.Ioo 0 1) (L : ℕ) :
    Retained σ q L ↔ (L : ℝ) < Real.log σ / (-Real.log q) := by
  have hs : 0 < σ := zero_lt_one.trans hσ
  have hden : 0 < -Real.log q := neg_pos.mpr (Real.log_neg hq.1 hq.2)
  rw [Retained, ← Real.log_pos_iff (mul_pos hs (pow_pos hq.1 L)).le,
    Real.log_mul hs.ne' (pow_pos hq.1 L).ne', Real.log_pow, lt_div_iff₀ hden]
  constructor <;> intro h <;> linarith

/-- The greatest natural length is the ceiling of the real cutoff less one.
This handles an integral cutoff and the case where only length zero survives. -/
theorem greatest_retained_length {σ q : ℝ} (hσ : 1 < σ) (hq : q ∈ Set.Ioo 0 1) :
    IsGreatest {L : ℕ | Retained σ q L} (⌈Real.log σ / (-Real.log q)⌉₊ - 1) := by
  have hpos := Nat.ceil_pos.mpr (div_pos (Real.log_pos hσ) (neg_pos.mpr (Real.log_neg hq.1 hq.2)))
  have criterion (L : ℕ) := (eigen_error_threshold hσ hq L).trans Nat.lt_ceil.symm
  constructor
  · apply (criterion _).mpr
    omega
  · intro L hL
    have := (criterion L).mp hL
    omega

/-- Frequency update in a two-class model with unit background fitness and no
transitions from the background class back to the master class. -/
def nextMasterShare (σ fidelity x : ℝ) : ℝ :=
  σ * fidelity * x / (1 + (σ - 1) * x)

/-- A positive stationary share is uniquely determined by the fitness excess. -/
theorem stationary_share_iff {σ fidelity x : ℝ} (hσ : 1 < σ) (hx : 0 < x) :
    nextMasterShare σ fidelity x = x ↔ x = (σ * fidelity - 1) / (σ - 1) := by
  have hs := sub_pos.mpr hσ
  have hd : 0 < 1 + (σ - 1) * x := by positivity
  rw [nextMasterShare, div_eq_iff hd.ne', eq_div_iff (sub_pos.mpr hσ).ne']
  constructor
  · intro h
    have hz : (σ * fidelity - 1 - x * (σ - 1)) * x = 0 := by linear_combination h
    linarith [(mul_eq_zero.mp hz).resolve_right hx.ne']
  · intro h
    calc
      σ * fidelity * x = (1 + x * (σ - 1)) * x := by rw [h]; ring
      _ = x * (1 + (σ - 1) * x) := by ring

/-- A stationary population with positive master frequency exists exactly
below the logarithmic length threshold. -/
theorem positive_stationary_share_iff {σ q : ℝ} (hσ : 1 < σ) (hq : q ∈ Set.Ioo 0 1) (L : ℕ) :
    (∃ x ∈ Set.Ioc (0 : ℝ) 1, nextMasterShare σ (q ^ L) x = x) ↔
      (L : ℝ) < Real.log σ / (-Real.log q) := by
  rw [← eigen_error_threshold hσ hq]
  have hd := sub_pos.mpr hσ
  constructor
  · rintro ⟨x, hx, stationary⟩
    have h := (stationary_share_iff hσ hx.1).mp stationary
    apply sub_pos.mp
    rw [← (eq_div_iff hd.ne').mp h]
    exact mul_pos hx.1 hd
  · intro retained
    have hx := div_pos (sub_pos.mpr retained) hd
    refine ⟨_, ⟨hx, (div_le_one hd).mpr ?_⟩, (stationary_share_iff hσ hx).mpr rfl⟩
    have hpow := pow_le_one₀ hq.1.le hq.2.le (n := L)
    linarith [mul_le_of_le_one_right (zero_lt_one.trans hσ).le hpow]

/-- Exact equality at an integer length is neutral. Shorter words can still
be retained with the same parameters. -/
theorem integral_threshold_witness :
    Retained 4 (1 / 2) 1 ∧ (4 : ℝ) * (1 / 2) ^ 2 = 1 ∧ ¬ Retained 4 (1 / 2) 2 := by
  norm_num [Retained]

/-! ## Coupled success across stages -/

/-- A marginal stage yield is a probability, including the endpoints. -/
abbrev StageRate := Set.Icc (0 : ℝ) 1

/-- Completing the entire staged sequence requires success at every stage. -/
def stagedYield {k : ℕ} (p : Fin k → StageRate) : ℝ := ∏ i, (p i : ℝ)

/-- Joint law of the Boolean stage outcomes, with true denoting success. -/
def stageOutcomes {k : ℕ} (p : Fin k → StageRate) : Source (Fin k → Bool) :=
  wordLaw (error := fun i => 1 - p i)
    (fun i => ⟨sub_nonneg.mpr (p i).2.2, sub_le_self _ (p i).2.1⟩) (fun _ => true)

/-- The product yield is the mass of the all-success atom in the specified law. -/
theorem stagedYield_as_probability {k : ℕ} (p : Fin k → StageRate) :
    (stageOutcomes p).mass (fun _ => true) = stagedYield p := by
  simp [stageOutcomes, wordLaw_exactCopy, stagedYield]

/-- Interference retains a fraction of the nominal yield at each exposed
stage. Unexposed stages retain their original marginal. -/
def coupledRates {k : ℕ} (p : Fin k → StageRate) (exposed : Finset (Fin k))
    (α : StageRate) (i : Fin k) : StageRate :=
  let f : StageRate := if i ∈ exposed then α else ⟨1, zero_le_one, le_rfl⟩
  ⟨f.val * (p i).val, mul_nonneg f.2.1 (p i).2.1,
    (mul_le_of_le_one_left (p i).2.1 f.2.2).trans (p i).2.2⟩

/-- The one-pot yield under independent success at the attenuated rates. -/
def onePotYield {k : ℕ} (p : Fin k → StageRate) (exposed : Finset (Fin k)) (α : StageRate) : ℝ :=
  stagedYield (coupledRates p exposed α)

/-- The exact multiplicative penalty counts exposed stages, regardless of
the nominal probabilities or which stages are exposed. -/
theorem onePotYield_factorization {k : ℕ} (p : Fin k → StageRate)
    (exposed : Finset (Fin k)) (α : StageRate) :
    onePotYield p exposed α = (α : ℝ) ^ exposed.card * stagedYield p := by
  have h (i : Fin k) : (coupledRates p exposed α i : ℝ) =
      (if i ∈ exposed then (α : ℝ) else 1) * p i := by
    by_cases hi : i ∈ exposed <;> simp [coupledRates, hi]
  simp only [onePotYield, stagedYield, h, Finset.prod_mul_distrib,
    Finset.prod_ite_mem_eq exposed (fun _ => (α : ℝ)), Finset.prod_const]

/-- Strict loss requires both an exposed stage and a positive baseline at
every stage. These conditions suffice even under complete interference. -/
theorem onePotYield_lt_iff {k : ℕ} (p : Fin k → StageRate)
    (exposed : Finset (Fin k)) {α : StageRate} (hα : (α : ℝ) < 1) :
    onePotYield p exposed α < stagedYield p ↔
      exposed.Nonempty ∧ ∀ i, 0 < (p i : ℝ) := by
  rw [onePotYield_factorization]
  constructor
  · intro loss
    constructor
    · apply Finset.nonempty_iff_ne_empty.mpr
      rintro rfl
      simp at loss
    · intro i
      by_contra! hi
      have hz : stagedYield p = 0 :=
        Finset.prod_eq_zero (mem_univ i) (le_antisymm hi (p i).2.1)
      simp [hz] at loss
  · rintro ⟨hne, hp⟩
    exact mul_lt_of_lt_one_left (Finset.prod_pos (fun i _ => hp i))
      (pow_lt_one₀ α.2.1 hα hne.card_pos.ne')

/-- Charging each stage yields one factor per stage. -/
theorem all_stages_penalty {k : ℕ} (p : Fin k → StageRate) (α : StageRate) :
    onePotYield p univ α = (α : ℝ) ^ k * stagedYield p := by
  simp [onePotYield_factorization]

/-- Charging only transfers leaves the initial stage unpenalized. There are
exactly `k` transfers between `k + 1` stages. -/
theorem transfer_penalty (k : ℕ) (p : Fin (k + 1) → StageRate) (α : StageRate) :
    onePotYield p (univ.erase 0) α = (α : ℝ) ^ k * stagedYield p := by
  simp [onePotYield_factorization, Finset.card_erase_of_mem]

/-- With an increasing number of exposures, even varying nominal yields are
bounded above by a geometric sequence converging to zero. -/
theorem onePotYield_tendsto_zero (p : (k : ℕ) → Fin k → StageRate)
    {α : StageRate} (hα : (α : ℝ) < 1) :
    Filter.Tendsto (fun k => onePotYield (p k) univ α) Filter.atTop (nhds 0) := by
  have baseline (k : ℕ) : stagedYield (p k) ∈ Set.Icc 0 1 := by
    exact ⟨Finset.prod_nonneg (fun i _ => (p k i).2.1),
      Finset.prod_le_one₀ (fun i _ => (p k i).2.1) (fun i _ => (p k i).2.2)⟩
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_pow_atTop_nhds_zero_of_lt_one α.2.1 hα)
  · intro k
    change 0 ≤ onePotYield (p k) univ α
    rw [all_stages_penalty]
    exact mul_nonneg (pow_nonneg α.2.1 _) (baseline k).1
  · intro k
    change onePotYield (p k) univ α ≤ (α : ℝ) ^ k
    rw [all_stages_penalty]
    exact mul_le_of_le_one_right (pow_nonneg α.2.1 _) (baseline k).2

/-- In a model of synthesis, ligation, and copying with nominal yield one half
per stage, a factor of one half at each transfer gives a fourfold loss. -/
theorem three_stage_witness :
    ∃ (p : Fin 3 → StageRate) (α : StageRate),
      stagedYield p = 1 / 8 ∧ onePotYield p (univ.erase 0) α = 1 / 32 := by
  let half : StageRate := ⟨1 / 2, by constructor <;> norm_num⟩
  refine ⟨fun _ => half, half, ?_, ?_⟩
  · norm_num [stagedYield, half]
  · rw [transfer_penalty 2]
    norm_num [stagedYield, half]

/-! ## Heredity, boundaries, and translation -/

/-- Two heritable types, a damaged/intact cellular boundary, and two catalyst types.
A word has two symbols. Expression can fail to produce a catalyst.
Descendant counts are per individual and one tick is one generation. -/
structure Organization where
  inheritType : Bool → Bool
  descendants : Bool → ℕ
  boundaryStep : Bool → Bool
  express : (Fin 2 → Bool) → Option Bool
  activity : Bool → ℕ

namespace Organization

/-- Two faithfully inherited types both leave descendants, at different rates. -/
def DifferentialPersistence (M : Organization) : Prop :=
  ∃ i j, M.inheritType i = i ∧ M.inheritType j = j ∧
    0 < M.descendants i ∧ M.descendants i < M.descendants j

/-- An intact boundary persists under the driven dynamics, and a damaged
boundary reaches the intact state after finitely many ticks. -/
def BoundaryMaintenance (M : Organization) : Prop :=
  M.boundaryStep true = true ∧ ∃ n : ℕ, M.boundaryStep^[n] false = true

/-- The first symbol codes a catalyst independently of the second symbol.
The two code values specify catalysts with distinguishable activities. -/
def CodedTranslation (M : Organization) : Prop :=
  ∃ decode : Bool → Bool,
    (∀ w, M.express w = some (decode (w 0))) ∧
    M.activity (decode false) ≠ M.activity (decode true)

/-- An edge records one generation of actual descent. A type with zero
descendants has no outgoing edge. The generation index is a causal clock. -/
def lineage (M : Organization) : CausalHistory (ℕ × Bool) ℕ where
  step s t := t.1 = s.1 + 1 ∧ t.2 = M.inheritType s.2 ∧ 0 < M.descendants s.2
  date := Prod.fst
  advances := by
    intro s t edge
    change s.1 < t.1
    rw [edge.1]
    exact Nat.lt_succ_self _

/-- Faithful transmission with positive offspring gives a causal path through
every finite generation of that type. -/
theorem lineage_to_generation {M : Organization} {i : Bool}
    (faithful : M.inheritType i = i) (fertile : 0 < M.descendants i) (n : ℕ) :
    Relation.ReflTransGen M.lineage.step (0, i) (n, i) := by
  induction n with
  | zero => exact .refl
  | succ n ih => exact ih.tail ⟨rfl, faithful.symm, fertile⟩

/-- Starting from one individual per type, the count advantage persists
at every positive generation and both types have a causal history there. -/
theorem differential_lineages {M : Organization} (h : M.DifferentialPersistence) :
    ∃ i j, i ≠ j ∧ ∀ n : ℕ,
      Relation.ReflTransGen M.lineage.step (0, i) (n + 1, i) ∧
      Relation.ReflTransGen M.lineage.step (0, j) (n + 1, j) ∧
      M.descendants i ^ (n + 1) < M.descendants j ^ (n + 1) := by
  obtain ⟨i, j, hi, hj, fertile, diff⟩ := h
  refine ⟨i, j, fun e => diff.ne (congrArg M.descendants e), fun n => ?_⟩
  exact ⟨lineage_to_generation hi fertile _, lineage_to_generation hj (fertile.trans diff) _,
    pow_lt_pow_left₀ diff (Nat.zero_le _) (Nat.succ_ne_zero n)⟩

/-- All examples use the same carriers. The controls vary the descendant
counts, the boundary dynamics, and the actual molecule expressed. -/
def finiteModel (h b c : Bool) : Organization where
  inheritType := id
  descendants i := if h && i then 2 else 1
  boundaryStep := fun _ => b
  express w := some (if c then w 0 else false)
  activity a := if a then 1 else 0

private theorem finiteModel_persistence (h b c : Bool) :
    (finiteModel h b c).DifferentialPersistence ↔ h = true := by
  cases h
  · simp [DifferentialPersistence, finiteModel]
  · exact iff_of_true ⟨false, true, rfl, rfl, by norm_num [finiteModel],
      by norm_num [finiteModel]⟩ rfl

private theorem finiteModel_boundary (h b c : Bool) :
    (finiteModel h b c).BoundaryMaintenance ↔ b = true := by
  cases b
  · simp [BoundaryMaintenance, finiteModel]
  · exact iff_of_true ⟨rfl, 1, rfl⟩ rfl

private theorem finiteModel_translation (h b c : Bool) :
    (finiteModel h b c).CodedTranslation ↔ c = true := by
  cases c
  · refine iff_of_false ?_ (by decide)
    rintro ⟨decode, reads, different⟩
    have same (v : Bool) : false = decode v :=
      Option.some.inj (reads (fun _ => v))
    exact different (congrArg (finiteModel h b false).activity ((same false).symm.trans (same true)))
  · exact iff_of_true ⟨id, fun _ => rfl, by simp [finiteModel]⟩ rfl

/-- Every Boolean valuation of the three properties is realized by operations
on the same finite carriers. This includes each singleton, each pair alone,
the joint realization, and the model lacking all three. -/
theorem three_axis_independence (h b c : Bool) :
    ∃ M : Organization, (M.DifferentialPersistence ↔ h = true) ∧
      (M.BoundaryMaintenance ↔ b = true) ∧ (M.CodedTranslation ↔ c = true) :=
  ⟨finiteModel h b c, finiteModel_persistence h b c, finiteModel_boundary h b c,
    finiteModel_translation h b c⟩

/-- Even the conjunction of the other two properties fails to force the third. -/
theorem pairwise_countermodels :
    (∃ M : Organization, M.DifferentialPersistence ∧ M.BoundaryMaintenance ∧ ¬ M.CodedTranslation) ∧
    (∃ M : Organization, M.DifferentialPersistence ∧ ¬ M.BoundaryMaintenance ∧ M.CodedTranslation) ∧
    (∃ M : Organization, ¬ M.DifferentialPersistence ∧ M.BoundaryMaintenance ∧ M.CodedTranslation) := by
  obtain ⟨x, hx, bx, cx⟩ := three_axis_independence true true false
  obtain ⟨y, hy, by', cy⟩ := three_axis_independence true false true
  obtain ⟨z, hz, bz, cz⟩ := three_axis_independence false true true
  exact ⟨⟨x, hx.mpr rfl, bx.mpr rfl, fun h => Bool.noConfusion (cx.mp h)⟩,
    ⟨y, hy.mpr rfl, fun h => Bool.noConfusion (by'.mp h), cy.mpr rfl⟩,
    ⟨z, fun h => Bool.noConfusion (hz.mp h), bz.mpr rfl, cz.mpr rfl⟩⟩

end Organization

end

end DDF.Physics.InformationThermodynamicsAndLife
