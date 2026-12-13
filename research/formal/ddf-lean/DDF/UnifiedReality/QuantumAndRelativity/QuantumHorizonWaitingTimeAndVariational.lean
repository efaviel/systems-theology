/- Discipline: Systems Theology | Elijah Faviel -/
import DDF.Foundations.StoppingTimeAndRenewal
import DDF.Foundations.BudgetedExclusionAndProtection
import DDF.Foundations.FiniteProbabilityAndTilting
import DDF.Physics.QuantumCore
import DDF.UnifiedReality.QuantumAndRelativity.RaychaudhuriFocusingAndCovariantHorizonEntropy
import DDF.UnifiedReality.HingesAndCalibration.AllFiveHingesScopeSensitiveMDLParity
import DDF.UnifiedReality.CombinatoricsAndGraphs.SheafCohomologyBraessBorelCantelliAndSpeedLimit
import DDF.UnifiedReality.CombinatoricsAndGraphs.ElectricalStemmaticsAppealsSiloAndPinning
import DDF.UnifiedReality.QuantumAndRelativity.ConwayKochenMonogamyAndNonSemialgebraicDPI
import DDF.FrontierDiscovery.QuantumSteinLemmaFiniteBlocklength
import DDF.Hinges.FreeRefusalVsRestorativeGraceHinge
import DDF.Interop.AlgorithmicInformationAndMDL
import DDF.FrontierDiscovery.GoodhartPhaseTransitionsAndDistributionalShift
import DDF.FrontierDiscovery.ObservedCurrentTURAndRedundantResetHeat
import DDF.FrontierDiscovery.MartingaleOptionalStoppingAndDoobMaximal
import DDF.Reality.TypedBridgeConstitution
import DDF.Meta.KernelHygieneAndVacuityAudit
import QuantumInfo.ResourceTheory.HypothesisTesting

/-!
# Quantum testing, focused horizons and waiting times

In DDF's systems theology, finite information
budgets constrain observations at a cut. The same survival probability sets the
price of a missed audit, a coded reserve and a sequential alarm.
-/

noncomputable section

namespace DDF.UnifiedReality.QuantumAndRelativity.QuantumHorizonWaitingTimeAndVariational

open MeasureTheory Filter Finset
open scoped BigOperators ENNReal Topology
open DDF.Foundations.StoppingTimeAndRenewal
open DDF.UnifiedReality.QuantumAndRelativity.RaychaudhuriFocusingAndCovariantHorizonEntropy
open DDF.UnifiedReality.HingesAndCalibration.AllFiveHingesScopeSensitiveMDLParity
open DDF.UnifiedReality.CombinatoricsAndGraphs.SheafCohomologyBraessBorelCantelliAndSpeedLimit
  (AlmostSureCascadeRecovery randomSchedule fadingArchiveRate fadingArchiveRate_bounds
   fading_archive_critical_survival_dichotomy coinPainPanel coinPainPanel_stepRatio_eq)
open DDF.FrontierDiscovery.EpistemicLockInAndPolarizationPhaseTransition (Accuracy)
open DDF.FrontierDiscovery.AuditedCascadeInfiniteScheduleZeroOneLaw
  (audited_cascade_consistent_iff_infinite_schedule)
open DDF.Interop.AlgorithmicInformationAndMDL (mdl idealLength)

/-! ## Focusing and survival -/

def focusedCapacity {T : ℝ} (L : CovariantLightSheet T) (ℓ t : ℝ) : ℝ :=
  bekensteinHawkingEntropy ℓ (L.radius 0) * (1 + L.θ 0 * t / 2)^2

/-- Both geometric bounds apply to the same remaining information budget. -/
def effectiveCapacity {T : ℝ} (L : CovariantLightSheet T) (ℓ t debit : ℝ) : ℝ :=
  min (focusedCapacity L ℓ t) (bekensteinHawkingEntropy ℓ (L.radius 0) - debit)

private theorem effective_floor_le_cut_floor {T ℓ t debit : ℝ} (L : CovariantLightSheet T)
    (hℓ : 0 < ℓ) (ht : t ∈ Set.Icc 0 T)
    (hdebit : debit ≤ bekensteinHawkingEntropy ℓ (L.radius 0) - bekensteinHawkingEntropy ℓ (L.radius t)) :
    Real.exp (-effectiveCapacity L ℓ t debit) ≤ Real.exp (-bekensteinHawkingEntropy ℓ (L.radius t)) := by
  have ceiling : bekensteinHawkingEntropy ℓ (L.radius t) ≤ effectiveCapacity L ℓ t debit :=
    le_min (light_sheet_focused_entropy_ceiling L hℓ ht) (by linarith only [hdebit])
  exact Real.exp_le_exp.mpr (neg_le_neg ceiling)

/-- A floor on every finite survival product pays for the entire rate series. -/
private theorem hazard_budget_of_floor (r : ℕ → ℝ) (hr : ∀ i, 0 ≤ r i ∧ r i < 1)
    {b : ℝ} (hb : 0 < b) (floor : ∀ n, b ≤ survival r n) :
    Summable r ∧ ∑' i, r i ≤ -Real.log b := by
  have bound (n : ℕ) : ∑ i ∈ range n, r i ≤ -Real.log b := by
    have logs := Real.log_le_log hb (floor n)
    rw [survival, Real.log_prod (fun i _ => (sub_pos.mpr (hr i).2).ne')] at logs
    have term (i : ℕ) : Real.log (1 - r i) ≤ -r i := by
      linarith only [Real.log_le_sub_one_of_pos (sub_pos.mpr (hr i).2)]
    have total := sum_le_sum (s := range n) (fun i _ => term i)
    rw [sum_neg_distrib] at total
    linarith
  exact ⟨summable_of_sum_range_le (fun i => (hr i).1) bound,
    Real.tsum_le_of_sum_range_le (fun i => (hr i).1) bound⟩

/-- Optical depth parametrizes the entire comparison interval before its pole. -/
def cutTime (θ u : ℝ) : ℝ := (-2 / θ) * (1 - Real.exp (-u))

private theorem optical_cut {T ℓ : ℝ} (L : CovariantLightSheet T) (hθ : L.θ 0 < 0) (u : ℝ) :
    focusedCapacity L ℓ (cutTime (L.θ 0) u) =
      bekensteinHawkingEntropy ℓ (L.radius 0) * Real.exp (-2 * u) := by
  have factor : 1 + L.θ 0 * cutTime (L.θ 0) u / 2 = Real.exp (-u) := by
    unfold cutTime
    field_simp [hθ.ne]
    ring
  rw [focusedCapacity, factor, sq, ← Real.exp_add]
  ring_nf

/-- For a weight already horizon-bound at entry the strict regime begins at once.
Otherwise the envelope crosses the reserve at one interior time. -/
def ReserveCrossing {T : ℝ} (L : CovariantLightSheet T) (ℓ w : ℝ) : Prop :=
  let C := bekensteinHawkingEntropy ℓ (L.radius 0)
  let b := -Real.log w
  let pole := -2 / L.θ 0
  (C ≤ b → ∀ t ∈ Set.Ioo 0 pole, focusedCapacity L ℓ t < b) ∧
  (b < C → ∃ cross ∈ Set.Ioo 0 pole, ∀ t ∈ Set.Ico 0 pole,
      (t < cross ↔ b < focusedCapacity L ℓ t) ∧
      (t = cross ↔ b = focusedCapacity L ℓ t) ∧
      (cross < t ↔ focusedCapacity L ℓ t < b)) ∧
  (∀ t ∈ Set.Icc 0 T, focusedCapacity L ℓ t < b → bekensteinHawkingEntropy ℓ (L.radius t) < b) ∧
  ∃ t ∈ Set.Ioo 0 pole, focusedCapacity L ℓ t < b

theorem horizon_debit_caps_audit_budget_and_forces_caustic_reserve_crossover
    {T t ℓ : ℝ} (L : CovariantLightSheet T) (hθ : L.θ 0 < 0) (hℓ : 0 < ℓ)
    (ht : t ∈ Set.Icc 0 T) (current slope S : ℝ → ℝ)
    (deriv : ∀ u ∈ Set.Icc 0 T, HasDerivAt current (slope u) u)
    (initial : current 0 ≤ -L.θ 0 / (4 * ℓ^2))
    (matter : ∀ u ∈ Set.Icc 0 T, slope u ≤ L.Ric u / (4 * ℓ^2))
    (transport : ∀ u ∈ Set.Icc 0 T, HasDerivAt S (current u * horizonArea (L.radius u)) u)
    (r : ℕ → ℝ) (hr : ∀ i, 0 ≤ r i ∧ r i < 1)
    (fits : ∀ n, Real.exp (-bekensteinHawkingEntropy ℓ (L.radius t)) ≤ survival r n)
    (a : Accuracy) (state : Bool) :
    let Ceff := effectiveCapacity L ℓ t (S t - S 0)
    Summable r ∧ (∑' i, r i) ≤ Ceff ∧
    0 < scheduleLaw r hr {ω | firstHitTime ω = ⊤} ∧
    ¬ AlmostSureCascadeRecovery a state r hr ∧
    ∀ w : ℝ, 0 < w → w < 1 → ReserveCrossing L ℓ w := by
  dsimp only
  have focus := light_sheet_focused_entropy_ceiling L hℓ ht
  have debit := (covariant_entropy_of_ricci_controlled_current L hℓ current slope S
    deriv initial matter transport ht).1
  obtain ⟨hs, budget⟩ := hazard_budget_of_floor r hr (Real.exp_pos _) fits
  rw [Real.log_exp, neg_neg] at budget
  have never := (survival_hazard_tri_phase r hr).1.mp hs
  refine ⟨hs, le_min (budget.trans focus) (by linarith), never, ?_, ?_⟩
  · intro recovery
    have hit : ∀ᵐ ω ∂scheduleLaw r hr, firstHitTime ω ≠ ⊤ := by
      filter_upwards [recovery] with ω hω
      obtain ⟨i, hi⟩ := ((audited_cascade_consistent_iff_infinite_schedule a state _).mp hω).nonempty
      intro htop
      exact Bool.noConfusion ((hi : ω i = true).symm.trans
        ((firstHitTime_eq_top_iff ω).mp htop (i+1) i (Nat.lt_succ_self i)))
    exact never.ne' (by simpa using ae_iff.mp hit)
  · intro w hw hw₁
    let C := bekensteinHawkingEntropy ℓ (L.radius 0)
    let b := -Real.log w
    have hc : 0 < C := by
      change 0 < bekensteinHawkingEntropy ℓ (L.radius 0)
      rw [bekensteinHawkingEntropy_eq]
      exact mul_pos Real.pi_pos (sq_pos_of_pos (div_pos (L.radius_pos 0 ⟨le_rfl, L.time_nonneg⟩) hℓ))
    have hb : 0 < b := neg_pos.mpr (Real.log_neg hw hw₁)
    let pole := -2 / L.θ 0
    have hpole : 0 < pole := div_pos_of_neg_of_neg (by norm_num) hθ
    have clock : StrictMono (cutTime (L.θ 0)) := fun _ _ h =>
      mul_lt_mul_of_pos_left (sub_lt_sub_left (Real.exp_lt_exp.mpr (neg_lt_neg h)) 1) hpole
    have atZero : cutTime (L.θ 0) 0 = 0 := by simp [cutTime]
    have covers (s : ℝ) (hs : s < pole) : ∃ u, cutTime (L.θ 0) u = s := by
      have inside : 0 < 1-s/pole := sub_pos.mpr ((div_lt_one hpole).mpr hs)
      refine ⟨-Real.log (1-s/pole), ?_⟩
      change pole * (1-Real.exp (- -Real.log (1-s/pole))) = s
      rw [neg_neg, Real.exp_log inside, sub_sub_cancel]
      field_simp [hpole.ne']
    have alreadyBound : C ≤ b → ∀ s ∈ Set.Ioo 0 pole, focusedCapacity L ℓ s < b := by
      intro already s hs
      obtain ⟨u, rfl⟩ := covers s hs.2
      have hu : 0 < u := clock.lt_iff_lt.mp (atZero.trans_lt hs.1)
      rw [optical_cut L hθ]
      exact (mul_lt_of_lt_one_right hc (Real.exp_lt_one_iff.mpr (by linarith))).trans_le already
    have transition : b < C → ∃ cross ∈ Set.Ioo 0 pole, ∀ s ∈ Set.Ico 0 pole,
        (s < cross ↔ b < focusedCapacity L ℓ s) ∧ (s = cross ↔ b = focusedCapacity L ℓ s) ∧
          (cross < s ↔ focusedCapacity L ℓ s < b) := by
      intro starts
      let u := Real.log (C / b) / (2 - 0)
      have phases (v : ℝ) := log_crossover_trichotomy (a := 2) (b := 0) hb starts (by norm_num) v
      have hu : 0 < u := (phases 0).1
      refine ⟨cutTime (L.θ 0) u, ⟨atZero.symm.trans_lt (clock hu),
        mul_lt_of_lt_one_right hpole (sub_lt_self _ (Real.exp_pos _))⟩, fun s hs => ?_⟩
      obtain ⟨v,rfl⟩ := covers s hs.2
      simpa only [clock.lt_iff_lt, clock.injective.eq_iff, optical_cut L hθ, neg_zero, zero_mul,
        Real.exp_zero, mul_one] using (phases v).2
    refine ⟨alreadyBound, transition, fun s hs h => (light_sheet_focused_entropy_ceiling L hℓ hs).trans_lt h, ?_⟩
    rcases le_or_gt C b with already | starts
    · have mid : pole/2 ∈ Set.Ioo 0 pole := ⟨half_pos hpole, half_lt_self hpole⟩
      exact ⟨_,mid,alreadyBound already _ mid⟩
    · obtain ⟨cross,hcross,regimes⟩ := transition starts
      obtain ⟨s,hafter,hbefore⟩ := exists_between hcross.2
      have hs := hcross.1.trans hafter
      exact ⟨s,⟨hs,hbefore⟩,((regimes s ⟨hs.le,hbefore⟩).2.2).mp hafter⟩

/-- A single fair trial fits the calibrated vacuum cut. Varying only the
reserve realizes both initial regimes on the very same sheet. -/
theorem funded_vacuum_audit_witness (a : Accuracy) (state : Bool) :
    let L := vacuumLightSheet (T := 1) (by norm_num) (by norm_num)
    let ℓ := Real.sqrt (Real.pi / Real.log 2) / 2
    let C := bekensteinHawkingEntropy ℓ (L.radius 0)
    ∃ (r : ℕ → ℝ) (hr : ∀ i, 0 ≤ r i ∧ r i < 1),
      (∑' i, r i) = 1/2 ∧ 0 < scheduleLaw r hr {ω | firstHitTime ω = ⊤} ∧
      ¬ AlmostSureCascadeRecovery a state r hr ∧
      (∃ w ∈ Set.Ioo (0:ℝ) 1, C < -Real.log w ∧ ReserveCrossing L ℓ w) ∧
      (∃ w ∈ Set.Ioo (0:ℝ) 1, -Real.log w < C ∧ ReserveCrossing L ℓ w) := by
  intro L ℓ C
  have calibrated := bisimilar_panel_attains_focusing_ceiling
  have lengthPos : 0 < ℓ := calibrated.1
  have contract : L.θ 0 < 0 := calibrated.2.2.1
  have cut : bekensteinHawkingEntropy ℓ (L.radius 1) = Real.log 2 :=
    calibrated.2.2.2.2.1.trans (by simp)
  have hC : 0 < C := by
    change 0 < bekensteinHawkingEntropy ℓ (L.radius 0)
    rw [bekensteinHawkingEntropy_eq]
    exact mul_pos Real.pi_pos (sq_pos_of_pos (div_pos (L.radius_pos 0 (by norm_num)) lengthPos))
  let r (i : ℕ) : ℝ := if i = 0 then 1/2 else 0
  have hr (i : ℕ) : 0 ≤ r i ∧ r i < 1 := by by_cases h : i = 0 <;> norm_num [r,h]
  have fits (n : ℕ) : Real.exp (-bekensteinHawkingEntropy ℓ (L.radius 1)) ≤ survival r n := by
    rw [cut,Real.exp_neg,Real.exp_log (by norm_num : (0:ℝ)<2)]
    cases n with
    | zero => norm_num [survival]
    | succ k => rw [survival, prod_range_succ']; norm_num [r]
  have wall := horizon_debit_caps_audit_budget_and_forces_caustic_reserve_crossover L contract lengthPos
    (t := 1) (by norm_num) (fun _ => 0) (fun _ => 0) (fun _ => 0)
    (fun u _ => hasDerivAt_const u (0:ℝ)) (div_nonneg (neg_nonneg.mpr contract.le) (by positivity))
    (fun _ _ => by change (0:ℝ) ≤ 0 / _; simp)
    (fun u _ => by simpa only [zero_mul] using hasDerivAt_const u (0:ℝ)) r hr fits a state
  have weight (z : ℝ) (hz : 0 < z) : Real.exp (-z) ∈ Set.Ioo (0:ℝ) 1 :=
    ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (neg_neg_of_pos hz)⟩
  have high := weight (C+1) (by linarith)
  have low := weight (C/2) (half_pos hC)
  refine ⟨r,hr,?_,wall.2.2.1,wall.2.2.2.1,
    ⟨_,high,by rw [Real.log_exp]; linarith,wall.2.2.2.2 _ high.1 high.2⟩,
    ⟨_,low,by rw [Real.log_exp]; linarith,wall.2.2.2.2 _ low.1 low.2⟩⟩
  simp [r]

open DDF.Hinges.FreeRefusalVsRestorativeGraceHinge (harmonic_hazard_prod_exact)
open DDF.FrontierDiscovery.VanishingRateMiracleSummabilityDichotomy
  (harmonic_rate_bounds harmonic_rate_not_summable)

/-- The stay probabilities for the finite-prefix settlement twin. -/
def qVanish (M : ℕ) (p : ℕ → ℝ) (i : ℕ) : ℝ :=
  if i < M then p i else 1 - 1 / (((i - M : ℕ) : ℝ) + 2)

private theorem twin_bounds (M : ℕ) (p : ℕ → ℝ) (hp : ∀ i < M, 0 < p i ∧ p i ≤ 1) (i : ℕ) :
    0 ≤ 1 - qVanish M p i ∧ 1 - qVanish M p i < 1 := by
  unfold qVanish
  split_ifs with h
  · exact ⟨sub_nonneg.mpr (hp i h).2, sub_lt_self _ (hp i h).1⟩
  · simpa using harmonic_rate_bounds (i-M)

theorem hinge4_qVanish_infinite_mean_waiting_time_and_horizon_breach
    (M : ℕ) (p : ℕ → ℝ) (hp : ∀ i < M, 0 < p i ∧ p i ≤ 1)
    {T : ℝ} (L : CovariantLightSheet T) (ℓ t debit : ℝ) (hℓ : 0 < ℓ) (ht : t ∈ Set.Icc 0 T)
    (hdebit : debit ≤ bekensteinHawkingEntropy ℓ (L.radius 0) - bekensteinHawkingEntropy ℓ (L.radius t)) :
    let r := fun i => 1 - qVanish M p i
    let μ := scheduleLaw r (twin_bounds M p hp)
    let P := ∏ i ∈ range M, p i
    μ {ω | firstHitTime ω < ⊤} = 1 ∧ (∫⁻ ω, firstHitTime ω ∂μ) = ⊤ ∧
    ∀ N : ℕ, let s := μ.real (noHitBefore (M+N))
      s = P / (N+1) ∧ (P * Real.exp (effectiveCapacity L ℓ t debit) < N+1 →
        s < Real.exp (-effectiveCapacity L ℓ t debit) ∧
        s < Real.exp (-bekensteinHawkingEntropy ℓ (L.radius t))) := by
  intro r μ P
  have hP : 0 < P := prod_pos fun i hi => (hp i (mem_range.mp hi)).1
  have tail (N : ℕ) : survival r (M+N) = P / (N+1) := by
    simp only [survival, r, sub_sub_cancel, prod_range_add]
    have front : (∏ i ∈ range M, qVanish M p i) = P :=
      prod_congr rfl fun i hi => ite_eq_left (mem_range.mp hi)
    rw [front]
    have late (i : ℕ) : ¬ M + i < M := by omega
    simp only [qVanish, late, ↓reduceIte, Nat.add_sub_cancel_left]
    rw [← mul_one_div, ← harmonic_hazard_prod_exact.1 N]
  have rates : ¬ Summable r := by
    intro hs
    have h := (summable_nat_add_iff (f := r) M).2 hs
    apply harmonic_rate_not_summable
    simpa [r, qVanish, Nat.add_comm _ M] using h
  have tails : ¬ Summable (survival r) := by
    intro hs
    have h := (summable_nat_add_iff (f := survival r) M).2 hs
    have shifted : Summable (fun n : ℕ => P / ((n : ℝ)+1)) :=
      h.congr fun n => by simpa only [Nat.add_comm n M] using tail n
    have harmonic := shifted.mul_left P⁻¹
    apply Real.not_summable_one_div_natCast
    apply (summable_nat_add_iff 1).mp
    convert harmonic using 1
    funext n
    push_cast
    field_simp [hP.ne']
  obtain ⟨hit, mean⟩ := (survival_hazard_tri_phase r (twin_bounds M p hp)).2.2.1.mp ⟨rates, tails⟩
  refine ⟨hit, mean, fun N => ?_⟩
  have exactMass := (scheduleLaw_noHitBefore r (twin_bounds M p hp) (M+N)).2.trans (tail N)
  refine ⟨exactMass, fun breach => ?_⟩
  have bound : μ.real (noHitBefore (M+N)) < Real.exp (-effectiveCapacity L ℓ t debit) := by
    rw [exactMass, Real.exp_neg, div_lt_iff₀ (by positivity), ← div_eq_inv_mul]
    exact (lt_div_iff₀ (Real.exp_pos _)).2 breach
  exact ⟨bound, bound.trans_le (effective_floor_le_cut_floor L hℓ ht hdebit)⟩

/-- Reserve mass makes the observed quiet history certain on its protected branch.
The signed length difference uses the complete encoded five-slot profiles. -/
theorem fading_archive_five_hinge_mdl_phase_transition_and_horizon_breach
    {T : ℝ} (L : CovariantLightSheet T) (ℓ t debit : ℝ) (hℓ : 0 < ℓ) (ht : t ∈ Set.Icc 0 T)
    (hdebit : debit ≤ bekensteinHawkingEntropy ℓ (L.radius 0) - bekensteinHawkingEntropy ℓ (L.radius t))
    (A : FiveHingeProfileSpec) (k n : ℕ) :
    let C := effectiveCapacity L ℓ t debit
    let s := (scheduleLaw fadingArchiveRate fadingArchiveRate_bounds).real (noHitBefore n)
    let R := A.set hinge5Id (hinge5CodedReserveSlot k)
    let Δ := (totalFiveHingeBits R : ℤ) - (totalFiveHingeBits A : ℤ)
    let w := (dyadicReserve k : ℝ)
    0 < 1 / (2 * (n : ℝ) + 1) ∧ 1 / (2 * (n : ℝ) + 1) ≤ s ∧
    (Real.exp (2*C) < (n : ℝ)+1 → s < Real.exp (-C) ∧ s < Real.exp (-bekensteinHawkingEntropy ℓ (L.radius t))) ∧
    ((4 : ℝ)^(Δ + (k : ℤ)) < (n : ℝ)+1 →
      mdl (totalFiveHingeBits R) (idealLength (w + (1-w)*s)) <
        mdl (totalFiveHingeBits A) (idealLength s) ∧
      ∀ mass ∈ Set.Icc w 1, mdl (totalFiveHingeBits R) (idealLength mass) <
        mdl (totalFiveHingeBits A) (idealLength s)) := by
  intro C s R Δ w
  have panel := coinPainPanel_stepRatio_eq fadingArchiveRate fadingArchiveRate_bounds
  have archive := fading_archive_critical_survival_dichotomy coinPainPanel _ _ panel.1
    (fun i _ => (panel.2.2 i).le)
  have mass : s = (Nat.centralBinom n : ℝ) / 4^n := archive.1 n
  have lower : 1 / (2*(n : ℝ)+1) ≤ s := by
    rw [mass, div_le_div_iff₀ (by positivity) (by positivity), one_mul, mul_comm]
    exact_mod_cast Nat.four_pow_le_two_mul_add_one_mul_centralBinom n
  have upper : s ≤ 1 / Real.sqrt ((n : ℝ)+1) := mass.trans_le (archive.2.1 n)
  have sn : 0 < Real.sqrt ((n : ℝ)+1) := Real.sqrt_pos.mpr (by positivity)
  have sp : 0 < s := lt_of_lt_of_le (by positivity : 0 < 1 / (2*(n : ℝ)+1)) lower
  refine ⟨by positivity, lower, ?_, ?_⟩
  · intro h
    have scale : Real.exp C < Real.sqrt ((n : ℝ)+1) := by
      apply (Real.lt_sqrt (Real.exp_pos C).le).mpr
      rwa [sq, ← Real.exp_add, ← two_mul]
    have bound : s < Real.exp (-C) := upper.trans_lt (by
      simpa [Real.exp_neg, one_div] using (inv_lt_inv₀ sn (Real.exp_pos C)).2 scale)
    exact ⟨bound, bound.trans_le (effective_floor_le_cut_floor L hℓ ht hdebit)⟩
  · intro h
    have hw : 0 < w := pow_pos (by norm_num : (0:ℝ) < 1/2) k
    have protect : w ≤ w + (1-w)*s :=
      le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr (dyadicReserve k).2.2) sp.le)
    have rootBound : (2 : ℝ)^(Δ+(k:ℤ)) < Real.sqrt ((n:ℝ)+1) := by
      apply (Real.lt_sqrt (by positivity)).mpr
      rwa [sq, ← mul_zpow, show (2:ℝ)*2=4 by norm_num]
    rw [zpow_add₀ (by norm_num), zpow_natCast] at rootBound
    have price : (2:ℝ)^Δ * s < w := calc
      _ ≤ 2^Δ * (1 / Real.sqrt ((n:ℝ)+1)) := mul_le_mul_of_nonneg_left upper (by positivity)
      _ < w := by
        change _ < (1/2 : ℝ)^k
        rw [one_div_pow, mul_one_div, div_lt_div_iff₀ sn (by positivity), one_mul]
        exact rootBound
    have beats (q : ℝ) (hq : w ≤ q) : mdl (totalFiveHingeBits R) (idealLength q) <
        mdl (totalFiveHingeBits A) (idealLength s) :=
      (signed_mdl_comparison_iff _ _ (hw.trans_le hq) sp).2.1.mpr
        ((lt_div_iff₀ sp).mpr (price.trans_le hq))
    exact ⟨beats _ protect, fun q hq => beats q hq.1⟩

/-! ## Quantum tests and joint protection -/

open DDF.FrontierDiscovery.QuantumSteinLemmaFiniteBlocklength
  (Effect Test accept alpha beta iid iid_prob optimalBeta quantumAlpha quantumBeta quantumOptimalBeta)
open DDF.Groundings.QuantumInfoEntropyDPIBridge (diagonalState)
open DDF.Foundations.InformationAndCoding (IsProbabilityOn)
open DDF.UnifiedReality.CombinatoricsAndGraphs.ElectricalStemmaticsAppealsSiloAndPinning
  (LogEntry hedgeProbability hedge_born_table hedge_full_born_probability passes single_run_optimal_pass
   KrausChannel singlePass bearerRelief noOutside
   quantum_hedging_guarantees_program_pass_and_bearer_shortfall)
open DDF.FrontierDiscovery.TypedMoralRepairHallBoundary (hallDeficiency combinedElig)
open DDF.FrontierDiscovery.HallMarriageNonFungibleAllocationBoundary (Feasible)
open DDF.UnifiedReality.QuantumAndRelativity.ConwayKochenMonogamyAndNonSemialgebraicDPI
  (BinaryBox correlation fineFacet abBox acBox halfMixture signalingAtom signaling_mixture_trap cross_facet_monogamy
   chshVariantWinProb facetParity)
open DDF.FrontierDiscovery.MultipartiteEntanglementMonogamyAndHolism
  (NoSignalingBox Spin quantumBox quantumBox_correlations quantumCorrelations quantum_toner_verstraete
   no_signaling_scores_iff)

private theorem quantumOptimalBeta_singleton {X : Type} [Fintype X] [DecidableEq X]
    (ρ σ : MState X) (ε : Prob) :
    quantumOptimalBeta ρ σ ε = (OptimalHypothesisRate ρ ε {σ} : ℝ) := by
  have complement (T : Effect X) : ρ.exp_val (1 - T.val) = quantumAlpha ρ T := by
    simp only [MState.exp_val, inner_sub_right, HermitianMat.inner_one, MState.tr,
      quantumAlpha, quantumBeta, real_inner_comm T.val ρ.M]
  rw [quantumOptimalBeta, OptimalHypothesisRate.of_singleton, Set.Icc.coe_iInf zero_le_one]
  unfold iInf
  congr 1
  ext b
  constructor
  · rintro ⟨T, h, rfl⟩
    exact ⟨⟨T.val, (complement T).trans_le h, T.2⟩, real_inner_comm _ _⟩
  · rintro ⟨T, rfl⟩
    let t : Effect X := ⟨T.val, T.2.2⟩
    exact ⟨t, (complement t).symm.trans_le T.2.1, real_inner_comm _ _⟩

private theorem quantum_testing_of_order {X Y : Type} [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] (ρ σ : MState X) {c : ℝ} (hc : 0 ≤ c)
    (order : c • ρ.M ≤ σ.M) (Φ : CPTPMap X Y) (ε : Prob) :
    (1-(ε:ℝ))*c ≤ quantumOptimalBeta (Φ ρ) (Φ σ) ε := by
  have dpi := OptimalHypothesisRate.optimalHypothesisRate_antitone
    ρ σ Φ ε
  rw [quantumOptimalBeta_singleton]
  apply le_trans _ (show (OptimalHypothesisRate _ ε {σ} : ℝ) ≤ _ from dpi)
  rw [← quantumOptimalBeta_singleton, quantumOptimalBeta]
  let oneTest : Effect X := ⟨1, zero_le_one, le_rfl⟩
  refine le_csInf ?_ ?_
  · refine ⟨_, oneTest, ?_, rfl⟩
    simp [quantumAlpha, quantumBeta, oneTest]
  · rintro _ ⟨test, feasible, rfl⟩
    have testOrder := HermitianMat.inner_mono test.2.1 order
    rw [real_inner_smul_right] at testOrder
    change 1 - inner ℝ test.val ρ.M ≤ _ at feasible
    have power : 1-(ε:ℝ) ≤ inner ℝ test.val ρ.M := by linarith
    exact (mul_le_mul_of_nonneg_right power hc).trans
      (by simpa only [quantumBeta, mul_comm c] using testOrder)

theorem focused_testing_floor {X Y : Type} [Fintype X] [Nonempty X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] {p q : X → ℝ}
    (hp : IsProbabilityOn univ p) (hq : IsProbabilityOn univ q)
    (counts : StateCountingReference p q) {T t ℓ : ℝ} (L : CovariantLightSheet T)
    (hℓ : 0 < ℓ) (ht : t ∈ Set.Icc 0 T)
    (fits : Real.log (Fintype.card X : ℝ) ≤ bekensteinHawkingEntropy ℓ (L.radius t))
    (Φ : CPTPMap X Y) (ε : Prob) :
    (1 - (ε : ℝ)) * Real.exp (-focusedCapacity L ℓ t) ≤
      quantumOptimalBeta (Φ (diagonalState hp)) (Φ (diagonalState hq)) ε := by
  let c := Real.exp (-focusedCapacity L ℓ t)
  have hc : 0 < c := Real.exp_pos _
  have cardPos : 0 < (Fintype.card X : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have size := fits.trans (light_sheet_focused_entropy_ceiling L hℓ ht)
  have weight : c ≤ (Fintype.card X : ℝ)⁻¹ := by
    change Real.exp (-focusedCapacity L ℓ t) ≤ _
    rw [Real.exp_neg]
    exact (inv_le_inv₀ (Real.exp_pos _) cardPos).2
      ((Real.exp_log cardPos) ▸ Real.exp_le_exp.mpr size)
  have order : c • (diagonalState hp).M ≤ (diagonalState hq).M := by
    change c • HermitianMat.diagonal ℂ p ≤ HermitianMat.diagonal ℂ q
    rw [← HermitianMat.diagonal_mul]
    exact HermitianMat.diagonal_le_diagonal.mpr fun x =>
      (mul_le_mul_of_nonneg_right weight (hp.1 x (mem_univ _))).trans (counts x)
  exact quantum_testing_of_order _ _ hc.le order Φ ε

/-- On occupied words noise is a constant multiple of the null. A randomized
test on that support attains the lower bound at every tolerance. -/
private theorem flat_support_testing {X : Type} [Fintype X] (p q : X → ℝ)
    (hp : IsProbabilityOn univ p) (hq : ∀ x, 0 ≤ q x) {c : ℝ} (hc : 0 ≤ c)
    (onSupport : ∀ x, p x ≠ 0 → q x = c*p x) {ε : ℝ} (hε : ε ∈ Set.Icc 0 1) :
    optimalBeta p q ε = (1-ε)*c := by
  classical
  let t : Test X := fun x => if p x = 0 then 0 else ⟨1-ε, by constructor <;> linarith [hε.1, hε.2]⟩
  have power : accept p t = 1-ε := by
    calc
      _ = ∑ x, p x * (1-ε) := sum_congr rfl fun x _ => by by_cases h : p x = 0 <;> simp [t,h]
      _ = 1-ε := by rw [← sum_mul, hp.2, one_mul]
  have cost : beta q t = (1-ε)*c := by
    rw [mul_comm, ← power, beta, accept, accept, mul_sum]
    apply sum_congr rfl
    intro x _
    by_cases h : p x = 0
    · simp [t,h]
    · rw [onSupport x h, mul_assoc]
  have feasible : alpha p t ≤ ε := by simp [alpha,power]
  unfold optimalBeta
  apply le_antisymm
  · refine csInf_le ?_ ⟨t, feasible, cost⟩
    refine ⟨0, ?_⟩
    rintro _ ⟨u, _, rfl⟩
    exact sum_nonneg (fun x _ => mul_nonneg (hq x) (u x).2.1)
  · refine le_csInf ⟨_, t, feasible, rfl⟩ ?_
    rintro _ ⟨u, hu, rfl⟩
    have dom (x) : c*p x ≤ q x := by
      by_cases z : p x = 0
      · simpa [z] using hq x
      · exact (onSupport x z).ge
    calc
      _ ≤ accept p u * c := mul_le_mul_of_nonneg_right (by unfold alpha at hu; linarith) hc
      _ = ∑ x, (c*p x)*(u x : ℝ) := by rw [mul_comm, accept, mul_sum]; apply sum_congr rfl; intros; ring
      _ ≤ beta q u := sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (dom x) (u x).2.1

theorem hedge_testing_at_focused_cut (n : ℕ) {ε : ℝ} (hε : ε ∈ Set.Icc 0 1) :
    let L := vacuumLightSheet (T := 1) (by norm_num) (by norm_num)
    let ℓ := Real.sqrt (Real.pi / Real.log 2) / 2
    optimalBeta (iid hedgeProbability n) (iid (uniformPanelLaw LogEntry) n) ε =
      (1-ε) * Real.exp (-(n:ℝ) * bekensteinHawkingEntropy ℓ (L.radius 1)) := by
  intro L ℓ
  have cut : bekensteinHawkingEntropy ℓ (L.radius 1) = Real.log 2 :=
    bisimilar_panel_attains_focusing_ceiling.2.2.2.2.1.trans (by simp)
  have hedgeLaw : IsProbabilityOn univ hedgeProbability := by
    constructor
    · rintro ⟨a,b⟩ _
      rw [hedge_born_table]
      split <;> norm_num
    · norm_num [Fintype.sum_prod_type, Fintype.sum_bool, hedge_born_table]
  have scale : Real.exp (-(n:ℝ) * Real.log 2) = (1/2 : ℝ)^n := by
    rw [neg_mul, Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by norm_num : (0:ℝ)<2), one_div_pow, one_div]
  rw [cut, scale]
  apply flat_support_testing _ _ (iid_prob hedgeLaw n) (fun w => prod_nonneg fun i _ => by
    change 0 ≤ 1 / (Fintype.card LogEntry : ℝ); positivity) (by positivity) _ hε
  intro w hw
  have atom (z : LogEntry) (hz : hedgeProbability z ≠ 0) :
      uniformPanelLaw LogEntry z = (1/2 : ℝ) * hedgeProbability z := by
    rcases z with ⟨a,b⟩
    by_cases eq : a = b
    · subst b
      exact (hz (by simp [hedge_born_table])).elim
    · rw [hedge_born_table, ite_eq_right eq]
      norm_num [uniformPanelLaw, LogEntry]
  calc
    _ = ∏ i, ((1/2 : ℝ) * hedgeProbability (w i)) :=
      prod_congr rfl fun i hi => atom _ ((prod_ne_zero_iff.mp hw) i hi)
    _ = _ := by simp [prod_mul_distrib, iid]

theorem hedge_completion_companion_zero (P : NoSignalingBox)
    (hAB : ∀ x y a b, abBox P x y a b = hedgeProbability (a, xor b (!(x && y)))) :
    ∀ u v s : Bool, fineFacet (acBox P) u v s = 0 := by
  have table : abBox P = halfMixture := by
    funext x y a b
    rw [hAB, hedge_born_table]
    cases x <;> cases y <;> cases a <;> cases b <;> norm_num [halfMixture, signalingAtom]
  intro u v s
  have wall := cross_facet_monogamy P false false false u v s
  rw [table, signaling_mixture_trap.2.2.2.2, abs_of_pos (by norm_num)] at wall
  exact abs_nonpos_iff.mp (by linarith)

/-- A fair independent third output realizes all four required tables at once. -/
theorem hedge_completion_attained :
    ∃ P : NoSignalingBox,
      (∀ x y a b, abBox P x y a b = hedgeProbability (a, xor b (!(x && y)))) ∧
      (∀ u v s, fineFacet (acBox P) u v s = 0) := by
  have mixture := signaling_mixture_trap
  let P : NoSignalingBox :=
    { p := fun x y _ a b _ => halfMixture x y a b / 2
      nonneg := fun x y _ a b _ => div_nonneg (mixture.2.1.nonneg x y a b) (by norm_num)
      normalized := fun x y _ => by
        simpa only [Fintype.sum_bool, add_halves] using mixture.2.1.normalized x y
      ab := fun _ _ _ _ _ => rfl
      ac := fun x y z a c => by rw [← sum_div, ← sum_div, mixture.2.2.1, mixture.2.2.1]
      bc := fun x y z b c => by rw [← sum_div, ← sum_div, mixture.2.2.2.1, mixture.2.2.2.1] }
  have table (x y a b) : abBox P x y a b = hedgeProbability (a, xor b (!(x && y))) := by
    simp only [P, abBox, Fintype.sum_bool, add_halves, hedge_born_table]
    cases x <;> cases y <;> cases a <;> cases b <;> norm_num [halfMixture,signalingAtom]
  exact ⟨P,table,hedge_completion_companion_zero P table⟩

open DDF.Foundations.BudgetedExclusionAndProtection
open DDF.FrontierDiscovery.MultipartiteEntanglementMonogamyAndHolism
  (Correlations ThreeQubits bisectorSpin axisSpin three_qubit_scores_iff)

/-- For a uniformly sampled CHSH setting, a signed score of two wins three games in four. -/
def chshWin (s : ℝ) := 1/2 + s/8

open DDF.Physics.QuantumEntanglementAndBellInequality (chsh sign)

private theorem box_win_from_score (P : BinaryBox) (rows : ∀ x y, ∑ a, ∑ b, P x y a b = 1) :
    chshVariantWinProb false false false P = chshWin (chsh (correlation P) false true false true) := by
  have h₀₀ := rows false false
  have h₀₁ := rows false true
  have h₁₀ := rows true false
  have h₁₁ := rows true true
  simp only [Fintype.sum_bool] at h₀₀ h₀₁ h₁₀ h₁₁
  norm_num [chshVariantWinProb, chshWin, chsh, correlation, sign, facetParity, Fintype.sum_bool]
  linarith only [h₀₀,h₀₁,h₁₀,h₁₁]

private theorem marginal_win_rates (P : NoSignalingBox) :
    chshVariantWinProb false false false (abBox P) = chshWin P.correlations.S_AB ∧
    chshVariantWinProb false false false (acBox P) = chshWin P.correlations.S_AC := by
  refine ⟨box_win_from_score _ (fun x y => P.normalized x y false), box_win_from_score _ ?_⟩
  intro x z
  calc
    _ = ∑ a, ∑ b, ∑ c, P.p x false z a b c :=
      sum_congr rfl fun _ _ => sum_comm
    _ = 1 := P.normalized x false z

/-- Independent evaluation of the two marginal games. -/
def independentOr (p q : ℝ) := 1 - (1-p)*(1-q)

private theorem quantum_product_contact (x y : ℝ) (disk : x^2+y^2 ≤ 8) :
    independentOr (chshWin x) (chshWin y) ≤ 15/16 ∧
    (independentOr (chshWin x) (chshWin y) = 15/16 ↔ chshWin x = 3/4 ∧ chshWin y = 3/4) := by
  have gap : 128 * (15/16 - independentOr (chshWin x) (chshWin y)) =
      (x+y-4)^2 + (8-(x^2+y^2)) := by unfold independentOr chshWin; ring
  constructor
  · linarith [sq_nonneg (x+y-4)]
  · constructor
    · intro h
      rw [h, sub_self, mul_zero] at gap
      have sum4 : x+y-4 = 0 := sq_eq_zero_iff.mp (by linarith [sq_nonneg (x+y-4)])
      let f (i : Bool) := if i then y else x
      have contact : (∑ i, f i)^2 = (Fintype.card Bool : ℝ) * ∑ i, (f i)^2 := by
        simp [f]
        nlinarith only [sum4, gap, congrArg (fun t : ℝ => t^2) (show x+y=4 by linarith)]
      have symm := l2_contact_forces_symmetry f contact false
      simp [f] at symm
      unfold chshWin
      constructor <;> linarith
    · rintro ⟨hx,hy⟩
      norm_num [independentOr, hx, hy]

/-- The Born support consists of a fair bit and its complement. -/
def hedgeProtection : MultiCopyProtection Bool Bool where
  law := ProbabilityTheory.bernoulliMeasure true false ⟨1/2, by norm_num, by norm_num⟩
  probability := inferInstance
  protectedEvent i := {i}
  measurable i := measurableSet_singleton i

private theorem hedge_union_mass :
    hedgeProtection.law.real (hedgeProtection.anyProtected univ) = 1 ∧
    ∀ a b : Bool, hedgeProtection.law.real
      {i | (decide (i = true), decide (i = false)) = (a,b)} = hedgeProbability (a,b) := by
  have fair (i : Bool) : hedgeProtection.law.real {i} = 1/2 := by
    change (ProbabilityTheory.bernoulliMeasure true false ⟨1/2, by norm_num, by norm_num⟩).real {i} = 1/2
    cases i <;> norm_num [ProbabilityTheory.bernoulliMeasure_real_apply]
  have entries (a b : Bool) : hedgeProtection.law.real
      {i | (decide (i = true), decide (i = false)) = (a,b)} = hedgeProbability (a,b) := by
    have off (j : Bool) : {i : Bool | (decide (i = true), decide (i = false)) = (j,!j)} = {j} := by
      ext i; cases i <;> cases j <;> decide
    have diag (j : Bool) : {i : Bool | (decide (i = true), decide (i = false)) = (j,j)} = ∅ := by
      ext i; cases i <;> cases j <;> decide
    rw [hedge_born_table]
    by_cases h : a = b
    · subst b
      rw [diag, measureReal_empty, ite_eq_left rfl]
    · have flip : b = !a := by cases a <;> cases b <;> simp_all
      rw [ite_eq_right h, flip, off, fair]
  have ie := (inclusion_exclusion_hedging_vs_covenant_duality hedgeProtection univ).1
  have subsets : ((univ : Finset Bool).powerset.filter (·.Nonempty)) =
      {{true}, {false}, {true,false}} := by decide
  have e (i : Bool) : hedgeProtection.allProtected {i} = {i} := by
    change (⋂ j ∈ ({i} : Finset Bool), ({j} : Set Bool)) = {i}
    simp
  have none : hedgeProtection.allProtected {true,false} = ∅ := by
    change (⋂ j ∈ ({true,false} : Finset Bool), ({j} : Set Bool)) = ∅
    ext i
    cases i <;> simp
  rw [subsets] at ie
  refine ⟨ie.trans ?_, entries⟩
  rw [sum_insert (by decide), sum_insert (by decide), sum_singleton, e, e, none, fair, fair,
    measureReal_empty, mul_zero]
  norm_num

def oneRunPasses : Set ℝ :=
  {p | ∃ (n : ℕ) (K : Fin n → Matrix Bool Bool ℂ), KrausChannel K ∧ singlePass K = p}

/-- Both scores use a common Alice. Their independent-trial union has its unique
quantum maximum at the classical pair. Every supported Born outcome gives one
program pass and leaves one bearer without eligible relief. -/
theorem quantum_chsh_winprob_hedging_monogamy_ladder
    {I J K : Type} [Fintype I] [Fintype J] [Fintype K] [DecidableEq I] [DecidableEq J]
    [DecidableEq K] (ρ : DDF.Physics.QuantumCore.Density ((I × J) × K))
    (A : Bool → Spin I) (B : Bool → Spin J) (C : Bool → Spin K) :
    let P := quantumBox ρ A B C
    let p := chshVariantWinProb false false false (abBox P)
    let q := chshVariantWinProb false false false (acBox P)
    let v := Real.cos (Real.pi/8)^2
    independentOr p q ≤ 15/16 ∧ (independentOr p q = 15/16 ↔ p = 3/4 ∧ q = 3/4) ∧
    (∃ ρ₀ : DDF.Physics.QuantumCore.Density ThreeQubits,
      let E₀ := quantumCorrelations ρ₀ bisectorSpin axisSpin axisSpin
      chshWin E₀.S_AB = 3/4 ∧ chshWin E₀.S_AC = 3/4) ∧
    15/16 < 1 - (1-v)^2 ∧ 1 - (1-v)^2 < 1 ∧
    hedgeProtection.law.real (hedgeProtection.anyProtected univ) = 1 ∧
    (∑ z ∈ univ.filter (fun z => passes z = 1), hedgeProbability z) = 1 ∧
    (∀ z, 0 < hedgeProbability z → passes z = 1 ∧
      hallDeficiency (combinedElig (bearerRelief z) noOutside) univ = 1 ∧
      ¬ Feasible (combinedElig (bearerRelief z) noOutside)) ∧
    (∀ a b : Bool, hedgeProtection.law.real
      {i | (decide (i = true), decide (i = false)) = (a,b)} = hedgeProbability (a,b)) ∧
    IsGreatest {z | ∃ p ∈ oneRunPasses, ∃ q ∈ oneRunPasses, independentOr p q = z}
      (1-(1-v)^2) ∧ (type_of% hedge_full_born_probability) := by
  intro P p q v
  have rates := marginal_win_rates P
  rw [show P.correlations = quantumCorrelations ρ A B C from quantumBox_correlations ρ A B C] at rates
  have shared := quantum_product_contact _ _ (quantum_toner_verstraete ρ A B C)
  rw [← rates.1, ← rates.2] at shared
  obtain ⟨ρ₀, h₁, h₂⟩ := (three_qubit_scores_iff 2 2).mpr (by norm_num)
  have hv := single_run_optimal_pass.2
  have win : 3/4 < v := by
    dsimp only [v]
    rw [Real.cos_pi_div_eight, div_pow, Real.sq_sqrt (by positivity)]
    linarith [show (1:ℝ) < Real.sqrt 2 by exact (Real.lt_sqrt (by norm_num)).2 (by norm_num)]
  have improve : (1-v)^2 < (1/4 : ℝ)^2 :=
    sq_lt_sq' (by linarith [hv.2.1]) (by linarith)
  have best : IsGreatest oneRunPasses v := single_run_optimal_pass.1
  have hedged := quantum_hedging_guarantees_program_pass_and_bearer_shortfall
  refine ⟨shared.1, shared.2, ⟨ρ₀, by norm_num [chshWin,h₁], by norm_num [chshWin,h₂]⟩,
    by linarith, hv.2.2, hedge_union_mass.1, hedged.1, hedged.2.2.2.1, hedge_union_mass.2,
    ⟨⟨v,best.1,v,best.1,by simp [independentOr,sq]⟩, ?_⟩, hedge_full_born_probability⟩
  rintro z ⟨p,hp,q,hq,rfl⟩
  have miss : 0 ≤ 1-v := sub_nonneg.mpr hv.2.1.le
  have fp := sub_le_sub_left (best.2 hp) 1
  have fq := sub_le_sub_left (best.2 hq) 1
  exact sub_le_sub_left (by simpa [sq] using mul_le_mul fp fq miss (miss.trans fp)) 1

def localCHSHTable (A B : Bool → Bool) (x y a b : Bool) : ℝ :=
  if a = A x ∧ b = B y then 1 else 0

/-- The larger no-signaling diamond has a PR vertex. In the joint game even
local response functions can arrange their losing settings on opposite Alice inputs. -/
theorem no_signaling_and_joint_game_boundaries :
    (∃ P : NoSignalingBox, let p := chshVariantWinProb false false false (abBox P)
      let q := chshVariantWinProb false false false (acBox P)
      p = 1 ∧ q = 1/2 ∧ independentOr p q = 1) ∧
    (∀ (P : NoSignalingBox) (b : ℝ), 3/4 < b →
      chshWin P.correlations.S_AB < b ∨ chshWin P.correlations.S_AC < b) ∧
    (∃ A B C : Bool → Bool,
      chshVariantWinProb false false false (localCHSHTable A B) = 3/4 ∧
      chshVariantWinProb false false false (localCHSHTable A C) = 3/4 ∧
      ∀ x y z, xor (A x) (B y) = (x && y) ∨ xor (A x) (C z) = (x && z)) := by
  obtain ⟨P,hx,hy⟩ := (no_signaling_scores_iff 4 0).mpr (by norm_num)
  obtain ⟨pwin,qwin⟩ := marginal_win_rates P
  refine ⟨⟨P,by dsimp only; rw [pwin,qwin,hx,hy]; norm_num [chshWin,independentOr]⟩, ?_, ?_⟩
  · intro Q b hb
    let x := Q.correlations.S_AB
    let y := Q.correlations.S_AC
    let env : BudgetedEnvelope Bool :=
      { allocation := fun i => if i then |x| else |y|
        budget := 4
        nonneg := fun i => by split <;> exact abs_nonneg _
        bounded := by
          simpa [Fintype.sum_bool, x, y] using
            DDF.FrontierDiscovery.MultipartiteEntanglementMonogamyAndHolism.no_signaling_chsh_monogamy Q }
    obtain ⟨i, hi⟩ := no_universal_escape env (fun _ => 8*(b-1/2)) (by
      change 4 < ∑ _ : Bool, 8*(b-1/2)
      rw [Fintype.sum_bool]
      linarith)
    cases i
    · right
      change |y| < _ at hi
      change 1/2 + y/8 < b
      linarith [le_abs_self y]
    · left
      change |x| < _ at hi
      change 1/2 + x/8 < b
      linarith [le_abs_self x]
  · have count : (({true,false} : Finset Bool).filter (· = false)).card = 1 := by decide
    refine ⟨fun _ => false, fun _ => false, id, ?_, ?_, by decide⟩
    all_goals norm_num [chshVariantWinProb, Fintype.sum_bool, facetParity, localCHSHTable, count]

open scoped Kronecker

/-- A local test has the same first moment after discarding the spectator.
Its second moment still bounds the square of the observed joint expectation. -/
theorem spectator_test_variance {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (ρ : DDF.Physics.QuantumCore.Density (X × Y)) (H : Matrix X X ℂ) (hH : H.IsHermitian) :
    ρ.expect (H ⊗ₖ (1 : Matrix Y Y ℂ))^2 ≤ ρ.reduced.expect (H*H) := by
  rw [DDF.Physics.QuantumCore.Density.expect_kronecker_one]
  exact ρ.reduced.born_variance H hH

open DDF.Foundations.FiniteProbabilityAndTilting
  (FiniteLaw klNats expectation weightedExpectation afterSelectionLaw selection_fenchel_gap
   correlation_obstruction bounded_selection_rr covariance)

/-- An all-order input certificate suffices for the same operational test floor. -/
theorem all_order_focused_testing_floor {X Y : Type} [Fintype X] [Nonempty X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] (p q : FiniteLaw ℝ X)
    (support : ∀ x, 0 < p.prob x → 0 < q.prob x)
    (orders : ∀ a > 0, renyiDivergence p.prob q.prob a ≤ Real.log (Fintype.card X : ℝ))
    {T t ℓ : ℝ} (L : CovariantLightSheet T) (hℓ : 0 < ℓ) (ht : t ∈ Set.Icc 0 T)
    (fits : Real.log (Fintype.card X : ℝ) ≤ bekensteinHawkingEntropy ℓ (L.radius t))
    (Φ : CPTPMap X Y) (ε : Prob) :
    (1-(ε:ℝ))*Real.exp (-focusedCapacity L ℓ t) ≤
      quantumOptimalBeta (Φ (diagonalState p.isProbabilityOn)) (Φ (diagonalState q.isProbabilityOn)) ε := by
  have cardPos : 0 < (Fintype.card X : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have dom := (pointwise_domination_iff_all_orders p q _ cardPos support).mpr orders
  exact focused_testing_floor _ _ (fun x => (inv_mul_le_iff₀ cardPos).2 (dom x)) L hℓ ht fits Φ ε

/-! ## Selection and reversible reset -/

open DDF.FrontierDiscovery.GoodhartPhaseTransitionsAndDistributionalShift.ThreePolicy
  (mass score truth mass_pos concrete_landscape)
open DDF.FrontierDiscovery.GoodhartPhaseTransitionsAndDistributionalShift
  (tilt tilt_isLaw objective objective_shortfall payoff mean_eq_payoff)
open DDF.FrontierDiscovery.GoodhartPhaseTransitionsAndDistributionalShift (partition weight proxy)

/-- Baseline law and likelihood weights for the three-policy return experiment. -/
def goodhartPrior : FiniteLaw ℝ (Fin 3) :=
  let law := tilt_isLaw (mass_pos (a := 2) (b := 1) (by norm_num) (by norm_num)) score 0
  ⟨tilt (mass 2 1) score 0, law.1, law.2⟩

def returnWeight (i : Fin 3) : ℝ := 4^i.val

private theorem return_weights (i : Fin 3) : Real.exp (Real.log 4 * score i) = returnWeight i := by
  fin_cases i <;> norm_num [score, truth, proxy,
    DDF.FrontierDiscovery.GoodhartPhaseTransitionsAndDistributionalShift.ThreePolicy.gap,
    returnWeight, mul_two, Real.exp_add, Real.exp_log]

private theorem return_normalizer : expectation goodhartPrior returnWeight = 4 := by
  norm_num [expectation, goodhartPrior, tilt, partition, weight, mass, returnWeight, Fin.sum_univ_three]

private theorem return_selected :
    (afterSelectionLaw goodhartPrior returnWeight (fun _ => by unfold returnWeight; positivity)
      (return_normalizer.trans_gt (by norm_num))).prob = tilt (mass 2 1) score (Real.log 4) := by
  funext i
  change goodhartPrior.prob i * returnWeight i / expectation goodhartPrior returnWeight = _
  rw [return_normalizer]
  fin_cases i <;> norm_num [goodhartPrior, tilt, partition, weight, return_weights,
    mass, returnWeight, Fin.sum_univ_three]

theorem goodhart_baseline_return_one_bit :
    let w := mass 2 1
    let p := tilt w score 0
    let q := tilt w score (Real.log 4)
    payoff p truth = payoff q truth ∧ klNats p q = Real.log 2 ∧
      objective w score (Real.log 4) q - objective w score (Real.log 4) p = 1/2 := by
  intro w p q
  have val := concrete_landscape
  have pay : payoff p truth = payoff q truth := by
    simpa only [DDF.FrontierDiscovery.GoodhartPhaseTransitionsAndDistributionalShift.ThreePolicy.value,
      mean_eq_payoff] using val.2.1.trans val.2.2.2.symm
  have hlog : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4:ℝ) = 2^2 by norm_num, Real.log_pow, Nat.cast_ofNat]
  have meanLog : expectation goodhartPrior (fun i => Real.log (returnWeight i)) = Real.log 4 / 2 := by
    simp only [returnWeight, Real.log_pow]
    norm_num [expectation, goodhartPrior, tilt, partition, weight, mass, Fin.sum_univ_three]
    ring
  have pos (i) : 0 < goodhartPrior.prob i :=
    DDF.FrontierDiscovery.GoodhartPhaseTransitionsAndDistributionalShift.tilt_pos
      (mass_pos (by norm_num) (by norm_num)) score 0 i
  have fenchel := (selection_fenchel_gap goodhartPrior goodhartPrior returnWeight
    (fun _ => by unfold returnWeight; positivity) (return_normalizer.trans_gt (by norm_num))
    (fun i _ => ⟨pos i, by unfold returnWeight; positivity⟩)).1
  rw [return_selected, DDF.Foundations.FiniteProbabilityAndTilting.klNats_self, meanLog,
    return_normalizer] at fenchel
  have oneBit : klNats p q = Real.log 2 := by
    change klNats goodhartPrior.prob (tilt (mass 2 1) score (Real.log 4)) = _
    linarith only [fenchel,hlog]
  have regret := objective_shortfall (mass_pos (a := 2) (b := 1) (by norm_num) (by norm_num))
    (tilt_isLaw (mass_pos (a := 2) (b := 1) (by norm_num) (by norm_num)) score 0) score
    (Real.log_pos (by norm_num : (1:ℝ)<4))
  change _ = klNats p q / Real.log 4 at regret
  refine ⟨pay,oneBit,regret.trans ?_⟩
  rw [oneBit, hlog]
  field_simp [DDF.Foundations.FiniteProbabilityAndTilting.log_two_pos.ne']

/-- The returning observable has zero selection covariance. Other bounded
observables at this same pressure can still increase by a factor of up to 8/5. -/
theorem goodhart_return_selection_limits :
    covariance goodhartPrior returnWeight truth = 0 ∧
    ∀ Y : Fin 3 → ℝ, (∀ i, 1 ≤ Y i ∧ Y i ≤ 2) →
      weightedExpectation goodhartPrior returnWeight Y / expectation goodhartPrior Y ≤ 8/5 := by
  have hZ : 0 < expectation goodhartPrior returnWeight := return_normalizer.trans_gt (by norm_num)
  have meanEq : weightedExpectation goodhartPrior returnWeight truth = expectation goodhartPrior truth := by
    rw [← DDF.Foundations.FiniteProbabilityAndTilting.expectation_afterSelectionLaw goodhartPrior
      returnWeight truth (fun i => by unfold returnWeight; positivity) hZ]
    unfold expectation
    rw [return_selected]
    exact goodhart_baseline_return_one_bit.1.symm
  constructor
  · have ob := correlation_obstruction goodhartPrior returnWeight truth
      (|covariance goodhartPrior returnWeight truth| / expectation goodhartPrior returnWeight) hZ
    rw [div_mul_cancel₀ _ hZ.ne', meanEq, sub_self, abs_zero] at ob
    exact abs_nonpos_iff.mp (by simpa using (div_le_iff₀ hZ).mp (ob.mpr le_rfl))
  · intro Y bounds
    have ratio := bounded_selection_rr goodhartPrior returnWeight Y 4 2 1
      (by norm_num) (by norm_num) (by norm_num) (fun _ => by unfold returnWeight; positivity)
      hZ (fun i => by rw [return_normalizer]; fin_cases i <;> norm_num [returnWeight])
      (fun i => by simpa using bounds i)
    norm_num at ratio ⊢
    exact ratio

open DDF.FrontierDiscovery.ObservedCurrentTURAndRedundantResetHeat (LocalReset)
open DDF.FrontierDiscovery.AlgorithmicEntropyAndMaxwellsDemonLimits (entropyNats infoNats mean)
open DDF.DeepReality.NonEquilibriumFluctuationTheorems
  (gibbsMass gibbsMass_probability gibbsMass_eq_exp freeEnergy)
open DDF.Foundations.InformationAndCoding
  (entropy entropyTerm uniformMass uniformMass_isProbabilityOn firstMarginal secondMarginal
   firstMarginal_isProbabilityOn secondMarginal_isProbabilityOn binaryEntropy
   product_isProbabilityOn entropyTerm_mul entropy_relabel entropy_bool_eq)

/-- Uniform base measure makes the variational remainder the bath KL in nats. -/
private theorem gibbs_selection_balance {X : Type*} [Fintype X] [Nonempty X] (E : X → ℝ)
    {β : ℝ} (hβ : 0 < β) (q : FiniteLaw ℝ X) :
    entropyNats q.prob + klNats q.prob (gibbsMass E β) = β * (mean q.prob E - freeEnergy E β) := by
  let U := FiniteLaw.ofIsProbabilityOn (uniformMass_isProbabilityOn (univ_nonempty : (univ : Finset X).Nonempty))
  let G := gibbsMass E β
  let u : ℝ := (Fintype.card X : ℝ)⁻¹
  have hu : 0 < u := inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
  have gpos (x) : 0 < G x := by
    change 0 < gibbsMass E β x
    rw [gibbsMass_eq_exp E hβ]
    exact Real.exp_pos _
  have massG := (gibbsMass_probability E β).2
  have z : expectation U G = u := by
    change (∑ x, u * G x) = u
    rw [← mul_sum, massG, mul_one]
  have selected : (afterSelectionLaw U G (fun i => (gpos i).le) (z.trans_gt hu)).prob = G := by
    funext x
    change u*G x / expectation U G = _
    rw [z, mul_div_cancel_left₀ _ hu.ne']
  have uniformKL : klNats q.prob U.prob = -entropyNats q.prob - Real.log u := by
    rw [DDF.Foundations.FiniteProbabilityAndTilting.klNats_eq_sum_log_sub q U (fun _ _ => hu)]
    change (∑ x, q.prob x * (Real.log (q.prob x) - Real.log u)) = _
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, q.sum_one, one_mul]
    congr 1
    rw [entropyNats, entropy, sum_mul, ← sum_neg_distrib]
    apply sum_congr rfl
    intro x _
    rw [entropyTerm, div_mul_cancel₀ _ DDF.Foundations.FiniteProbabilityAndTilting.log_two_pos.ne']
    simp [Real.negMulLog]
  have avg : expectation q (fun i => Real.log (G i)) = β * (freeEnergy E β - mean q.prob E) := by
    simp only [G, gibbsMass_eq_exp E hβ, Real.log_exp, expectation, mean]
    simp only [mul_sub, mul_comm β (E _), ← mul_assoc, sum_sub_distrib, ← sum_mul, q.sum_one, one_mul]
    ring
  have gap := (selection_fenchel_gap U q G (fun i => (gpos i).le) (z.trans_gt hu)
    (fun x _ => ⟨hu,gpos x⟩)).1
  rw [selected, uniformKL, z, avg] at gap
  linarith

theorem local_reset_heat_gap {A : Type*} [Fintype A] [Nonempty A] (L : LocalReset A)
    (m : Bool → ℝ) (hm : IsProbabilityOn univ m) (β : ℝ) (hβ : 0 < β) :
    let o := L.output m β
    β * L.heat m β - (entropyNats m - binaryEntropy (L.nonblank m β) * Real.log 2) =
      infoNats o + klNats (secondMarginal o) (gibbsMass L.energy β) := by
  intro o
  let G := gibbsMass L.energy β
  have hG : IsProbabilityOn univ G := gibbsMass_probability L.energy β
  have hin := product_isProbabilityOn hm hG
  have hout : IsProbabilityOn univ o :=
    ⟨fun z _ => hin.1 (L.perm.symm z) (mem_univ _), (L.perm.symm.sum_comp _).trans hin.2⟩
  have conserve : entropyNats o = entropyNats m + entropyNats G := by
    simp only [o, entropyNats, LocalReset.output, entropy_relabel]
    change entropy univ (fun z : Bool × A => m z.1 * G z.2) * Real.log 2 = _
    rw [← add_mul]
    congr 1
    simp only [entropy, Fintype.sum_prod_type, entropyTerm_mul, sum_add_distrib,
      ← sum_mul, ← mul_sum, hG.2, hm.2, one_mul]
  have bit : entropyNats (firstMarginal o) = binaryEntropy (L.nonblank m β) * Real.log 2 :=
    congrArg (· * Real.log 2) (entropy_bool_eq (firstMarginal_isProbabilityOn hout).2)
  let bath := FiniteLaw.ofIsProbabilityOn (secondMarginal_isProbabilityOn hout)
  let equilibrium := FiniteLaw.ofIsProbabilityOn hG
  have outBalance := gibbs_selection_balance L.energy hβ bath
  have inBalance := gibbs_selection_balance L.energy hβ equilibrium
  rw [show gibbsMass L.energy β = equilibrium.prob from rfl,
    DDF.Foundations.FiniteProbabilityAndTilting.klNats_self] at inBalance
  unfold infoNats
  rw [bit, conserve]
  change β * (mean bath.prob L.energy - mean equilibrium.prob L.energy) - _ = _
  change entropyNats equilibrium.prob + 0 = _ at inBalance
  change entropyNats bath.prob + klNats (secondMarginal o) (gibbsMass L.energy β) = _ at outBalance
  change _ = _ + entropyNats bath.prob - (entropyNats m + entropyNats equilibrium.prob) + _
  linarith only [outBalance,inBalance]

/-! ## Sequential alarms -/

open DDF.FrontierDiscovery.MartingaleOptionalStoppingAndDoobMaximal
  (likelihoodRatio likelihoodRatio_martingale ville_bayesFactor_anytime)

/-- Conditional first-alarm hazards telescope without independence. Their product
law reproduces the original survival curve and its infinite unconditional mean. -/
def FirstAlarmBudget {Ω : Type*} [MeasurableSpace Ω] (P₀ : Measure Ω) (B : ℕ → Ω → ℝ) (α : ℝ) : Prop :=
    let S := fun n : ℕ => P₀.real {ω | ∀ k < n, B k ω < 1/α}
    let r := fun n : ℕ => 1 - S (n+1) / S n
    Summable r ∧ (∑' n, r n) ≤ -Real.log (1-α) ∧
      (∫⁻ ω, firstHitTime (fun k => decide (1/α ≤ B k ω)) ∂P₀) = ⊤ ∧
      ∃ hr : ∀ i, 0 ≤ r i ∧ r i < 1,
        (∀ n, (scheduleLaw r hr).real (noHitBefore n) = S n) ∧
        (∫⁻ ω, firstHitTime ω ∂scheduleLaw r hr) = ⊤ ∧ (∑' n, ENNReal.ofReal (S n)) = ⊤

private theorem first_alarm_from_anytime {Ω : Type*} [MeasurableSpace Ω] (P₀ : Measure Ω)
    [IsProbabilityMeasure P₀] (B : ℕ → Ω → ℝ) (obs : ∀ k, Measurable (B k))
    {α : ℝ} (h₁ : α < 1) (anytime : P₀.real {ω | ∃ k, 1/α ≤ B k ω} ≤ α) :
    FirstAlarmBudget P₀ B α := by
  classical
  unfold FirstAlarmBudget
  intro S r
  let alarm := {ω | ∃ k, 1/α ≤ B k ω}
  have threshold (k : ℕ) : MeasurableSet {ω | 1/α ≤ B k ω} :=
    measurableSet_le measurable_const (obs k)
  have measurableAlarm : MeasurableSet alarm := by
    change MeasurableSet {ω | ∃ k, 1/α ≤ B k ω}
    simpa only [Set.ofPred_exists] using MeasurableSet.iUnion threshold
  have safe : 1-α ≤ P₀.real alarmᶜ := by
    rw [measureReal_compl measurableAlarm, probReal_univ]
    exact sub_le_sub_left anytime 1
  have floor (n) : 1-α ≤ S n := safe.trans (measureReal_mono (fun ω hω k _ =>
    lt_of_not_ge fun crosses => hω ⟨k,crosses⟩))
  have positive (n) : 0 < S n := (sub_pos.mpr h₁).trans_le (floor n)
  have hr (n) : 0 ≤ r n ∧ r n < 1 := by
    have shrink : S (n+1) ≤ S n := measureReal_mono fun ω hω k hk => hω k (by omega)
    exact ⟨sub_nonneg.mpr ((div_le_one (positive n)).2 shrink),
      sub_lt_self _ (div_pos (positive _) (positive _))⟩
  have telescope (n) : survival r n = S n := by
    induction n with
    | zero => simp [survival,S]
    | succ n ih =>
      change (∏ k ∈ range (n+1), (1-r k)) = _
      rw [prod_range_succ, ← show survival r n = ∏ k ∈ range n, (1-r k) from rfl, ih]
      simp only [r, sub_sub_cancel]
      field_simp [(positive n).ne']
  obtain ⟨hs,budget⟩ := hazard_budget_of_floor r hr (sub_pos.mpr h₁)
    (fun n => (floor n).trans_eq (telescope n).symm)
  let path (ω : Ω) (k : ℕ) := decide (1/α ≤ B k ω)
  have paths : Measurable path := by
    apply Measurable.of_eval
    intro k
    apply measurable_to_bool
    convert threshold k using 1
    ext ω
    exact decide_eq_true_iff
  have never : {ω | firstHitTime (path ω) = ⊤} = alarmᶜ := by
    ext ω
    simp only [Set.mem_ofPred_eq, firstHitTime_eq_top_iff, Set.mem_compl_iff, alarm]
    constructor
    · intro h ⟨k,hk⟩
      exact (of_decide_eq_false (h (k+1) k (Nat.lt_succ_self k))) hk
    · intro h n k _
      exact decide_eq_false (fun h' => h ⟨k,h'⟩)
  have actual : (∫⁻ ω, firstHitTime (path ω) ∂P₀) = ⊤ := by
    apply lintegral_eq_top_of_measure_eq_top_ne_zero (measurable_firstHitTime.comp paths).aemeasurable
    change P₀ {ω | firstHitTime (path ω) = ⊤} ≠ 0
    rw [never]
    intro zero
    have z : P₀.real alarmᶜ = 0 := by simp [measureReal_def,zero]
    linarith
  have modelMass (n) := (scheduleLaw_noHitBefore r hr n).2.trans (telescope n)
  have modelMean := (survival_hazard_tri_phase r hr).2.1 hs
  have series := (scheduleLaw_firstHitTime_tail_sum r hr).trans
    (tsum_congr (fun n => congrArg ENNReal.ofReal (telescope n)))
  exact ⟨hs,budget,actual,hr,modelMass,modelMean,series.symm.trans modelMean⟩


theorem ville_first_alarm_budget {Ω : Type*} {m : MeasurableSpace Ω}
    (P₀ P₁ : Measure Ω) [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁]
    (ℱ : Filtration ℕ m) (hac : P₁ ≪ P₀) {α : ℝ} (h₀ : 0 < α) (h₁ : α < 1) :
    FirstAlarmBudget P₀ (likelihoodRatio P₀ P₁ ℱ) α :=
  first_alarm_from_anytime P₀ _ (fun k =>
    ((likelihoodRatio_martingale (ℱ := ℱ) hac).stronglyMeasurable k).measurable.le (ℱ.le k))
    h₁ (ville_bayesFactor_anytime (ℱ := ℱ) hac h₀)

/-- Optional stopping at the first crossing gives the same alarm budget for
every nonnegative supermartingale of initial mean at most one. -/
theorem supermartingale_first_alarm_budget {Ω : Type*} {m : MeasurableSpace Ω}
    (P : Measure Ω) [IsProbabilityMeasure P] (ℱ : Filtration ℕ m) (B : ℕ → Ω → ℝ)
    (process : Supermartingale B ℱ P) (positive : ∀ n, 0 ≤ᵐ[P] B n)
    (initial : (∫ ω, B 0 ω ∂P) ≤ 1) {α : ℝ} (h₀ : 0 < α) (h₁ : α < 1) :
    FirstAlarmBudget P B α := by
  classical
  have obs (i) := (process.stronglyMeasurable i).measurable.le (ℱ.le i)
  apply first_alarm_from_anytime P B obs h₁
  let c := 1/α
  let A (n : ℕ) := {ω | ∃ k ≤ n, c ≤ B k ω}
  have measurableA (n) : MeasurableSet (A n) := by
    simp only [A,Set.ofPred_exists]
    apply MeasurableSet.iUnion
    intro k
    by_cases hk : k ≤ n
    · simpa only [hk, true_and] using (measurableSet_le (measurable_const (a := c)) (obs k))
    · simp [hk]
  have finite (n : ℕ) : P.real (A n) ≤ α := by
    let τ (ω : Ω) : WithTop ℕ := (hittingBtwn B (Set.Ici c) 0 n ω : ℕ)
    have stop : IsStoppingTime ℱ τ :=
      process.stronglyAdapted.adapted.isStoppingTime_hittingBtwn measurableSet_Ici
    have bounded (ω : Ω) : τ ω ≤ n := WithTop.coe_le_coe.mpr (hittingBtwn_le ω)
    have pay : (A n).indicator (fun _ => c) ≤ᵐ[P] stoppedValue B τ := by
      filter_upwards [ae_all_iff.mpr positive] with ω nonneg
      by_cases h : ω ∈ A n
      · obtain ⟨k,hk,cross⟩ := h
        rw [Set.indicator_of_mem (show ω ∈ A n from ⟨k,hk,cross⟩)]
        have hit : ∃ j ∈ Set.Icc 0 n, B j ω ∈ Set.Ici c := ⟨k,⟨Nat.zero_le _,hk⟩,cross⟩
        exact stoppedValue_hittingBtwn_mem hit
      · rw [Set.indicator_of_notMem h]
        exact nonneg _
    have stopped := process.neg.expected_stoppedValue_mono (isStoppingTime_const ℱ 0) stop
      (fun _ => bot_le) bounded
    have before : (∫ ω, stoppedValue B τ ω ∂P) ≤ ∫ ω, B 0 ω ∂P := by
      rw [stoppedValue_const] at stopped
      simpa only [stoppedValue_neg, Pi.neg_apply, integral_neg, neg_le_neg_iff] using stopped
    have price : c * P.real (A n) ≤ 1 := calc
      _ = ∫ ω, (A n).indicator (fun _ => c) ω ∂P := by
        rw [integral_indicator_const c (measurableA n), smul_eq_mul, mul_comm]
      _ ≤ ∫ ω, stoppedValue B τ ω ∂P := integral_mono_ae
        ((integrable_const c).indicator (measurableA n)) (integrable_stoppedValue ℕ stop process.integrable bounded) pay
      _ ≤ 1 := before.trans initial
    simpa [c, one_div, inv_mul_le_iff₀ h₀] using price
  have inc : Monotone A := fun _ _ h _ ⟨k,hk,cross⟩ => ⟨k,hk.trans h,cross⟩
  have union : {ω | ∃ k, 1/α ≤ B k ω} = ⋃ n, A n := by
    ext ω
    exact ⟨fun ⟨k,h⟩ => Set.mem_iUnion.mpr ⟨k,k,le_rfl,h⟩, fun h => by
      obtain ⟨_,k,_,cross⟩ := Set.mem_iUnion.mp h
      exact ⟨k,cross⟩⟩
  apply ENNReal.toReal_le_of_le_ofReal h₀.le
  rw [union, inc.measure_iUnion]
  exact iSup_le fun n => (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top P _) h₀.le).mpr (finite n)

/-! ## Transfer atlas and joint result -/

open DDF.Reality.TypedBridgeConstitution (ConstraintTransfer)

def wave12QuantumHorizonTransfers : List ConstraintTransfer := [
  ConstraintTransfer.ofNames "XFER.W12QHV.DEBIT" .r1_disposition .r5_developmentalEndpoint
    ``covariant_entropy_of_ricci_controlled_current
    ``horizon_debit_caps_audit_budget_and_forces_caustic_reserve_crossover .forbids
    ["Almost sure recovery with a uniformly funded survival floor"]
    "Integrated current debits the initial area budget."
    "The initial reserve weight and the length of the surviving sheet are free."
    "Converging null sheet with a controlled current",
  ConstraintTransfer.ofNames "XFER.W12QHV.ARCHIVEMDL" .r5_developmentalEndpoint .r9_ultimateTelos
    ``signed_mdl_comparison_iff ``fading_archive_five_hinge_mdl_phase_transition_and_horizon_breach .prices
    ["An indefinite MDL advantage for the unreserved archive"]
    "The entire profile code and the dyadic reserve determine the sufficient sample size."
    "Early finite records can favor either profile." "Central binomial survival",
  ConstraintTransfer.ofNames "XFER.W12QHV.HEDGELADDER" .informationalQuantumSubstrate .r8_moralObligation
    ``quantum_hedging_guarantees_program_pass_and_bearer_shortfall
    ``quantum_chsh_winprob_hedging_monogamy_ladder .shapes
    ["A product-law explanation of perfect two-copy survival", "Full repair of both bearers from the hedged pass alone"]
    "The quantum disk fixes the maximizing marginal pair. Each supported hedge outcome has Hall deficiency one."
    "Outside relief for the uncovered bearer remains possible." "Two binary CHSH readouts and a two-copy hedge",
  ConstraintTransfer.ofNames "XFER.W12QHV.CUTTEST" .r1_disposition .informationalQuantumSubstrate
    ``bisimilar_panel_attains_focusing_ceiling ``hedge_testing_at_focused_cut .prices
    ["A smaller type-II error at the calibrated cut"]
    "Every additional copy halves the attainable acceptance cost under uniform noise."
    "The tolerance can include either endpoint." "One-bit vacuum cut",
  ConstraintTransfer.ofNames "XFER.W12QHV.ONEBIT" .r3_selectedEffect .r4_regulatoryTarget
    ``selection_fenchel_gap ``goodhart_baseline_return_one_bit .leavesOpen
    ["Inferring a return of the policy law from a return of its payoff"]
    "One bit of KL gives an objective shortfall of one half."
    "Redistribution among policies with equal true payoff remains possible." "Three-policy tilt",
  ConstraintTransfer.ofNames "XFER.W12QHV.FIRSTALARM" .r2_causalRole .r5_developmentalEndpoint
    ``ville_bayesFactor_anytime ``ville_first_alarm_budget .forbids
    ["Finite unconditional mean first-alarm time under the null"]
    "The significance level bounds the sum of conditional first-alarm hazards."
    "Alarm hazards can depend on the entire observation history." "Anytime likelihood-ratio monitoring"
]

theorem wave12_quantum_horizon_waiting_time_and_variational_master :
    (type_of% @horizon_debit_caps_audit_budget_and_forces_caustic_reserve_crossover) ∧
    (type_of% @fading_archive_five_hinge_mdl_phase_transition_and_horizon_breach) ∧
    (type_of% @hinge4_qVanish_infinite_mean_waiting_time_and_horizon_breach) ∧
    (type_of% @quantum_chsh_winprob_hedging_monogamy_ladder) ∧
    (type_of% @focused_testing_floor) ∧
    (type_of% @hedge_testing_at_focused_cut) ∧
    (type_of% @hedge_completion_companion_zero) ∧
    (type_of% @hedge_completion_attained) ∧
    (type_of% @no_signaling_and_joint_game_boundaries) ∧
    (type_of% @spectator_test_variance) ∧
    (type_of% @all_order_focused_testing_floor) ∧
    (type_of% @goodhart_baseline_return_one_bit) ∧
    (type_of% @goodhart_return_selection_limits) ∧
    (type_of% @local_reset_heat_gap.{0}) ∧
    (type_of% @ville_first_alarm_budget.{0}) ∧
    (type_of% @supermartingale_first_alarm_budget.{0}) ∧
    (type_of% @funded_vacuum_audit_witness) ∧
    wave12QuantumHorizonTransfers.length = 6 :=
  ⟨@horizon_debit_caps_audit_budget_and_forces_caustic_reserve_crossover,
   @fading_archive_five_hinge_mdl_phase_transition_and_horizon_breach,
   @hinge4_qVanish_infinite_mean_waiting_time_and_horizon_breach,
   @quantum_chsh_winprob_hedging_monogamy_ladder,
   @focused_testing_floor,
   @hedge_testing_at_focused_cut,
   @hedge_completion_companion_zero,
   @hedge_completion_attained,
   @no_signaling_and_joint_game_boundaries,
   @spectator_test_variance,
   @all_order_focused_testing_floor,
   @goodhart_baseline_return_one_bit,
   @goodhart_return_selection_limits,
   @local_reset_heat_gap.{0},
   @ville_first_alarm_budget.{0},
   @supermartingale_first_alarm_budget.{0}, @funded_vacuum_audit_witness, rfl⟩

/-- The witnesses attain the testing price, complete the four hedge tables, and exhibit
almost-sure settlement with divergent mean. The funded vacuum audit realizes both reserve
regimes, and the Goodhart tilt returns the baseline payoff at a cost of one bit. -/
theorem wave12_quantum_horizon_waiting_time_and_variational_master_witness_nonvacuous :
    let r := fun i => 1 - qVanish 0 (fun _ => 1) i
    let μ := scheduleLaw r (twin_bounds 0 (fun _ => 1) (by simp))
    let a : Accuracy := ⟨3/4, by norm_num, by norm_num⟩
    optimalBeta (iid hedgeProbability 1) (iid (uniformPanelLaw LogEntry) 1) (1/2) = 1/4 ∧
    μ {ω | firstHitTime ω < ⊤} = 1 ∧ (∫⁻ ω, firstHitTime ω ∂μ) = ⊤ ∧
    μ.real (noHitBefore 2) = 1/3 ∧
    (∃ P : NoSignalingBox,
      (∀ x y a b, abBox P x y a b = hedgeProbability (a, xor b (!(x && y)))) ∧
      (∀ u v s, fineFacet (acBox P) u v s = 0)) ∧
    (type_of% (funded_vacuum_audit_witness a true)) ∧
    (type_of% goodhart_baseline_return_one_bit) := by
  intro r μ a
  obtain ⟨_, _, twin, _, _, testing, _, completion, _, _, _, oneBit, _, _, _, _, funded, _⟩ :=
    wave12_quantum_horizon_waiting_time_and_variational_master
  let L := vacuumLightSheet (T := 1) (by norm_num) (by norm_num)
  let ℓ := Real.sqrt (Real.pi / Real.log 2) / 2
  have calibrated := bisimilar_panel_attains_focusing_ceiling
  have cut : bekensteinHawkingEntropy ℓ (L.radius 1) = Real.log 2 :=
    calibrated.2.2.2.2.1.trans (by simp)
  have ht : (1 : ℝ) ∈ Set.Icc 0 1 := ⟨zero_le_one, le_rfl⟩
  have hdebit : 0 ≤ bekensteinHawkingEntropy ℓ (L.radius 0) - bekensteinHawkingEntropy ℓ (L.radius 1) :=
    sub_nonneg.mpr (div_le_div_of_nonneg_right
      (light_sheet_area_antitone L ⟨le_rfl, zero_le_one⟩ ht zero_le_one) (by positivity))
  have price := testing 1 (ε := 1/2) (by constructor <;> norm_num)
  have phases := twin 0 (fun _ => 1) (by simp) L ℓ 1 0 calibrated.1 ht hdebit
  refine ⟨?_, phases.1, phases.2.1, ?_, completion, funded a true, oneBit⟩
  · change _ = (1-1/2)*Real.exp (-(1:ℝ)*bekensteinHawkingEntropy ℓ (L.radius 1)) at price
    rw [cut] at price
    norm_num [Real.exp_neg, Real.exp_log] at price
    exact price
  · exact ((phases.2.2 2).1).trans (by norm_num)

end DDF.UnifiedReality.QuantumAndRelativity.QuantumHorizonWaitingTimeAndVariational

end

open DDF.UnifiedReality.QuantumAndRelativity.QuantumHorizonWaitingTimeAndVariational
open DDF.Foundations.StoppingTimeAndRenewal
open DDF.Foundations.BudgetedExclusionAndProtection
open DDF.Foundations.FiniteProbabilityAndTilting
open DDF.Meta.KernelHygieneAndVacuityAudit

run_cmd do
  let env ← Lean.getEnv
  let some (.thmInfo master) := env.find? ``wave12_quantum_horizon_waiting_time_and_variational_master
    | throwError "Missing master theorem"
  Lean.logInfo m!"Wave 12B-3 master levelParams = {master.levelParams}"

#ddf_audit_frontier_module {
  label := "DDF.UnifiedReality.QuantumAndRelativity.QuantumHorizonWaitingTimeAndVariational"
  master := some ``wave12_quantum_horizon_waiting_time_and_variational_master
  transfers := AuditTransfer.ofList wave12QuantumHorizonTransfers
  bridgeIdPrefix := "XFER.W12QHV."
  expectedTransferCount := some 6
  requireAllFourKinds := true
  requireUniqueTargets := true
  reachabilityMode := .directPruned
  auditNonVacuous := true
  auditPrivateTheorems := true
  checkAllLocalStructures := true
  requireMasterWitness := true
  requireMasterCoversPublic := true
  extraCouplings := [
    (``survival_hazard_tri_phase, ``hinge4_qVanish_infinite_mean_waiting_time_and_horizon_breach),
    (``log_crossover_trichotomy, ``horizon_debit_caps_audit_budget_and_forces_caustic_reserve_crossover),
    (``DDF.UnifiedReality.CombinatoricsAndGraphs.SheafCohomologyBraessBorelCantelliAndSpeedLimit.fading_archive_critical_survival_dichotomy,
      ``fading_archive_five_hinge_mdl_phase_transition_and_horizon_breach),
    (``DDF.UnifiedReality.QuantumAndRelativity.ConwayKochenMonogamyAndNonSemialgebraicDPI.cross_facet_monogamy,
      ``hedge_completion_companion_zero),
    (``DDF.UnifiedReality.CombinatoricsAndGraphs.ElectricalStemmaticsAppealsSiloAndPinning.hedge_born_table,
      ``hedge_testing_at_focused_cut),
    (``DDF.UnifiedReality.QuantumAndRelativity.RaychaudhuriFocusingAndCovariantHorizonEntropy.light_sheet_focused_entropy_ceiling,
      ``focused_testing_floor),
    (``pointwise_domination_iff_all_orders, ``all_order_focused_testing_floor),
    (``correlation_obstruction, ``goodhart_return_selection_limits),
    (``bounded_selection_rr, ``goodhart_return_selection_limits),
    (``no_universal_escape, ``no_signaling_and_joint_game_boundaries),
    (``DDF.FrontierDiscovery.MultipartiteEntanglementMonogamyAndHolism.quantumBox_correlations,
      ``quantum_chsh_winprob_hedging_monogamy_ladder),
    (``DDF.FrontierDiscovery.MultipartiteEntanglementMonogamyAndHolism.quantum_toner_verstraete,
      ``quantum_chsh_winprob_hedging_monogamy_ladder),
    (``l2_contact_forces_symmetry, ``DDF.UnifiedReality.QuantumAndRelativity.QuantumHorizonWaitingTimeAndVariational.quantum_product_contact),
    (``inclusion_exclusion_hedging_vs_covenant_duality,
      ``DDF.UnifiedReality.QuantumAndRelativity.QuantumHorizonWaitingTimeAndVariational.hedge_union_mass),
    (``selection_fenchel_gap, ``DDF.UnifiedReality.QuantumAndRelativity.QuantumHorizonWaitingTimeAndVariational.gibbs_selection_balance),
    (``scheduleLaw_firstHitTime_tail_sum, ``DDF.UnifiedReality.QuantumAndRelativity.QuantumHorizonWaitingTimeAndVariational.first_alarm_from_anytime),
    (``DDF.Physics.QuantumCore.Density.born_variance, ``spectator_test_variance),
    (``DDF.Physics.QuantumCore.Density.expect_kronecker_one, ``spectator_test_variance)]
}
