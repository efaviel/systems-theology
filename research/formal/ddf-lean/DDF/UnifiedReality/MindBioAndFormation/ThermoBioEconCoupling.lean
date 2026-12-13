import DDF.Physics.InformationThermodynamicsAndLife
import DDF.Economics.InequalityGiniAtkinsonAndPovertyFloors
import DDF.Economics.DebtUsuryAndJubileeResetDynamics
import DDF.Biology.GeneRegulatoryNetworksAndHomeostasis
import DDF.Biology.EcosystemTrophicNetworksAndResilience
import DDF.FrontierDiscovery.ObservedCurrentTURAndRedundantResetHeat
import DDF.FrontierDiscovery.SafeJustCorridorRobustRepairAndSabbathConservation
import DDF.Reality.TypedBridgeConstitution
import Lean.Util.CollectAxioms

/-! Household reserves, feedback travel, stock recovery, and the cost of signed service. -/

namespace DDF.UnifiedReality.MindBioAndFormation.ThermoBioEconCoupling

open DDF.Physics.InformationThermodynamicsAndLife
open DDF.Economics.InequalityGiniAtkinsonAndPovertyFloors
open DDF.Economics.DebtUsuryAndJubileeResetDynamics
open DDF.Biology.GeneRegulatoryNetworksAndHomeostasis
open DDF.Biology.EcosystemTrophicNetworksAndResilience
open DDF.FrontierDiscovery.QuantumThermodynamicUncertaintyRelation
open DDF.FrontierDiscovery.ObservedCurrentTURAndRedundantResetHeat
open DDF.FrontierDiscovery.SafeJustCorridorRobustRepairAndSabbathConservation (SlotRole)
open DDF.Reality.TypedBridgeConstitution
open Filter
open scoped BigOperators Topology

noncomputable section

/-- A recurring cash allocation restores household floors and funds a finite payoff
with strictly positive surplus at every payment date. -/
def ProtectedPayoff {ι : Type*} (s : Finset ι) (floor income loss : ι → ℝ)
    (cash r D : ℝ) : Prop :=
  ∃ C : ℝ,
    (∃ aid : ι → ℝ, (∀ i ∈ s, 0 ≤ aid i) ∧
      (∀ i ∈ s, floor i ≤ afterReform income loss aid i) ∧
      (∑ i ∈ s, aid i) ≤ cash - C) ∧
    (∃ pay, Feasible C pay ∧ (∀ t, 0 ≤ debt r D pay t ∧ 0 < surplus C pay t) ∧
      ∃ N, ∀ t ≥ N, debt r D pay t = 0 ∧ pay t = 0)

theorem protectedCash_iff {ι : Type*} (s : Finset ι) (floor income loss : ι → ℝ)
    (cash r D : ℝ) (hr : 0 < r) (hD : 0 < D) :
    ProtectedPayoff s floor income loss cash r D ↔
      r * D + povertyGap s floor (fun i ↦ income i - loss i) < cash := by
  let gap := povertyGap s floor (fun i ↦ income i - loss i)
  constructor
  · rintro ⟨C, aid, pay⟩
    have hg := (floor_protection_budget_iff s floor income loss (cash - C)).mp aid
    have hi := (lt_div_iff₀ hr).mp ((finite_payoff_iff hr hD).mp pay)
    linarith
  · intro h
    refine ⟨cash - gap, (floor_protection_budget_iff s floor income loss _).mpr ?_,
      (finite_payoff_iff hr hD).mpr ((lt_div_iff₀ hr).mpr ?_)⟩ <;> dsimp [gap] <;> linarith

theorem protected_payoff_iff {ι : Type*} (s : Finset ι) (floor income loss : ι → ℝ)
    (F : ReservoirFlux) (a b κ B r D : ℝ) (hr : 0 < r) (hD : 0 < D) :
    let cash := B - κ * (F.temperature * F.entropyExport a b)
    ProtectedPayoff s floor income loss cash r D ↔
      r * D + povertyGap s floor (fun i ↦ income i - loss i) < cash :=
  protectedCash_iff s floor income loss _ r D hr hD

/-- The distance traveled over a finite recovery includes every overshoot. -/
theorem feedback_travel_identity {g : ℝ} (hg : 0 ≤ g) (z x : ℝ) (N : ℕ) :
    (∑ t ∈ Finset.range N, |trajectory g z x (t+1) - trajectory g z x t|) *
        (1 - |1-g|) = g * |x-z| * (1 - |1-g| ^ N) := by
  have tick (t : ℕ) : |trajectory g z x (t+1) - trajectory g z x t| =
      g * |x-z| * |1-g| ^ t := by
    simp only [trajectory, feedback, add_sub_cancel_left, abs_mul, abs_of_nonneg hg]
    rw [abs_sub_comm z, absolute_error]
    ring
  simp_rw [tick]
  rw [← Finset.mul_sum, mul_assoc, geom_sum_mul_neg]

theorem feedback_budget_iff {g z x κ E : ℝ} (hg : 0 < g ∧ g < 2) (N : ℕ) :
    κ * (∑ t ∈ Finset.range N, |trajectory g z x (t+1) - trajectory g z x t|) ≤ E ↔
      κ * g * |x-z| * (1 - |1-g| ^ N) ≤ (1 - |1-g|) * E := by
  have hpos : 0 < 1 - |1-g| := sub_pos.mpr (abs_lt.mpr ⟨by linarith [hg.2], by linarith [hg.1]⟩)
  rw [← mul_le_mul_iff_left₀ hpos, mul_assoc, feedback_travel_identity hg.1.le,
    mul_comm E, ← mul_assoc, ← mul_assoc]

theorem seizure_recovery_envelope (M : AlleeModel) {b k V : ℝ}
    (hb : 0 ≤ b) (hA : b < M.threshold) (hk : 0 ≤ k)
    (pay : ℕ → ℝ) (cap : ∀ n, pay n ≤ k * M.step^[n] b) (N : ℕ) :
    let q := M.multiplier b
    V + (∑ n ∈ Finset.range N, pay n) ≤ V + k * b * (1 - q ^ N) / (1 - q) := by
  dsimp only
  have hq : 0 < 1 - M.multiplier b := by
    have hc := sub_pos.mpr ((div_lt_one₀ (M.threshold_pos.trans M.threshold_lt)).mpr
      (hA.trans M.threshold_lt))
    have ht := sub_pos.mpr ((div_lt_one₀ M.threshold_pos).mpr hA)
    simpa [AlleeModel.multiplier] using mul_pos (mul_pos M.rate_pos hc) ht
  apply add_le_add_right
  calc
    _ ≤ ∑ n ∈ Finset.range N, k * b * M.multiplier b ^ n := by
      apply Finset.sum_le_sum
      intro n _
      simpa only [mul_assoc] using
        (cap n).trans (mul_le_mul_of_nonneg_left (M.subcritical_envelope hb hA n).2 hk)
    _ = _ := by
      rw [← Finset.mul_sum, eq_div_iff hq.ne', mul_assoc, geom_sum_mul_neg]

/-- Only active service contributes to the throughput meter. -/
def activeSlots {n T : ℕ} (v : Fin n → Fin T → SlotRole) : ℕ :=
  ∑ t : Fin T, (Finset.univ.filter fun i => v i t = .activeService).card

section Roster

variable {Ω Y : Type*} [Fintype Ω] [Fintype Y] {n T : ℕ}
    (v : Fin n → Fin T → SlotRole) (P : PathLaw Ω) (r : Ω → Y) (σ : Y ≃ Y)
    (rev : ∀ x, r (P.reverse x) = σ (r x)) (J : Y → ℝ) (odd : ∀ y, J (σ y) = -J y)

include rev odd

theorem roster_current_bounds {d m H : ℝ} (hd : 0 ≤ d)
    (work : d ≤ (activeSlots v : ℝ) * P.mean (J ∘ r))
    (moment : P.second (J ∘ r) ≤ m) (budget : (activeSlots v : ℝ) * P.entropy ≤ H) :
    2 * d ^ 2 ≤ H * m * (activeSlots v : ℝ) ∧
      d ^ 2 ≤ (activeSlots v : ℝ) ^ 2 * observedPrecision P r * m := by
  let A : ℝ := activeSlots v
  have hA : 0 ≤ A := Nat.cast_nonneg _
  have lifted : P.OddCurrent (J ∘ r) := fun x ↦ by simp only [Function.comp_apply, rev, odd]
  have obs := (observed_current_optimum P r σ rev).1
  have hsq : d ^ 2 ≤ A ^ 2 * P.mean (J ∘ r) ^ 2 := by
    simpa only [mul_pow] using pow_le_pow_left₀ hd work 2
  have hS := P.second_nonneg (J ∘ r)
  have hEnt : 0 ≤ P.entropy := by
    rw [P.entropy_as_cost]
    exact Finset.sum_nonneg fun x _ ↦ mul_nonneg (P.weight_pos x).le
      ((by positivity : 0 ≤ 2 * P.bias x ^ 2).trans (twice_sq_le_binaryCost (P.abs_bias_lt x)))
  constructor
  · calc
      2 * d ^ 2 ≤ A ^ 2 * (2 * P.mean (J ∘ r) ^ 2) := by linarith only [hsq]
      _ ≤ A ^ 2 * (P.entropy * P.second (J ∘ r)) :=
        mul_le_mul_of_nonneg_left (P.symmetric_current_TUR lifted) (sq_nonneg A)
      _ = (A * P.entropy) * P.second (J ∘ r) * A := by ring
      _ ≤ H * m * A := mul_le_mul_of_nonneg_right
        (mul_le_mul budget moment hS ((mul_nonneg hA hEnt).trans budget)) hA
  · calc
      d ^ 2 ≤ A ^ 2 * P.mean (J ∘ r) ^ 2 := hsq
      _ ≤ A ^ 2 * (observedPrecision P r * m) := mul_le_mul_of_nonneg_left
        ((obs.2 J odd).trans (mul_le_mul_of_nonneg_left moment obs.1)) (sq_nonneg A)
      _ = _ := (mul_assoc ..).symm

end Roster

/-- At positive demand the normalized signal must be strictly below one, and its
binary cost gives the entropy price for the active person-slots. -/
theorem sharp_roster_price {Ω : Type*} [Fintype Ω] {n T : ℕ}
    (v : Fin n → Fin T → SlotRole) (P : PathLaw Ω) (J : Ω → ℝ) (odd : P.OddCurrent J)
    {d m H : ℝ} (hd : 0 < d) (work : d ≤ (activeSlots v : ℝ) * P.mean J)
    (moment : P.second J ≤ m) (budget : (activeSlots v : ℝ) * P.entropy ≤ H) :
    let A : ℝ := activeSlots v
    let signal := d / Real.sqrt m / A
    d / Real.sqrt m < A ∧ A * binaryCost signal ≤ H := by
  let A : ℝ := activeSlots v
  have hwork : 0 < A * P.mean J := hd.trans_le work
  have hmean := pos_of_mul_pos_right hwork (Nat.cast_nonneg _)
  have hA := pos_of_mul_pos_left hwork hmean.le
  have hS := P.second_pos_of_mean_ne_zero odd hmean.ne'
  have hm := hS.trans_le moment
  have hroot := Real.sqrt_pos.mpr hm
  have hsig := (div_lt_iff₀ hS).mp (P.signal_lt_one odd hS)
  have hmeanRoot : P.mean J < Real.sqrt m :=
    Real.lt_sqrt_of_sq_lt ((by simpa only [one_mul] using hsig : P.mean J ^ 2 < P.second J).trans_le moment)
  have interior : d / Real.sqrt m < A := (div_lt_iff₀ hroot).mpr
    (work.trans_lt (mul_lt_mul_of_pos_left hmeanRoot hA))
  let u := d / Real.sqrt m / A
  have hu : 0 < u := div_pos (div_pos hd hroot) hA
  have scale : u * Real.sqrt m ≤ P.mean J := by
    apply (mul_le_mul_iff_right₀ hA).mp
    have cancel : A * (u * Real.sqrt m) = d := by dsimp [u]; field_simp
    rwa [cancel]
  have square := pow_le_pow_left₀ (mul_nonneg hu.le hroot.le) scale 2
  rw [mul_pow, Real.sq_sqrt hm.le] at square
  refine ⟨interior, (mul_le_mul_of_nonneg_left (P.entropy_floor_at_signal odd hS
    (r := u) ?_ ?_) hA.le).trans budget⟩
  · rw [abs_of_pos hu]
    exact (div_lt_one₀ hA).mpr interior
  · exact (mul_le_mul_of_nonneg_left moment (sq_nonneg u)).trans square

section SharedBudget

variable {ι Ω Y : Type*} [Fintype Ω] [Fintype Y] {n T : ℕ}
    (s : Finset ι) (floor income loss : ι → ℝ) (v : Fin n → Fin T → SlotRole)
    (P : PathLaw Ω) (r : Ω → Y) (σ : Y ≃ Y) (rev : ∀ x, r (P.reverse x) = σ (r x))
    (J : Y → ℝ) (odd : ∀ y, J (σ y) = -J y)
    {d m H B W price rate D : ℝ}

include rev odd

/-- The actuator charge and the priced entropy reserve draw on the same recurring
budget as household support and debt. Rest slots supply no active throughput. -/
theorem thermal_credit_rest_exclusion (hd : 0 ≤ d) (hm : 0 < m) (hA : 0 < (activeSlots v : ℝ))
    (work : d ≤ (activeSlots v : ℝ) * P.mean (J ∘ r)) (moment : P.second (J ∘ r) ≤ m)
    (budget : (activeSlots v : ℝ) * P.entropy ≤ H) (hp : 0 ≤ price)
    (hr : 0 < rate) (hD : 0 < D)
    (plan : ProtectedPayoff s floor income loss (B - W - price * H) rate D) :
    rate * D + povertyGap s floor (fun i ↦ income i - loss i) + W +
      price * (2 * d ^ 2 / (m * (activeSlots v : ℝ))) < B := by
  have lower := (roster_current_bounds v P r σ rev J odd hd work moment budget).1
  have required := (div_le_iff₀ (mul_pos hm hA)).mpr (by simpa only [mul_assoc] using lower)
  have cash := (protectedCash_iff s floor income loss _ rate D hr hD).mp plan
  linarith only [cash, mul_le_mul_of_nonneg_left required hp]

/-- A funded service simultaneously needs staffing headroom, observable precision,
and enough cash to pay the sharp entropy price after the actuator and household costs. -/
theorem thermo_bio_econ_frontier_master (hd : 0 < d)
    (work : d ≤ (activeSlots v : ℝ) * P.mean (J ∘ r)) (moment : P.second (J ∘ r) ≤ m)
    (budget : (activeSlots v : ℝ) * P.entropy ≤ H) (hp : 0 ≤ price)
    (hr : 0 < rate) (hD : 0 < D)
    (plan : ProtectedPayoff s floor income loss (B - W - price * H) rate D) :
    let A : ℝ := activeSlots v
    let demand := d / Real.sqrt m
    demand < A ∧ d ^ 2 ≤ A ^ 2 * observedPrecision P r * m ∧
      rate * D + povertyGap s floor (fun i ↦ income i - loss i) + W +
        price * (A * binaryCost (demand / A)) < B := by
  have lifted : P.OddCurrent (J ∘ r) := fun x ↦ by simp only [Function.comp_apply, rev, odd]
  obtain ⟨staff, entropy⟩ := sharp_roster_price v P (J ∘ r) lifted hd work moment budget
  have info := (roster_current_bounds v P r σ rev J odd hd.le work moment budget).2
  have cash := (protectedCash_iff s floor income loss _ rate D hr hD).mp plan
  exact ⟨staff, info, by linarith only [cash, mul_le_mul_of_nonneg_left entropy hp]⟩

end SharedBudget

/-- A convergent controller can consume enough opening stock in its first correction
to cause extinction and bound all subsequent undiscounted receipts. -/
theorem stable_pulse_seizure_ceiling (M : AlleeModel) {g z x η b₀ k V : ℝ}
    (hg : 0 < g ∧ g < 2) (hη : 0 < η) (hx : x ≠ z)
    (cross : (b₀ - M.threshold) / (η * |x-z|) < g)
    (hb : 0 ≤ b₀ - η * |trajectory g z x 1 - x|) (hk : 0 ≤ k)
    (pay : ℕ → ℝ) (cap : ∀ n, pay n ≤ k * M.step^[n] (b₀ - η * |trajectory g z x 1 - x|)) :
    let b := b₀ - η * |trajectory g z x 1 - x|
    Tendsto (trajectory g z x) atTop (𝓝 z) ∧
      Tendsto (fun n : ℕ => M.step^[n] b) atTop (𝓝 0) ∧
      ∀ N, V + (∑ n ∈ Finset.range N, pay n) ≤
        V + k * b * (1 - M.multiplier b ^ N) / (1 - M.multiplier b) := by
  have movement : |trajectory g z x 1 - x| = g * |x-z| := by
    simp [trajectory, feedback, abs_mul, abs_of_pos hg.1, abs_sub_comm z x]
  have pulse := (div_lt_iff₀ (mul_pos hη (abs_pos.mpr (sub_ne_zero.mpr hx)))).mp cross
  have below : b₀ - η * |trajectory g z x 1 - x| < M.threshold := by
    rw [movement]
    linarith only [pulse]
  exact ⟨(negative_feedback_stability hg z x).2, M.subcritical_extinction hb below,
    seizure_recovery_envelope M hb below hk pay cap⟩

/-- With opening stock twelve, the first correction leaves nine. Even an unlimited
collection horizon cannot reach the comparison receipt of one hundred eighty. -/
theorem worked_seizure_witness :
    let M : AlleeModel := ⟨1, 20, 10, by norm_num, by norm_num, by norm_num, by norm_num⟩
    let b := 12 - |trajectory (3/2) 0 2 1 - 2|
    b = 9 ∧ M.multiplier b = 189/200 ∧
      Tendsto (trajectory (3/2) 0 2) atTop (𝓝 0) ∧
      ∀ (pay : ℕ → ℝ), (∀ n, pay n ≤ M.step^[n] b) → ∀ N,
        10 + (∑ n ∈ Finset.range N, pay n) ≤ 1910/11 ∧ (1910/11 : ℝ) < 180 := by
  intro M b
  have stock : b = 9 := by norm_num [b, trajectory, feedback]
  have ratio : M.multiplier b = 189/200 := by norm_num [stock, M, AlleeModel.multiplier]
  refine ⟨stock, ratio, (negative_feedback_stability (by constructor <;> norm_num) 0 2).2, ?_⟩
  intro pay cap N
  have receipts := seizure_recovery_envelope (V := 10) (k := 1) (b := b) M
    (by rw [stock]; norm_num) (by rw [stock]; norm_num [M]) zero_le_one pay
    (by simpa only [one_mul] using cap) N
  dsimp only at receipts
  rw [ratio, stock] at receipts
  refine ⟨receipts.trans ?_, by norm_num⟩
  calc
    _ ≤ 10 + 1 * 9 * 1 / (1 - 189/200 : ℝ) := by
      gcongr
      exact sub_le_self _ (pow_nonneg (by norm_num : (0 : ℝ) ≤ 189/200) N)
    _ = _ := by norm_num

def thermoBioEconTransfers : List ConstraintTransfer :=
  [ { bridgeId := "XFER.TBE.SEIZURE"
      sourceNode := .r1_disposition
      targetNode := .r2_causalRole
      sourceLawName := (``AlleeModel.subcritical_envelope).toString
      targetConsequenceName := (``stable_pulse_seizure_ceiling).toString
      kind := .forbids
      eliminates := ["Receipts above the geometric ceiling after the first seizure"]
      pricesOrShapes := "Remaining stock bounds each future collection."
      leavesOpen := "Additional recruitment changes the stock trajectory."
      regime := "Nonnegative subthreshold stock, closed dynamics, and bounded yield." }
  , { bridgeId := "XFER.TBE.TRAVEL"
      sourceNode := .r4_regulatoryTarget
      targetNode := .r2_causalRole
      sourceLawName := (``absolute_error).toString
      targetConsequenceName := (``feedback_budget_iff).toString
      kind := .prices
      eliminates := ["Costing an overshoot by net displacement alone"]
      pricesOrShapes := "Every unit of absolute movement incurs the calibrated charge."
      leavesOpen := "The gain and the episode length can vary."
      regime := "Fixed target, gain strictly between zero and two, linear movement charge." }
  , { bridgeId := "XFER.TBE.CREDIT"
      sourceNode := .r1_disposition
      targetNode := .r8_moralObligation
      sourceLawName := (``floor_protection_budget_iff).toString
      targetConsequenceName := (``protected_payoff_iff).toString
      kind := .shapes
      eliminates := ["Positive-reserve amortization at the break-even interest boundary"]
      pricesOrShapes := "Metered dissipation and the household gap reduce debt capacity."
      leavesOpen := "Any principal strictly inside the resulting payoff interval."
      regime := "Recurring cash, fixed floors, positive interest and positive opening debt." }
  , { bridgeId := "XFER.TBE.REPORT"
      sourceNode := .informationalQuantumSubstrate
      targetNode := .r4_regulatoryTarget
      sourceLawName := (``observed_current_optimum).toString
      targetConsequenceName := (``roster_current_bounds).toString
      kind := .leavesOpen
      eliminates := ["Positive expected signed throughput at zero report precision"]
      pricesOrShapes := "The report limits the squared signal attainable per active slot."
      leavesOpen := "A redesigned observation may retain more reversal information."
      regime := "Finite common path law, reversal-compatible report, additive entropy budget." } ]

theorem thermoBioEconTransfers_verified :
    (thermoBioEconTransfers.map ConstraintTransfer.bridgeId).Nodup ∧
    thermoBioEconTransfers.length = 4 ∧
    ∀ k : TransferKind, (thermoBioEconTransfers.map ConstraintTransfer.kind).contains k := by
  refine ⟨by decide, rfl, ?_⟩
  intro k
  cases k <;> decide

open Lean in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for (name, _) in (← getEnv).constants.map₂.toList do
    for dep in ← collectAxioms name do
      unless allowed.contains dep do
        throwError "{name} depends on {dep}"

end

end DDF.UnifiedReality.MindBioAndFormation.ThermoBioEconCoupling

