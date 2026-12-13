import DDF.UnifiedReality.HingesAndCalibration.ScopeSensitiveMDLHinge3
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-!
# Continuous clause prices at Hinge 3

With evidence held fixed, only the difference of the two prices enters the odds.
The eleven Bayes factors come from the scope-sensitive MDL calibration in systems theology.
Uniform area on a square measures the size of each verdict region. At the critical
width its adverse corner ties. Absolute error in estimating the price difference
gives a separate minimax criterion, requiring no probability law on prices.
-/

namespace DDF.UnifiedReality.HingesAndCalibration.Hinge3WeightSweepFrontier

open Set MeasureTheory
open DDF.UnifiedReality.HingesAndCalibration.ScopeSensitiveMDLHinge3
open DDF.Hinges.CreatorVsCommissionedAgentHinge
open DDF.Reality.TypedBridgeConstitution

noncomputable section

/-! ## Real prices and the indifference hyperplane -/

/-- Creator-to-Agent odds after charging one real-valued price on each side. -/
def contOdds (BF w_C w_A : ℝ) : ℝ := BF * (2 : ℝ) ^ (w_A - w_C)

theorem contOdds_continuous (BF : ℝ) :
    Continuous (fun p : ℝ × ℝ => contOdds BF p.1 p.2) := by
  unfold contOdds
  fun_prop (disch := norm_num)

/-- The continuous model agrees with the original signed code lengths at every natural price. -/
theorem signedOdds_eq_contOdds {ι : Type} (I : Inquiry ι) (L : SignedCodeLengths) (E : Dossier ι) :
    signedOdds I L E = contOdds (BF_cosmo I * BF_miracle I * prerogativeBF I E)
      L.creatorBits L.agentBits := by
  rw [signedOdds_eq, contOdds, Real.rpow_sub (by norm_num : (0 : ℝ) < 2)]
  simp only [Real.rpow_natCast, mul_div_assoc]

theorem logb_contOdds {BF : ℝ} (h : 0 < BF) (c a : ℝ) :
    Real.logb 2 (contOdds BF c a) = Real.logb 2 BF - (c - a) := by
  rw [contOdds, Real.logb_mul h.ne' (Real.rpow_pos_of_pos (by norm_num) _).ne',
    Real.logb_rpow (by norm_num) (by norm_num)]
  ring

theorem contOdds_gt_one_iff {BF : ℝ} (h : 0 < BF) (c a : ℝ) :
    1 < contOdds BF c a ↔ c - a < Real.logb 2 BF := by
  have hp : 0 < contOdds BF c a := mul_pos h (Real.rpow_pos_of_pos (by norm_num) _)
  rw [← Real.logb_pos_iff (by norm_num : (1 : ℝ) < 2) hp, logb_contOdds h, sub_pos]

theorem contOdds_lt_one_iff {BF : ℝ} (h : 0 < BF) (c a : ℝ) :
    contOdds BF c a < 1 ↔ Real.logb 2 BF < c - a := by
  have hp : 0 < contOdds BF c a := mul_pos h (Real.rpow_pos_of_pos (by norm_num) _)
  rw [← Real.logb_lt_logb_iff (by norm_num : (1 : ℝ) < 2) hp zero_lt_one,
    Real.logb_one, logb_contOdds h, sub_neg]

theorem contOdds_eq_one_iff {BF : ℝ} (h : 0 < BF) (c a : ℝ) :
    contOdds BF c a = 1 ↔ c - a = Real.logb 2 BF := by
  have h₁ := contOdds_gt_one_iff h c a
  have h₂ := contOdds_lt_one_iff h c a
  grind

def breakEvenRatio (BF a : ℝ) : ℝ := 1 + Real.logb 2 BF / a

theorem break_even_penalty_ratio_iff {BF a : ℝ} (h : 0 < BF) (ha : 0 < a) (c : ℝ) :
    1 < contOdds BF c a ↔ c / a < breakEvenRatio BF a := by
  rw [contOdds_gt_one_iff h, breakEvenRatio, div_lt_iff₀ ha, add_mul, div_mul_cancel₀ _ ha.ne', one_mul]
  constructor <;> intro _ <;> linarith

/-- Half the evidence margin gives a strictly higher Creator price with a strict Creator win. -/
theorem harder_creator_witness {BF a : ℝ} (h : 1 < BF) (ha : 0 < a) :
    1 < breakEvenRatio BF a ∧
    ∃ c, a < c ∧ 1 < contOdds BF c a := by
  have hd := Real.logb_pos (by norm_num : (1 : ℝ) < 2) h
  refine ⟨lt_add_of_pos_right _ (div_pos hd ha), a + Real.logb 2 BF / 2, by linarith, ?_⟩
  rw [contOdds_gt_one_iff (zero_lt_one.trans h)]
  linarith

/-- For favorable evidence, the largest allowed Agent price is the exact worst case for
a fixed relative price. Taking a = W shows the uniform ratio cannot be increased. -/
theorem capped_uniform_ratio_iff {BF W : ℝ} (h : 1 < BF) (hW : 0 < W) (r : ℝ) :
    (∀ a ∈ Ioc 0 W, 1 < contOdds BF (r * a) a) ↔ r < breakEvenRatio BF W := by
  have hp := zero_lt_one.trans h
  have hd := (Real.logb_pos (by norm_num : (1 : ℝ) < 2) h).le
  constructor
  · intro hall
    simpa [hW.ne'] using (break_even_penalty_ratio_iff hp hW _).mp (hall W ⟨hW, le_rfl⟩)
  · rintro hr a ⟨ha, haW⟩
    apply (break_even_penalty_ratio_iff hp ha _).mpr
    rw [mul_div_cancel_right₀ _ ha.ne']
    apply hr.trans_le
    unfold breakEvenRatio
    linarith [div_le_div_of_nonneg_left hd ha haW]

/-- A positive Creator price can win exactly when the available Agent price clears
the adverse evidence margin. The midpoint witnesses sufficiency. -/
theorem positive_price_feasible_iff {BF : ℝ} (hp : 0 < BF) (a : ℝ) :
    (∃ c : ℝ, 0 < c ∧ 1 < contOdds BF c a) ↔ -Real.logb 2 BF < a := by
  simp only [contOdds_gt_one_iff hp]
  constructor
  · rintro ⟨c, hc, hw⟩
    linarith
  · intro h
    exact ⟨(a + Real.logb 2 BF) / 2, by linarith, by linarith⟩

/-- One rule and a natural number of exclusion steps on each side. -/
def boundaryOdds (BF rC rA eC eA : ℝ) (bC bA : ℕ) : ℝ :=
  contOdds BF (rC + bC * eC) (rA + bA * eA)

theorem boundary_cost_frontier {BF : ℝ} (h : 0 < BF) (rC rA eC eA : ℝ) (bC bA : ℕ) :
    let gap := rC - rA + bC * eC - bA * eA
    (1 < boundaryOdds BF rC rA eC eA bC bA ↔ gap < Real.logb 2 BF) ∧
    (boundaryOdds BF rC rA eC eA bC bA = 1 ↔ gap = Real.logb 2 BF) ∧
    (boundaryOdds BF rC rA eC eA bC bA < 1 ↔ Real.logb 2 BF < gap) := by
  dsimp only
  simp only [boundaryOdds, contOdds_gt_one_iff h, contOdds_eq_one_iff h, contOdds_lt_one_iff h]
  ring_nf
  simp

/-- For arbitrary exclusion prices and counts, positive rule prices realize a tie.
Moving either rule price up by one bit then realizes both strict verdicts. -/
theorem boundary_frontier_attainable {BF : ℝ} (hp : 0 < BF) (eC eA : ℝ) (bC bA : ℕ) :
    ∃ rC rA : ℝ, 0 < rC ∧ 0 < rA ∧ boundaryOdds BF rC rA eC eA bC bA = 1 ∧
      boundaryOdds BF (rC + 1) rA eC eA bC bA < 1 ∧
      1 < boundaryOdds BF rC (rA + 1) eC eA bC bA := by
  let d := Real.logb 2 BF - bC * eC + bA * eA
  refine ⟨1 + |d| + d, 1 + |d|, by linarith [neg_le_abs d], by positivity, ?_⟩
  simp only [boundaryOdds, contOdds_eq_one_iff hp, contOdds_lt_one_iff hp, contOdds_gt_one_iff hp]
  dsimp [d]
  exact ⟨by ring, by linarith, by linarith⟩

/-! ## The eleven calibrated evidence margins -/

/-- All eleven evidence calibrations with published open dyadic brackets. -/
inductive Cell where
  | cell1 | worship2 | cell2 | cell3 | cell4 | twoNarrow | twoBroad
  | sixNarrow | sixCompiler | sixCultic | sixFull
  deriving DecidableEq, Repr

def Cell.factor : Cell → ℚ
  | .cell1 => bfCell1
  | .worship2 => bfCell1Worship2
  | .cell2 => bfCell2
  | .cell3 => bfCell3
  | .cell4 => bfCell4
  | .twoNarrow => bfCell4Worship2Narrow
  | .twoBroad => bfCell4Worship2Broad
  | .sixNarrow => bfCell4Worship6Narrow
  | .sixCompiler => bfCell4Worship6BroadCompiler
  | .sixCultic => bfCell4Worship6BroadCulticOnly
  | .sixFull => bfCell4Worship6BroadFull

def Cell.floorBits : Cell → ℤ
  | .cell1 => 11
  | .worship2 => 18
  | .cell2 => -1
  | .cell3 => 6
  | .cell4 => -6
  | .twoNarrow => 2
  | .twoBroad => -2
  | .sixNarrow => 16
  | .sixCompiler => 12
  | .sixCultic => 6
  | .sixFull => 5

private theorem cell_dyadic (i : Cell) :
    (2 : ℚ) ^ i.floorBits < i.factor ∧ i.factor < (2 : ℚ) ^ (i.floorBits + 1) := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁,_⟩ := all_cells_exact_dyadic_brackets
  cases i <;> assumption

theorem cell_factor_pos (i : Cell) : 0 < (i.factor : ℝ) := by
  exact_mod_cast lt_trans (zpow_pos (by norm_num : (0 : ℚ) < 2) _) (cell_dyadic i).1

theorem calibrated_log_brackets (i : Cell) :
    (i.floorBits : ℝ) < Real.logb 2 i.factor ∧ Real.logb 2 i.factor < (i.floorBits : ℝ) + 1 := by
  obtain ⟨lo, hi⟩ := cell_dyadic i
  rw [Real.lt_logb_iff_rpow_lt (by norm_num) (cell_factor_pos i),
    Real.logb_lt_iff_lt_rpow (by norm_num) (cell_factor_pos i), Real.rpow_intCast,
    ← Int.cast_one (R := ℝ), ← Int.cast_add, Real.rpow_intCast]
  simpa only [Rat.cast_zpow, Rat.cast_ofNat] using
    And.intro ((Rat.cast_lt (K := ℝ)).mpr lo) ((Rat.cast_lt (K := ℝ)).mpr hi)

/-- Exact rational endpoints at price three are obtained by substituting a = 3. -/
theorem calibrated_ratio_brackets (i : Cell) {a : ℝ} (ha : 0 < a) :
    1 + i.floorBits / a < breakEvenRatio i.factor a ∧
    breakEvenRatio i.factor a < 1 + ((i.floorBits : ℝ) + 1) / a := by
  simpa only [breakEvenRatio, add_lt_add_iff_left, div_lt_div_iff_of_pos_right ha] using
    calibrated_log_brackets i

/-- On a capped interval the lower bound improves for positive cells as the price decreases.
For negative cells it is the upper bound that decreases. -/
theorem capped_price_bounds (i : Cell) {a W : ℝ} (ha : 0 < a) (hW : a ≤ W) :
    (0 ≤ i.floorBits → 1 + i.floorBits / W < breakEvenRatio i.factor a) ∧
    (i.floorBits + 1 ≤ 0 → breakEvenRatio i.factor a < 1 + ((i.floorBits : ℝ) + 1) / W) := by
  obtain ⟨lo, hi⟩ := calibrated_ratio_brackets i ha
  constructor
  · intro hm
    have h₀ : (0 : ℝ) ≤ i.floorBits := by exact_mod_cast hm
    linarith [div_le_div_of_nonneg_left h₀ ha hW]
  · intro hm
    apply hi.trans_le
    apply add_le_add_right
    rw [div_le_div_iff₀ ha (ha.trans_le hW)]
    exact mul_le_mul_of_nonpos_left hW (by exact_mod_cast hm)

theorem calibrated_price_three (i : Cell) :
    ((i.floorBits : ℝ) + 3) / 3 < breakEvenRatio i.factor 3 ∧
    breakEvenRatio i.factor 3 < ((i.floorBits : ℝ) + 4) / 3 := by
  obtain ⟨lo, hi⟩ := calibrated_ratio_brackets i (by norm_num : (0 : ℝ) < 3)
  exact ⟨by linarith, by linarith⟩

/-- Raw Cell 4 requires more than five extra Agent bits. Six suffice, five fail. -/
theorem raw_cell4_reversal (c a : ℝ) :
    (1 < contOdds bfCell4 c a ↔ -Real.logb 2 bfCell4 < a - c) ∧
    (-Real.logb 2 bfCell4 ∈ Ioo (5 : ℝ) 6) ∧
    contOdds bfCell4 c (c + 5) < 1 ∧ 1 < contOdds bfCell4 c (c + 6) := by
  have hp := cell_factor_pos .cell4
  obtain ⟨lo, hi⟩ := calibrated_log_brackets .cell4
  change (-6 : ℝ) < Real.logb 2 bfCell4 at lo
  change Real.logb 2 bfCell4 < (-6 : ℝ) + 1 at hi
  change 0 < (bfCell4 : ℝ) at hp
  rw [contOdds_gt_one_iff hp, contOdds_lt_one_iff hp, contOdds_gt_one_iff hp]
  exact ⟨by constructor <;> intro _ <;> linarith, ⟨by linarith, by linarith⟩,
    by linarith, by linarith⟩

/-- Raw Cell 4 has no positive winning Creator price when the Agent price is three. -/
theorem raw_cell4_three_bit_impossibility :
    ∀ c : ℝ, 0 < c → contOdds bfCell4 c 3 < 1 := by
  intro c hc
  have hp : 0 < (bfCell4 : ℝ) := cell_factor_pos .cell4
  rw [contOdds_lt_one_iff hp]
  have hi := (calibrated_log_brackets .cell4).2
  change Real.logb 2 bfCell4 < (-6 : ℝ) + 1 at hi
  linarith

/-! ## Lebesgue area of the strict verdict regions -/

/-- The strict winning set in coordinates (Creator price, Agent price). -/
def winningRegion (a b D : ℝ) : Set (ℝ × ℝ) :=
  {p | p.1 ∈ Icc a b ∧ p.2 ∈ Icc a b ∧ p.1 - p.2 < D}

/-- Squared positive parts give one formula on both tails and both interior phases. -/
def unitPhase (t : ℝ) : ℝ :=
  (max (t + 1) 0 ^ 2 - 2 * max t 0 ^ 2 + max (t - 1) 0 ^ 2) / 2

def phaseAreaFraction (L D : ℝ) : ℝ := unitPhase (D / L)

theorem unitPhase_zero {t : ℝ} (h : t ≤ -1) : unitPhase t = 0 := by
  simp [unitPhase, max_eq_right (by linarith : t + 1 ≤ 0),
    max_eq_right (by linarith : t ≤ 0), max_eq_right (by linarith : t - 1 ≤ 0)]

theorem unitPhase_negative {t : ℝ} (lo : -1 ≤ t) (hi : t ≤ 0) :
    unitPhase t = (1 + t) ^ 2 / 2 := by
  simp [unitPhase, max_eq_left (by linarith : 0 ≤ t + 1), max_eq_right hi,
    max_eq_right (by linarith : t - 1 ≤ 0), add_comm]

theorem unitPhase_positive {t : ℝ} (lo : 0 ≤ t) (hi : t ≤ 1) :
    unitPhase t = 1 - (1 - t) ^ 2 / 2 := by
  rw [unitPhase, max_eq_left (by linarith : 0 ≤ t + 1), max_eq_left lo,
    max_eq_right (by linarith : t - 1 ≤ 0)]
  ring

theorem unitPhase_one {t : ℝ} (h : 1 ≤ t) : unitPhase t = 1 := by
  rw [unitPhase, max_eq_left (by linarith : 0 ≤ t + 1), max_eq_left (by linarith : 0 ≤ t),
    max_eq_left (by linarith : 0 ≤ t - 1)]
  ring

private def sliceLength (a b D y : ℝ) : ℝ :=
  max (y + D - a) 0 - max (y + D - b) 0

private theorem sliceLength_nonneg {a b : ℝ} (hab : a ≤ b) (D y : ℝ) :
    0 ≤ sliceLength a b D y :=
  sub_nonneg.mpr (max_le_max_right _ (by linarith))

private theorem fiber_volume {a b : ℝ} (hab : a ≤ b) (D y : ℝ) :
    volume ((fun x => (x, y)) ⁻¹' winningRegion a b D) =
      (Icc a b).indicator (fun z => ENNReal.ofReal (sliceLength a b D z)) y := by
  by_cases hy : y ∈ Icc a b
  · rw [indicator_of_mem hy]
    by_cases ht : y + D ≤ b
    · have hset : (fun x => (x, y)) ⁻¹' winningRegion a b D = Ico a (y + D) := by
        ext x
        change (x ∈ Icc a b ∧ y ∈ Icc a b ∧ x - y < D) ↔ a ≤ x ∧ x < y + D
        simp only [hy, true_and, mem_Icc]
        grind
      rw [hset, Real.volume_Ico, sliceLength, max_eq_right (by linarith : y + D - b ≤ 0),
        sub_zero]
      rcases le_total 0 (y + D - a) with h | h
      · rw [max_eq_left h]
      · rw [max_eq_right h, ENNReal.ofReal_of_nonpos h, ENNReal.ofReal_zero]
    · have hset : (fun x => (x, y)) ⁻¹' winningRegion a b D = Icc a b := by
        ext x
        change (x ∈ Icc a b ∧ y ∈ Icc a b ∧ x - y < D) ↔ x ∈ Icc a b
        simp only [mem_Icc, hy, true_and] at *
        grind
      rw [hset, Real.volume_Icc, sliceLength, max_eq_left (by linarith : 0 ≤ y + D - a),
        max_eq_left (by linarith : 0 ≤ y + D - b)]
      congr 1
      ring
  · have hset : (fun x => (x, y)) ⁻¹' winningRegion a b D = ∅ := by
      ext x
      change (x ∈ Icc a b ∧ y ∈ Icc a b ∧ x - y < D) ↔ False
      simp only [hy, false_and, and_false]
    rw [hset, measure_empty, indicator_of_notMem hy]

private theorem winning_volume_integral {a b : ℝ} (hab : a ≤ b) (D : ℝ) :
    volume (winningRegion a b D) = ENNReal.ofReal (∫ y in a..b, sliceLength a b D y) := by
  have hm : MeasurableSet (winningRegion a b D) :=
    (measurable_fst measurableSet_Icc).inter ((measurable_snd measurableSet_Icc).inter
      (measurableSet_lt (measurable_fst.sub measurable_snd) measurable_const))
  have hc : Continuous (sliceLength a b D) := by unfold sliceLength; fun_prop
  rw [MeasureTheory.Measure.volume_eq_prod, Measure.prod_apply_symm hm]
  simp_rw [fiber_volume hab D]
  rw [lintegral_indicator measurableSet_Icc, ← ofReal_integral_eq_lintegral_ofReal
    hc.integrableOn_Icc (Filter.Eventually.of_forall (sliceLength_nonneg hab D)),
    integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le hab]

private theorem integral_posPart (t : ℝ) :
    (∫ x in 0..t, max x 0) = max t 0 ^ 2 / 2 := by
  rcases le_total 0 t with ht | ht
  · rw [max_eq_left ht]
    calc
      _ = ∫ x in 0..t, x := intervalIntegral.integral_congr fun x hx =>
        max_eq_left (uIcc_of_le ht ▸ hx : x ∈ Icc 0 t).1
      _ = _ := by simp
  · rw [max_eq_right ht]
    calc
      _ = ∫ _ in 0..t, (0 : ℝ) := intervalIntegral.integral_congr fun x hx =>
        max_eq_right (uIcc_of_ge ht ▸ hx : x ∈ Icc t 0).2
      _ = _ := by simp

private theorem integral_shifted_posPart (a b z : ℝ) :
    (∫ x in a..b, max (x + z) 0) = (max (b + z) 0 ^ 2 - max (a + z) 0 ^ 2) / 2 := by
  have hc : Continuous (fun x : ℝ => max x 0) := continuous_id.max continuous_const
  rw [intervalIntegral.integral_comp_add_right (fun x : ℝ => max x 0) z,
    ← intervalIntegral.integral_interval_sub_left (hc.intervalIntegrable 0 (b + z))
      (hc.intervalIntegrable 0 (a + z)), integral_posPart, integral_posPart]
  ring

private theorem integral_slice (a b D : ℝ) :
    (∫ y in a..b, sliceLength a b D y) =
      (max (D + (b - a)) 0 ^ 2 - 2 * max D 0 ^ 2 + max (D - (b - a)) 0 ^ 2) / 2 := by
  have hc (z : ℝ) : Continuous (fun x : ℝ => max (x + z) 0) := by fun_prop
  simp only [sliceLength, add_sub_assoc]
  rw [intervalIntegral.integral_sub ((hc _).intervalIntegrable ..) ((hc _).intervalIntegrable ..),
    integral_shifted_posPart, integral_shifted_posPart]
  rw [show b + (D - a) = D + (b - a) by ring, show a + (D - a) = D by ring,
    show b + (D - b) = D by ring, show a + (D - b) = D - (b - a) by ring]
  ring

private theorem scaled_phase {L : ℝ} (hL : 0 < L) (D : ℝ) :
    L ^ 2 * phaseAreaFraction L D =
      (max (D + L) 0 ^ 2 - 2 * max D 0 ^ 2 + max (D - L) 0 ^ 2) / 2 := by
  have hmax (x : ℝ) : max (x / L) 0 = max x 0 / L := by
    simpa only [zero_div] using max_div_div_right hL.le x 0
  unfold phaseAreaFraction unitPhase
  rw [show D / L + 1 = (D + L) / L by field_simp,
    show D / L - 1 = (D - L) / L by field_simp]
  simp only [hmax]
  field_simp

/-- Product Lebesgue measure of the actual strict region, including both closed box edges. -/
theorem winning_region_volume {a b : ℝ} (hab : a < b) (D : ℝ) :
    volume (winningRegion a b D) = ENNReal.ofReal ((b - a) ^ 2 * phaseAreaFraction (b - a) D) := by
  rw [winning_volume_integral hab.le, integral_slice, scaled_phase (sub_pos.mpr hab)]

/-- The normalized real Lebesgue measure of the strict odds verdict in the actual box. -/
theorem odds_winning_fraction {a b BF : ℝ} (hab : a < b) (hp : 0 < BF) :
    volume.real {p : ℝ × ℝ | p.1 ∈ Icc a b ∧ p.2 ∈ Icc a b ∧ 1 < contOdds BF p.1 p.2} /
      (b - a) ^ 2 = phaseAreaFraction (b - a) (Real.logb 2 BF) := by
  simp only [contOdds_gt_one_iff hp]
  change (volume (winningRegion a b (Real.logb 2 BF))).toReal / _ = _
  have hn := intervalIntegral.integral_nonneg (μ := volume) hab.le
    (fun y _ => sliceLength_nonneg hab.le (Real.logb 2 BF) y)
  rw [integral_slice, ← scaled_phase (sub_pos.mpr hab)] at hn
  rw [winning_region_volume hab, ENNReal.toReal_ofReal hn]
  field_simp [(sub_pos.mpr hab).ne']

theorem phase_translation_scale (a b s D : ℝ) {k : ℝ} (hk : 0 < k) :
    phaseAreaFraction ((b + s) - (a + s)) D = phaseAreaFraction (b - a) D ∧
    phaseAreaFraction (k * (b - a)) (k * D) = phaseAreaFraction (b - a) D := by
  simp [phaseAreaFraction, mul_div_mul_left _ _ hk.ne']

theorem phase_complement (L D : ℝ) : phaseAreaFraction L (-D) = 1 - phaseAreaFraction L D := by
  simp only [phaseAreaFraction, neg_div]
  generalize D / L = t
  rcases le_total t (-1) with h | h
  · rw [unitPhase_zero h, unitPhase_one (by linarith : 1 ≤ -t)]
    ring
  rcases le_total t 0 with h₀ | h₀
  · rw [unitPhase_negative h h₀, unitPhase_positive (by linarith : 0 ≤ -t) (by linarith)]
    ring
  rcases le_total t 1 with h₁ | h₁
  · rw [unitPhase_positive h₀ h₁, unitPhase_negative (by linarith : -1 ≤ -t) (by linarith)]
    ring
  rw [unitPhase_one h₁, unitPhase_zero (by linarith : -t ≤ -1)]
  ring


private theorem unitPhase_increases_left {s t : ℝ} (hs : -1 ≤ s) (ht : t ≤ 0) (hst : s < t) :
    unitPhase s < unitPhase t := by
  rw [unitPhase_negative hs (by linarith), unitPhase_negative (by linarith) ht]
  exact div_lt_div_of_pos_right (sq_lt_sq' (by linarith) (by linarith)) (by norm_num)

private theorem unitPhase_increases_right {s t : ℝ} (hs : 0 ≤ s) (ht : t ≤ 1) (hst : s < t) :
    unitPhase s < unitPhase t := by
  rw [unitPhase_positive hs (by linarith), unitPhase_positive (by linarith) ht]
  have h : (1 - t) ^ 2 < (1 - s) ^ 2 := sq_lt_sq' (by linarith) (by linarith)
  linarith

theorem unitPhase_strictMonoOn : StrictMonoOn unitPhase (Icc (-1) 1) := by
  intro s hs t ht hst
  rcases le_or_gt t 0 with h | h
  · exact unitPhase_increases_left hs.1 h hst
  rcases le_or_gt 0 s with h' | h'
  · exact unitPhase_increases_right h' ht.2 hst
  exact (unitPhase_increases_left hs.1 le_rfl h').trans (unitPhase_increases_right le_rfl ht.2 h)

private theorem unitPhase_strict_above {s t : ℝ} (hs : -1 ≤ s) (hs' : s < 1) (hst : s < t) :
    unitPhase s < unitPhase t := by
  by_cases ht : t ≤ 1
  · exact unitPhase_strictMonoOn ⟨hs, hs'.le⟩ ⟨hs.trans hst.le, ht⟩ hst
  rw [unitPhase_one (le_of_not_ge ht), ← unitPhase_one (le_refl (1 : ℝ))]
  exact unitPhase_strictMonoOn ⟨hs, hs'.le⟩ ⟨by norm_num, le_rfl⟩ hs'

theorem unitPhase_strictConcaveOn : StrictConcaveOn ℝ (Icc 0 1) unitPhase := by
  refine ⟨convex_Icc .., ?_⟩
  intro x hx y hy hxy u v hu hv huv
  have hm := (convex_Icc (0 : ℝ) 1 : Convex ℝ _ ) hx hy hu.le hv.le huv
  rw [unitPhase_positive hm.1 hm.2, unitPhase_positive hx.1 hx.2, unitPhase_positive hy.1 hy.2]
  simp only [smul_eq_mul]
  have hpos := mul_pos (mul_pos hu hv) (sq_pos_of_ne_zero (sub_ne_zero.mpr hxy))
  have hv' : v = 1 - u := by linarith
  rw [hv'] at hpos ⊢
  nlinarith only [hpos]

/-- Creator takes a strict majority of area exactly on the positive evidence side. -/
theorem phase_majority {L : ℝ} (hL : 0 < L) (D : ℝ) :
    (1 / 2 < phaseAreaFraction L D ↔ 0 < D) ∧
    (phaseAreaFraction L D < 1 / 2 ↔ D < 0) := by
  have half : unitPhase 0 = 1 / 2 := by norm_num [unitPhase]
  have pos (x : ℝ) (hx : 0 < x) : 1 / 2 < phaseAreaFraction L x := by
    rw [phaseAreaFraction, ← half]
    exact unitPhase_strict_above (by norm_num) (by norm_num) (div_pos hx hL)
  rcases lt_trichotomy D 0 with h | rfl | h
  · have hn := pos (-D) (neg_pos.mpr h)
    rw [phase_complement] at hn
    exact ⟨by constructor <;> intro _ <;> linarith, by constructor <;> intro _ <;> linarith⟩
  · simp [phaseAreaFraction, half]
  · have hp := pos D h
    exact ⟨by constructor <;> intro _ <;> linarith, by constructor <;> intro _ <;> linarith⟩

/-- Exact saturation of area, with equality at both critical widths. -/
theorem phase_saturation_iff {L : ℝ} (hL : 0 < L) (D : ℝ) :
    (phaseAreaFraction L D = 1 ↔ L ≤ D) ∧ (phaseAreaFraction L D = 0 ↔ D ≤ -L) := by
  have top (d : ℝ) : phaseAreaFraction L d = 1 ↔ L ≤ d := by
    rw [phaseAreaFraction, ← one_le_div hL]
    constructor
    · intro h
      by_contra! ht
      by_cases hs : -1 ≤ d / L
      · have hlt := unitPhase_strict_above hs ht ht
        rw [unitPhase_one (le_refl (1 : ℝ)), h] at hlt
        exact (lt_irrefl _ hlt)
      · rw [unitPhase_zero (le_of_not_ge hs)] at h
        norm_num at h
    · exact unitPhase_one
  refine ⟨top D, ?_⟩
  have hn := top (-D)
  rw [phase_complement] at hn
  constructor
  · intro h
    have := hn.mp (by linarith)
    linarith
  · intro h
    have := hn.mpr (by linarith)
    linarith

/-- The two opposite corners certify the exact universal strict-win thresholds. -/
theorem box_robustness_iff {a b BF : ℝ} (hab : a ≤ b) (hp : 0 < BF) :
    ((∀ c ∈ Icc a b, ∀ w ∈ Icc a b, 1 < contOdds BF c w) ↔ b - a < Real.logb 2 BF) ∧
    ((∀ c ∈ Icc a b, ∀ w ∈ Icc a b, contOdds BF c w < 1) ↔ Real.logb 2 BF < -(b - a)) := by
  simp only [contOdds_gt_one_iff hp, contOdds_lt_one_iff hp]
  constructor
  · refine ⟨fun h => h b ⟨hab, le_rfl⟩ a ⟨le_rfl, hab⟩, ?_⟩
    rintro h c ⟨_, hc⟩ w ⟨hw, _⟩
    linarith
  · refine ⟨fun h => ?_, ?_⟩
    · have := h a ⟨le_rfl, hab⟩ b ⟨hab, le_rfl⟩
      linarith
    · rintro h c ⟨hc, _⟩ w ⟨_, hw⟩
      linarith

theorem critical_box_corner {a b c w : ℝ} (hc : c ∈ Icc a b) (hw : w ∈ Icc a b) :
    (c - w = b - a ↔ c = b ∧ w = a) := by
  obtain ⟨_, hc⟩ := hc
  obtain ⟨hw, _⟩ := hw
  constructor
  · intro h
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨rfl, rfl⟩
    rfl

/-- A radius - r price interval has width 2r. At equality its upper/lower corner ties. -/
theorem zero_sensitivity_radius {s r BF : ℝ} (hr : 0 < r) (hp : 0 < BF) :
    ((∀ c ∈ Icc (s - r) (s + r), ∀ w ∈ Icc (s - r) (s + r), 1 < contOdds BF c w) ↔
      r < Real.logb 2 BF / 2) ∧
    (phaseAreaFraction (2 * r) (Real.logb 2 BF) = 1 ↔ r ≤ Real.logb 2 BF / 2) ∧
    (contOdds BF (s + r) (s - r) = 1 ↔ r = Real.logb 2 BF / 2) := by
  rw [(box_robustness_iff (show s - r ≤ s + r by linarith) hp).1,
    (phase_saturation_iff (show 0 < 2 * r by linarith) _).1, contOdds_eq_one_iff hp]
  exact ⟨by constructor <;> intro _ <;> linarith,
    by constructor <;> intro _ <;> linarith, by constructor <;> intro _ <;> linarith⟩

/-! ## Rational area bounds for the two calibration boxes -/

/-- All rational lower bounds share denominator 2L², counting twice the triangle areas. -/
def Cell.box9Numerator : Cell → ℕ
  | .cell1 | .worship2 | .sixNarrow | .sixCompiler => 162
  | .cell2 => 64
  | .cell3 | .sixCultic => 153
  | .cell4 => 9
  | .twoNarrow => 113
  | .twoBroad => 49
  | .sixFull => 146

def Cell.box14Numerator : Cell → ℕ
  | .cell1 => 383
  | .worship2 | .sixNarrow => 392
  | .cell2 => 169
  | .cell3 | .sixCultic => 328
  | .cell4 => 64
  | .twoNarrow => 248
  | .twoBroad => 144
  | .sixCompiler => 388
  | .sixFull => 311

/-- The reported value is an attained full area or a strict lower bound. -/
def AreaBound (q f : ℝ) : Prop := if q = 1 then f = 1 else q < f

private theorem phase_floor_bound {L m D : ℝ} (hL : 0 < L) (hm : -L ≤ m) (hd : m < D) :
    AreaBound (phaseAreaFraction L m) (phaseAreaFraction L D) := by
  unfold AreaBound phaseAreaFraction
  have hlo : -1 ≤ m / L := (le_div_iff₀ hL).mpr (by linarith)
  have hlt := (div_lt_div_iff_of_pos_right hL).mpr hd
  by_cases hsat : 1 ≤ m / L
  · simp [unitPhase_one hsat, unitPhase_one (hsat.trans hlt.le)]
  · have hpartial := unitPhase_strict_above hlo (lt_of_not_ge hsat) hlt
    have htop := unitPhase_strict_above hlo (lt_of_not_ge hsat) (lt_of_not_ge hsat)
    rw [unitPhase_one (le_refl (1 : ℝ))] at htop
    simp [htop.ne, hpartial]

theorem calibrated_box_fractions (i : Cell) :
    AreaBound (i.box9Numerator / 162) (phaseAreaFraction 9 (Real.logb 2 i.factor)) ∧
    AreaBound (i.box14Numerator / 392) (phaseAreaFraction 14 (Real.logb 2 i.factor)) := by
  have h9 : (i.box9Numerator : ℝ) / 162 = phaseAreaFraction 9 i.floorBits := by
    cases i <;> norm_num [Cell.box9Numerator, Cell.floorBits, phaseAreaFraction, unitPhase, max_def]
  have h14 : (i.box14Numerator : ℝ) / 392 = phaseAreaFraction 14 i.floorBits := by
    cases i <;> norm_num [Cell.box14Numerator, Cell.floorBits, phaseAreaFraction, unitPhase, max_def]
  have hlo : (-9 : ℝ) ≤ i.floorBits := by cases i <;> norm_num [Cell.floorBits]
  rw [h9, h14]
  exact ⟨phase_floor_bound (by norm_num) hlo (calibrated_log_brackets i).1,
    phase_floor_bound (by norm_num) (by linarith) (calibrated_log_brackets i).1⟩

/-! ## Absolute-error minimax estimation -/

/-- Possible absolute errors of a scalar estimate of the unknown bit difference. -/
def regretSet (a b estimate : ℝ) : Set ℝ :=
  {r | ∃ c ∈ Icc a b, ∃ w ∈ Icc a b, r = |estimate - (c - w)|}

theorem worst_regret_attained {a b : ℝ} (hab : a ≤ b) (e : ℝ) :
    IsGreatest (regretSet a b e) ((b - a) + |e|) := by
  constructor
  · rcases le_total 0 e with h | h
    · refine ⟨a, ⟨le_rfl, hab⟩, b, ⟨hab, le_rfl⟩, ?_⟩
      rw [abs_of_nonneg h, abs_of_nonneg (by linarith : 0 ≤ e - (a - b))]
      ring
    · refine ⟨b, ⟨hab, le_rfl⟩, a, ⟨le_rfl, hab⟩, ?_⟩
      rw [abs_of_nonpos h, abs_of_nonpos (by linarith : e - (b - a) ≤ 0)]
      ring
  · rintro _ ⟨c, ⟨hc₁, hc₂⟩, w, ⟨hw₁, hw₂⟩, rfl⟩
    apply abs_le.mpr
    constructor <;> linarith [le_abs_self e, neg_le_abs e]

/-- Zero is the only minimax estimate. Every diagonal pair realizes it, at risk b - a. -/
theorem minimax_regret_diagonal_iff {a b : ℝ} (hab : a ≤ b) (c₀ w₀ : ℝ) :
    (∀ e : ℝ, ∃ r ∈ regretSet a b e, ∀ q ∈ regretSet a b (c₀ - w₀), q ≤ r) ↔ c₀ = w₀ := by
  constructor
  · intro h
    obtain ⟨r, hr, hq⟩ := h 0
    have h₁ := (worst_regret_attained hab 0).2 hr
    have h₂ := hq _ (worst_regret_attained hab (c₀ - w₀)).1
    rw [abs_zero, add_zero] at h₁
    have hz : |c₀ - w₀| = 0 := by linarith [abs_nonneg (c₀ - w₀)]
    exact sub_eq_zero.mp (abs_eq_zero.mp hz)
  · rintro rfl e
    refine ⟨_, (worst_regret_attained hab e).1, ?_⟩
    intro q hq
    have h := (worst_regret_attained hab (c₀ - c₀)).2 hq
    simp only [sub_self, abs_zero, add_zero] at h
    linarith [abs_nonneg e]

/-! ## Transfer catalog and kernel audit -/

/-- The four transfers share the signed Hinge 3 evidence model and its eleven calibrations. -/
def hinge3WeightSweepTransfers : List ConstraintTransfer :=
  [ .mkPrefixed "XFER.W20H3F." "SIGNED_PRICES" .informationalQuantumSubstrate .r9_ultimateTelos
      ``signedOdds_eq ``signedOdds_eq_contOdds .prices
      ["Changing the old odds at integer code lengths"]
      "Each real bit of differential price multiplies the odds by a factor of two or one half."
      "The absolute price on either side." "Fixed dossier and positive evidence odds."
  , .mkPrefixed "XFER.W20H3F." "BOX_AREA" .informationalQuantumSubstrate .r9_ultimateTelos
      ``all_cells_exact_dyadic_brackets ``calibrated_box_fractions .shapes
      ["A single weight choice standing in for the area of a price box"]
      "The dyadic evidence margins give rational area certificates for two box widths."
      "Which box or distribution describes a reader's price uncertainty." "Uniform area on a square."
  , .mkPrefixed "XFER.W20H3F." "ADVERSE_FEASIBILITY" .informationalQuantumSubstrate .r9_ultimateTelos
      ``all_cells_exact_dyadic_brackets ``raw_cell4_three_bit_impossibility .forbids
      ["A positive winning Creator price for raw Cell 4 at Agent price three"]
      "The adverse margin exceeds five bits." "The result at a sufficiently large Agent price."
      "Raw dependence and instrumental creation without worship."
  , .mkPrefixed "XFER.W20H3F." "REVERSAL" .informationalQuantumSubstrate .r9_ultimateTelos
      ``all_cells_exact_dyadic_brackets ``raw_cell4_reversal .leavesOpen
      ["An unconditional verdict for raw Cell 4 over all positive prices"]
      "Five extra Agent bits lose for Creator and six win."
      "Prices on either side of the unique intervening tie." "Fixed raw Cell 4 Bayes factor." ]

theorem hinge3WeightSweepTransfers_catalog_ok :
    ConstraintTransfer.CatalogOk "XFER.W20H3F." 4 hinge3WeightSweepTransfers :=
  ConstraintTransfer.catalogOk_of_bool (by decide +kernel)

/-- Concrete estimates at all three verdicts and the unique minimax difference on [1, 10]. -/
theorem hinge3_weight_sweep_frontier_master_witness_nonvacuous :
    1 < contOdds bfCell1Worship2 21 3 ∧ contOdds bfCell4 1 6 < 1 ∧
    contOdds 2 4 3 = 1 ∧ IsGreatest (regretSet 1 10 0) 9 := by
  have hw := (calibrated_log_brackets .worship2).1
  change (18 : ℝ) < Real.logb 2 bfCell1Worship2 at hw
  have hp : 0 < (bfCell1Worship2 : ℝ) := cell_factor_pos .worship2
  refine ⟨(contOdds_gt_one_iff hp 21 3).mpr (by linarith),
    by simpa only [show (1 : ℝ) + 5 = 6 by norm_num] using (raw_cell4_reversal 1 6).2.2.1, ?_, ?_⟩
  · norm_num [contOdds, show (3 : ℝ) - 4 = -(1 : ℝ) by norm_num, Real.rpow_neg]
  · convert worst_regret_attained (by norm_num : (1 : ℝ) ≤ 10) 0 using 1
    norm_num

/-- The continuous frontier, its measured phases, the calibrated certificates, and minimax risk. -/
theorem hinge3_weight_sweep_frontier_master :
    (type_of% @contOdds_continuous) ∧
    (type_of% @signedOdds_eq_contOdds) ∧
    (type_of% @logb_contOdds) ∧
    (type_of% @contOdds_gt_one_iff) ∧
    (type_of% @contOdds_lt_one_iff) ∧
    (type_of% @contOdds_eq_one_iff) ∧
    (type_of% @break_even_penalty_ratio_iff) ∧
    (type_of% @harder_creator_witness) ∧
    (type_of% @capped_uniform_ratio_iff) ∧
    (type_of% @positive_price_feasible_iff) ∧
    (type_of% @boundary_cost_frontier) ∧
    (type_of% @boundary_frontier_attainable) ∧
    (type_of% @cell_factor_pos) ∧
    (type_of% @calibrated_log_brackets) ∧
    (type_of% @calibrated_ratio_brackets) ∧
    (type_of% @capped_price_bounds) ∧
    (type_of% @calibrated_price_three) ∧
    (type_of% @raw_cell4_reversal) ∧
    (type_of% @raw_cell4_three_bit_impossibility) ∧
    (type_of% @unitPhase_zero) ∧
    (type_of% @unitPhase_negative) ∧
    (type_of% @unitPhase_positive) ∧
    (type_of% @unitPhase_one) ∧
    (type_of% @winning_region_volume) ∧
    (type_of% @odds_winning_fraction) ∧
    (type_of% @phase_translation_scale) ∧
    (type_of% @phase_complement) ∧
    (type_of% @unitPhase_strictMonoOn) ∧
    (type_of% @unitPhase_strictConcaveOn) ∧
    (type_of% @phase_majority) ∧
    (type_of% @phase_saturation_iff) ∧
    (type_of% @box_robustness_iff) ∧
    (type_of% @critical_box_corner) ∧
    (type_of% @zero_sensitivity_radius) ∧
    (type_of% @calibrated_box_fractions) ∧
    (type_of% @worst_regret_attained) ∧
    (type_of% @minimax_regret_diagonal_iff) ∧
    (type_of% @hinge3WeightSweepTransfers_catalog_ok) :=
  ⟨@contOdds_continuous,
   @signedOdds_eq_contOdds,
   @logb_contOdds,
   @contOdds_gt_one_iff,
   @contOdds_lt_one_iff,
   @contOdds_eq_one_iff,
   @break_even_penalty_ratio_iff,
   @harder_creator_witness,
   @capped_uniform_ratio_iff,
   @positive_price_feasible_iff,
   @boundary_cost_frontier,
   @boundary_frontier_attainable,
   @cell_factor_pos,
   @calibrated_log_brackets,
   @calibrated_ratio_brackets,
   @capped_price_bounds,
   @calibrated_price_three,
   @raw_cell4_reversal,
   @raw_cell4_three_bit_impossibility,
   @unitPhase_zero,
   @unitPhase_negative,
   @unitPhase_positive,
   @unitPhase_one,
   @winning_region_volume,
   @odds_winning_fraction,
   @phase_translation_scale,
   @phase_complement,
   @unitPhase_strictMonoOn,
   @unitPhase_strictConcaveOn,
   @phase_majority,
   @phase_saturation_iff,
   @box_robustness_iff,
   @critical_box_corner,
   @zero_sensitivity_radius,
   @calibrated_box_fractions,
   @worst_regret_attained,
   @minimax_regret_diagonal_iff,
   @hinge3WeightSweepTransfers_catalog_ok⟩

end

open DDF.Meta.KernelHygieneAndVacuityAudit in
#ddf_audit_frontier_module {
  label := "Continuous Hinge 3 weight sweep"
  master := some ``hinge3_weight_sweep_frontier_master
  requireMasterWitness := true
  requireMasterCoversPublic := true
  -- The master covers every authored theorem. Lean also generates a constructor-index
  -- round trip and eleven constructor-size identities, all included in the kernel audit.
  masterCoverExempt := ``Cell.ofNat_ctorIdx :: [``Cell.cell1, ``Cell.worship2, ``Cell.cell2, ``Cell.cell3, ``Cell.cell4,
    ``Cell.twoNarrow, ``Cell.twoBroad, ``Cell.sixNarrow, ``Cell.sixCompiler, ``Cell.sixCultic,
    ``Cell.sixFull].map (· ++ `sizeOf_spec)
  auditNonVacuous := true
  auditPrivateTheorems := true
  transfers := AuditTransfer.ofList hinge3WeightSweepTransfers
  bridgeIdPrefix := "XFER.W20H3F."
  reachabilityMode := .transitiveLocalThmPruned
  requireImportedSources := true
  requireUniqueTargets := true
  requireAllFourKinds := true
  expectedTransferCount := some 4
}

#print axioms hinge3_weight_sweep_frontier_master

end DDF.UnifiedReality.HingesAndCalibration.Hinge3WeightSweepFrontier
