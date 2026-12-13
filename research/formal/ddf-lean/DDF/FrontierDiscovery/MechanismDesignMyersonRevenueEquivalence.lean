import DDF.Economics.MechanismDesignAndIncentiveCompatibility
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Myerson's payment identity and revenue equivalence

Two reports bound each other's truthful utility. On a real interval, bisection
turns these finite bounds into an exact integral even for a discontinuous
allocation. In the auction application, payments are interim expectations
over an independent rival, and first-price reports encode equilibrium bids.
-/

namespace DDF.FrontierDiscovery.MechanismDesignMyersonRevenueEquivalence

open Set Filter MeasureTheory
open scoped Topology

noncomputable section

/-- Utility from reporting one's own value. -/
def utility (x p : ℝ → ℝ) (v : ℝ) : ℝ := v * x v - p v

/-- A truthful report maximizes quasilinear payoff among feasible reports. -/
def IncentiveCompatibleOn (s : Set ℝ) (x p : ℝ → ℝ) : Prop :=
  ∀ ⦃v⦄, v ∈ s → ∀ ⦃r⦄, r ∈ s → v * x r - p r ≤ utility x p v

variable {s : Set ℝ} {x p : ℝ → ℝ} {a b v : ℝ}

/-- The two IC constraints bound the payment increment even on a discrete type set. -/
theorem payment_sandwich (h : IncentiveCompatibleOn s x p) (ha : a ∈ s) (hb : b ∈ s) :
    a * (x b - x a) ≤ p b - p a ∧ p b - p a ≤ b * (x b - x a) := by
  have hab := h ha hb
  have hba := h hb ha
  unfold utility at hab hba
  constructor <;> linarith

theorem allocation_monotoneOn (h : IncentiveCompatibleOn s x p) : MonotoneOn x s := by
  intro a ha b hb hab
  rcases hab.eq_or_lt with rfl | hlt
  · exact le_rfl
  obtain ⟨lo, hi⟩ := payment_sandwich h ha hb
  by_contra! hrev
  nlinarith [mul_pos (sub_pos.mpr hlt) (sub_pos.mpr hrev)]

theorem utility_sandwich (h : IncentiveCompatibleOn s x p) (ha : a ∈ s) (hb : b ∈ s) :
    (b - a) * x a ≤ utility x p b - utility x p a ∧
      utility x p b - utility x p a ≤ (b - a) * x b := by
  obtain ⟨lo, hi⟩ := payment_sandwich h ha hb
  unfold utility
  constructor <;> linarith

private theorem integral_sandwich (hx : MonotoneOn x s) (hab : a ≤ b) (hs : Icc a b ⊆ s) :
    (b - a) * x a ≤ (∫ t in a..b, x t) ∧ (∫ t in a..b, x t) ≤ (b - a) * x b := by
  have hm := hx.mono hs
  have hi := (uIcc_of_le hab ▸ hm : MonotoneOn x (uIcc a b)).intervalIntegrable (μ := volume)
  constructor
  · simpa only [intervalIntegral.integral_const, smul_eq_mul] using
      intervalIntegral.integral_mono_on hab (f := fun _ => x a) intervalIntegrable_const hi
        (fun t ht => hm ⟨le_rfl, hab⟩ ht ht.1)
  · simpa only [intervalIntegral.integral_const, smul_eq_mul] using
      intervalIntegral.integral_mono_on hab hi (g := fun _ => x b) intervalIntegrable_const
        (fun t ht => hm ht ⟨hab, le_rfl⟩ ht.2)

/-- After each bisection the mesh halves and the allocation increments telescope. -/
private theorem dyadic_error (h : IncentiveCompatibleOn s x p) (n : ℕ)
    (hab : a ≤ b) (hs : Icc a b ⊆ s) :
    |utility x p b - utility x p a - ∫ t in a..b, x t| ≤
      (b - a) * (x b - x a) / 2 ^ n := by
  induction n generalizing a b with
  | zero =>
    obtain ⟨ul, ur⟩ := utility_sandwich h (hs ⟨le_rfl, hab⟩) (hs ⟨hab, le_rfl⟩)
    obtain ⟨il, ir⟩ := integral_sandwich (allocation_monotoneOn h) hab hs
    rw [pow_zero, div_one, abs_le]
    constructor <;> linarith
  | succ n ih =>
    let m := (a + b) / 2
    have ham : a ≤ m := by dsimp [m]; linarith
    have hmb : m ≤ b := by dsimp [m]; linarith
    have left : Icc a m ⊆ s := (Icc_subset_Icc_right hmb).trans hs
    have right : Icc m b ⊆ s := (Icc_subset_Icc_left ham).trans hs
    have hint {u w : ℝ} (huw : u ≤ w) (sub : Icc u w ⊆ s) :
        IntervalIntegrable x volume u w :=
      ((allocation_monotoneOn h).mono (uIcc_of_le huw ▸ sub)).intervalIntegrable
    have hadd := intervalIntegral.integral_add_adjacent_intervals (hint ham left) (hint hmb right)
    calc
      _ = |(utility x p m - utility x p a - ∫ t in a..m, x t) +
            (utility x p b - utility x p m - ∫ t in m..b, x t)| := by rw [← hadd]; ring_nf
      _ ≤ _ := (abs_add_le ..).trans (add_le_add (ih ham left) (ih hmb right))
      _ = _ := by rw [pow_succ]; dsimp [m]; ring

/-- The exact envelope on any feasible segment, including its endpoints in either order. -/
theorem utility_increment_eq_integral (h : IncentiveCompatibleOn s x p) (hs : uIcc a b ⊆ s) :
    utility x p b - utility x p a = ∫ t in a..b, x t := by
  have ordered {u w : ℝ} (huw : u ≤ w) (sub : Icc u w ⊆ s) :
      utility x p w - utility x p u = ∫ t in u..w, x t := by
    have hlim : Tendsto (fun n : ℕ => (w - u) * (x w - x u) / 2 ^ n) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
    exact sub_eq_zero.mp (abs_nonpos_iff.mp (ge_of_tendsto' hlim fun n => dyadic_error h n huw sub))
  rcases le_total a b with hab | hba
  · exact ordered hab (uIcc_of_le hab ▸ hs)
  · rw [intervalIntegral.integral_symm, ← ordered hba (uIcc_of_ge hba ▸ hs)]
    abel

/-- The zero-type utility fixes the additive constant in Myerson's payment formula. -/
theorem myerson_payment (h : IncentiveCompatibleOn s x p) (hs : uIcc 0 v ⊆ s) :
    p v = v * x v - utility x p 0 - ∫ t in 0..v, x t := by
  have he := utility_increment_eq_integral h hs
  unfold utility at *
  linarith

/-- At each interior continuity point of the allocation, both one-sided slopes agree. -/
theorem envelope_hasDerivAt (h : IncentiveCompatibleOn s x p) (hs : s ∈ 𝓝 v)
    (hc : ContinuousAt x v) :
    HasDerivAt (utility x p) (x v) v := by
  have hv := mem_of_mem_nhds hs
  apply hasDerivAt_iff_tendsto_slope_left_right.mpr
  constructor
  · have bounds : ∀ᶠ t in 𝓝[<] v, x t ≤ slope (utility x p) v t ∧
          slope (utility x p) v t ≤ x v := by
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hs] with t ht hts
      have hneg : t - v < 0 := sub_neg.mpr ht
      obtain ⟨lo, hi⟩ := utility_sandwich h hv hts
      rw [slope_def_field]
      exact ⟨(le_div_iff_of_neg hneg).2 (by linarith), (div_le_iff_of_neg hneg).2 (by linarith)⟩
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hc.continuousWithinAt tendsto_const_nhds
      (bounds.mono fun _ => And.left) (bounds.mono fun _ => And.right)
  · have bounds : ∀ᶠ t in 𝓝[>] v, x v ≤ slope (utility x p) v t ∧
          slope (utility x p) v t ≤ x t := by
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hs] with t ht hts
      have hpos : 0 < t - v := sub_pos.mpr ht
      obtain ⟨lo, hi⟩ := utility_sandwich h hv hts
      rw [slope_def_field]
      exact ⟨(le_div_iff₀ hpos).2 (by linarith), (div_le_iff₀ hpos).2 (by linarith)⟩
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hc.continuousWithinAt
      (bounds.mono fun _ => And.left) (bounds.mono fun _ => And.right)

/-- Monotonicity leaves at most countably many exceptional values for the derivative. -/
theorem envelope_countable_exceptions (h : IncentiveCompatibleOn univ x p) :
    {v | ¬ HasDerivAt (utility x p) (x v) v}.Countable := by
  have hm := monotoneOn_univ.mp (allocation_monotoneOn h)
  apply hm.countable_not_continuousAt.mono
  intro v hv hc
  exact hv (envelope_hasDerivAt h univ_mem hc)

/-- A posted price gives an IC mechanism with distinct one-sided utility slopes at the price. -/
theorem posted_price_kink (c : ℝ) : ∃ x p : ℝ → ℝ, IncentiveCompatibleOn univ x p ∧
    ¬ DifferentiableAt ℝ (utility x p) c := by
  let x (v : ℝ) : ℝ := if c ≤ v then 1 else 0
  let p (v : ℝ) := c * x v
  refine ⟨x, p, ?_, ?_⟩
  · intro v _ r _
    by_cases hr : c ≤ r <;> by_cases hv : c ≤ v <;> simp [utility, p, x, hr, hv]
    linarith
  · intro hd
    have left : ∀ t ∈ Iic c, utility x p t = 0 := by
      intro t ht
      rcases eq_or_lt_of_le (show t ≤ c from ht) with rfl | hlt
      · simp [utility, x, p]
      · simp [utility, x, p, not_le.mpr hlt]
    have right : ∀ t ∈ Ici c, utility x p t = t - c := by
      intro t ht
      simp [utility, x, p, show c ≤ t from ht]
    have dl : deriv (utility x p) c = 0 :=
      (uniqueDiffWithinAt_Iic c).eq_deriv _ hd.hasDerivAt.hasDerivWithinAt
        ((hasDerivAt_const c (0 : ℝ)).hasDerivWithinAt.congr_of_mem left self_mem_Iic)
    have dr : deriv (utility x p) c = 1 :=
      (uniqueDiffWithinAt_Ici c).eq_deriv _ hd.hasDerivAt.hasDerivWithinAt
        (((hasDerivAt_id c).sub_const c).hasDerivWithinAt.congr_of_mem right self_mem_Ici)
    linarith

/-- On an interval, monotonicity and the payment identity also suffice for IC. -/
theorem myerson_characterization [hs : OrdConnected s] (h0 : 0 ∈ s) :
    IncentiveCompatibleOn s x p ↔ MonotoneOn x s ∧
      ∀ v ∈ s, p v = v * x v - utility x p 0 - ∫ t in 0..v, x t := by
  constructor
  · intro h
    exact ⟨allocation_monotoneOn h, fun _ hv => myerson_payment h (hs.uIcc_subset h0 hv)⟩
  · rintro ⟨hm, hp⟩ v hv r hr
    have hint {u w : ℝ} (hu : u ∈ s) (hw : w ∈ s) :=
      (hm.mono (hs.uIcc_subset hu hw)).intervalIntegrable (μ := volume)
    have hadd := intervalIntegral.integral_add_adjacent_intervals (hint h0 hr) (hint hr hv)
    have support : (v - r) * x r ≤ ∫ t in r..v, x t := by
      rcases le_total r v with hrv | hvr
      · exact (integral_sandwich hm hrv (hs.out hr hv)).1
      · have hi := (integral_sandwich hm hvr (hs.out hv hr)).2
        rw [intervalIntegral.integral_symm]
        linarith
    unfold utility
    linarith [hp v hv, hp r hr]

/-- A monotone allocation is implementable with any prescribed payment at zero. -/
theorem implementable_iff_monotoneOn [OrdConnected s] (h0 : 0 ∈ s) (base : ℝ) :
    (∃ p : ℝ → ℝ, p 0 = base ∧ IncentiveCompatibleOn s x p) ↔ MonotoneOn x s := by
  constructor
  · rintro ⟨p, _, hp⟩
    exact allocation_monotoneOn hp
  · intro hm
    let p (v : ℝ) := v * x v + base - ∫ t in 0..v, x t
    have hbase : p 0 = base := by simp [p]
    refine ⟨p, hbase, (myerson_characterization h0).2 ⟨hm, ?_⟩⟩
    intro v _
    simp [utility, hbase, p]

/-- Equal allocations on the feasible segment and equal base payments determine the transfer. -/
theorem revenue_equivalence_on {y q : ℝ → ℝ} (hp : IncentiveCompatibleOn s x p)
    (hq : IncentiveCompatibleOn s y q) (hxy : EqOn x y s) (h0 : p 0 = q 0)
    (hs : uIcc 0 v ⊆ s) : p v = q v := by
  rw [myerson_payment hp hs, myerson_payment hq hs, intervalIntegral.integral_congr (hxy.mono hs)]
  simp [utility, h0, hxy (hs right_mem_uIcc)]

theorem exact_revenue_equivalence {q : ℝ → ℝ} (hp : IncentiveCompatibleOn univ x p)
    (hq : IncentiveCompatibleOn univ x q) (h0 : p 0 = q 0) : ∀ v, p v = q v :=
  fun v => revenue_equivalence_on hp hq (fun _ _ => rfl) h0 (subset_univ (uIcc 0 v))

section UniformAuctions

open DDF.Economics.MechanismDesignAndIncentiveCompatibility

variable (R : HighestBidRule Bool) (i : Bool)

/-- The bidder submits b and the rival of type t submits k times t. -/
def uniformBids (i : Bool) (k b t : ℝ) : Profile Bool :=
  Function.update (fun _ => (k * t).toNNReal) i b.toNNReal

/-- The allocation of the common highest-bid rule, averaged over the rival's type. -/
def winProbability (k b : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1, (firstPrice R).allocation (uniformBids i k b t) i

/-- Expected transfer at a raw first-price bid against a rival who bids half their value. -/
def firstPayment (b : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1, ((firstPrice R).payment (uniformBids i (1 / 2) b t) i : ℝ)

/-- Expected transfer at a raw second-price bid against a truthful rival. -/
def secondPayment (b : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1, ((vickrey R).payment (uniformBids i 1 b t) i : ℝ)

private theorem rival_price (k b t : ℝ) :
    rivalMax (uniformBids i k b t) i = (k * t).toNNReal := by
  rw [uniformBids, rivalMax_update]
  exact rivalMax_const (j := !i) (by cases i <;> decide) _

/-- Integrate the winning charge up to the rival-type cutoff. Ties lie at endpoints. -/
private theorem uniform_cutoff {k b : ℝ} (hk : 0 < k) (hb : 0 ≤ b)
    {f g : ℝ → ℝ} (hg : Continuous g)
    (won : ∀ t ∈ Ioo 0 1, R.winner (uniformBids i k b t) = i → f t = g t)
    (lost : ∀ t ∈ Ioo 0 1, R.winner (uniformBids i k b t) ≠ i → f t = 0) :
    (∫ t in (0 : ℝ)..1, f t) = ∫ t in (0 : ℝ)..min (b / k) 1, g t := by
  let c := min (b / k) 1
  have hc : 0 ≤ c := le_min (div_nonneg hb hk.le) zero_le_one
  have hc1 : c ≤ 1 := min_le_right ..
  have threshold (t : ℝ) :
      rivalMax (fun _ : Bool => (k * t).toNNReal) i = (k * t).toNNReal :=
    by simpa only [uniformBids, rivalMax_update] using rival_price i k b t
  have left : EqOn f g (uIoo 0 c) := by
    rw [uIoo_of_le hc]
    intro t ht
    apply won t ⟨ht.1, ht.2.trans_le hc1⟩
    apply wins_above_threshold R
    rw [threshold, Real.toNNReal_lt_toNNReal_iff_of_nonneg (mul_nonneg hk.le ht.1.le)]
    have := (lt_div_iff₀ hk).mp (ht.2.trans_le (min_le_left ..))
    linarith
  have right : EqOn f (fun _ => 0) (uIoo c 1) := by
    rw [uIoo_of_le hc1]
    intro t ht
    apply lost t ⟨hc.trans_lt ht.1, ht.2⟩
    apply loses_below_threshold R
    rw [threshold, Real.toNNReal_lt_toNNReal_iff_of_nonneg hb]
    have hlt : b / k < t := (min_lt_iff.mp ht.1).resolve_right (not_lt.mpr ht.2.le)
    have := (div_lt_iff₀ hk).mp hlt
    linarith
  rw [← intervalIntegral.integral_add_adjacent_intervals
    ((hg.intervalIntegrable 0 c).congr_uIoo left.symm)
    (intervalIntegrable_const.congr_uIoo right.symm),
    intervalIntegral.integral_congr_uIoo left, intervalIntegral.integral_congr_uIoo right]
  simp [c]

theorem winProbability_eq {k b : ℝ} (hk : 0 < k) (hb : 0 ≤ b) :
    winProbability R i k b = min (b / k) 1 := by
  unfold winProbability
  rw [uniform_cutoff R i hk hb (g := fun _ => 1) continuous_const
    (fun _ _ h => by simp [SingleItemAuction.allocation, firstPrice, h])
    (fun _ _ h => by simp [SingleItemAuction.allocation, firstPrice, h])]
  simp

theorem firstPayment_eq {b : ℝ} (hb : 0 ≤ b) :
    firstPayment R i b = b * min (2 * b) 1 := by
  unfold firstPayment
  rw [uniform_cutoff R i (k := 1 / 2) (by norm_num) hb (g := fun _ => b) continuous_const
    (fun _ _ h => by
      simp only [firstPrice, ite_eq_left h]
      simpa only [uniformBids, Function.update_self] using Real.coe_toNNReal b hb)
    (fun _ _ h => by simp only [firstPrice, ite_eq_right h, NNReal.coe_zero])]
  simp [div_eq_mul_inv, mul_comm]

theorem secondPayment_eq {b : ℝ} (hb : 0 ≤ b) :
    secondPayment R i b = (min b 1) ^ 2 / 2 := by
  unfold secondPayment
  rw [uniform_cutoff R i (k := 1) zero_lt_one hb (g := id) continuous_id
    (fun t ht h => by simp [vickrey, h, rival_price, Real.coe_toNNReal _ ht.1.le])
    (fun _ _ h => by simp [vickrey, h])]
  simp

/-- Every nonnegative bid deviation is covered, including bids above the rival's support. -/
theorem firstPrice_best_response {v b : ℝ} (hv : v ∈ Icc 0 1) (hb : 0 ≤ b) :
    v * winProbability R i (1 / 2) b - firstPayment R i b ≤
      v * winProbability R i (1 / 2) (v / 2) - firstPayment R i (v / 2) := by
  have hv0 := div_nonneg hv.1 (by norm_num : (0 : ℝ) ≤ 2)
  rw [winProbability_eq R i (by norm_num) hb, winProbability_eq R i (by norm_num) hv0,
    firstPayment_eq R i hb, firstPayment_eq R i hv0]
  have half (z : ℝ) : z / (1 / 2) = 2 * z := by ring
  have cancel : 2 * (v / 2) = v := by ring
  rw [half, half, cancel, min_eq_left hv.2]
  let c := min (2 * b) 1
  have hc : 0 ≤ c := le_min (by linarith) zero_le_one
  have hcb : c ≤ 2 * b := min_le_left ..
  change v * c - b * c ≤ _
  nlinarith [sq_nonneg (v - c), mul_nonneg (sub_nonneg.mpr hcb) hc]

theorem secondPrice_best_response {v b : ℝ} (hv : v ∈ Icc 0 1) (hb : 0 ≤ b) :
    v * winProbability R i 1 b - secondPayment R i b ≤
      v * winProbability R i 1 v - secondPayment R i v := by
  rw [winProbability_eq R i zero_lt_one hb, winProbability_eq R i zero_lt_one hv.1,
    secondPayment_eq R i hb, secondPayment_eq R i hv.1]
  simp only [div_one, min_eq_left hv.2]
  nlinarith [sq_nonneg (v - min b 1)]

theorem uniform_first_ic : IncentiveCompatibleOn (Icc 0 1)
    (fun r => winProbability R i (1 / 2) (r / 2)) (fun r => firstPayment R i (r / 2)) :=
  fun _ hv _ hr => firstPrice_best_response R i hv (div_nonneg hr.1 (by norm_num))

theorem uniform_second_ic : IncentiveCompatibleOn (Icc 0 1)
    (winProbability R i 1) (secondPayment R i) :=
  fun _ hv _ hr => secondPrice_best_response R i hv hr.1

/-- Apply payment uniqueness to the two equilibrium-induced direct mechanisms. -/
theorem uniform_revenue_equivalence {v : ℝ} (hv : v ∈ Icc 0 1) :
    firstPayment R i (v / 2) = secondPayment R i v := by
  apply revenue_equivalence_on (uniform_first_ic R i) (uniform_second_ic R i)
  · intro r hr
    change winProbability R i (1 / 2) (r / 2) = winProbability R i 1 r
    rw [winProbability_eq R i (k := 1 / 2) (by norm_num) (div_nonneg hr.1 (by norm_num)),
      winProbability_eq R i zero_lt_one hr.1]
    congr 1
    ring
  · norm_num [firstPayment_eq R i, secondPayment_eq R i]
  · rw [uIcc_of_le hv.1]
    exact Icc_subset_Icc_right hv.2

/-- Integrate each bidder's interim payment against their own independent uniform type. -/
def expectedSellerRevenue (payment : Bool → ℝ → ℝ) : ℝ :=
  (∫ v in (0 : ℝ)..1, payment false v) + ∫ v in (0 : ℝ)..1, payment true v

theorem uniform_seller_revenues :
    expectedSellerRevenue (fun j v => firstPayment R j (v / 2)) = 1 / 3 ∧
      expectedSellerRevenue (secondPayment R) = 1 / 3 := by
  have hsecond (j : Bool) {v : ℝ} (hv : v ∈ Icc 0 1) :
      secondPayment R j v = v ^ 2 / 2 := by rw [secondPayment_eq R j hv.1, min_eq_left hv.2]
  have eval (f : ℝ → ℝ) (hf : EqOn f (fun v => v ^ 2 / 2) (Icc 0 1)) :
      (∫ v in (0 : ℝ)..1, f v) = 1 / 6 := by
    rw [intervalIntegral.integral_congr (uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ hf),
      intervalIntegral.integral_div, integral_pow]
    norm_num
  have first (j : Bool) := eval _ (fun v hv => (uniform_revenue_equivalence R j hv).trans (hsecond j hv))
  have second (j : Bool) := eval _ (fun _ hv => hsecond j hv)
  unfold expectedSellerRevenue
  constructor
  · rw [first, first]; norm_num
  · rw [second, second]; norm_num

end UniformAuctions

end

end DDF.FrontierDiscovery.MechanismDesignMyersonRevenueEquivalence
