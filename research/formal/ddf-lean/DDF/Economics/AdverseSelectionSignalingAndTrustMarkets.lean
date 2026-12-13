import DDF.Foundations.AgencyChoiceAndIncentives
import DDF.Foundations.ProbabilityAndBayesianInference
import Mathlib.Tactic.NormNum

/-!
# Adverse selection, costly signals, and competitive prices

A buyer values one unit of private quality. Sellers accept an anonymous bid at their
reservation value or above. A competitive bid breaks even on the sellers who accept.
Every higher bid that attracts positive volume yields at most its purchase price.

A second institution publishes whether nonnegative effort meets a certification
standard. Either type can obtain the certificate. Its informational content comes
from effort choices, and its price comes from the induced posterior. We distinguish
incentives to reveal quality from incentives to bring the good to market.
-/

namespace DDF.Economics.AdverseSelectionSignalingAndTrustMarkets

open DDF.Foundations.AgencyChoiceAndIncentives (StrictDominance)
open DDF.Foundations.ProbabilityAndBayesianInference (viability_evidence_favors_iff)

noncomputable section

inductive Quality where
  | low | high
  deriving DecidableEq

open Quality

structure Market where
  value : Quality → ℝ
  reserve : Quality → ℝ
  value_lt : value low < value high

namespace Market

variable (M : Market)

/-- The gross price premium paid when quality is publicly identified. -/
def premium : ℝ := M.value high - M.value low

/-- Expected value for a buyer assigning probability `q` to high quality. -/
def priceAt (q : ℝ) : ℝ := q * M.value high + (1 - q) * M.value low

/-- The critical high share is the fraction of the premium needed to induce entry. -/
theorem pool_below_reserve_iff (q : ℝ) :
    M.priceAt q < M.reserve high ↔ q < (M.reserve high - M.value low) / M.premium := by
  unfold priceAt premium
  rw [lt_div_iff₀ (sub_pos.mpr M.value_lt)]
  constructor <;> intro h <;> linarith

/-- The value of a posterior improves strictly exactly when its high share improves. -/
theorem priceAt_lt_iff (q r : ℝ) : M.priceAt q < M.priceAt r ↔ q < r := by
  have affine (x : ℝ) : M.priceAt x = M.value low + x * M.premium := by
    unfold priceAt premium
    ring
  rw [affine, affine, add_lt_add_iff_left]
  exact mul_lt_mul_iff_left₀ (show 0 < M.premium from sub_pos.mpr M.value_lt)

/-- The price at any nonnegative high share covers the low buyer valuation. -/
theorem low_value_le_priceAt {q : ℝ} (hq : 0 ≤ q) : M.value low ≤ M.priceAt q := by
  unfold priceAt
  nlinarith [mul_nonneg hq (sub_nonneg.mpr M.value_lt.le)]

/-- Total probability of an observation with type-specific likelihoods `a` and `b`. -/
def mass (q a b : ℝ) : ℝ := q * a + (1 - q) * b

/-- Bayes price upon an observation. Economic uses require positive observation mass. -/
def bid (q a b : ℝ) : ℝ := M.priceAt (q * a / mass q a b)

/-- An observation raises the price precisely when high quality produces it more often. -/
theorem bid_gt_pool_iff (q a b : unitInterval) (hq : 0 < q.val) (hq' : q.val < 1)
    (hm : 0 < mass q.val a.val b.val) :
    M.priceAt q.val < M.bid q.val a.val b.val ↔ b.val < a.val := by
  exact (M.priceAt_lt_iff _ _).trans (viability_evidence_favors_iff q a b hq hq' hm)

/-! ## Anonymous trade -/

/-- A seller chooses sale (`true`) or retention (`false`) after seeing the bid. -/
def cashPayoff (t : Quality) (sell : Bool) (p : ℝ) : ℝ :=
  if sell then p else M.reserve t

/-- Exit strictly dominates sale for every high seller across the entire bid menu. -/
theorem high_exit_dominates {q : ℝ} (hpool : M.priceAt q < M.reserve high) :
    StrictDominance
      (fun sell (p : {p : ℝ // p ≤ M.priceAt q}) => M.cashPayoff high sell p.val) false := by
  intro p sell hne
  cases sell with
  | false => exact (hne rfl).elim
  | true => exact p.property.trans_lt hpool

/-- High sellers reject every bid below the pooling cap, even when the buyer and
seller can both gain strictly from a public-quality trade. -/
theorem high_exit_below_pool_cap {q : ℝ} (hpool : M.priceAt q < M.reserve high)
    (hgains : M.reserve high < M.value high) :
    (∀ p ≤ M.priceAt q, ¬ M.reserve high ≤ p) ∧
      ∃ p, M.reserve high < p ∧ p < M.value high := by
  refine ⟨fun p hp => not_le.mpr (hp.trans_lt hpool), ?_⟩
  exact ⟨(M.reserve high + M.value high) / 2, by linarith, by linarith⟩

/-- The acceptance convention includes a seller who breaks even. -/
def supply (t : Quality) (p : ℝ) : ℝ := if M.reserve t ≤ p then 1 else 0

theorem supply_nonneg (t : Quality) (p : ℝ) : 0 ≤ M.supply t p := by
  unfold supply
  split <;> norm_num

/-- A bid attracts positive volume and equals the conditional value of its supply. -/
def BreakEvenBid (q : unitInterval) (p : ℝ) : Prop :=
  0 < mass q.val (M.supply high p) (M.supply low p) ∧
    p = M.bid q.val (M.supply high p) (M.supply low p)

/-- A competitive bid breaks even and leaves no profitable higher offer. A buyer
who outbids the market earns the conditional value of the sellers its own bid attracts. -/
def Clears (q : unitInterval) (p : ℝ) : Prop :=
  M.BreakEvenBid q p ∧ ∀ r > p, 0 < mass q.val (M.supply high r) (M.supply low r) →
    M.bid q.val (M.supply high r) (M.supply low r) ≤ r

/-- The posterior price lies between the two valuations whenever the accepting
masses are nonnegative and their sum is positive. -/
theorem bid_mem_Icc {q : unitInterval} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hm : 0 < mass q.val a b) : M.bid q.val a b ∈ Set.Icc (M.value low) (M.value high) := by
  have hnum := mul_nonneg q.property.1 ha
  have hlow := mul_nonneg (sub_nonneg.mpr q.property.2) hb
  have hpost : q.val * a / mass q.val a b ≤ 1 :=
    (div_le_one hm).mpr (le_add_of_nonneg_right hlow)
  refine ⟨M.low_value_le_priceAt (div_nonneg hnum hm.le), ?_⟩
  calc
    M.bid q.val a b ≤ M.priceAt 1 :=
      le_of_not_gt (fun h => hpost.not_gt ((M.priceAt_lt_iff _ _).mp h))
    _ = M.value high := by simp [priceAt]

/-- Every competitive price lies in the closed interval of buyer valuations. -/
theorem clearing_price_mem_Icc {q : unitInterval} {p : ℝ} (h : M.Clears q p) :
    p ∈ Set.Icc (M.value low) (M.value high) := by
  rw [h.1.2]
  exact M.bid_mem_Icc (M.supply_nonneg high p) (M.supply_nonneg low p) h.1.1

/-- Entry by both types leaves the pooling price unchanged. -/
private theorem bid_both (q : ℝ) : M.bid q 1 1 = M.priceAt q := by
  simp [bid, mass]

private theorem bid_low_only {q : ℝ} : M.bid q 0 1 = M.value low := by
  simp [bid, priceAt]

private theorem bid_high_only {q : ℝ} (hq : 0 < q) : M.bid q 1 0 = M.value high := by
  simp [bid, mass, priceAt, hq.ne']

/-- With willing low sellers, repricing after high exit clears at exactly the low
valuation. This is the unique anonymous competitive price with positive volume. -/
theorem clears_iff_low_value {q : unitInterval} (hq : q.val < 1)
    (hpool : M.priceAt q.val < M.reserve high) (hlow : M.reserve low ≤ M.value low)
    (p : ℝ) : M.Clears q p ↔ p = M.value low := by
  have hLH := (M.low_value_le_priceAt q.property.1).trans_lt hpool
  constructor
  · rintro ⟨⟨hvol, hprice⟩, _⟩
    by_cases hh : M.reserve high ≤ p
    · have hl := hlow.trans (hLH.le.trans hh)
      rw [supply, ite_eq_left hh, supply, ite_eq_left hl, M.bid_both] at hprice
      exact ((hprice ▸ hh).not_gt hpool).elim
    · rw [supply, ite_eq_right hh] at hvol hprice
      by_cases hl : M.reserve low ≤ p
      · simpa only [supply, ite_eq_left hl, M.bid_low_only] using hprice
      · simp [supply, hl, mass] at hvol
  · rintro rfl
    have hh : ¬ M.reserve high ≤ M.value low := not_le.mpr hLH
    constructor
    · simpa [BreakEvenBid, supply, hh, hlow, M.bid_low_only, mass] using sub_pos.mpr hq
    · intro r hr _
      have hl := hlow.trans hr.le
      by_cases enters : M.reserve high ≤ r
      · simpa [supply, hl, enters, M.bid_both] using hpool.le.trans enters
      · simpa [supply, hl, enters, M.bid_low_only] using hr.le

/-- Anonymous trade clears at the low value. At every clearing bid only low sellers
enter, even though a publicly identified high good can trade at a strict mutual gain. -/
theorem complete_market_unraveling {q : unitInterval} (hq : q.val < 1)
    (hpool : M.priceAt q.val < M.reserve high) (hlow : M.reserve low ≤ M.value low)
    (hgains : M.reserve high < M.value high) :
    M.Clears q (M.value low) ∧
      (∀ p, M.Clears q p → p = M.value low ∧ M.supply high p = 0 ∧ M.supply low p = 1) ∧
      ∃ p, M.reserve high < p ∧ p < M.value high := by
  have unique := M.clears_iff_low_value hq hpool hlow
  obtain ⟨rejects, gains⟩ := M.high_exit_below_pool_cap hpool hgains
  refine ⟨(unique _).mpr rfl, ?_, gains⟩
  intro p hp
  obtain rfl := (unique p).mp hp
  have hh := rejects _ (M.low_value_le_priceAt q.property.1)
  simp [supply, hh, hlow]

/-- If both types accept the pooling price, every higher bid attracts the same
types at a higher cost. Pooling clears even when a seller breaks even. -/
theorem pooling_clears {q : unitInterval} (hH : M.reserve high ≤ M.priceAt q.val)
    (hL : M.reserve low ≤ M.priceAt q.val) : M.Clears q (M.priceAt q.val) := by
  constructor
  · simp [BreakEvenBid, supply, hH, hL, mass, M.bid_both]
  · intro r hr _
    simpa [supply, hH.trans hr.le, hL.trans hr.le, M.bid_both] using hr.le

/-! ## Costly certification -/

/-- Marginal costs are positive. Single crossing is a hypothesis on their order. -/
structure Costs where
  rate : Quality → ℝ
  positive : ∀ t, 0 < rate t

/-- Effort is privately chosen. The public observes only whether it meets the standard. -/
def certified (s effort : ℝ) : Bool := decide (s ≤ effort)

/-- Under truthful pricing a certified seller earns the high price before effort cost. -/
def revenue (certificate : Bool) : ℝ := if certificate then M.value high else M.value low

def payoff (C : Costs) (s : ℝ) (t : Quality) (effort : ℝ) : ℝ :=
  M.revenue (certified s effort) - C.rate t * effort

/-- The candidate effort schedule spends exactly the standard on high goods. -/
def effortAt (s : ℝ) : Quality → ℝ
  | low => 0
  | high => s

/-- Likelihood of a public certificate outcome under the candidate schedule. -/
def likelihood (s : ℝ) (t : Quality) (outcome : Bool) : ℝ :=
  if certified s (effortAt s t) = outcome then 1 else 0

/-- Both public outcomes occur and competitive bids agree with conditional values. -/
def FairQuotes (q s : ℝ) : Prop :=
  ∀ outcome, 0 < mass q (likelihood s high outcome) (likelihood s low outcome) ∧
    M.revenue outcome = M.bid q (likelihood s high outcome) (likelihood s low outcome)

/-- Strict best responses against every other feasible effort, including overinvestment
and partial effort below the standard. Both prescribed effort levels must be feasible. -/
def StrictEfforts (C : Costs) (s : ℝ) : Prop :=
  ∀ t, 0 ≤ effortAt s t ∧ ∀ e : ℝ, 0 ≤ e → e ≠ effortAt s t →
    M.payoff C s t e < M.payoff C s t (effortAt s t)

/-- Strict separation in the trading game, with both types present in the prior. -/
def Separates (C : Costs) (q s : ℝ) : Prop :=
  0 < s ∧ M.FairQuotes q s ∧ M.StrictEfforts C s

/-- Bayes' rule determines both quotes from the induced likelihoods. -/
theorem fairQuotes_of_truthful {q s : ℝ} (hq : 0 < q) (hq' : q < 1) (hs : 0 < s) :
    M.FairQuotes q s := by
  have hzero : ¬ s ≤ 0 := not_le.mpr hs
  intro outcome
  cases outcome <;>
    simp [likelihood, effortAt, certified, hzero, mass, revenue, M.bid_low_only,
      M.bid_high_only hq, hq, sub_pos.mpr hq']

private theorem payoff_certified (C : Costs) {s e : ℝ} (t : Quality) (he : s ≤ e) :
    M.payoff C s t e = M.value high - C.rate t * e := by
  simp [payoff, certified, revenue, he]

private theorem payoff_uncertified (C : Costs) {s e : ℝ} (t : Quality) (he : e < s) :
    M.payoff C s t e = M.value low - C.rate t * e := by
  simp [payoff, certified, revenue, not_le.mpr he]

/-- Within each public outcome the cheapest effort maximizes earnings. It suffices
to compare zero with the standard for each type, even with a continuum of deviations. -/
theorem strictEfforts_iff (C : Costs) {s : ℝ} (hs : 0 < s) :
    M.StrictEfforts C s ↔ C.rate high * s < M.premium ∧ M.premium < C.rate low * s := by
  have base (t : Quality) : M.payoff C s t 0 = M.value low := by
    rw [M.payoff_uncertified C t hs, mul_zero, sub_zero]
  have cert (t : Quality) := M.payoff_certified C t (le_refl s)
  constructor
  · intro best
    have hi := (best high).2 0 (le_refl _) (ne_of_lt hs)
    have lo := (best low).2 s hs.le hs.ne'
    change M.payoff C s high 0 < M.payoff C s high s at hi
    change M.payoff C s low s < M.payoff C s low 0 at lo
    rw [base, cert] at hi
    rw [base, cert] at lo
    unfold premium
    constructor <;> linarith
  · rintro ⟨hi, lo⟩ t
    unfold premium at hi lo
    cases t with
    | high =>
      refine ⟨hs.le, ?_⟩
      intro e he hne
      change M.payoff C s high e < M.payoff C s high s
      rw [cert]
      by_cases meets : s ≤ e
      · rw [M.payoff_certified C high meets]
        linarith [mul_lt_mul_of_pos_left (lt_of_le_of_ne meets (Ne.symm hne)) (C.positive high)]
      · rw [M.payoff_uncertified C high (lt_of_not_ge meets)]
        linarith [mul_nonneg (C.positive high).le he]
    | low =>
      refine ⟨le_refl _, ?_⟩
      intro e he hne
      change M.payoff C s low e < M.payoff C s low 0
      rw [base]
      by_cases meets : s ≤ e
      · rw [M.payoff_certified C low meets]
        linarith [mul_le_mul_of_nonneg_left meets (C.positive low).le]
      · rw [M.payoff_uncertified C low (lt_of_not_ge meets)]
        linarith [mul_pos (lt_of_le_of_ne he (Ne.symm hne)) (C.positive low)]

/-- The open Spence interval is exact. Each endpoint allows an indifferent type. -/
theorem separates_iff (C : Costs) {q : ℝ} (hq : 0 < q) (hq' : q < 1) (s : ℝ) :
    M.Separates C q s ↔
      s ∈ Set.Ioo (M.premium / C.rate low) (M.premium / C.rate high) := by
  constructor
  · rintro ⟨hs, _, best⟩
    obtain ⟨hi, lo⟩ := (M.strictEfforts_iff C hs).mp best
    exact ⟨(div_lt_iff₀ (C.positive low)).mpr (by linarith),
      (lt_div_iff₀ (C.positive high)).mpr (by linarith)⟩
  · rintro ⟨lo, hi⟩
    have hs := (div_pos (sub_pos.mpr M.value_lt : 0 < M.premium) (C.positive low)).trans lo
    refine ⟨hs, M.fairQuotes_of_truthful hq hq' hs, (M.strictEfforts_iff C hs).mpr ?_⟩
    have hL := (div_lt_iff₀ (C.positive low)).mp lo
    have hH := (lt_div_iff₀ (C.positive high)).mp hi
    constructor <;> linarith

/-- Positive price premia make single crossing necessary as well as sufficient.
The arithmetic midpoint implements strict separation whenever the interval opens. -/
theorem exists_separating_standard_iff (C : Costs) {q : ℝ} (hq : 0 < q) (hq' : q < 1) :
    (∃ s, M.Separates C q s) ↔ C.rate high < C.rate low := by
  have hΔ : 0 < M.premium := sub_pos.mpr M.value_lt
  have order := div_lt_div_iff_of_pos_left hΔ (C.positive low) (C.positive high)
  constructor
  · rintro ⟨s, h⟩
    obtain ⟨lo, hi⟩ := (M.separates_iff C hq hq' s).mp h
    exact order.mp (lo.trans hi)
  · intro crossing
    have gap := order.mpr crossing
    refine ⟨(M.premium / C.rate low + M.premium / C.rate high) / 2,
      (M.separates_iff C hq hq' _).mpr ⟨?_, ?_⟩⟩ <;> linarith

/-! ## Voluntary trade -/

/-- Both types strictly prefer trade at their separating efforts to taking their
reservation values without incurring effort costs. -/
def StrictParticipationSeparation (C : Costs) (q s : ℝ) : Prop :=
  M.Separates C q s ∧ ∀ t, M.reserve t < M.payoff C s t (effortAt s t)

/-- The original voluntary-trade convention uses strict participation. -/
abbrev VoluntarySeparation := M.StrictParticipationSeparation

/-- With entry at reservation, participation may be weak while the effort choice
among trading strategies remains strict. -/
def WeakParticipationSeparation (C : Costs) (q s : ℝ) : Prop :=
  M.Separates C q s ∧ ∀ t, M.reserve t ≤ M.payoff C s t (effortAt s t)

/-- Entry at reservation includes the high participation ceiling. Both endpoints
of the strict effort interval still exclude an indifferent effort choice. -/
theorem weakParticipationSeparation_iff (C : Costs) {q : ℝ} (hq : 0 < q) (hq' : q < 1) (s : ℝ) :
    M.WeakParticipationSeparation C q s ↔
      M.reserve low ≤ M.value low ∧
      s ∈ Set.Ioo (M.premium / C.rate low) (M.premium / C.rate high) ∧
      s ≤ (M.value high - M.reserve high) / C.rate high := by
  have participation (sep : M.Separates C q s) :
      (∀ t, M.reserve t ≤ M.payoff C s t (effortAt s t)) ↔
      M.reserve low ≤ M.value low ∧ s ≤ (M.value high - M.reserve high) / C.rate high := by
    rw [le_div_iff₀ (C.positive high)]
    have lowPay : M.payoff C s low (effortAt s low) = M.value low := by
      simp [effortAt, M.payoff_uncertified C low sep.1]
    have highPay := M.payoff_certified C high (le_refl s)
    constructor
    · intro h
      refine ⟨lowPay ▸ h low, ?_⟩
      have hi := h high
      rw [effortAt, highPay] at hi
      linarith
    · rintro ⟨lo, hi⟩ t
      cases t with
      | low => simpa only [lowPay] using lo
      | high =>
        rw [effortAt, highPay]
        linarith
  constructor
  · rintro ⟨sep, enters⟩
    obtain ⟨lo, hi⟩ := (participation sep).mp enters
    exact ⟨lo, (M.separates_iff C hq hq' s).mp sep, hi⟩
  · rintro ⟨lo, interval, hi⟩
    have sep := (M.separates_iff C hq hq' s).mpr interval
    exact ⟨sep, (participation sep).mpr ⟨lo, hi⟩⟩

/-- High sellers must also recover the cost of certification from their gains to trade.
The upper bound is the tighter of their incentive and participation constraints. -/
theorem voluntarySeparation_iff (C : Costs) {q : ℝ} (hq : 0 < q) (hq' : q < 1) (s : ℝ) :
    M.VoluntarySeparation C q s ↔
      M.reserve low < M.value low ∧ s ∈ Set.Ioo (M.premium / C.rate low)
        (min (M.premium / C.rate high) ((M.value high - M.reserve high) / C.rate high)) := by
  constructor
  · rintro ⟨sep, enters⟩
    obtain ⟨lo, hi⟩ := (M.separates_iff C hq hq' s).mp sep
    have lowIR := enters low
    have highIR := enters high
    change M.reserve low < M.payoff C s low 0 at lowIR
    change M.reserve high < M.payoff C s high s at highIR
    rw [M.payoff_uncertified C low sep.1, mul_zero, sub_zero] at lowIR
    rw [M.payoff_certified C high (le_refl s)] at highIR
    exact ⟨lowIR, lo, lt_min hi ((lt_div_iff₀ (C.positive high)).mpr (by linarith))⟩
  · rintro ⟨lowIR, lo, hi⟩
    obtain ⟨hiIC, hiIR⟩ := lt_min_iff.mp hi
    have sep := (M.separates_iff C hq hq' s).mpr ⟨lo, hiIC⟩
    refine ⟨sep, ?_⟩
    intro t
    cases t with
    | low => simpa [effortAt, M.payoff_uncertified C low sep.1] using lowIR
    | high =>
      change M.reserve high < M.payoff C s high s
      rw [M.payoff_certified C high (le_refl s)]
      have := (lt_div_iff₀ (C.positive high)).mp hiIR
      linarith

/-- A single standard restores both types precisely when the deterrence threshold
leaves enough room beneath both high-type bounds. -/
theorem exists_voluntary_separation_iff (C : Costs) {q : ℝ} (hq : 0 < q) (hq' : q < 1) :
    (∃ s, M.VoluntarySeparation C q s) ↔
      M.reserve low < M.value low ∧ C.rate high < C.rate low ∧
        M.premium / C.rate low < (M.value high - M.reserve high) / C.rate high := by
  constructor
  · rintro ⟨s, h⟩
    obtain ⟨lowIR, lo, hi⟩ := (M.voluntarySeparation_iff C hq hq' s).mp h
    exact ⟨lowIR, (M.exists_separating_standard_iff C hq hq').mp ⟨s, h.1⟩,
      lo.trans (lt_min_iff.mp hi).2⟩
  · rintro ⟨lowIR, crossing, affordable⟩
    have gap := div_lt_div_of_pos_left (sub_pos.mpr M.value_lt : 0 < M.premium)
      (C.positive high) crossing
    have room := lt_min gap affordable
    obtain ⟨s, lo, hi⟩ := exists_between room
    exact ⟨s, (M.voluntarySeparation_iff C hq hq' s).mpr ⟨lowIR, lo, hi⟩⟩

/-- In a market that has unraveled, the high seller's outside option binds before the
low-price alternative. Recovery is therefore governed by one comparison: the high
seller's cost of deterring imitation versus the gross gains from high-quality trade. -/
theorem restoration_after_unraveling (C : Costs) {q : unitInterval}
    (hq : 0 < q.val) (hq' : q.val < 1) (hpool : M.priceAt q.val < M.reserve high)
    (hlow : M.reserve low < M.value low) :
    (∀ p, M.Clears q p ↔ p = M.value low) ∧
      ((∃ s, M.VoluntarySeparation C q.val s) ↔
        M.premium * C.rate high < (M.value high - M.reserve high) * C.rate low) := by
  refine ⟨M.clears_iff_low_value hq' hpool hlow.le, ?_⟩
  have hΔ : 0 < M.premium := sub_pos.mpr M.value_lt
  have aboveLow := (M.low_value_le_priceAt hq.le).trans_lt hpool
  have tighter : (M.value high - M.reserve high) / C.rate high < M.premium / C.rate high := by
    apply div_lt_div_of_pos_right _ (C.positive high)
    unfold premium
    linarith
  rw [M.exists_voluntary_separation_iff C hq hq',
    ← div_lt_div_iff₀ (C.positive low) (C.positive high)]
  constructor
  · exact fun h => h.2.2
  · intro affordable
    have crossing := (div_lt_div_iff_of_pos_left hΔ (C.positive low) (C.positive high)).mp
      (affordable.trans tighter)
    exact ⟨hlow, crossing, affordable⟩

end Market

/-! ## Witnesses and countermodels -/

namespace Examples

/-- Vary only the high seller's reservation value while keeping buyer values fixed. -/
def market (outside : ℝ) : Market where
  value := fun | low => 4 | high => 12
  reserve := fun | low => 2 | high => outside
  value_lt := by norm_num

def costs : Market.Costs where
  rate := fun | low => 4 | high => 1
  positive := by intro t; cases t <;> norm_num

def prior : unitInterval := ⟨1 / 4, by constructor <;> norm_num⟩

/-- In the same economy the anonymous quote falls from six to four after selection.
A standard of three then restores voluntary trade with both types strictly optimizing. -/
theorem collapse_and_restoration :
    (market 8).priceAt prior.val = 6 ∧
    (∀ p, (market 8).Clears prior p ↔ p = 4) ∧
    (market 8).VoluntarySeparation costs prior.val 3 := by
  refine ⟨by norm_num [Market.priceAt, market, prior], ?_, ?_⟩
  · intro p
    apply (market 8).clears_iff_low_value (q := prior) (by norm_num [prior])
      (by norm_num [Market.priceAt, market, prior]) (by norm_num [market])
  · apply ((market 8).voluntarySeparation_iff costs (q := prior.val)
      (by norm_num [prior]) (by norm_num [prior]) 3).mpr
    norm_num [Set.mem_Ioo, Market.premium, market, costs]

/-- High quality still creates gains to trade at reservation eleven. Single crossing
still permits revelation among traders, yet every deterring standard costs too much
to bring the high goods to market. -/
theorem single_crossing_without_voluntary_trade :
    (market 11).reserve high < (market 11).value high ∧
    (∃ s, (market 11).Separates costs prior.val s) ∧
    ¬ ∃ s, (market 11).VoluntarySeparation costs prior.val s := by
  have hq : 0 < prior.val := by norm_num [prior]
  have hq' : prior.val < 1 := by norm_num [prior]
  rw [(market 11).exists_separating_standard_iff costs hq hq',
    (market 11).exists_voluntary_separation_iff costs hq hq']
  norm_num [market, costs, Market.premium]

/-- At the critical prior of one half, pooling survives under acceptance at equality.
The strict inequality in the exit theorem matters even when both goods have gains. -/
theorem pooling_at_reservation :
    (market 8).priceAt (1 / 2) = (market 8).reserve high ∧
    (market 8).Clears ⟨1 / 2, by constructor <;> norm_num⟩ 8 := by
  have atReserve : (market 8).priceAt (1 / 2) = 8 := by norm_num [Market.priceAt, market]
  refine ⟨atReserve, ?_⟩
  have clears := (market 8).pooling_clears (q := ⟨1 / 2, by constructor <;> norm_num⟩)
    (by rw [atReserve]; exact le_rfl) (by rw [atReserve]; norm_num [market])
  simpa only [atReserve] using clears

/-- When low sellers require thirteen, the high-only bid of twelve clears
despite the pooled value of six falling below the high reservation of eight. -/
theorem high_only_clears_when_low_refuses :
    let M : Market := { market 8 with reserve := fun | low => 13 | high => 8 }
    M.priceAt prior.val < M.reserve high ∧ M.reserve high < M.value high ∧
      M.Clears prior 12 ∧ M.supply high 12 = 1 ∧ M.supply low 12 = 0 := by
  intro M
  have hh : M.supply high 12 = 1 := by norm_num [Market.supply, M]
  have hl : M.supply low 12 = 0 := by norm_num [Market.supply, M]
  refine ⟨by norm_num [Market.priceAt, M, market, prior], by norm_num [M, market],
    ⟨?_, ?_⟩, hh, hl⟩
  · rw [Market.BreakEvenBid, hh, hl]
    norm_num [Market.bid, Market.mass, Market.priceAt, prior, M, market]
  · intro r hr hm
    exact (M.bid_mem_Icc (M.supply_nonneg high r) (M.supply_nonneg low r) hm).2.trans hr.le

/-- At a high share of three quarters, four breaks even on low goods. An offer of
eight attracts both types, worth ten on average. The pooling bid of ten clears. -/
theorem profitable_overbid_at_low_price :
    let q : unitInterval := ⟨3 / 4, by constructor <;> norm_num⟩
    (market 8).BreakEvenBid q 4 ∧ ¬ (market 8).Clears q 4 ∧ (market 8).Clears q 10 := by
  intro q
  have pool : (market 8).priceAt q.val = 10 := by norm_num [Market.priceAt, market, q]
  refine ⟨?_, ?_, ?_⟩
  · norm_num [Market.BreakEvenBid, Market.supply, Market.bid, Market.priceAt, Market.mass, market, q]
  · intro h
    have noProfit := h.2 8 (by norm_num) (by norm_num [Market.mass, Market.supply, market, q])
    norm_num [Market.supply, Market.bid, Market.mass, Market.priceAt, market, q] at noProfit
  · rw [← pool]
    apply (market 8).pooling_clears <;> rw [pool] <;> norm_num [market]

/-- At effort three the high seller earns exactly its reservation of nine.
Entry at equality supports separation, while strict participation fails. -/
theorem weak_entry_at_reservation :
    (market 9).WeakParticipationSeparation costs prior.val 3 ∧
      ¬ (market 9).VoluntarySeparation costs prior.val 3 := by
  have hq : 0 < prior.val := by norm_num [prior]
  have hq' : prior.val < 1 := by norm_num [prior]
  rw [(market 9).weakParticipationSeparation_iff costs hq hq',
    (market 9).voluntarySeparation_iff costs hq hq']
  norm_num [Set.mem_Ioo, Market.premium, market, costs]

end Examples

end

end DDF.Economics.AdverseSelectionSignalingAndTrustMarkets
