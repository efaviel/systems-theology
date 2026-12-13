import DDF.Foundations.AgencyChoiceAndIncentives
import Mathlib.Data.Finset.Max
import Mathlib.Basic.NNReal.Basic
import Mathlib.Tactic.NormNum

/-!
# Incentives in single-item auctions

One indivisible item is assigned to one bidder. Values and sealed reports are
nonnegative reals. Utility is real, so a bidder can incur a loss. Both auctions
use the same allocation rule, which may resolve equal highest bids in any way.

The highest rival report is independent of a bidder's own report. At this
price the truthful bidder receives the positive part of the gains from trade.
Under first-price payment a winning underbid lets the bidder retain the discount.
-/

namespace DDF.Economics.MechanismDesignAndIncentiveCompatibility

noncomputable section

open scoped NNReal

variable {ι : Type*}

/-- A valuation profile or a submitted bid profile, indexed by bidder. -/
abbrev Profile (ι : Type*) := ι → ℝ≥0

/-- Direct sealed-bid mechanism. A single winner encodes feasibility. Payments
are transfers from bidders to the seller. -/
structure SingleItemAuction (ι : Type*) where
  winner : Profile ι → ι
  payment : Profile ι → ι → ℝ≥0

/-- Both pricing rules use a selector that awards the item to a highest bidder. -/
structure HighestBidRule (ι : Type*) where
  winner : Profile ι → ι
  highest : ∀ (b : Profile ι) (i : ι), b i ≤ b (winner b)

/-- Every nonempty finite bidder set supports a highest-bid allocation rule. -/
def highestBidRule [Fintype ι] [Nonempty ι] : HighestBidRule ι where
  winner b := (Finset.univ.exists_max_image b Finset.univ_nonempty).choose
  highest b i := (Finset.univ.exists_max_image b Finset.univ_nonempty).choose_spec.2
    i (Finset.mem_univ i)

variable [DecidableEq ι]

/-- The winner receives one unit and each other bidder receives zero. -/
def SingleItemAuction.allocation (A : SingleItemAuction ι) (b : Profile ι) (i : ι) : ℝ :=
  if A.winner b = i then 1 else 0

/-- Quasilinear utility at the bidder's private value, evaluated on submitted bids. -/
def SingleItemAuction.utility (A : SingleItemAuction ι) (i : ι) (v : ℝ≥0)
    (b : Profile ι) : ℝ :=
  A.allocation b i * (v : ℝ) - A.payment b i

/-- Only bidder `i` replaces a report. The coordinate `b i` is overwritten. -/
def SingleItemAuction.payoff (A : SingleItemAuction ι) (i : ι) (v : ℝ≥0)
    (report : ℝ≥0) (b : Profile ι) : ℝ :=
  A.utility i v (Function.update b i report)

/-- A report maximizes payoff for every fixed profile of opponents' reports. -/
def WeaklyDominant (A : SingleItemAuction ι) (i : ι) (v report : ℝ≥0) : Prop :=
  ∀ (b : Profile ι) (alternative : ℝ≥0), A.payoff i v alternative b ≤ A.payoff i v report b

/-- Dominant-strategy incentive compatibility at every possible private value. -/
def DSIC (A : SingleItemAuction ι) : Prop :=
  ∀ i v, WeaklyDominant A i v v

variable [Fintype ι]

/-- Highest bid among all other bidders. The empty supremum is zero. -/
def rivalMax (b : Profile ι) (i : ι) : ℝ≥0 :=
  (Finset.univ.erase i).sup b

theorem le_rivalMax (b : Profile ι) {i j : ι} (h : j ≠ i) : b j ≤ rivalMax b i :=
  Finset.le_sup (Finset.mem_erase.mpr ⟨h, Finset.mem_univ j⟩)

/-- Replacing one's own bid leaves the rival price unchanged. -/
@[simp] theorem rivalMax_update (b : Profile ι) (i : ι) (report : ℝ≥0) :
    rivalMax (Function.update b i report) i = rivalMax b i :=
  Finset.sup_congr rfl fun _ hj => Function.update_of_ne (Finset.mem_erase.mp hj).1 _ _

/-- If every rival bids the same amount, one rival suffices to set the price. -/
theorem rivalMax_const {i j : ι} (h : j ≠ i) (t : ℝ≥0) :
    rivalMax (fun _ : ι => t) i = t :=
  le_antisymm Finset.sup_const_le (le_rivalMax (fun _ => t) h)

variable (R : HighestBidRule ι)

theorem rivalMax_le_winner (b : Profile ι) (i : ι) :
    rivalMax b i ≤ b (R.winner b) :=
  Finset.sup_le fun j _ => R.highest b j

/-- When another bidder wins, that bidder realizes the highest rival report. -/
theorem rivalMax_eq_of_lost (b : Profile ι) {i : ι} (h : R.winner b ≠ i) :
    rivalMax b i = b (R.winner b) :=
  le_antisymm (rivalMax_le_winner R b i) (le_rivalMax b h)

/-- A winning report meets the rival price, including when a tie is won. -/
theorem threshold_of_won {b : Profile ι} {i : ι} {r : ℝ≥0}
    (h : R.winner (Function.update b i r) = i) : rivalMax b i ≤ r := by
  simpa [h] using rivalMax_le_winner R (Function.update b i r) i

theorem threshold_of_lost {b : Profile ι} {i : ι} {r : ℝ≥0}
    (h : R.winner (Function.update b i r) ≠ i) : r ≤ rivalMax b i := by
  have hr := R.highest (Function.update b i r) i
  rw [← rivalMax_eq_of_lost R _ h] at hr
  simpa using hr

theorem wins_above_threshold {b : Profile ι} {i : ι} {r : ℝ≥0}
    (h : rivalMax b i < r) : R.winner (Function.update b i r) = i := by
  by_contra lost
  exact h.not_ge (threshold_of_lost R lost)

theorem loses_below_threshold {b : Profile ι} {i : ι} {r : ℝ≥0}
    (h : r < rivalMax b i) : R.winner (Function.update b i r) ≠ i :=
  fun won => h.not_ge (threshold_of_won R won)

/-- The winner pays the highest rival report, and losing bidders pay zero. -/
def vickrey : SingleItemAuction ι where
  winner := R.winner
  payment b i := if R.winner b = i then rivalMax b i else 0

/-- Reported welfare of the other bidders if bidder `recipient` gets the item. -/
def othersWelfare (b : Profile ι) (i recipient : ι) : ℝ≥0 :=
  if recipient = i then 0 else b recipient

/-- Maximizing the welfare of the other bidders gives the rival price. Assigning
the item to `i` represents the zero-welfare option for the others. -/
theorem max_othersWelfare (b : Profile ι) (i : ι) :
    Finset.univ.sup (othersWelfare b i) = rivalMax b i := by
  apply le_antisymm
  · apply Finset.sup_le
    intro j _
    by_cases h : j = i
    · simp [othersWelfare, h]
    · simpa [othersWelfare, h] using le_rivalMax b h
  · apply Finset.sup_le
    intro j hj
    have h := (Finset.mem_erase.mp hj).1
    simpa [othersWelfare, h] using
      (Finset.le_sup (f := othersWelfare b i) (Finset.mem_univ j))

/-- The VCG (Clarke pivot) transfer is the welfare forgone by the others when
the item is assigned to the actual winner. This identity also covers losers. -/
theorem vickrey_payment_eq_pivot (b : Profile ι) (i : ι) :
    ((vickrey R).payment b i : ℝ) =
      (Finset.univ.sup (othersWelfare b i) : ℝ≥0) - (othersWelfare b i (R.winner b) : ℝ) := by
  rw [max_othersWelfare]
  by_cases h : R.winner b = i
  · simp [vickrey, othersWelfare, h]
  · simp [vickrey, othersWelfare, h, rivalMax_eq_of_lost R b h]

/-- Every report offers the bidder the same two possible payoffs. Only the
identity of the selected winner can change. -/
theorem vickrey_payoff (i : ι) (v r : ℝ≥0) (b : Profile ι) :
    (vickrey R).payoff i v r b =
      if R.winner (Function.update b i r) = i then (v : ℝ) - rivalMax b i else 0 := by
  by_cases h : R.winner (Function.update b i r) = i <;>
    simp [SingleItemAuction.payoff, SingleItemAuction.utility, SingleItemAuction.allocation,
      vickrey, h]

/-- Truth wins whenever gains from trade are positive. At a tie both possible
allocations yield zero surplus. -/
theorem vickrey_truthful_payoff (i : ι) (v : ℝ≥0) (b : Profile ι) :
    (vickrey R).payoff i v v b = max ((v : ℝ) - rivalMax b i) 0 := by
  rw [vickrey_payoff]
  split
  next h =>
    exact (max_eq_left (sub_nonneg.mpr (show (rivalMax b i : ℝ) ≤ v from
      threshold_of_won R h))).symm
  next h =>
    exact (max_eq_right (sub_nonpos.mpr (show (v : ℝ) ≤ rivalMax b i from
      threshold_of_lost R h))).symm

/-- Vickrey's truthful-bidding theorem. The comparison permits every
alternative report for each bidder, value and profile of opponent bids. -/
theorem vickrey_truthful_dominant (i : ι) (v : ℝ≥0) :
    WeaklyDominant (vickrey R) i v v := by
  intro b r
  rw [vickrey_truthful_payoff, vickrey_payoff]
  split
  · exact le_max_left _ _
  · exact le_max_right _ _

/-- Truthful reports implement the highest-value allocation in dominant
strategies and guarantee every bidder a nonnegative realized surplus. -/
theorem vickrey_implementation :
    DSIC (vickrey R) ∧ ∀ (v : Profile ι) (i : ι),
      v i ≤ v ((vickrey R).winner v) ∧ 0 ≤ (vickrey R).utility i (v i) v := by
  refine ⟨vickrey_truthful_dominant R, fun v i => ⟨R.highest v i, ?_⟩⟩
  have h := vickrey_truthful_payoff R i (v i) v
  simpa [SingleItemAuction.payoff] using (le_max_right _ _).trans h.ge

/-- Each false report has a strict witness when a rival exists. Choose a common
rival bid strictly between the value and the false report. -/
theorem vickrey_misreport_strict_loss {i j : ι} (other : j ≠ i) {v r : ℝ≥0} (hr : r ≠ v) :
    ∃ b : Profile ι, (vickrey R).payoff i v r b < (vickrey R).payoff i v v b := by
  rcases lt_or_gt_of_ne hr with under | over
  · obtain ⟨t, hrt, htv⟩ := exists_between under
    let b : Profile ι := fun _ => t
    have ht : rivalMax b i = t := rivalMax_const other t
    have lost := loses_below_threshold R (hrt.trans_eq ht.symm)
    have won := wins_above_threshold R (ht.trans_lt htv)
    refine ⟨b, ?_⟩
    rw [vickrey_payoff, vickrey_payoff, ite_eq_right lost, ite_eq_left won, ht]
    exact sub_pos.mpr htv
  · obtain ⟨t, hvt, htr⟩ := exists_between over
    let b : Profile ι := fun _ => t
    have ht : rivalMax b i = t := rivalMax_const other t
    have won := wins_above_threshold R (ht.trans_lt htr)
    have lost := loses_below_threshold R (hvt.trans_eq ht.symm)
    refine ⟨b, ?_⟩
    rw [vickrey_payoff, vickrey_payoff, ite_eq_left won, ite_eq_right lost, ht]
    exact sub_neg.mpr hvt

/-- With at least one rival, truth is the unique weakly dominant report. -/
theorem vickrey_dominant_iff_truth {i j : ι} (other : j ≠ i) (v r : ℝ≥0) :
    WeaklyDominant (vickrey R) i v r ↔ r = v := by
  constructor
  · intro best
    by_contra hr
    obtain ⟨b, loss⟩ := vickrey_misreport_strict_loss R other hr
    exact loss.not_ge (best b v)
  · intro truthful
    subst r
    exact vickrey_truthful_dominant R i v

section
omit [Fintype ι]

/-- The allocation rule is shared with Vickrey. The winner pays their own bid. -/
def firstPrice : SingleItemAuction ι where
  winner := R.winner
  payment b i := if R.winner b = i then b i else 0

theorem firstPrice_payoff (i : ι) (v r : ℝ≥0) (b : Profile ι) :
    (firstPrice R).payoff i v r b =
      if R.winner (Function.update b i r) = i then (v : ℝ) - r else 0 := by
  by_cases h : R.winner (Function.update b i r) = i <;>
    simp [SingleItemAuction.payoff, SingleItemAuction.utility, SingleItemAuction.allocation,
      firstPrice, h]

theorem firstPrice_truthful_payoff (i : ι) (v : ℝ≥0) (b : Profile ι) :
    (firstPrice R).payoff i v v b = 0 := by
  simp [firstPrice_payoff]

/-- A deviation strictly improves on truth exactly when it wins at a discount. -/
theorem firstPrice_gain_iff (i : ι) (v r : ℝ≥0) (b : Profile ι) :
    (firstPrice R).payoff i v v b < (firstPrice R).payoff i v r b ↔
      R.winner (Function.update b i r) = i ∧ r < v := by
  rw [firstPrice_truthful_payoff, firstPrice_payoff]
  by_cases h : R.winner (Function.update b i r) = i <;> simp [h, sub_pos]

/-- A fixed underbid weakly improves on truth against every opponent profile. -/
theorem firstPrice_underbid_weakly_improves (i : ι) {v r : ℝ≥0} (hr : r ≤ v) (b : Profile ι) :
    (firstPrice R).payoff i v v b ≤ (firstPrice R).payoff i v r b := by
  rw [firstPrice_truthful_payoff, firstPrice_payoff]
  split
  · exact sub_nonneg.mpr hr
  · rfl

end

/-- Whenever the rival price is below value, an intermediate bid wins and
strictly improves on the truthful payoff, regardless of tie resolution. -/
theorem firstPrice_profitable_underbid (i : ι) (v : ℝ≥0) (b : Profile ι)
    (h : rivalMax b i < v) :
    ∃ r, rivalMax b i < r ∧ r < v ∧
      (firstPrice R).payoff i v v b < (firstPrice R).payoff i v r b := by
  obtain ⟨r, htr, hrv⟩ := exists_between h
  exact ⟨r, htr, hrv, (firstPrice_gain_iff R i v r b).2 ⟨wins_above_threshold R htr, hrv⟩⟩

/-- Every positive type can profit against zero rival bids. For a zero type,
no winning price yields a positive surplus. -/
theorem firstPrice_truthful_dominant_iff (i : ι) (v : ℝ≥0) :
    WeaklyDominant (firstPrice R) i v v ↔ v = 0 := by
  constructor
  · intro best
    by_contra hv
    let b : Profile ι := fun _ => 0
    have hz : rivalMax b i ≤ 0 := Finset.sup_const_le
    obtain ⟨r, _, _, gain⟩ := firstPrice_profitable_underbid R i v b
      (hz.trans_lt (pos_iff_ne_zero.mpr hv))
    exact gain.not_ge (best b r)
  · rintro rfl b r
    apply le_of_not_gt
    intro gain
    exact (not_lt_of_ge zero_le) ((firstPrice_gain_iff R i 0 r b).1 gain).2

/-- The positive type with value one already refutes first-price DSIC. -/
theorem firstPrice_not_dsic (i : ι) : ¬ DSIC (firstPrice R) :=
  fun dsic => one_ne_zero ((firstPrice_truthful_dominant_iff R i 1).1 (dsic i 1))

/-- With a rival, any two reports tie at zero against a sufficiently high rival
bid. In particular no underbid can improve strictly on truth at every profile. -/
theorem firstPrice_joint_loss {i j : ι} (other : j ≠ i) (v r s : ℝ≥0) :
    ∃ b : Profile ι, (firstPrice R).payoff i v r b = 0 ∧
      (firstPrice R).payoff i v s b = 0 := by
  let b : Profile ι := fun _ => max r s + 1
  have ht : rivalMax b i = max r s + 1 := rivalMax_const other _
  have high : max r s < rivalMax b i := ht ▸ lt_add_of_pos_right _ zero_lt_one
  have hr := loses_below_threshold R ((le_max_left r s).trans_lt high)
  have hs := loses_below_threshold R ((le_max_right r s).trans_lt high)
  exact ⟨b, by rw [firstPrice_payoff, ite_eq_right hr],
    by rw [firstPrice_payoff, ite_eq_right hs]⟩

/-- No first-price report strictly beats every alternative at every profile. -/
theorem firstPrice_no_strictly_dominant_report {i j : ι} (other : j ≠ i) (v r : ℝ≥0) :
    ¬ DDF.Foundations.AgencyChoiceAndIncentives.StrictDominance
      ((firstPrice R).payoff i v) r := by
  obtain ⟨b, hr, hs⟩ := firstPrice_joint_loss R other v r (r + 1)
  intro best
  have strict := best b (r + 1) (ne_of_gt (lt_add_of_pos_right _ zero_lt_one))
  rw [hr, hs] at strict
  exact (lt_irrefl _) strict

/-- A concrete auction on two bidders. In a tie the item goes to `false`. -/
def twoBidderRule : HighestBidRule Bool where
  winner b := if b true ≤ b false then false else true
  highest b i := by
    by_cases h : b true ≤ b false
    · cases i <;> simp [h]
    · cases i <;> simp [h, le_of_not_ge h]

/-- At value ten against a bid of four, bids ten and seven win in both
auctions. The bidder keeps six under Vickrey and gains three by shading
under first price. -/
theorem two_bidder_payment_comparison :
    let b : Profile Bool := fun _ => 4
    (vickrey twoBidderRule).payoff false 10 10 b = 6 ∧
    (vickrey twoBidderRule).payoff false 10 7 b = 6 ∧
    (firstPrice twoBidderRule).payoff false 10 10 b = 0 ∧
    (firstPrice twoBidderRule).payoff false 10 7 b = 3 := by
  dsimp only
  have ht := rivalMax_const (i := false) (j := true) (by decide) 4
  have win (r : ℝ≥0) (hr : 4 < r) :=
    wins_above_threshold twoBidderRule (ht.trans_lt hr)
  norm_num [vickrey_payoff, firstPrice_payoff, ht, win 10 (by norm_num), win 7 (by norm_num)]

end

end DDF.Economics.MechanismDesignAndIncentiveCompatibility
