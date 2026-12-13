import DDF.Foundations.ResourceAllocationAndFairness
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
# Income transfers and individual poverty floors

Each member of a finite population has equal weight. A progressive transfer moves
income between two members while preserving their strict income order. The change
in quadratic dispersion has a closed form, independent of the center. Pairwise
absolute differences and the harmonic mean give two relative inequality indices.

Reform losses and compensation are recorded separately for each household. Poverty
shortfalls are measured in income units and may use a different floor for each member.
-/

namespace DDF.Economics.InequalityGiniAtkinsonAndPovertyFloors

open scoped BigOperators
open DDF.Foundations.ResourceAllocationAndFairness (FloorOn)

noncomputable section

variable {ι : Type*}

/-- Credit the poorer household and debit the richer household by the same amount.
The transfer results below establish distinctness from the income gap. -/
def transfer [DecidableEq ι] (x : ι → ℝ) (low high : ι) (δ : ℝ) (i : ι) : ℝ :=
  if i = low then x i + δ else if i = high then x i - δ else x i

/-- The strict half-gap bound keeps the recipient poorer than the donor. -/
structure Progressive (x : ι → ℝ) (low high : ι) (δ : ℝ) : Prop where
  positive : 0 < δ
  below_half : δ < (x high - x low) / 2

namespace Progressive

variable {x : ι → ℝ} {low high : ι} {δ : ℝ}

theorem distinct (h : Progressive x low high δ) : low ≠ high := by
  rintro rfl
  linarith [h.positive, h.below_half]

theorem ordered (h : Progressive x low high δ) : x low + δ < x high - δ := by
  linarith [h.below_half]

theorem preserves_positive [DecidableEq ι] (h : Progressive x low high δ)
    (hx : ∀ i, 0 < x i) : ∀ i, 0 < transfer x low high δ i := by
  intro i
  by_cases hl : i = low
  · subst i
    simpa [transfer] using add_pos (hx low) h.positive
  by_cases hh : i = high
  · subst i
    simpa [transfer, hl] using (add_pos (hx low) h.positive).trans h.ordered
  · simpa [transfer, hl, hh] using hx i

end Progressive

section Population

variable [Fintype ι]

def totalIncome (x : ι → ℝ) : ℝ := ∑ i, x i

def meanIncome (x : ι → ℝ) : ℝ := totalIncome x / Fintype.card ι

/-- Sum of squared deviations about a specified center, in squared income units. -/
def dispersion (x : ι → ℝ) (center : ℝ) : ℝ := ∑ i, (x i - center) ^ 2

def variance (x : ι → ℝ) : ℝ := dispersion x (meanIncome x) / Fintype.card ι

/-- Anonymity of centered dispersion under relabeling, including at the new mean. -/
theorem dispersion_relabel (x : ι → ℝ) (e : Equiv.Perm ι) :
    dispersion (x ∘ e) (meanIncome (x ∘ e)) = dispersion x (meanIncome x) := by
  have hm : meanIncome (x ∘ e) = meanIncome x := by
    unfold meanIncome totalIncome
    rw [show (∑ i, (x ∘ e) i) = ∑ i, x i from Equiv.sum_comp e x]
  rw [hm]
  exact Equiv.sum_comp e (fun i ↦ (x i - meanIncome x) ^ 2)

/-- Squared deviations vanish in aggregate precisely at a constant income profile. -/
theorem dispersion_eq_zero_iff (x : ι → ℝ) (center : ℝ) :
    dispersion x center = 0 ↔ ∀ i, x i = center := by
  unfold dispersion
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ sq_nonneg (x i - center))]
  simp [sub_eq_zero]

variable [DecidableEq ι]

/-- For any individual score, only the recipient and donor contribute to the change
in its population sum. The score can be nonlinear. -/
theorem sum_transfer_change (x : ι → ℝ) {low high : ι} (hne : low ≠ high)
    (δ : ℝ) (f : ℝ → ℝ) :
    (∑ i, f (transfer x low high δ i)) - (∑ i, f (x i)) =
      (f (x low + δ) - f (x low)) + (f (x high - δ) - f (x high)) := by
  rw [← Finset.sum_sub_distrib]
  calc
    _ = ∑ i : ι, ((if i = low then f (x low + δ) - f (x low) else 0) +
        (if i = high then f (x high - δ) - f (x high) else 0)) := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases hl : i = low
      · subst i
        simp [transfer, hne]
      · by_cases hh : i = high
        · subst i
          simp [transfer, hl]
        · simp [transfer, hl, hh]
    _ = _ := by simp [Finset.sum_add_distrib]

theorem totalIncome_transfer (x : ι → ℝ) {low high : ι} (hne : low ≠ high) (δ : ℝ) :
    totalIncome (transfer x low high δ) = totalIncome x := by
  unfold totalIncome
  have h := sum_transfer_change x hne δ id
  dsimp only [id] at h
  linarith

theorem meanIncome_transfer (x : ι → ℝ) {low high : ι} (hne : low ≠ high) (δ : ℝ) :
    meanIncome (transfer x low high δ) = meanIncome x := by
  rw [meanIncome, totalIncome_transfer x hne, meanIncome]

/-- Exact reduction, also valid for signed transfers and arbitrary centers. -/
theorem dispersion_drop (x : ι → ℝ) {low high : ι} (hne : low ≠ high) (δ center : ℝ) :
    dispersion x center - dispersion (transfer x low high δ) center =
      2 * δ * (x high - x low - δ) := by
  unfold dispersion
  linear_combination -(sum_transfer_change x hne δ (fun t ↦ (t - center) ^ 2))

/-- The transfer principle for both unnormalized dispersion and population variance.
Each profile is centered at its own arithmetic mean. -/
theorem pigouDalton (x : ι → ℝ) {low high : ι} {δ : ℝ} (h : Progressive x low high δ) :
    let y := transfer x low high δ
    totalIncome y = totalIncome x ∧ y low < y high ∧
      dispersion y (meanIncome y) < dispersion x (meanIncome x) ∧ variance y < variance x := by
  dsimp only
  have hgap : 0 < x high - x low - δ := by linarith [h.positive, h.ordered]
  have hd : dispersion (transfer x low high δ) (meanIncome x) < dispersion x (meanIncome x) := by
    apply sub_pos.mp
    rw [dispersion_drop x h.distinct]
    exact mul_pos (mul_pos (by norm_num) h.positive) hgap
  have hc : (0 : ℝ) < Fintype.card ι := by
    exact_mod_cast Fintype.card_pos_iff.mpr ⟨low⟩
  refine ⟨totalIncome_transfer x h.distinct δ, ?_, ?_, ?_⟩
  · simpa [transfer, h.distinct.symm] using h.ordered
  · rwa [meanIncome_transfer x h.distinct]
  · simpa only [variance, meanIncome_transfer x h.distinct] using div_lt_div_of_pos_right hd hc

/-- The richer of two households with incomes 2 and 8 transfers one unit to the poorer. -/
theorem twoHousehold_transfer :
    let x : Fin 2 → ℝ := ![2, 8]
    let y := transfer x 0 1 1
    Progressive x 0 1 1 ∧ meanIncome y = 5 ∧ variance x = 9 ∧ variance y = 4 := by
  dsimp only
  refine ⟨⟨by norm_num, by norm_num⟩, ?_⟩
  norm_num [variance, dispersion, meanIncome, totalIncome, transfer, Fin.sum_univ_succ]

end Population

section RelativeIndices

variable [Fintype ι]

/-- Sum of absolute income distances from one reference income. -/
def distanceSum (x : ι → ℝ) (z : ℝ) : ℝ := ∑ i, |z - x i|

/-- Ordered-pair Gini coefficient for an equal-weight population with positive total. -/
def gini (x : ι → ℝ) : ℝ :=
  (∑ i, distanceSum x (x i)) / (2 * Fintype.card ι * totalIncome x)

/-- At inequality aversion two, equally distributed equivalent income is the
harmonic mean. The economic domain of this index is strictly positive incomes. -/
def atkinsonTwo (x : ι → ℝ) : ℝ :=
  1 - ((Fintype.card ι : ℝ) / (∑ i, 1 / x i)) / meanIncome x

/-- Changing the income unit leaves the relative Gini coefficient unchanged. -/
theorem gini_scale (x : ι → ℝ) {c : ℝ} (hc : 0 < c) :
    gini (fun i ↦ c * x i) = gini x := by
  have hrow (i : ι) : distanceSum (fun j ↦ c * x j) (c * x i) = c * distanceSum x (x i) := by
    simp only [distanceSum, ← mul_sub, abs_mul, abs_of_pos hc, Finset.mul_sum]
  simp only [gini, hrow, totalIncome, ← Finset.mul_sum]
  rw [← mul_left_comm c]
  exact mul_div_mul_left _ _ hc.ne'

private theorem pair_distance_le (a b δ z : ℝ) (hd : 0 ≤ δ) (ho : a + δ ≤ b - δ) :
    |z - (a + δ)| + |z - (b - δ)| ≤ |z - a| + |z - b| := by
  rcases le_total z (a + δ) with hz | hz
  · rw [abs_of_nonpos (sub_nonpos.mpr hz), abs_of_nonpos (sub_nonpos.mpr (hz.trans ho))]
    linarith [neg_le_abs (z - a), neg_le_abs (z - b)]
  rcases le_total z (b - δ) with hz' | hz'
  · rw [abs_of_nonneg (sub_nonneg.mpr hz), abs_of_nonpos (sub_nonpos.mpr hz')]
    linarith [le_abs_self (z - a), neg_le_abs (z - b)]
  · rw [abs_of_nonneg (sub_nonneg.mpr hz), abs_of_nonneg (sub_nonneg.mpr hz')]
    linarith [le_abs_self (z - a), le_abs_self (z - b)]

variable [DecidableEq ι]

private theorem distanceSum_transfer_le (x : ι → ℝ) {low high : ι} {δ : ℝ}
    (h : Progressive x low high δ) (z : ℝ) :
    distanceSum (transfer x low high δ) z ≤ distanceSum x z := by
  unfold distanceSum
  have he := sum_transfer_change x h.distinct δ (fun t ↦ |z - t|)
  linarith only [he, pair_distance_le (x low) (x high) δ z h.positive.le h.ordered.le]

omit [DecidableEq ι] in
private theorem distanceSum_comm (x y : ι → ℝ) :
    (∑ i, distanceSum x (y i)) = ∑ j, distanceSum y (x j) := by
  unfold distanceSum
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ abs_sub_comm _ _

/-- Moving the endpoints inward weakly reduces distances from every fixed income.
At the recipient's new income the distance sum falls strictly. Summing both
arguments of the symmetric distance gives strict Gini improvement. -/
theorem gini_transfer_lt (x : ι → ℝ) {low high : ι} {δ : ℝ}
    (h : Progressive x low high δ) (ht : 0 < totalIncome x) :
    gini (transfer x low high δ) < gini x := by
  let y := transfer x low high δ
  have hrow (z : ℝ) : distanceSum y z ≤ distanceSum x z := distanceSum_transfer_le x h z
  have hstrict : distanceSum y (y low) < distanceSum x (y low) := by
    have he := sum_transfer_change x h.distinct δ (fun t ↦ |(x low + δ) - t|)
    rw [show y low = x low + δ by simp [y, transfer]]
    unfold distanceSum
    rw [sub_self, abs_zero, add_sub_cancel_left, abs_of_pos h.positive,
      abs_of_neg (sub_neg.mpr h.ordered),
      abs_of_neg (by linarith [h.ordered, h.positive] : x low + δ - x high < 0)] at he
    dsimp only [y]
    linarith [h.positive]
  have hnum : (∑ i, distanceSum y (y i)) < ∑ i, distanceSum x (x i) := calc
    _ < ∑ i, distanceSum x (y i) :=
      Finset.sum_lt_sum (fun i _ ↦ hrow (y i)) ⟨low, Finset.mem_univ _, hstrict⟩
    _ = ∑ j, distanceSum y (x j) := distanceSum_comm x y
    _ ≤ _ := Finset.sum_le_sum fun j _ ↦ hrow (x j)
  have hc : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos_iff.mpr ⟨low⟩
  unfold gini
  rw [totalIncome_transfer x h.distinct]
  exact div_lt_div_of_pos_right hnum (mul_pos (mul_pos (by norm_num) hc) ht)

private theorem reciprocal_pair_lt {a b δ : ℝ} (ha : 0 < a) (hd : 0 < δ) (ho : a + δ < b - δ) :
    1 / (a + δ) + 1 / (b - δ) < 1 / a + 1 / b := by
  have hl := add_pos ha hd
  have hr := hl.trans ho
  have hb : 0 < b := by linarith
  have hprod : a * b < (a + δ) * (b - δ) := by
    have hgap : 0 < b - a - δ := by linarith
    nlinarith only [mul_pos hd hgap]
  calc
    _ = (a + b) / ((a + δ) * (b - δ)) := by field_simp; ring
    _ < (a + b) / (a * b) := div_lt_div_of_pos_left (add_pos ha hb) (mul_pos ha hb) hprod
    _ = _ := by field_simp; ring

/-- The transfer raises harmonic mean income at fixed arithmetic mean, strictly
reducing the Atkinson index at aversion two. -/
theorem atkinsonTwo_transfer_lt (x : ι → ℝ) {low high : ι} {δ : ℝ}
    (h : Progressive x low high δ) (hx : ∀ i, 0 < x i) :
    atkinsonTwo (transfer x low high δ) < atkinsonTwo x := by
  let y := transfer x low high δ
  let : Nonempty ι := ⟨low⟩
  have hc : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hm : 0 < meanIncome x :=
    div_pos (Finset.sum_pos (fun i _ ↦ hx i) Finset.univ_nonempty) hc
  have hy : 0 < ∑ i, 1 / y i :=
    Finset.sum_pos (fun i _ ↦ one_div_pos.mpr (h.preserves_positive hx i)) Finset.univ_nonempty
  have hsum : (∑ i, 1 / y i) < ∑ i, 1 / x i := by
    have he := sum_transfer_change x h.distinct δ (fun t ↦ 1 / t)
    dsimp only [y]
    linarith only [he, reciprocal_pair_lt (hx low) h.positive h.ordered]
  unfold atkinsonTwo
  rw [meanIncome_transfer x h.distinct]
  exact sub_lt_sub_left (div_lt_div_of_pos_right (div_lt_div_of_pos_left hc hy hsum) hm) 1

end RelativeIndices

section Poverty

/-- Disposable income after withdrawal of the subsidy and payment of compensation. -/
def afterReform (income loss pay : ι → ℝ) (i : ι) : ℝ := income i - loss i + pay i

/-- The least nonnegative addition that brings one income up to its floor. -/
def shortfall (floor income : ℝ) : ℝ := max (floor - income) 0

/-- Sum the positive parts of the deficits relative to each household's own threshold. -/
def povertyGap (s : Finset ι) (floor income : ι → ℝ) : ℝ :=
  ∑ i ∈ s, shortfall (floor i) (income i)

/-- A nonnegative payment meets the floor exactly when it covers the shortfall. -/
theorem shortfall_le_iff {floor income payment : ℝ} :
    shortfall floor income ≤ payment ↔ floor ≤ income + payment ∧ 0 ≤ payment := by
  rw [shortfall, max_le_iff]
  constructor <;> rintro ⟨hf, hp⟩ <;> exact ⟨by linarith, hp⟩

/-- Surpluses elsewhere cannot cancel an individual shortfall. -/
theorem povertyGap_pos_iff (s : Finset ι) (floor income : ι → ℝ) :
    0 < povertyGap s floor income ↔ ∃ i ∈ s, income i < floor i := by
  unfold povertyGap shortfall
  rw [Finset.sum_pos_iff_of_nonneg (fun i _ ↦ le_max_right (floor i - income i) 0)]
  simp [lt_max_iff, sub_pos]

/-- A zero gap for a common threshold certifies the allocation floor for every member. -/
theorem povertyGap_zero_iff_floorOn (s : Finset ι) (floor : ℝ) (income : ι → ℝ) :
    povertyGap s (fun _ ↦ floor) income = 0 ↔ FloorOn s floor income := by
  unfold povertyGap FloorOn DDF.Foundations.OrderAndLattices.FloorOn shortfall
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ le_max_right (floor - income i) 0)]
  simp

/-- Initial income above the floor cushions exactly that much uncompensated loss. -/
theorem floorOn_afterReform_iff (s : Finset ι) (floor : ℝ) (income loss pay : ι → ℝ) :
    FloorOn s floor (afterReform income loss pay) ↔
      ∀ i ∈ s, loss i - pay i ≤ income i - floor := by
  unfold FloorOn afterReform
  constructor <;> intro h i hi <;> linarith [h i hi]

/-- The least budget protecting all household-specific floors is the sum of their
shortfalls after losses. Paying precisely those shortfalls attains the bound. -/
theorem floor_protection_budget_iff (s : Finset ι) (floor income loss : ι → ℝ) (budget : ℝ) :
    (∃ pay : ι → ℝ, FloorOn s 0 pay ∧
      (∀ i ∈ s, floor i ≤ afterReform income loss pay i) ∧ (∑ i ∈ s, pay i) ≤ budget) ↔
      povertyGap s floor (fun i ↦ income i - loss i) ≤ budget := by
  constructor
  · rintro ⟨pay, hn, hf, hb⟩
    exact (Finset.sum_le_sum fun i hi ↦ (shortfall_le_iff.mpr ⟨hf i hi, hn i hi⟩)).trans hb
  · intro hb
    let pay i := shortfall (floor i) (income i - loss i)
    have hpay (i : ι) : floor i ≤ afterReform income loss pay i ∧ 0 ≤ pay i :=
      shortfall_le_iff.mp (le_refl (pay i))
    exact ⟨pay, fun i _ ↦ (hpay i).2, fun i _ ↦ (hpay i).1, hb⟩

end Poverty

/-- A bottom quintile has exactly a fifth of the population, with each member earning
at most as much as any outsider. Ties at the boundary are permitted. -/
def IsPoorestQuintile [Fintype ι] (s : Finset ι) (income : ι → ℝ) : Prop :=
  s.Nonempty ∧ 5 * s.card = Fintype.card ι ∧ ∀ i ∈ s, ∀ j ∉ s, income i ≤ income j

namespace ReformExample

/-- The two lowest earners in a population of ten equally weighted households. -/
def cohort : Finset (Fin 10) := {0, 1}

def income (i : Fin 10) : ℝ := if i = 0 then 10 else if i = 1 then 11 else 30

def loss (i : Fin 10) : ℝ := if i = 0 then 4 else if i = 1 then 2 else 0

/-- All surplus is paid to the second household. The first receives one unit. -/
def payment (surplus : ℝ) (i : Fin 10) : ℝ :=
  if i = 0 then 1 else if i = 1 then 5 + surplus else 0

theorem cohort_poorest : IsPoorestQuintile cohort income := by
  refine ⟨⟨0, by simp [cohort]⟩, by norm_num [cohort], ?_⟩
  intro i hi j hj
  have hout : j ≠ 0 ∧ j ≠ 1 := by simpa [cohort, not_or] using hj
  have hin : i = 0 ∨ i = 1 := by simpa [cohort] using hi
  obtain rfl | rfl := hin <;> norm_num [income, hout.1, hout.2]

/-- Every member of the population initially meets the poverty floor of ten. -/
theorem initial_floor : FloorOn Finset.univ 10 income := by
  intro i _
  unfold income
  split_ifs <;> norm_num

/-- Any prescribed positive aggregate surplus coexists with a three-unit shortfall
at the first household. Both ledgers have nonnegative entries. -/
theorem compensation_gap (surplus : ℝ) (hs : 0 < surplus) :
    let pay := payment surplus
    let post := afterReform income loss pay
    IsPoorestQuintile cohort income ∧
      (∀ i, 0 ≤ loss i ∧ 0 ≤ pay i) ∧
      (∑ i ∈ cohort, loss i) < (∑ i ∈ cohort, pay i) ∧
      (∑ i ∈ cohort, pay i) - (∑ i ∈ cohort, loss i) = surplus ∧
      (∃ k ∈ cohort, pay k < loss k ∧ post k < income k ∧ post k < 10) ∧
      ¬ FloorOn cohort 10 post ∧ povertyGap cohort (fun _ ↦ 10) post = 3 := by
  dsimp only
  have ht : (∑ i ∈ cohort, payment surplus i) = 6 + surplus := by
    norm_num [cohort, payment]
    ring
  have hl : (∑ i ∈ cohort, loss i) = 6 := by norm_num [cohort, loss]
  have hzero : afterReform income loss (payment surplus) 0 = 7 := by
    norm_num [afterReform, income, loss, payment]
  have hone : 10 ≤ afterReform income loss (payment surplus) 1 := by
    norm_num [afterReform, income, loss, payment]
    linarith
  refine ⟨cohort_poorest, ?_, by linarith, by linarith, ?_, ?_, ?_⟩
  · intro i
    unfold loss payment
    split_ifs <;> constructor <;> linarith
  · exact ⟨0, by simp [cohort], by norm_num [payment, loss], by norm_num [hzero, income],
      by norm_num [hzero]⟩
  · intro hf
    have h := hf 0 (by simp [cohort])
    linarith
  · norm_num [povertyGap, cohort, hzero, shortfall, max_eq_right (sub_nonpos.mpr hone)]

/-- Reassigning three units from the second household to the first uses precisely
the same quintile budget and restores the floor across the population. -/
theorem same_budget_protects (surplus : ℝ) (hs : 0 ≤ surplus) :
    ∃ pay : Fin 10 → ℝ, (∀ i, loss i ≤ pay i) ∧
      (∑ i ∈ cohort, pay i) = (∑ i ∈ cohort, payment surplus i) ∧
      FloorOn Finset.univ 10 (afterReform income loss pay) := by
  let pay (i : Fin 10) := if i = 1 then 2 + surplus else loss i
  have hcover (i : Fin 10) : loss i ≤ pay i := by
    by_cases h : i = 1
    · subst i
      norm_num [pay, loss]
      linarith
    · simp [pay, h]
  refine ⟨pay, hcover, ?_, ?_⟩
  · norm_num [pay, cohort, loss, payment]
    ring
  · intro i hi
    unfold afterReform
    linarith [initial_floor i hi, hcover i]

/-- With eight units of compensation for six units of lost subsidies, quintile
income rises from 21 to 23 while the group's total poverty gap rises from zero to three. -/
theorem income_gain_with_deeper_poverty :
    let post := afterReform income loss (payment 2)
    ((∑ i ∈ cohort, loss i), (∑ i ∈ cohort, payment 2 i)) = (6, 8) ∧
      ((∑ i ∈ cohort, income i), (∑ i ∈ cohort, post i)) = (21, 23) ∧
      (povertyGap cohort (fun _ ↦ 10) income, povertyGap cohort (fun _ ↦ 10) post) = (0, 3) := by
  norm_num [povertyGap, shortfall, cohort, afterReform, payment, loss, income]

/-- After losses the two members have six and nine units. Five units of correctly
allocated compensation are necessary and sufficient to guarantee both floors. -/
theorem exact_protection_budget (budget : ℝ) :
    (∃ pay : Fin 10 → ℝ, FloorOn cohort 0 pay ∧
      (∀ i ∈ cohort, 10 ≤ afterReform income loss pay i) ∧ (∑ i ∈ cohort, pay i) ≤ budget) ↔
      5 ≤ budget := by
  rw [floor_protection_budget_iff cohort (fun _ ↦ 10) income loss budget]
  norm_num [povertyGap, shortfall, cohort, income, loss]

end ReformExample

end

end DDF.Economics.InequalityGiniAtkinsonAndPovertyFloors
