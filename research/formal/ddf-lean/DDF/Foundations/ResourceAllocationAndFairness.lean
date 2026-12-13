import DDF.Foundations.OrderAndLattices
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Resource allocation and fairness

Finite additive budgets, losses between entitlement and receipt, and the effect of
selective recruitment on population rates and enrollee means. All costs in one budget
share a unit and a time horizon. Population comparisons use the same eligible cohort.
-/

namespace DDF.Foundations.ResourceAllocationAndFairness

open scoped BigOperators

variable {ι K : Type*}

/-- Every member of the cohort receives at least the given floor. -/
abbrev FloorOn [LE K] (s : Finset ι) (floor : K) (amount : ι → K) : Prop :=
  DDF.Foundations.OrderAndLattices.FloorOn s floor amount

section Budget

variable [AddCommMonoid K]

/-- Signed net accounting allows a credit on one task to offset a debit on another. -/
def NetBudgetFeasible [LE K] (s : Finset ι) (obligation friction : ι → K) (budget : K) : Prop :=
  ∃ spend : ι → K, (∀ i ∈ s, obligation i + friction i ≤ spend i) ∧
    ∑ i ∈ s, spend i ≤ budget

/-- The componentwise minimum is attainable in the additive budget model. -/
theorem netBudgetFeasible_iff [PartialOrder K] [IsOrderedAddMonoid K]
    (s : Finset ι) (obligation friction : ι → K) (budget : K) :
    NetBudgetFeasible s obligation friction budget ↔
      (∑ i ∈ s, obligation i) + (∑ i ∈ s, friction i) ≤ budget := by
  rw [← Finset.sum_add_distrib]
  constructor
  · rintro ⟨spend, hmin, hbudget⟩
    exact (Finset.sum_le_sum hmin).trans hbudget
  · exact fun h ↦ ⟨_, fun _ _ ↦ le_rfl, h⟩

/-- A spending plan pays nonnegative claims and costs from a single budget. -/
def BudgetFeasible [LE K] (s : Finset ι) (obligation friction : ι → K) (budget : K) : Prop :=
  FloorOn s 0 obligation ∧ FloorOn s 0 friction ∧
    ∃ spend : ι → K, FloorOn s 0 spend ∧
      (∀ i ∈ s, obligation i + friction i ≤ spend i) ∧ ∑ i ∈ s, spend i ≤ budget

/-- At the exact minimum the plan pays each task its claim plus its cost. -/
theorem budgetFeasible_iff [PartialOrder K] [IsOrderedAddMonoid K]
    (s : Finset ι) (obligation friction : ι → K) (budget : K) :
    BudgetFeasible s obligation friction budget ↔
      FloorOn s 0 obligation ∧ FloorOn s 0 friction ∧
      (∑ i ∈ s, obligation i) + (∑ i ∈ s, friction i) ≤ budget := by
  constructor
  · rintro ⟨ho, hf, spend, _, hmin, hbudget⟩
    exact ⟨ho, hf, (netBudgetFeasible_iff ..).mp ⟨spend, hmin, hbudget⟩⟩
  · rintro ⟨ho, hf, hbudget⟩
    exact ⟨ho, hf, fun i ↦ obligation i + friction i, fun i hi ↦ add_nonneg (ho i hi) (hf i hi),
      fun _ _ ↦ le_rfl, by rwa [Finset.sum_add_distrib]⟩

theorem budgetFeasible_at_minimum [PartialOrder K] [IsOrderedAddMonoid K]
    {s : Finset ι} {obligation friction : ι → K} (ho : FloorOn s 0 obligation)
    (hf : FloorOn s 0 friction) :
    BudgetFeasible s obligation friction ((∑ i ∈ s, obligation i) + ∑ i ∈ s, friction i) :=
  (budgetFeasible_iff ..).2 ⟨ho, hf, le_rfl⟩

/-- A plan within an insufficient budget must miss at least one task's minimum. -/
theorem exists_underfunded_of_budget_lt [LinearOrder K]
    [IsOrderedAddMonoid K] (s : Finset ι) (obligation friction spend : ι → K) {budget : K}
    (hcost : budget < (∑ i ∈ s, obligation i) + ∑ i ∈ s, friction i)
    (hbudget : ∑ i ∈ s, spend i ≤ budget) :
    ∃ i ∈ s, spend i < obligation i + friction i := by
  by_contra! h
  exact hcost.not_ge ((netBudgetFeasible_iff s obligation friction budget).mp ⟨spend, h, hbudget⟩)

end Budget

/-- Even if some tasks receive more than their minima, the sum of individual unmet amounts
is at least the excess of the aggregate minimum over the available budget. -/
theorem deficit_le_sum_unmet [AddCommGroup K] [LinearOrder K] [IsOrderedAddMonoid K]
    (s : Finset ι) (obligation friction spend : ι → K) {budget : K}
    (hbudget : ∑ i ∈ s, spend i ≤ budget) :
    (∑ i ∈ s, obligation i) + (∑ i ∈ s, friction i) - budget ≤
      ∑ i ∈ s, max (obligation i + friction i - spend i) 0 := by
  calc
    _ ≤ (∑ i ∈ s, obligation i) + (∑ i ∈ s, friction i) - ∑ i ∈ s, spend i :=
      sub_le_sub_left hbudget _
    _ = ∑ i ∈ s, (obligation i + friction i - spend i) := by
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
    _ ≤ _ := Finset.sum_le_sum fun i _ ↦ le_max_left _ _

/-- Equal claims with zero friction have a sharp threshold for supplemental funding. -/
theorem uniformClaims_feasible_iff [AddCommGroup K] [LinearOrder K] [IsOrderedAddMonoid K]
    (s : Finset ι) (claim reserve extra : K) (hc : 0 ≤ claim) :
    BudgetFeasible s (fun _ ↦ claim) (fun _ ↦ 0) (reserve + extra) ↔
      s.card • claim - reserve ≤ extra := by
  simp [budgetFeasible_iff, FloorOn, DDF.Foundations.OrderAndLattices.FloorOn, hc,
    add_comm reserve extra]

/-- A negative fee offsets a positive claim only in the signed ledger. -/
theorem negative_friction_counterexample :
    let s : Finset (Fin 2) := Finset.univ
    let claim : Fin 2 → ℚ := ![10, 0]
    let fee : Fin 2 → ℚ := ![0, -10]
    NetBudgetFeasible s claim fee 0 ∧ ¬ BudgetFeasible s claim fee 0 := by
  dsimp only
  constructor
  · norm_num [netBudgetFeasible_iff, Fin.sum_univ_succ]
  · rintro ⟨_, hf, _⟩
    have h := hf 1 (Finset.mem_univ _)
    norm_num at h

/-- Quantities of a single entitlement in common units, with partial funding and receipt. -/
structure Pipeline (K : Type*) [Zero K] [LE K] where
  entitled : K
  allocated : K
  delivered : K
  delivered_nonneg : 0 ≤ delivered
  delivered_le_allocated : delivered ≤ allocated
  allocated_le_entitled : allocated ≤ entitled

namespace Pipeline

theorem delivered_le_entitled [Zero K] [Preorder K] (p : Pipeline K) :
    p.delivered ≤ p.entitled := p.delivered_le_allocated.trans p.allocated_le_entitled

/-- A claim funded and delivered in full. -/
def full [Zero K] [Preorder K] (claim : K) (h : 0 ≤ claim) : Pipeline K :=
  ⟨claim, claim, claim, h, le_rfl, le_rfl⟩

/-- Usable delivery through a channel with a hard capacity. -/
def capped [Zero K] [LinearOrder K] (entitled allocated capacity : K) (ha : 0 ≤ allocated) (hc : 0 ≤ capacity)
    (he : allocated ≤ entitled) : Pipeline K where
  entitled := entitled
  allocated := allocated
  delivered := min allocated capacity
  delivered_nonneg := le_min ha hc
  delivered_le_allocated := min_le_left _ _
  allocated_le_entitled := he

/-- Pool a finite portfolio of claims, retaining the stage inequalities. -/
def aggregate [AddCommMonoid K] [PartialOrder K] [IsOrderedAddMonoid K]
    (s : Finset ι) (p : ι → Pipeline K) : Pipeline K where
  entitled := ∑ i ∈ s, (p i).entitled
  allocated := ∑ i ∈ s, (p i).allocated
  delivered := ∑ i ∈ s, (p i).delivered
  delivered_nonneg := Finset.sum_nonneg fun i _ ↦ (p i).delivered_nonneg
  delivered_le_allocated := Finset.sum_le_sum fun i _ ↦ (p i).delivered_le_allocated
  allocated_le_entitled := Finset.sum_le_sum fun i _ ↦ (p i).allocated_le_entitled

/-- Equality of pooled delivery and entitlement certifies full delivery on every claim. -/
theorem full_delivery_iff_total [AddCommMonoid K] [PartialOrder K] [IsOrderedCancelAddMonoid K]
    (s : Finset ι) (p : ι → Pipeline K) :
    (∀ i ∈ s, (p i).delivered = (p i).entitled) ↔
      (aggregate s p).delivered = (aggregate s p).entitled := by
  constructor
  · exact fun h ↦ Finset.sum_congr rfl h
  · intro h i hi
    apply (p i).delivered_le_entitled.eq_of_not_lt
    intro hlt
    exact (Finset.sum_lt_sum (fun j _ ↦ (p j).delivered_le_entitled) ⟨i, hi, hlt⟩).ne h

/-- Entitlement still unfunded. -/
def allocationGap [Zero K] [Sub K] [LE K] (p : Pipeline K) : K := p.entitled - p.allocated

/-- Allocated entitlement still undelivered. -/
def deliveryGap [Zero K] [Sub K] [LE K] (p : Pipeline K) : K := p.allocated - p.delivered

/-- Entitlement still unreceived. -/
def totalGap [Zero K] [Sub K] [LE K] (p : Pipeline K) : K := p.entitled - p.delivered

variable [AddCommGroup K]

theorem totalGap_eq [LE K] (p : Pipeline K) : p.totalGap = p.allocationGap + p.deliveryGap :=
  (sub_add_sub_cancel p.entitled p.allocated p.delivered).symm

/-- With a fixed entitlement, the change in unmet need is leakage growth less new funding. -/
theorem totalGap_change [LE K] {before after : Pipeline K} (h : after.entitled = before.entitled) :
    after.totalGap - before.totalGap =
      (after.deliveryGap - before.deliveryGap) - (after.allocated - before.allocated) := by
  unfold totalGap deliveryGap
  rw [h]
  abel

/-- Delivery reaches the entitlement precisely when the final gap is zero. -/
theorem fully_reached_iff [PartialOrder K] (p : Pipeline K) :
    p.entitled ≤ p.delivered ↔ p.totalGap = 0 := by
  rw [totalGap, sub_eq_zero]
  exact ⟨fun h ↦ h.antisymm p.delivered_le_entitled, fun h ↦ h.le⟩

variable [LinearOrder K] [IsOrderedAddMonoid K]

/-- Either strict stage loss, and only such a loss, leaves an unmet claim. -/
theorem totalGap_pos_iff (p : Pipeline K) :
    0 < p.totalGap ↔ 0 < p.allocationGap ∨ 0 < p.deliveryGap := by
  simp only [totalGap, allocationGap, deliveryGap, sub_pos]
  constructor
  · intro h
    rcases p.allocated_le_entitled.lt_or_eq with hlt | heq
    · exact Or.inl hlt
    · exact Or.inr (heq ▸ h)
  · exact fun h ↦ h.elim (p.delivered_le_allocated.trans_lt ·) (·.trans_le p.allocated_le_entitled)

/-- Pooling preserves the two sources of leakage separately. -/
theorem aggregate_totalGap (s : Finset ι) (p : ι → Pipeline K) :
    (aggregate s p).totalGap = (∑ i ∈ s, (p i).allocationGap) + ∑ i ∈ s, (p i).deliveryGap := by
  simp only [totalGap_eq, allocationGap, deliveryGap, aggregate, Finset.sum_sub_distrib]

/-- Unmet claims cannot cancel in a portfolio with nested stage quantities. -/
theorem aggregate_totalGap_pos_iff (s : Finset ι) (p : ι → Pipeline K) :
    0 < (aggregate s p).totalGap ↔
      ∃ i ∈ s, 0 < (p i).allocationGap ∨ 0 < (p i).deliveryGap := by
  have hsum : (aggregate s p).totalGap = ∑ i ∈ s, (p i).totalGap := by
    simp only [aggregate, totalGap, Finset.sum_sub_distrib]
  have hn (i) (_ : i ∈ s) : 0 ≤ (p i).totalGap :=
    sub_nonneg.mpr ((p i).delivered_le_allocated.trans (p i).allocated_le_entitled)
  simp_rw [hsum, Finset.sum_pos_iff_of_nonneg hn, totalGap_pos_iff]

/-- Other claims absorb at most their entitlements, leaving a lower bound on one receipt. -/
theorem bearer_receipt_lower_bound [DecidableEq ι] {s : Finset ι} (p : ι → Pipeline K)
    {i : ι} (hi : i ∈ s) :
    (aggregate s p).delivered - (aggregate (s.erase i) p).entitled ≤ (p i).delivered := by
  apply sub_le_iff_le_add.mpr
  change ∑ j ∈ s, (p j).delivered ≤ _
  rw [← Finset.add_sum_erase s (fun j ↦ (p j).delivered) hi]
  exact add_le_add le_rfl (Finset.sum_le_sum fun j _ ↦ (p j).delivered_le_entitled)

/-- Delivering all other claims in full attains the residual bound for any admissible receipt. -/
theorem bearer_receipt_bound_attainable [DecidableEq ι] {s : Finset ι} {i : ι} (hi : i ∈ s)
    (claim : ι → K) (hc : ∀ j, 0 ≤ claim j) (receipt : K) (lo : 0 ≤ receipt)
    (cap : receipt ≤ claim i) :
    ∃ p : ι → Pipeline K, (∀ j, (p j).entitled = claim j ∧ (p j).allocated = claim j) ∧
      (p i).delivered = receipt ∧
      (aggregate s p).delivered - (∑ j ∈ s.erase i, claim j) = receipt := by
  let p (j : ι) : Pipeline K := if h : j = i then
    ⟨claim j, claim j, receipt, lo, h ▸ cap, le_rfl⟩ else full (claim j) (hc j)
  have paid : (p i).delivered = receipt := by simp [p]
  refine ⟨p, fun j ↦ ?_, paid, ?_⟩
  · by_cases h : j = i <;> simp [p, h, full]
  · change (∑ j ∈ s, (p j).delivered) - _ = _
    rw [← Finset.add_sum_erase s (fun j ↦ (p j).delivered) hi, paid]
    have others : (∑ j ∈ s.erase i, (p j).delivered) = ∑ j ∈ s.erase i, claim j :=
      Finset.sum_congr rfl fun j hj ↦ by simp [p, (Finset.mem_erase.mp hj).1, full]
    rw [others, add_sub_cancel_right]

/-- A funding increment fully absorbed in the delivery gap cannot reduce the unmet claim. -/
theorem margin_absorbed_iff {before after : Pipeline K} (h : after.entitled = before.entitled) :
    before.totalGap ≤ after.totalGap ↔
      after.allocated - before.allocated ≤ after.deliveryGap - before.deliveryGap := by
  rw [← sub_nonneg, totalGap_change h, sub_nonneg]

/-- Increasing funding strictly improves receipt exactly while the old allocation is below
the fixed delivery capacity. A funding increase can cross the cap. -/
theorem capped_totalGap_lt_iff {entitled old new capacity : K}
    (ho : 0 ≤ old) (hinc : old < new) (he : new ≤ entitled) (hc : 0 ≤ capacity) :
    (capped entitled new capacity (ho.trans hinc.le) hc he).totalGap <
      (capped entitled old capacity ho hc (hinc.le.trans he)).totalGap ↔ old < capacity := by
  change entitled - min new capacity < entitled - min old capacity ↔ _
  rw [sub_lt_sub_iff_left]
  by_cases h : old < capacity
  · rw [min_eq_left h.le]
    exact iff_of_true (lt_min hinc h) h
  · have hco := le_of_not_gt h
    rw [min_eq_right hco, min_eq_right (hco.trans hinc.le)]
    simp [h]

end Pipeline

/-- Full delivery is affordable exactly when each claim and its access cost can be paid.
Only obligations on the specified cohort enter the budget or the delivery requirement. -/
theorem full_service_with_friction_iff [AddCommMonoid K] [LinearOrder K] [IsOrderedAddMonoid K]
    (s : Finset ι) (claim fee : ι → K) (budget : K) (hc : FloorOn s 0 claim)
    (hf : FloorOn s 0 fee) :
    BudgetFeasible s claim fee budget ↔
      ∃ p : ι → Pipeline K, (∀ i ∈ s, (p i).entitled = claim i ∧ (p i).delivered = claim i) ∧
        ∑ i ∈ s, ((p i).allocated + fee i) ≤ budget := by
  rw [budgetFeasible_iff, ← Finset.sum_add_distrib]
  constructor
  · rintro ⟨_, _, hbudget⟩
    let p (i : ι) := Pipeline.full (max (claim i) 0) (le_max_right ..)
    have hfull (i) (hi : i ∈ s) : max (claim i) 0 = claim i := max_eq_left (hc i hi)
    refine ⟨p, fun i hi ↦ ⟨hfull i hi, hfull i hi⟩, ?_⟩
    exact (Finset.sum_congr rfl fun i hi ↦ congrArg (· + fee i) (hfull i hi)).le.trans hbudget
  · rintro ⟨p, hfull, hbudget⟩
    exact ⟨hc, hf, (Finset.sum_le_sum fun i hi ↦
      add_le_add ((hfull i hi).2 ▸ (p i).delivered_le_allocated) le_rfl).trans hbudget⟩

/-- With zero friction, full delivery is possible precisely at or above the sum of claims. -/
theorem full_delivery_feasible_iff [AddCommMonoid K] [LinearOrder K] [IsOrderedAddMonoid K]
    (s : Finset ι) (claim : ι → K) (budget : K) (hc : FloorOn s 0 claim) :
    (∃ p : ι → Pipeline K, (∀ i ∈ s, (p i).entitled = claim i ∧ (p i).delivered = claim i) ∧
      ∑ i ∈ s, (p i).allocated ≤ budget) ↔ ∑ i ∈ s, claim i ≤ budget := by
  have hz : FloorOn s 0 (fun _ ↦ (0 : K)) := fun _ _ ↦ le_rfl
  simpa [budgetFeasible_iff, hc, hz] using (full_service_with_friction_iff s claim _ budget hc hz).symm

section Composition

/-- A finite weighted sum. Both weights and scores may be signed in this identity. -/
def weightedTotal [Semiring K] (s : Finset ι) (mass score : ι → K) : K :=
  ∑ i ∈ s, mass i * score i

theorem weightedTotal_add_mass [Semiring K] (s : Finset ι) (old gain score : ι → K) :
    weightedTotal s (old + gain) score = weightedTotal s old score + weightedTotal s gain score := by
  simp only [weightedTotal, Pi.add_apply, add_mul, Finset.sum_add_distrib]

variable [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Enrolled mass in each stratum of a fixed finite population. -/
structure Enrollment (s : Finset ι) (population : ι → K) where
  mass : ι → K
  nonneg : FloorOn s 0 mass
  within_population : ∀ i ∈ s, mass i ≤ population i

variable {s : Finset ι} {population : ι → K}

theorem Enrollment.population_pos (e : Enrollment s population) (h : 0 < ∑ i ∈ s, e.mass i) :
    0 < ∑ i ∈ s, population i := h.trans_le (Finset.sum_le_sum e.within_population)

/-- The mean score among enrollees of a positive-mass cohort. -/
def weightedMean (e : Enrollment s population) (score : ι → K) (_h : 0 < ∑ i ∈ s, e.mass i) : K :=
  weightedTotal s e.mass score / ∑ i ∈ s, e.mass i

/-- The enrolled fraction of a positive-mass eligible population. -/
def enrollmentRate (e : Enrollment s population) (_h : 0 < ∑ i ∈ s, population i) : K :=
  (∑ i ∈ s, e.mass i) / ∑ i ∈ s, population i

theorem enrollmentRate_mem_Icc (e : Enrollment s population) (hp : 0 < ∑ i ∈ s, population i) :
    enrollmentRate e hp ∈ Set.Icc 0 1 :=
  ⟨div_nonneg (Finset.sum_nonneg e.nonneg) hp.le,
    (div_le_one₀ hp).2 (Finset.sum_le_sum e.within_population)⟩

/-- Enrollees' contribution per eligible person. The score may be signed. -/
def perCapita (e : Enrollment s population) (score : ι → K) (_h : 0 < ∑ i ∈ s, population i) : K :=
  weightedTotal s e.mass score / ∑ i ∈ s, population i

theorem perCapita_nonneg (e : Enrollment s population) {score : ι → K} (hs : FloorOn s 0 score)
    (hp : 0 < ∑ i ∈ s, population i) : 0 ≤ perCapita e score hp :=
  div_nonneg (Finset.sum_nonneg fun i hi ↦ mul_nonneg (e.nonneg i hi) (hs i hi)) hp.le

/-- Nonenrollees retain a common baseline probability. Each enrollee has the outcome
probability of their stratum, so their contribution above baseline may have either sign. -/
def outcomeRate (e : Enrollment s population) (baseline : Set.Icc (0 : K) 1)
    (outcome : ι → Set.Icc (0 : K) 1) (hp : 0 < ∑ i ∈ s, population i) : K :=
  baseline.val + perCapita e (fun i ↦ (outcome i).val - baseline.val) hp

theorem outcomeRate_mem_Icc (e : Enrollment s population) (baseline : Set.Icc (0 : K) 1)
    (outcome : ι → Set.Icc (0 : K) 1) (hp : 0 < ∑ i ∈ s, population i) :
    outcomeRate e baseline outcome hp ∈ Set.Icc 0 1 := by
  let events i := (population i - e.mass i) * baseline.val + e.mass i * (outcome i).val
  have hsplit : outcomeRate e baseline outcome hp = (∑ i ∈ s, events i) / ∑ i ∈ s, population i := by
    apply (eq_div_iff hp.ne').2
    unfold outcomeRate perCapita weightedTotal
    rw [add_mul, div_mul_cancel₀ _ hp.ne', Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by dsimp [events]; ring
  rw [hsplit]
  constructor
  · apply div_nonneg (Finset.sum_nonneg _) hp.le
    intro i hi
    exact add_nonneg (mul_nonneg (sub_nonneg.2 (e.within_population i hi)) baseline.property.1)
      (mul_nonneg (e.nonneg i hi) (outcome i).property.1)
  · apply (div_le_one₀ hp).2 (Finset.sum_le_sum _)
    intro i hi
    have hb := mul_le_mul_of_nonneg_left baseline.property.2 (sub_nonneg.2 (e.within_population i hi))
    have ht := mul_le_mul_of_nonneg_left (outcome i).property.2 (e.nonneg i hi)
    simpa [events] using add_le_add hb ht

/-- A weighted mean cannot exceed an upper bound on every stratum score. -/
theorem weightedMean_le_of_forall_le (e : Enrollment s population) (score : ι → K) {bound : K}
    (hs : 0 < ∑ i ∈ s, e.mass i) (hb : ∀ i ∈ s, score i ≤ bound) :
    weightedMean e score hs ≤ bound := by
  apply (div_le_iff₀ hs).2
  rw [mul_comm bound, Finset.sum_mul]
  exact Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left (hb i hi) (e.nonneg i hi)

/-- A strict bound needs to hold only on the positive-mass support. -/
theorem weightedMean_lt_of_support_lt (e : Enrollment s population) (score : ι → K) {bound : K}
    (hs : 0 < ∑ i ∈ s, e.mass i) (hb : ∀ i ∈ s, 0 < e.mass i → score i < bound) :
    weightedMean e score hs < bound := by
  apply (div_lt_iff₀ hs).2
  rw [mul_comm bound, Finset.sum_mul]
  have hterm (i) (hi : i ∈ s) (hp : 0 < e.mass i) :
      e.mass i * score i < e.mass i * bound := mul_lt_mul_of_pos_left (hb i hi hp) hp
  obtain ⟨j, hj, hjpos⟩ := (Finset.sum_pos_iff_of_nonneg e.nonneg).mp hs
  refine Finset.sum_lt_sum (fun i hi ↦ ?_) ⟨j, hj, hterm j hj hjpos⟩
  rcases (e.nonneg i hi).eq_or_lt with hz | hp
  · simp [← hz]
  · exact (hterm i hi hp).le

/-- Recruitment adds nonnegative mass in each stratum of the same eligible population. -/
structure EnrollmentExpansion (s : Finset ι) (population : ι → K) where
  old : ι → K
  gain : ι → K
  old_nonneg : FloorOn s 0 old
  gain_nonneg : FloorOn s 0 gain
  within_population : ∀ i ∈ s, old i + gain i ≤ population i

namespace EnrollmentExpansion

variable (e : EnrollmentExpansion s population)

def before : Enrollment s population :=
  ⟨e.old, e.old_nonneg, fun i hi ↦ (le_add_of_nonneg_right (e.gain_nonneg i hi)).trans
    (e.within_population i hi)⟩

def newcomers : Enrollment s population :=
  ⟨e.gain, e.gain_nonneg, fun i hi ↦ (le_add_of_nonneg_left (e.old_nonneg i hi)).trans
    (e.within_population i hi)⟩

def after : Enrollment s population :=
  ⟨e.old + e.gain, fun i hi ↦ add_nonneg (e.old_nonneg i hi) (e.gain_nonneg i hi),
    e.within_population⟩

theorem after_pos (ho : 0 < ∑ i ∈ s, e.old i) (hg : 0 < ∑ i ∈ s, e.gain i) :
    0 < ∑ i ∈ s, e.after.mass i := by
  simpa only [after, Pi.add_apply, Finset.sum_add_distrib] using add_pos ho hg

end EnrollmentExpansion

/-- Recruitment lowers the combined mean exactly when newcomers average below incumbents. -/
theorem weightedMean_add_lt_iff (e : EnrollmentExpansion s population) (score : ι → K)
    (ho : 0 < ∑ i ∈ s, e.old i) (hg : 0 < ∑ i ∈ s, e.gain i) :
    weightedMean e.after score (e.after_pos ho hg) < weightedMean e.before score ho ↔
      weightedMean e.newcomers score hg < weightedMean e.before score ho := by
  simp only [weightedMean, EnrollmentExpansion.after, EnrollmentExpansion.before,
    EnrollmentExpansion.newcomers, weightedTotal_add_mass, Pi.add_apply, Finset.sum_add_distrib,
    div_lt_div_iff₀ (add_pos ho hg) ho, div_lt_div_iff₀ hg ho, add_mul, mul_add, add_lt_add_iff_left]

/-- With a fixed population, the change per eligible person is the newcomers' contribution. -/
theorem perCapita_change (e : EnrollmentExpansion s population) (score : ι → K)
    (hp : 0 < ∑ i ∈ s, population i) :
    perCapita e.after score hp - perCapita e.before score hp = perCapita e.newcomers score hp := by
  simp only [perCapita, EnrollmentExpansion.after, EnrollmentExpansion.before,
    EnrollmentExpansion.newcomers, weightedTotal_add_mass, add_div, add_sub_cancel_left]

/-- A per-capita score rises exactly when recruitment adds a positive total score. -/
theorem perCapita_lt_iff (e : EnrollmentExpansion s population) (score : ι → K)
    (hp : 0 < ∑ i ∈ s, population i) :
    perCapita e.before score hp < perCapita e.after score hp ↔ 0 < weightedTotal s e.gain score := by
  rw [← sub_pos, perCapita_change]
  exact div_pos_iff_of_pos_right hp

/-- The population outcome rate stays constant exactly when gains above and below baseline balance. -/
theorem outcomeRate_eq_iff (e : EnrollmentExpansion s population) (baseline : Set.Icc (0 : K) 1)
    (outcome : ι → Set.Icc (0 : K) 1) (hp : 0 < ∑ i ∈ s, population i) :
    outcomeRate e.after baseline outcome hp = outcomeRate e.before baseline outcome hp ↔
      weightedTotal s e.gain (fun i ↦ (outcome i).val - baseline.val) = 0 := by
  rw [outcomeRate, outcomeRate, add_right_inj, ← sub_eq_zero, perCapita_change]
  simp [perCapita, EnrollmentExpansion.newcomers, hp.ne']

/-- Pointwise selection below the old mean gives every maximizing stratum zero gain. -/
theorem gain_eq_zero_of_max (e : EnrollmentExpansion s population) (need : ι → K)
    (ho : 0 < ∑ i ∈ s, e.old i)
    (hselect : ∀ i ∈ s, 0 < e.gain i → need i < weightedMean e.before need ho)
    {k : ι} (hk : k ∈ s) (hmax : ∀ i ∈ s, need i ≤ need k) : e.gain k = 0 := by
  have hbound := weightedMean_le_of_forall_le e.before need ho hmax
  exact le_antisymm (le_of_not_gt fun hp ↦ (hselect k hk hp).not_ge hbound) (e.gain_nonneg k hk)

/-- Selective recruitment raises enrollment and lowers mean need. An inhabited maximizer
that was initially unreached remains unreached in the expanded cohort. -/
theorem composition_proxy_divergence (e : EnrollmentExpansion s population) (need : ι → K)
    (ho : 0 < ∑ i ∈ s, e.old i) (hg : 0 < ∑ i ∈ s, e.gain i)
    (hselect : ∀ i ∈ s, 0 < e.gain i → need i < weightedMean e.before need ho)
    (hunreached : ∃ k ∈ s, 0 < population k ∧ (∀ i ∈ s, need i ≤ need k) ∧ e.old k = 0) :
    enrollmentRate e.before (e.before.population_pos ho) <
        enrollmentRate e.after (e.before.population_pos ho) ∧
      weightedMean e.after need (e.after_pos ho hg) < weightedMean e.before need ho ∧
      ∃ k ∈ s, 0 < population k ∧ (∀ i ∈ s, need i ≤ need k) ∧
        e.old k = 0 ∧ e.after.mass k = 0 := by
  refine ⟨?_, (weightedMean_add_lt_iff e need ho hg).2
    (weightedMean_lt_of_support_lt e.newcomers need hg hselect), ?_⟩
  · simpa only [enrollmentRate, EnrollmentExpansion.before, EnrollmentExpansion.after, Pi.add_apply,
      Finset.sum_add_distrib, div_lt_div_iff_of_pos_right (e.before.population_pos ho),
      lt_add_iff_pos_right] using hg
  · obtain ⟨k, hk, hpop, hmax, hold⟩ := hunreached
    exact ⟨k, hk, hpop, hmax, hold, by
      simp [EnrollmentExpansion.after, hold, gain_eq_zero_of_max e need ho hselect hk hmax]⟩

end Composition

/-- In four inhabited strata, two groups enter below the old mean need. Overall utilization
rises and their opposite outcome effects cancel at a common baseline of one half. -/
theorem fourStrata_countermodel :
    let s : Finset (Fin 4) := Finset.univ
    let population : Fin 4 → ℝ := ![20, 30, 40, 10]
    let need : Fin 4 → ℝ := ![1, 2, 4, 9]
    let visits : Fin 4 → ℝ := ![1, 1 / 2, 1 / 2, 0]
    let baseline : Set.Icc (0 : ℝ) 1 := ⟨1 / 2, by constructor <;> norm_num⟩
    let outcome : Fin 4 → Set.Icc (0 : ℝ) 1 :=
      ![⟨3 / 4, by constructor <;> norm_num⟩, ⟨0, by constructor <;> norm_num⟩,
        ⟨1, by constructor <;> norm_num⟩, baseline]
    ∃ (e : EnrollmentExpansion s population) (ho : 0 < ∑ i ∈ s, e.old i)
        (hg : 0 < ∑ i ∈ s, e.gain i),
      let hp := e.before.population_pos ho
      e.old = ![0, 0, 10, 0] ∧ e.gain = ![4, 2, 0, 0] ∧
      (∀ i, 0 < population i ∧ 0 ≤ visits i) ∧
      (∀ i, i ≠ 3 → need i < need 3) ∧ (e.old 3, e.after.mass 3) = (0, 0) ∧
      (∀ i, 0 < e.gain i → need i < weightedMean e.before need ho) ∧
      (enrollmentRate e.before hp, enrollmentRate e.after hp) = (1 / 10, 4 / 25) ∧
      (weightedMean e.before need ho, weightedMean e.after need (e.after_pos ho hg)) = (4, 3) ∧
      (perCapita e.before visits hp, perCapita e.after visits hp) = (1 / 20, 1 / 10) ∧
      (e.gain 0 * ((outcome 0).val - baseline.val),
        e.gain 1 * ((outcome 1).val - baseline.val)) = (1, -1) ∧
      (outcomeRate e.before baseline outcome hp, outcomeRate e.after baseline outcome hp) =
        (11 / 20, 11 / 20) := by
  let e : EnrollmentExpansion Finset.univ (![20, 30, 40, 10] : Fin 4 → ℝ) := {
    old := ![0, 0, 10, 0]
    gain := ![4, 2, 0, 0]
    old_nonneg := by intro i _; fin_cases i <;> norm_num [Fin.isValue]
    gain_nonneg := by intro i _; fin_cases i <;> norm_num [Fin.isValue]
    within_population := by intro i _; fin_cases i <;> norm_num [Fin.isValue] }
  have ho : 0 < ∑ i, e.old i := by norm_num [e, Fin.sum_univ_succ]
  have hg : 0 < ∑ i, e.gain i := by norm_num [e, Fin.sum_univ_succ]
  refine ⟨e, ho, hg, rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> norm_num [Fin.isValue]
  · intro i
    fin_cases i <;> norm_num [Fin.isValue]
  · norm_num [e, EnrollmentExpansion.after]
  · intro i
    fin_cases i <;>
      norm_num [e, weightedMean, EnrollmentExpansion.before, weightedTotal, Fin.sum_univ_succ,
        Fin.isValue]
  · norm_num [e, enrollmentRate, weightedMean, outcomeRate, perCapita, weightedTotal,
      EnrollmentExpansion.before, EnrollmentExpansion.after, Pi.add_apply, Fin.sum_univ_succ]

end DDF.Foundations.ResourceAllocationAndFairness
