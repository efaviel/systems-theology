import DDF.Foundations.AgencyChoiceAndIncentives
import DDF.Reality.GoodPrivationAndSuffering
import Mathlib.Algebra.Order.Archimedean.Basic

/-!
# Intergenerational obligations and ecology

Geometric discounting ranks dated consumption. A separate floor protects each
cohort. Harvest precedes regeneration, and crossing the reserve permanently
closes the resource. Habitat area and relief for individually identified animals
draw on the harvest budget. Area, relief, and current consumption use a common
resource unit at unit cost. A unit saved yields a specified gross future return.
-/

namespace DDF.Extensions.IntergenerationalObligationsAndEcology

open DDF.Foundations.AgencyChoiceAndIncentives (FloorOn floorOn_univ)
open DDF.Reality.GoodPrivationAndSuffering
open scoped BigOperators NNReal

noncomputable section

section Discounting

/-- The accumulation factor at a nonnegative per-period discount rate. -/
def accumulation (rate : ℝ≥0) (delay : ℕ) : ℝ := (1 + (rate : ℝ)) ^ delay

private theorem accumulation_pos (rate : ℝ≥0) (delay : ℕ) : 0 < accumulation rate delay := by
  unfold accumulation
  positivity

/-- Present value of two dated payments, measured in units of current consumption. -/
def datedValue (rate : ℝ≥0) (delay : ℕ) (current future : ℝ) : ℝ :=
  current + future / accumulation rate delay

/-- The exact future loss a present gain can outweigh at a fixed horizon. -/
theorem prefers_advance_iff (rate : ℝ≥0) (delay : ℕ) (current future gain loss : ℝ) :
    datedValue rate delay current future < datedValue rate delay (current + gain) (future - loss) ↔
      loss < gain * accumulation rate delay := by
  unfold datedValue
  have pos := accumulation_pos rate delay
  rw [add_div' _ _ _ pos.ne', add_div' _ _ _ pos.ne', div_lt_div_iff_of_pos_right pos]
  constructor <;> intro h <;> nlinarith

/-- A transfer with no undiscounted net gain eventually wins at every longer
horizon exactly when both the present gain and the discount rate are positive. -/
theorem eventual_preference_iff {gain loss : ℝ} (noSurplus : gain ≤ loss) (rate : ℝ≥0) :
    (∃ N : ℕ, ∀ n ≥ N, datedValue rate n 0 0 < datedValue rate n gain (-loss)) ↔
      0 < gain ∧ 0 < rate := by
  have pref (n : ℕ) := prefers_advance_iff rate n 0 0 gain loss
  simp only [zero_add, zero_sub] at pref
  have base : (1 : ℝ) ≤ 1 + rate := by linarith [rate.coe_nonneg]
  constructor
  · rintro ⟨n, later⟩
    have hh := (pref n).1 (later n le_rfl)
    constructor
    · by_contra! hg
      have := mul_le_mul_of_nonpos_left (one_le_pow₀ base (n := n)) hg
      dsimp [accumulation] at hh
      linarith
    · by_contra! hr
      obtain rfl := nonpos_iff_eq_zero.mp hr
      simp [accumulation] at hh
      exact noSurplus.not_gt hh
  · rintro ⟨hg, hr⟩
    have hb : (1 : ℝ) < 1 + rate := by linarith [show (0 : ℝ) < rate by exact_mod_cast hr]
    obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (loss / gain) hb
    refine ⟨N, fun n hn => (pref n).2 ?_⟩
    have h := (div_lt_iff₀ hg).mp (hN.trans_le (pow_le_pow_right₀ base hn))
    simpa [accumulation, mul_comm] using h

/-- Invariance under exchanging the two cohorts characterizes zero elapsed time
or zero discounting. Unequal unit payments already detect every failure. -/
theorem cohort_exchange_invariant_iff (rate : ℝ≥0) (delay : ℕ) :
    (∀ a b : ℝ, datedValue rate delay a b = datedValue rate delay b a) ↔
      delay = 0 ∨ rate = 0 := by
  constructor
  · intro h
    by_cases hn : delay = 0
    · exact Or.inl hn
    · right
      have test := h 0 1
      simp [datedValue] at test
      have base := (pow_eq_one_iff_of_nonneg (by positivity : 0 ≤ 1 + (rate : ℝ)) hn).mp
        (show accumulation rate delay = 1 by simpa using test)
      exact_mod_cast (show (rate : ℝ) = 0 by linarith)
  · rintro (rfl | rfl) a b <;> simp [datedValue, accumulation, add_comm]

/-- One present unit against two future units loses, ties, then wins on
successive horizons. A genuine net gain can win even at rate zero. -/
theorem delay_reversal_with_tie :
    datedValue 1 0 1 (-2) < 0 ∧ datedValue 1 1 1 (-2) = 0 ∧ 0 < datedValue 1 2 1 (-2) ∧
      ∀ n, 0 < datedValue 0 n 2 (-1) := by
  norm_num [datedValue, accumulation]

/-- Investment is taken out of today's endowment and matures at the future date. -/
def savingValue (rate : ℝ≥0) (delay : ℕ) (endowment gross saving : ℝ) : ℝ :=
  datedValue rate delay (endowment - saving) (gross * saving)

theorem saving_comparison_iff (rate : ℝ≥0) (delay : ℕ) (endowment gross x y : ℝ) :
    savingValue rate delay endowment gross x ≤ savingValue rate delay endowment gross y ↔
      0 ≤ (y - x) * (gross - accumulation rate delay) := by
  unfold savingValue datedValue
  have pos := accumulation_pos rate delay
  rw [add_div' _ _ _ pos.ne', add_div' _ _ _ pos.ne', div_le_div_iff_of_pos_right pos]
  constructor <;> intro h <;> nlinarith

/-- The entire maximizing set, including the tie at the market break-even return. -/
theorem optimal_saving_iff (rate : ℝ≥0) (delay : ℕ) {endowment gross x : ℝ}
    (hx : x ∈ Set.Icc 0 endowment) :
    IsMaxOn (savingValue rate delay endowment gross) (Set.Icc 0 endowment) x ↔
      (gross < accumulation rate delay → x = 0) ∧
      (accumulation rate delay < gross → x = endowment) := by
  constructor
  · intro opt
    have atZero := (saving_comparison_iff ..).1 (isMaxOn_iff.mp opt 0 ⟨le_rfl, hx.1.trans hx.2⟩)
    have atEnd := (saving_comparison_iff ..).1
      (isMaxOn_iff.mp opt endowment ⟨hx.1.trans hx.2, le_rfl⟩)
    constructor
    · intro h
      by_contra ne
      exact atZero.not_gt (mul_neg_of_pos_of_neg (sub_pos.mpr (lt_of_le_of_ne hx.1 (Ne.symm ne)))
        (sub_neg.mpr h))
    · intro h
      by_contra ne
      exact atEnd.not_gt (mul_neg_of_neg_of_pos (sub_neg.mpr (lt_of_le_of_ne hx.2 ne))
        (sub_pos.mpr h))
  · rintro ⟨low, high⟩
    apply isMaxOn_iff.mpr
    intro y hy
    apply (saving_comparison_iff ..).2
    rcases lt_trichotomy gross (accumulation rate delay) with h | h | h
    · rw [low h]
      exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hy.1) (sub_nonpos.mpr h.le)
    · simp [h]
    · rw [high h]
      exact mul_nonneg (sub_nonneg.mpr hy.2) (sub_nonneg.mpr h.le)

/-- The same standing requirement applies to the current and future cohort. -/
def CohortFloor (floor endowment gross saving : ℝ) : Prop :=
  FloorOn Finset.univ floor (fun future : Bool => if future then gross * saving else endowment - saving)

theorem cohortFloor_iff (floor endowment gross saving : ℝ) :
    CohortFloor floor endowment gross saving ↔ floor ≤ endowment - saving ∧ floor ≤ gross * saving := by
  rw [CohortFloor, floorOn_univ]
  exact ⟨fun h => ⟨h false, h true⟩, fun ⟨a, b⟩ i => by cases i <;> assumption⟩

/-- An allocation meeting a strictly positive floor can maximize present value
only at the break-even return, where every feasible saving level maximizes it. -/
theorem fair_optimum_iff (rate : ℝ≥0) (delay : ℕ) {floor endowment gross x : ℝ}
    (hf : 0 < floor) (hx : x ∈ Set.Icc 0 endowment) (fair : CohortFloor floor endowment gross x) :
    IsMaxOn (savingValue rate delay endowment gross) (Set.Icc 0 endowment) x ↔
      gross = accumulation rate delay := by
  obtain ⟨now, later⟩ := (cohortFloor_iff ..).1 fair
  rw [optimal_saving_iff rate delay hx]
  constructor
  · rintro ⟨low, high⟩
    rcases lt_trichotomy gross (accumulation rate delay) with h | h | h
    · rw [low h, mul_zero] at later
      linarith
    · exact h
    · rw [high h, sub_self] at now
      linarith
  · rintro rfl
    simp

/-- An interior allocation attains four units for each cohort. The lower and
higher rates select opposite endpoints, while the middle rate allows all savings. -/
theorem three_rates_one_endowment :
    CohortFloor 4 6 2 2 ∧ CohortFloor 0 6 2 0 ∧ CohortFloor 0 6 2 6 ∧ ∀ x ∈ Set.Icc (0 : ℝ) 6,
      (IsMaxOn (savingValue 0 1 6 2) (Set.Icc 0 6) x ↔ x = 6) ∧
      IsMaxOn (savingValue 1 1 6 2) (Set.Icc 0 6) x ∧
      (IsMaxOn (savingValue 2 1 6 2) (Set.Icc 0 6) x ↔ x = 0) := by
  refine ⟨(cohortFloor_iff ..).2 (by norm_num), (cohortFloor_iff ..).2 (by norm_num),
    (cohortFloor_iff ..).2 (by norm_num), fun x hx => ?_⟩
  norm_num [optimal_saving_iff _ _ hx, accumulation]

end Discounting

section Stock

/-- Stock under the accounting identity alone, extended past any threshold crossing. -/
def balance (initial : ℝ≥0) (harvest growth : ℕ → ℝ≥0) (n : ℕ) : ℝ :=
  initial + ∑ k ∈ Finset.range n, ((growth k : ℝ) - harvest k)

/-- Stock just before each harvest. The residual must meet the reserve before
that period's regeneration is credited. Equality at the reserve is viable. -/
def trajectory (reserve initial : ℝ≥0) (harvest growth : ℕ → ℝ≥0) : ℕ → Option ℝ
  | 0 => some initial
  | n + 1 => (trajectory reserve initial harvest growth n).bind fun stock =>
      if (reserve : ℝ) ≤ stock - harvest n then some (stock - harvest n + growth n) else none

/-- Complete finite-horizon solution, including the stock on every surviving path. -/
theorem trajectory_eq_prefix_test (reserve initial : ℝ≥0) (harvest growth : ℕ → ℝ≥0) (n : ℕ) :
    trajectory reserve initial harvest growth n =
      if ∀ k < n, (reserve : ℝ) ≤ balance initial harvest growth k - harvest k
      then some (balance initial harvest growth n) else none := by
  induction n with
  | zero => simp [trajectory, balance]
  | succ n ih =>
    have step : balance initial harvest growth (n + 1) =
        balance initial harvest growth n - harvest n + growth n := by
      simp [balance, Finset.sum_range_succ]
      ring
    let P (k : ℕ) := (reserve : ℝ) ≤ balance initial harvest growth k - harvest k
    have extend : (∀ k < n + 1, P k) ↔ (∀ k < n, P k) ∧ P n := by
      constructor
      · intro h
        exact ⟨fun k hk => h k (by omega), h n (by omega)⟩
      · rintro ⟨prior, last⟩ k hk
        rcases (show k < n ∨ k = n by omega) with lt | rfl
        · exact prior k lt
        · exact last
    rw [trajectory, ih]
    by_cases past : ∀ k < n, P k
    · rw [ite_eq_left past]
      change (if P n then some (balance initial harvest growth n - harvest n + growth n) else none) = _
      by_cases last : P n
      · rw [ite_eq_left last, ite_eq_left (extend.mpr ⟨past, last⟩), step]
      · rw [ite_eq_right last, ite_eq_right (fun h => last (extend.mp h).2)]
    · rw [ite_eq_right past, ite_eq_right (fun h => past (extend.mp h).1)]
      rfl

theorem collapse_iff_prefix_deficit (reserve initial : ℝ≥0) (harvest growth : ℕ → ℝ≥0) (n : ℕ) :
    trajectory reserve initial harvest growth n = none ↔
      ∃ k < n, balance initial harvest growth k - harvest k < reserve := by
  rw [trajectory_eq_prefix_test]
  split_ifs with h <;> simp_all

/-- Later regeneration of any size cannot reopen the resource. -/
theorem collapse_persists {reserve initial : ℝ≥0} {harvest growth : ℕ → ℝ≥0} {m n : ℕ}
    (lost : trajectory reserve initial harvest growth m = none) (later : m ≤ n) :
    trajectory reserve initial harvest growth n = none := by
  obtain ⟨k, hkm, deficit⟩ := (collapse_iff_prefix_deficit ..).1 lost
  exact (collapse_iff_prefix_deficit ..).2 ⟨k, hkm.trans_le later, deficit⟩

/-- A constant physical flow leaves an affine unconstrained stock path. -/
theorem balance_constant (initial harvest growth : ℝ≥0) (n : ℕ) :
    balance initial (fun _ => harvest) (fun _ => growth) n =
      initial + n * ((growth : ℝ) - harvest) := by simp [balance, mul_sub]

/-- A schedule supplies the specified quota at each date without ever closing the resource. -/
def Sustains (reserve initial quota : ℝ≥0) (harvest growth : ℕ → ℝ≥0) : Prop :=
  (∀ n, quota ≤ harvest n) ∧ ∀ n, trajectory reserve initial harvest growth n ≠ none

/-- With constant regeneration, arbitrary time-varying harvests cannot improve
the largest perpetual quota. The constant quota realizes both weak boundaries. -/
theorem sustainable_quota_iff (reserve initial quota growth : ℝ≥0) :
    (∃ harvest, Sustains reserve initial quota harvest (fun _ => growth)) ↔
      reserve + quota ≤ initial ∧ quota ≤ growth := by
  constructor
  · rintro ⟨harvest, lower, live⟩
    have safe (k : ℕ) : (reserve : ℝ) ≤ balance initial harvest (fun _ => growth) k - harvest k :=
      le_of_not_gt fun h => live (k+1) ((collapse_iff_prefix_deficit ..).2 ⟨k, by omega, h⟩)
    have bound (k : ℕ) : balance initial harvest (fun _ => growth) k ≤
        initial + k * ((growth : ℝ) - quota) := by
      rw [← balance_constant]
      unfold balance
      apply add_le_add_right
      apply Finset.sum_le_sum
      intro i _
      exact sub_le_sub_left (show (quota : ℝ) ≤ harvest i from lower i) _
    constructor
    · have h := safe 0
      simp [balance] at h
      exact_mod_cast (show (reserve : ℝ) + quota ≤ initial by
        linarith [show (quota : ℝ) ≤ harvest 0 from lower 0])
    · by_contra! over
      have hd : (0 : ℝ) < quota - growth := sub_pos.mpr (show (growth : ℝ) < quota from over)
      obtain ⟨k, hk⟩ := exists_nat_gt (((initial : ℝ) - quota - reserve) / (quota - growth))
      have short := (div_lt_iff₀ hd).mp hk
      nlinarith [safe k, bound k, show (quota : ℝ) ≤ harvest k from lower k]
  · rintro ⟨buffer, renewal⟩
    refine ⟨fun _ => quota, fun _ => le_rfl, fun n lost => ?_⟩
    obtain ⟨k, _, deficit⟩ := (collapse_iff_prefix_deficit ..).1 lost
    rw [balance_constant] at deficit
    have drift := mul_nonneg (Nat.cast_nonneg (α := ℝ) k)
      (sub_nonneg.mpr (show (quota : ℝ) ≤ growth from renewal))
    linarith [show (reserve : ℝ) + quota ≤ initial from buffer]

/-- For any length of audit there is a positive reserve and regeneration for
which every audited harvest succeeds and the very next harvest closes the stock. -/
theorem finite_audit_can_miss_collapse (N : ℕ) :
    let stock := trajectory 1 (N + 2) (fun _ => 2) (fun _ => 1)
    (∀ n ≤ N, stock n ≠ none) ∧ stock (N + 1) = none := by
  dsimp only
  constructor
  · intro n hn h
    obtain ⟨k, hk, deficit⟩ := (collapse_iff_prefix_deficit ..).1 h
    have earlier : (k : ℝ) + 1 ≤ N := by exact_mod_cast (show k + 1 ≤ N by omega)
    norm_num [balance_constant] at deficit
    linarith
  · apply (collapse_iff_prefix_deficit ..).2
    refine ⟨N, by omega, ?_⟩
    norm_num [balance_constant]

/-- Equal total extraction and regeneration give opposite outcomes when only
the order of the two harvests changes. Both nominal terminal stocks exceed the reserve. -/
theorem harvest_order_changes_survival :
    let early := fun k : ℕ => if k = 0 then (2 : ℝ≥0) else 1
    let late := fun k : ℕ => if k = 0 then (1 : ℝ≥0) else 2
    let grow := fun _ : ℕ => (3 : ℝ≥0)
    balance 2 early grow 2 = 5 ∧ balance 2 late grow 2 = 5 ∧
      trajectory 1 2 early grow 2 = none ∧ trajectory 1 2 late grow 2 = some 5 := by
  norm_num [balance, Finset.sum_range_succ, trajectory]

end Stock

section Mitigation

variable {Animal : Type*}

/-- The acute loss in the same animal's measured welfare units. -/
def repairNeed (h : WelfareHistory Animal) (i : Animal) : ℝ≥0 :=
  ⟨h.loss i, le_max_left ..⟩

/-- Protected habitat area and relief delivered to each animal. Spending and
welfare accounting below cover exactly the designated finite population. -/
structure Mitigation (Animal : Type*) where
  habitat : ℝ≥0
  aid : Animal → ℝ≥0

/-- Review the original injury under a proposed allocation. Relief is additive
in the same measured aspect of welfare as the baseline and acute readings. -/
def Mitigation.outcome (p : Mitigation Animal) (h : WelfareHistory Animal) : WelfareHistory Animal :=
  { h with review := fun i => h.acute i + p.aid i }

def Mitigation.cost (p : Mitigation Animal) (s : Finset Animal) : ℝ≥0 :=
  p.habitat + ∑ i ∈ s, p.aid i

def Mitigation.Adequate (p : Mitigation Animal) (s : Finset Animal) (h : WelfareHistory Animal)
    (target : ℝ≥0) : Prop :=
  target ≤ p.habitat ∧ ∀ i ∈ s, IndividualRedress (p.outcome h) i

/-- Redress is decided by the recipient's own allocation, including the case
of a zero acute loss. -/
theorem redress_iff_aid (p : Mitigation Animal) (h : WelfareHistory Animal) (i : Animal) :
    IndividualRedress (p.outcome h) i ↔ repairNeed h i ≤ p.aid i := by
  change h.baseline i ≤ h.acute i + p.aid i ↔ max 0 (h.baseline i - h.acute i) ≤ (p.aid i : ℝ)
  rw [max_le_iff]
  constructor
  · intro hr
    exact ⟨(p.aid i).coe_nonneg, by linarith⟩
  · rintro ⟨_, cover⟩
    linarith

/-- The pointwise least adequate plan on the specified population. -/
def fullRepair (h : WelfareHistory Animal) (target : ℝ≥0) : Mitigation Animal :=
  ⟨target, repairNeed h⟩

theorem fullRepair_adequate (s : Finset Animal) (h : WelfareHistory Animal) (target : ℝ≥0) :
    (fullRepair h target).Adequate s h target :=
  ⟨le_rfl, fun i _ => (redress_iff_aid _ h i).2 le_rfl⟩

theorem fullRepair_cost_le {s : Finset Animal} {h : WelfareHistory Animal} {target : ℝ≥0}
    {p : Mitigation Animal} (meets : p.Adequate s h target) :
    (fullRepair h target).cost s ≤ p.cost s :=
  add_le_add meets.1 (Finset.sum_le_sum fun i hi => (redress_iff_aid ..).1 (meets.2 i hi))

/-- The habitat target adds its full unit cost to the sum of individual repair needs. -/
theorem affordable_mitigation_iff (s : Finset Animal) (h : WelfareHistory Animal) (target budget : ℝ≥0) :
    (∃ p : Mitigation Animal, p.Adequate s h target ∧ p.cost s ≤ budget) ↔
      target + ∑ i ∈ s, repairNeed h i ≤ budget :=
  ⟨fun ⟨_, adequate, funded⟩ => (fullRepair_cost_le adequate).trans funded,
    fun funds => ⟨fullRepair h target, fullRepair_adequate .., funds⟩⟩

/-- Observable area and total welfare at review on the surveyed population. -/
def Mitigation.survey (p : Mitigation Animal) (s : Finset Animal) (h : WelfareHistory Animal) :
    ℝ≥0 × ℝ :=
  (p.habitat, ∑ i ∈ s, (p.outcome h).review i)

/-- For the same acute profile the survey identifies precisely area and total
spending. All information about the division of relief is lost. -/
theorem survey_eq_iff (p q : Mitigation Animal) (s : Finset Animal) (h : WelfareHistory Animal) :
    p.survey s h = q.survey s h ↔ p.habitat = q.habitat ∧ p.cost s = q.cost s := by
  simp only [Mitigation.survey, Prod.mk.injEq, Mitigation.outcome, Finset.sum_add_distrib,
    add_right_inj, ← NNReal.coe_sum, NNReal.coe_inj, Mitigation.cost]
  constructor <;> rintro ⟨area, total⟩ <;> refine ⟨area, ?_⟩ <;> simpa [area] using total

/-- At any habitat area and any surplus over full repair, two plans spend the
same budget and receive identical surveys. Only one redresses the injured animal. -/
theorem equal_surveys_opposite_redress {s : Finset Animal} (two : 2 ≤ s.card)
    {i : Animal} (hi : i ∈ s) (h : WelfareHistory Animal) (injured : 0 < repairNeed h i)
    (target extra : ℝ≥0) :
    ∃ good bad : Mitigation Animal, good.habitat = target ∧
      good.cost s = (fullRepair h target).cost s + extra ∧
      good.survey s h = bad.survey s h ∧ good.Adequate s h target ∧
      SubsequentRestoration (good.outcome h) i ∧ ¬ IndividualRedress (bad.outcome h) i := by
  classical
  obtain ⟨j, hj, hji⟩ := s.exists_mem_ne two i
  let good : Mitigation Animal := ⟨target, fun k => repairNeed h k + if k = j then extra else 0⟩
  let bad : Mitigation Animal :=
    ⟨target, fun k => if k = j then (∑ a ∈ s, repairNeed h a) + extra else 0⟩
  have cost : good.cost s = (fullRepair h target).cost s + extra := by
    simp [good, fullRepair, Mitigation.cost, Finset.sum_add_distrib, hj, add_assoc]
  have same : good.cost s = bad.cost s := by
    rw [cost]
    simp [bad, fullRepair, Mitigation.cost, hj, add_assoc]
  have adequate : good.Adequate s h target :=
    ⟨le_rfl, fun k _ => (redress_iff_aid ..).2 (le_self_add)⟩
  refine ⟨good, bad, rfl, cost, (survey_eq_iff ..).2 ⟨rfl, same⟩, adequate,
    ⟨injured, adequate.2 i hi⟩, ?_⟩
  rw [redress_iff_aid]
  simpa [bad, hji.symm] using injured.not_ge

/-- A singleton survey does identify redress. Losing the second animal removes
the possibility of concealing a reallocation. -/
theorem singleton_survey_identifies_redress {p q : Mitigation Animal} (h : WelfareHistory Animal)
    (i : Animal) (same : p.survey {i} h = q.survey {i} h) :
    IndividualRedress (p.outcome h) i ↔ IndividualRedress (q.outcome h) i := by
  have eq := congrArg Prod.snd same
  simp [Mitigation.survey] at eq
  change h.baseline i ≤ (p.outcome h).review i ↔ h.baseline i ≤ (q.outcome h).review i
  rw [eq]

/-- At fixed habitat area and spending, a survey can conceal the focal animal's
redress exactly when it covers a second animal, the focal animal is injured,
and the budget covers the habitat and the focal animal's own repair. -/
theorem ambiguous_focal_redress_iff {s : Finset Animal} {i : Animal} (hi : i ∈ s)
    (h : WelfareHistory Animal) (target budget : ℝ≥0) :
    (∃ good bad : Mitigation Animal, good.habitat = target ∧ good.cost s = budget ∧
      good.survey s h = bad.survey s h ∧ IndividualRedress (good.outcome h) i ∧
      ¬ IndividualRedress (bad.outcome h) i) ↔
      2 ≤ s.card ∧ 0 < repairNeed h i ∧ target + repairNeed h i ≤ budget := by
  constructor
  · rintro ⟨good, bad, area, cost, same, redressed, unpaid⟩
    have two : 2 ≤ s.card := by
      by_contra! small
      have only : s = {i} := by
        ext j
        simp only [Finset.mem_singleton]
        exact ⟨fun hj => Finset.card_le_one_iff.mp (by omega : s.card ≤ 1) hj hi,
          fun eq => eq ▸ hi⟩
      subst s
      exact unpaid ((singleton_survey_identifies_redress h i same).1 redressed)
    have deficit := lt_of_not_ge (fun covers => unpaid ((redress_iff_aid ..).2 covers))
    refine ⟨two, zero_le.trans_lt deficit, ?_⟩
    calc
      target + repairNeed h i ≤ good.habitat + good.aid i :=
        add_le_add area.symm.le ((redress_iff_aid ..).1 redressed)
      _ ≤ good.cost s :=
        add_le_add le_rfl (Finset.single_le_sum (fun k _ => (zero_le : 0 ≤ good.aid k)) hi)
      _ = budget := cost
  · rintro ⟨two, injured, funds⟩
    classical
    obtain ⟨j, hj, hji⟩ := s.exists_mem_ne two i
    let pay (recipient : Animal) : Mitigation Animal :=
      ⟨target, fun k => if k = recipient then budget - target else 0⟩
    have cost (k : Animal) (hk : k ∈ s) : (pay k).cost s = budget := by
      simpa [pay, Mitigation.cost, hk] using add_tsub_cancel_of_le (le_self_add.trans funds)
    refine ⟨pay i, pay j, rfl, cost i hi, (survey_eq_iff ..).2 ⟨rfl, (cost i hi).trans (cost j hj).symm⟩,
      (redress_iff_aid ..).2 ?_, ?_⟩
    · simpa [pay] using le_tsub_of_add_le_left funds
    · simpa [redress_iff_aid, pay, hji.symm] using injured.not_ge

/-- When one plan must redress every animal in the designated population, a plan
with the same survey can leave the focal injury unredressed exactly when there
is a second animal, the focal loss is positive, and the budget covers full repair
and the measured habitat area. -/
theorem ambiguous_redress_with_full_repair_iff {s : Finset Animal} {i : Animal} (hi : i ∈ s)
    (h : WelfareHistory Animal) (target budget : ℝ≥0) :
    (∃ good bad : Mitigation Animal, good.habitat = target ∧ good.cost s = budget ∧
      good.survey s h = bad.survey s h ∧ good.Adequate s h target ∧
      ¬ IndividualRedress (bad.outcome h) i) ↔
      2 ≤ s.card ∧ 0 < repairNeed h i ∧ (fullRepair h target).cost s ≤ budget := by
  constructor
  · rintro ⟨good, bad, area, cost, same, adequate, unpaid⟩
    obtain ⟨two, injured, _⟩ := (ambiguous_focal_redress_iff hi h target budget).1
      ⟨good, bad, area, cost, same, adequate.2 i hi, unpaid⟩
    exact ⟨two, injured, cost ▸ fullRepair_cost_le adequate⟩
  · rintro ⟨two, injured, funds⟩
    obtain ⟨good, bad, area, cost, same, adequate, _, unpaid⟩ :=
      equal_surveys_opposite_redress two hi h injured target (budget - (fullRepair h target).cost s)
    exact ⟨good, bad, area, cost.trans (add_tsub_cancel_of_le funds), same, adequate, unpaid⟩

/-- Three plans use five units. Reassigning relief preserves both survey readings.
Buying an extra unit of habitat increases area. Both changes leave one animal injured. -/
theorem fixed_budget_habitat_and_redress :
    let s : Finset Bool := {false, true}
    let h : WelfareHistory Bool := ⟨fun _ => 1, fun _ => 0, fun _ => 0⟩
    let repaired : Mitigation Bool := ⟨3, fun _ => 1⟩
    let diverted : Mitigation Bool := ⟨3, fun i => if i then 2 else 0⟩
    let expanded : Mitigation Bool := ⟨4, fun i => if i then 1 else 0⟩
    repaired.cost s = 5 ∧ diverted.cost s = 5 ∧ expanded.cost s = 5 ∧
      repaired.Adequate s h 3 ∧ repaired.survey s h = diverted.survey s h ∧
      repaired.habitat < expanded.habitat ∧ SubsequentRestoration (repaired.outcome h) false ∧
      ¬ IndividualRedress (diverted.outcome h) false ∧ ¬ IndividualRedress (expanded.outcome h) false := by
  norm_num [Mitigation.cost, Mitigation.Adequate, Mitigation.survey, Mitigation.outcome,
    IndividualRedress, SubsequentRestoration, WelfareHistory.loss]

end Mitigation

section Obligations

variable {Animal : Type*}

/-- The budget pays for a habitat and relief plan, current consumption, and
investment. Only investment delivers consumption at the future date. -/
def FundsObligations (s : Finset Animal) (h : WelfareHistory Animal)
    (target floor gross budget : ℝ≥0) : Prop :=
  ∃ (p : Mitigation Animal) (current saving : ℝ≥0), p.Adequate s h target ∧
    p.cost s + current + saving ≤ budget ∧
    CohortFloor floor ((current : ℝ) + saving) gross saving

private theorem funded_cohorts_iff (floor current saving gross : ℝ≥0) :
    CohortFloor floor ((current : ℝ) + saving) gross saving ↔ floor ≤ current ∧ floor ≤ gross * saving := by
  rw [cohortFloor_iff, add_sub_cancel_right]
  rfl

/-- Binding budget at positive productivity. The minimal plan delivers exactly
the target area, each animal's own loss, and the same floor to both cohorts. -/
def requiredBudget (s : Finset Animal) (h : WelfareHistory Animal) (target floor gross : ℝ≥0) : ℝ≥0 :=
  (fullRepair h target).cost s + floor + floor / gross

theorem fundsObligations_iff {s : Finset Animal} {h : WelfareHistory Animal}
    {target floor gross budget : ℝ≥0} (productive : 0 < gross) :
    FundsObligations s h target floor gross budget ↔ requiredBudget s h target floor gross ≤ budget := by
  constructor
  · rintro ⟨p, c, x, adequate, budgeted, fair⟩
    obtain ⟨hc, hx⟩ := (funded_cohorts_iff ..).1 fair
    have save : floor / gross ≤ x := (div_le_iff₀ productive).2 (by simpa [mul_comm] using hx)
    exact (add_le_add (add_le_add (fullRepair_cost_le adequate) hc) save).trans budgeted
  · intro funds
    refine ⟨fullRepair h target, floor, floor / gross, fullRepair_adequate .., funds,
      (funded_cohorts_iff ..).2 ⟨le_rfl, ?_⟩⟩
    rw [mul_div_cancel₀ _ productive.ne']

/-- At zero productivity any positive future floor is infeasible even with
unbounded habitat funding. A zero floor leaves precisely the mitigation cost. -/
theorem zero_return_funding_iff (s : Finset Animal) (h : WelfareHistory Animal) (target floor budget : ℝ≥0) :
    FundsObligations s h target floor 0 budget ↔ floor = 0 ∧ (fullRepair h target).cost s ≤ budget := by
  constructor
  · rintro ⟨p, c, x, adequate, paid, fair⟩
    obtain ⟨_, later⟩ := (funded_cohorts_iff ..).1 fair
    simp only [zero_mul, nonpos_iff_eq_zero] at later
    exact ⟨later, (fullRepair_cost_le adequate).trans ((le_self_add.trans le_self_add).trans paid)⟩
  · rintro ⟨rfl, funds⟩
    exact ⟨fullRepair h target, 0, 0, fullRepair_adequate .., by simpa using funds,
      (funded_cohorts_iff ..).2 (by simp)⟩

/-- After full mitigation, the greatest attainable common floor is the residual
budget times the gross return divided by one plus that return. This includes zero productivity. -/
theorem attainable_floor_iff (s : Finset Animal) (h : WelfareHistory Animal) (target floor gross budget : ℝ≥0) :
    FundsObligations s h target floor gross budget ↔
      (fullRepair h target).cost s ≤ budget ∧
      (floor : ℝ) ≤ ((budget : ℝ) - (fullRepair h target).cost s) * gross / (1 + gross) := by
  by_cases hg : gross = 0
  · subst gross
    have zero_floor : (floor : ℝ) ≤ 0 ↔ floor = 0 := by
      exact_mod_cast (nonpos_iff_eq_zero : floor ≤ 0 ↔ floor = 0)
    simp [zero_return_funding_iff, zero_floor, and_comm]
  have productive := pos_of_ne_zero hg
  let cost := (fullRepair h target).cost s
  rw [fundsObligations_iff productive]
  change (cost : ℝ) + floor + (floor : ℝ) / gross ≤ budget ↔
    (cost : ℝ) ≤ budget ∧ (floor : ℝ) ≤ ((budget : ℝ) - cost) * gross / (1 + gross)
  have hg' : (0 : ℝ) < gross := productive
  rw [le_div_iff₀ (by positivity : 0 < 1 + (gross : ℝ))]
  constructor
  · intro funds
    have bound : (floor : ℝ) / gross ≤ (budget : ℝ) - cost - floor := by linarith
    exact ⟨by linarith [floor.coe_nonneg, div_nonneg floor.coe_nonneg hg'.le],
      by nlinarith [(div_le_iff₀ hg').1 bound]⟩
  · rintro ⟨_, bound⟩
    have spare : (floor : ℝ) / gross ≤ (budget : ℝ) - cost - floor :=
      (div_le_iff₀ hg').2 (by nlinarith)
    linarith

/-- A live harvest schedule can meet the specified budget test at each date. -/
def PerpetualBudget (reserve initial growth : ℝ≥0) (test : ℝ≥0 → Prop) : Prop :=
  ∃ harvest : ℕ → ℝ≥0,
    (∀ n, trajectory reserve initial harvest (fun _ => growth) n ≠ none) ∧
    ∀ n, test (harvest n)

/-- Each harvest finances an instance of the same project for a current and a
future cohort. Each date may use a different allocation. -/
abbrev PerpetuallyFunded (s : Finset Animal) (h : WelfareHistory Animal)
    (target floor gross reserve initial growth : ℝ≥0) : Prop :=
  PerpetualBudget reserve initial growth (FundsObligations s h target floor gross)

/-- Exact joint frontier for a live ecological stock, habitat, individual animal
redress, and intergenerational sufficiency under repeated identical obligations. -/
theorem perpetuallyFunded_iff {s : Finset Animal} {h : WelfareHistory Animal}
    {target floor gross reserve initial growth : ℝ≥0} (productive : 0 < gross) :
    PerpetuallyFunded s h target floor gross reserve initial growth ↔
      reserve + requiredBudget s h target floor gross ≤ initial ∧
      requiredBudget s h target floor gross ≤ growth := by
  rw [← sustainable_quota_iff]
  constructor
  · rintro ⟨harvest, live, funded⟩
    exact ⟨harvest, fun n => (fundsObligations_iff productive).1 (funded n), live⟩
  · rintro ⟨harvest, quota, live⟩
    exact ⟨harvest, live, fun n => (fundsObligations_iff productive).2 (quota n)⟩

/-- After mitigation, the whole residual budget is divided between cohorts.
Saving must maximize present value over every feasible division of that residual. -/
def EfficientFunding (s : Finset Animal) (h : WelfareHistory Animal)
    (target floor gross rate : ℝ≥0) (delay : ℕ) (budget : ℝ≥0) : Prop :=
  ∃ (p : Mitigation Animal) (current saving : ℝ≥0), p.Adequate s h target ∧
    p.cost s + current + saving = budget ∧
    CohortFloor floor ((current : ℝ) + saving) gross saving ∧
    IsMaxOn (savingValue rate delay ((current : ℝ) + saving) gross)
      (Set.Icc 0 ((current : ℝ) + saving)) saving

/-- With a positive cohort floor, compatibility with unconstrained saving
optimality pins down the gross return as well as the least budget. -/
theorem efficientFunding_iff {s : Finset Animal} {h : WelfareHistory Animal}
    {target floor gross rate budget : ℝ≥0} {delay : ℕ} (positiveFloor : 0 < floor) :
    EfficientFunding s h target floor gross rate delay budget ↔
      (gross : ℝ) = accumulation rate delay ∧ requiredBudget s h target floor gross ≤ budget := by
  have inRange (c x : ℝ≥0) : (x : ℝ) ∈ Set.Icc 0 ((c : ℝ) + x) :=
    ⟨x.coe_nonneg, by linarith [c.coe_nonneg]⟩
  constructor
  · rintro ⟨p, c, x, adequate, paid, fair, opt⟩
    have eq := (fair_optimum_iff rate delay (show (0 : ℝ) < floor from positiveFloor)
      (inRange c x) fair).1 opt
    have productive : 0 < gross := show (0 : ℝ) < gross from eq ▸ accumulation_pos rate delay
    exact ⟨eq, (fundsObligations_iff productive).1 ⟨p, c, x, adequate, paid.le, fair⟩⟩
  · rintro ⟨eq, funded⟩
    have productive : 0 < gross := show (0 : ℝ) < gross from eq ▸ accumulation_pos rate delay
    let excess := budget - requiredBudget s h target floor gross
    let c := floor + excess
    let x := floor / gross
    have paid : (fullRepair h target).cost s + c + x = budget := calc
      _ = requiredBudget s h target floor gross + excess := by
        dsimp [c, x, requiredBudget]
        ac_rfl
      _ = budget := add_tsub_cancel_of_le funded
    have fair : CohortFloor floor ((c : ℝ) + x) gross x :=
      (funded_cohorts_iff ..).2 ⟨le_self_add, by simp [x, mul_div_cancel₀ _ productive.ne']⟩
    exact ⟨fullRepair h target, c, x, fullRepair_adequate .., paid, fair,
      (fair_optimum_iff rate delay (show (0 : ℝ) < floor from positiveFloor) (inRange c x) fair).2 eq⟩

/-- A single characterization of discount efficiency, both cohort floors,
recipient-specific repair, habitat area, and perpetual ecological viability. -/
theorem perpetual_efficiency_iff {s : Finset Animal} {h : WelfareHistory Animal}
    {target floor gross rate reserve initial growth : ℝ≥0} {delay : ℕ} (positiveFloor : 0 < floor) :
    PerpetualBudget reserve initial growth (EfficientFunding s h target floor gross rate delay) ↔
      (gross : ℝ) = accumulation rate delay ∧
      reserve + requiredBudget s h target floor gross ≤ initial ∧
      requiredBudget s h target floor gross ≤ growth := by
  rw [← sustainable_quota_iff]
  constructor
  · rintro ⟨harvest, live, opt⟩
    exact ⟨((efficientFunding_iff positiveFloor).1 (opt 0)).1, harvest,
      fun n => ((efficientFunding_iff positiveFloor).1 (opt n)).2, live⟩
  · rintro ⟨eq, harvest, quota, live⟩
    exact ⟨harvest, live, fun n => (efficientFunding_iff positiveFloor).2 ⟨eq, quota n⟩⟩

/-- The input loss is one unit of observed acute distress. At the joint frontier
either physical bound can fail independently, even with all allocations adaptive. -/
theorem observed_injury_at_frontier :
    let h := (CommunityMember.animalTrace 1).welfare CommunityMember.animalProtocol
      (CommunityMember.animal_observed 1)
    let program := PerpetuallyFunded (Finset.univ : Finset Unit) h 2 2 2 1
    program 7 6 ∧ ¬ program 6 6 ∧ ¬ program 7 5 ∧
      ∀ rate, PerpetualBudget 1 7 6 (EfficientFunding Finset.univ h 2 2 2 rate 1) ↔ rate = 1 := by
  dsimp only
  have need : repairNeed ((CommunityMember.animalTrace 1).welfare CommunityMember.animalProtocol
      (CommunityMember.animal_observed 1)) () = 1 :=
    Subtype.ext (CommunityMember.animal_relief_preserves_experienced_loss 1).1
  norm_num [perpetuallyFunded_iff (by norm_num : (0 : ℝ≥0) < 2),
    perpetual_efficiency_iff (by norm_num : (0 : ℝ≥0) < 2), requiredBudget,
    Mitigation.cost, fullRepair, need, accumulation]
  intro rate
  constructor
  · intro eq
    exact_mod_cast (show (rate : ℝ) = 1 by linarith)
  · rintro rfl
    norm_num

end Obligations

end
end DDF.Extensions.IntergenerationalObligationsAndEcology
