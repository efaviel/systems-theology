import DDF.Foundations.AgencyChoiceAndIncentives
import DDF.Foundations.ResourceAllocationAndFairness
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics

/-!
# Polycentric governance of a renewable commons

A finite set of harvesters chooses simultaneous withdrawals from a common stock.
One unit is a member's harvest capacity in a season of full availability. The
resource has an ecological yield independent of the assigned quotas. Near
extinction, regeneration and member harvests scale by the same availability.
After these flows settle, an outside resident can request some of the remaining
stock. The access rule determines whether this request succeeds.

Members receive the value of their own harvest and share the value of net stock
growth equally. A local authority can inspect a registered member and assess a
fine on the excess above quota. Equilibria are for the simultaneous seasonal
game. Welfare is the limit of time-average realized payoffs under stationary play.
-/

namespace DDF.Economics.CommonsGovernanceAndPolycentricRules

open scoped BigOperators Topology
open Filter
open DDF.Foundations.AgencyChoiceAndIncentives (StrictDominance)

noncomputable section

abbrev Action := Set.Icc (0 : ℝ) 1
abbrev Profile (n : ℕ) := Fin n → Action

def capacity : Action := ⟨1, by norm_num, le_rfl⟩
def intensive {n : ℕ} : Profile n := fun _ ↦ capacity

def harvest {n : ℕ} (p : Profile n) : ℝ := ∑ i, (p i : ℝ)

/-- A positive quota and some spare capacity are available to every member. -/
structure Commons (n : ℕ) where
  members_pos : 0 < n
  quota : Profile n
  quota_pos : ∀ i, 0 < (quota i : ℝ)
  quota_lt_cap : ∀ i, (quota i : ℝ) < 1
  renewableYield : ℝ
  yield_nonneg : 0 ≤ renewableYield
  yield_lt_capacity : renewableYield < harvest (intensive : Profile n)
  price : Fin n → ℝ
  depletionValue : ℝ
  depletion_nonneg : 0 ≤ depletionValue

namespace Commons

variable {n : ℕ} (G : Commons n)

abbrev sustainableYield := G.renewableYield

/-- Physical loss in one fully productive season at maximum extraction. -/
def overdraft := harvest (intensive : Profile n) - G.sustainableYield

theorem overdraft_pos : 0 < G.overdraft := sub_pos.mpr G.yield_lt_capacity

/-- Full productivity above one maximum overdraft, proportional productivity below it. -/
def availability (stock : ℝ) : ℝ := min (max 0 stock) G.overdraft / G.overdraft

theorem availability_mem_Icc (stock : ℝ) : G.availability stock ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨div_nonneg (le_min (le_max_left ..) G.overdraft_pos.le) G.overdraft_pos.le,
    (div_le_one G.overdraft_pos).mpr (min_le_right ..)⟩

theorem availability_pos {stock : ℝ} (hx : 0 < stock) : 0 < G.availability stock :=
  div_pos (lt_min (hx.trans_le (le_max_right ..)) G.overdraft_pos) G.overdraft_pos

theorem availability_budget (stock : ℝ) :
    G.availability stock * G.overdraft = min (max 0 stock) G.overdraft :=
  div_mul_cancel₀ _ G.overdraft_pos.ne'

def realizedHarvest (stock : ℝ) (p : Profile n) (i : Fin n) := G.availability stock * (p i : ℝ)
def renewal (stock : ℝ) := G.availability stock * G.sustainableYield

theorem realizedHarvest_nonneg (stock : ℝ) (p : Profile n) (i : Fin n) :
    0 ≤ G.realizedHarvest stock p i := mul_nonneg (G.availability_mem_Icc stock).1 (p i).property.1

theorem renewal_nonneg (stock : ℝ) : 0 ≤ G.renewal stock :=
  mul_nonneg (G.availability_mem_Icc stock).1 G.yield_nonneg

/-- Positive growth is a common dividend. Each member bears one equal share of losses. -/
def privateGain (i : Fin n) := G.price i - G.depletionValue / n

def excess (i : Fin n) (a : Action) : ℝ := max 0 ((a : ℝ) - G.quota i)

/-- Rates are expected fines per unit of realized excess harvest. -/
def payoff (rate : Fin n → ℝ) (stock : ℝ) (i : Fin n) (p : Profile n) : ℝ :=
  G.availability stock * (G.price i * (p i : ℝ) +
    G.depletionValue / n * (G.sustainableYield - harvest p) - rate i * G.excess i (p i))

def Nash (u : Fin n → Profile n → ℝ) (p : Profile n) : Prop :=
  ∀ i a, u i (Function.update p i a) ≤ u i p

def StrictNash (u : Fin n → Profile n → ℝ) (p : Profile n) : Prop :=
  ∀ i a, a ≠ p i → u i (Function.update p i a) < u i p

/-- Strictly dominant actions give a strict equilibrium and identify every weak equilibrium. -/
theorem equilibria_of_dominance {u : Fin n → Profile n → ℝ} {d : Profile n}
    (h : ∀ i, StrictDominance (fun a p ↦ u i (Function.update p i a)) (d i)) :
    StrictNash u d ∧ ∀ p, Nash u p ↔ p = d := by
  have hs : StrictNash u d := by
    intro i a ha
    simpa using h i d a ha
  refine ⟨hs, fun p ↦ ⟨?_, ?_⟩⟩
  · intro hp
    funext i
    by_contra hne
    have better := h i p (p i) hne
    simp only [Function.update_eq_self] at better
    exact better.not_ge (hp i (d i))
  · intro heq
    subst p
    intro i a
    by_cases he : a = d i
    · simp [he]
    · exact (hs i a he).le

private theorem sum_replace_diff (f : Fin n → Action → ℝ) (p : Profile n) (i : Fin n) (a b : Action) :
    (∑ j, f j (Function.update p i b j)) - ∑ j, f j (Function.update p i a j) =
      f i b - f i a := by
  have replace (c : Action) :
      (∑ j, f j (Function.update p i c j)) = f i c + ∑ j ∈ Finset.univ.erase i, f j (p j) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), Function.update_self]
    congr 1
    exact Finset.sum_congr rfl fun j hj ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [replace, replace]
  ring

private theorem harvest_replace_diff (p : Profile n) (i : Fin n) (a b : Action) :
    harvest (Function.update p i b) - harvest (Function.update p i a) = (b : ℝ) - a :=
  sum_replace_diff (fun _ c ↦ (c : ℝ)) p i a b

/-- The externality borne by the deviator is exactly one population share. -/
theorem unilateral_gain (rate : Fin n → ℝ) (stock : ℝ) (p : Profile n) (i : Fin n)
    (a b : Action) :
    G.payoff rate stock i (Function.update p i b) - G.payoff rate stock i (Function.update p i a) =
      G.availability stock * (G.privateGain i * ((b : ℝ) - a) -
        rate i * (G.excess i b - G.excess i a)) := by
  simp only [payoff, Function.update_self, privateGain]
  have hh := harvest_replace_diff p i a b
  rw [show harvest (Function.update p i b) =
    harvest (Function.update p i a) + ((b : ℝ) - a) by linarith]
  ring

/-- Summing open-access payoffs charges the entire depletion cost to the population. -/
theorem aggregate_unilateral_gain (stock : ℝ) (p : Profile n) (i : Fin n) (a b : Action) :
    (∑ j, G.payoff 0 stock j (Function.update p i b)) -
      ∑ j, G.payoff 0 stock j (Function.update p i a) =
      G.availability stock * ((G.price i - G.depletionValue) * ((b : ℝ) - a)) := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr G.members_pos.ne'
  have total (q : Profile n) :
      (∑ j, G.payoff 0 stock j q) = G.availability stock *
        ((∑ j, G.price j * (q j : ℝ)) + G.depletionValue * (G.renewableYield - harvest q)) := by
    simp [payoff, ← Finset.mul_sum, Finset.sum_add_distrib, nsmul_eq_mul, ← mul_assoc,
      mul_div_cancel₀, hn]
  rw [total, total]
  have revenue := sum_replace_diff (fun j c ↦ G.price j * (c : ℝ)) p i a b
  have quantity := harvest_replace_diff p i a b
  rw [sub_eq_iff_eq_add.mp revenue, sub_eq_iff_eq_add.mp quantity]
  ring

/-- With at least two members, an increase in extraction imposes part of the loss
on other members. Its aggregate gain is strictly below the deviator's own gain. -/
theorem shared_depletion_externality (hn : 2 ≤ n) (hv : 0 < G.depletionValue)
    {stock : ℝ} (hx : 0 < stock) (p : Profile n) (i : Fin n) {a b : Action} (hab : (a : ℝ) < b) :
    (∑ j, G.payoff 0 stock j (Function.update p i b)) - (∑ j, G.payoff 0 stock j (Function.update p i a)) <
      G.payoff 0 stock i (Function.update p i b) - G.payoff 0 stock i (Function.update p i a) := by
  rw [G.aggregate_unilateral_gain, G.unilateral_gain]
  simp only [Pi.zero_apply, zero_mul, sub_zero, privateGain]
  apply mul_lt_mul_of_pos_left _ (G.availability_pos hx)
  apply mul_lt_mul_of_pos_right _ (sub_pos.mpr hab)
  exact sub_lt_sub_left (div_lt_self hv (by exact_mod_cast (show 1 < n from hn))) _

theorem intensive_dominates {stock : ℝ} (hx : 0 < stock) (i : Fin n)
    (hm : 0 < G.privateGain i) :
    StrictDominance (fun a p ↦ G.payoff 0 stock i (Function.update p i a)) capacity := by
  intro p a ha
  apply sub_pos.mp
  rw [G.unilateral_gain]
  have hlt : (a : ℝ) < 1 := lt_of_le_of_ne a.property.2 (fun h ↦ ha (Subtype.ext h))
  simpa [capacity] using mul_pos (G.availability_pos hx) (mul_pos hm (sub_pos.mpr hlt))

/-- Below the quota a member gains from harvesting more. Above it the expected fine
reverses the marginal incentive. These comparisons hold against every rival profile. -/
theorem quota_dominates {rate : Fin n → ℝ} {stock : ℝ} (hx : 0 < stock) (i : Fin n)
    (hm : 0 < G.privateGain i) (hr : G.privateGain i < rate i) :
    StrictDominance (fun a p ↦ G.payoff rate stock i (Function.update p i a)) (G.quota i) := by
  intro p a ha
  apply sub_pos.mp
  rw [G.unilateral_gain]
  apply mul_pos (G.availability_pos hx)
  have hne : (a : ℝ) ≠ G.quota i := fun e ↦ ha (Subtype.ext e)
  rcases lt_or_gt_of_ne hne with h | h
  · simpa [excess, max_eq_left (sub_nonpos.mpr h.le)] using mul_pos hm (sub_pos.mpr h)
  · simp only [excess, sub_self, max_self, max_eq_right (sub_nonneg.mpr h.le), zero_sub]
    nlinarith [mul_pos (sub_pos.mpr hr) (sub_pos.mpr h)]

/-- A member facing a subthreshold fine profits from a deviation to capacity. -/
theorem capacity_profitable_of_rate_lt {rate : Fin n → ℝ} {stock : ℝ} (hx : 0 < stock)
    (i : Fin n) (hr : rate i < G.privateGain i) :
    G.payoff rate stock i G.quota < G.payoff rate stock i (Function.update G.quota i capacity) := by
  have h := G.unilateral_gain rate stock G.quota i (G.quota i) capacity
  rw [Function.update_eq_self] at h
  apply sub_pos.mp
  rw [h]
  simp only [excess, capacity, sub_self, max_self, sub_zero, max_eq_right (sub_nonneg.mpr (G.quota_lt_cap i).le),
    ← sub_mul]
  exact mul_pos (G.availability_pos hx) (mul_pos (sub_pos.mpr hr) (sub_pos.mpr (G.quota_lt_cap i)))

/-- Even a single member at the threshold can erase strictness. Testing the deviation
to capacity recovers the exact necessary expected fine at every jurisdiction. -/
theorem strict_quota_iff {rate : Fin n → ℝ} {stock : ℝ} (hx : 0 < stock)
    (hm : ∀ i, 0 < G.privateGain i) :
    StrictNash (G.payoff rate stock) G.quota ↔ ∀ i, G.privateGain i < rate i := by
  constructor
  · intro hs i
    have hcap := G.quota_lt_cap i
    have hn : capacity ≠ G.quota i := fun e ↦ hcap.ne (congrArg Subtype.val e).symm
    have hl := sub_neg.mpr (hs i capacity hn)
    have hdiff := G.unilateral_gain rate stock G.quota i (G.quota i) capacity
    rw [Function.update_eq_self] at hdiff
    rw [hdiff] at hl
    have h := neg_of_mul_neg_right hl (G.availability_pos hx).le
    simp only [excess, capacity, sub_self, max_self, sub_zero, max_eq_right (sub_nonneg.mpr hcap.le)]
      at h
    by_contra! hle
    nlinarith [mul_nonneg (sub_nonneg.mpr hle) (sub_nonneg.mpr hcap.le)]
  · intro hr
    exact (equilibria_of_dominance (fun i ↦ G.quota_dominates hx i (hm i) (hr i))).1

/-- At the threshold, any harvest from quota up to capacity is a best response to
every rival profile. Every action strictly below quota leaves income on the table. -/
theorem threshold_best_response_iff {rate : Fin n → ℝ} {stock : ℝ} (hx : 0 < stock)
    (p : Profile n) (i : Fin n) (hm : 0 < G.privateGain i) (hr : rate i = G.privateGain i)
    (a : Action) :
    (∀ b, G.payoff rate stock i (Function.update p i b) ≤ G.payoff rate stock i (Function.update p i a)) ↔
      (G.quota i : ℝ) ≤ a := by
  have trunc (c : Action) : (c : ℝ) - G.excess i c = min (c : ℝ) (G.quota i) := by
    rcases le_total (c : ℝ) (G.quota i) with h | h
    · simp [excess, max_eq_left (sub_nonpos.mpr h), min_eq_left h]
    · simp [excess, max_eq_right (sub_nonneg.mpr h), min_eq_right h]
  have compare (b : Action) :
      G.payoff rate stock i (Function.update p i b) ≤ G.payoff rate stock i (Function.update p i a) ↔
        min (b : ℝ) (G.quota i) ≤ min (a : ℝ) (G.quota i) := by
    rw [← sub_nonpos, G.unilateral_gain, hr, ← mul_sub, ← not_lt,
      mul_pos_iff_of_pos_left (G.availability_pos hx), mul_pos_iff_of_pos_left hm, not_lt,
      ← trunc, ← trunc]
    constructor <;> intro h <;> linarith
  constructor
  · intro h
    have hb := (compare (G.quota i)).mp (h _)
    simpa using hb
  · intro h b
    exact (compare b).mpr (by rw [min_eq_right h]; exact min_le_right ..)

/-- A fixed profile is played each season. Renewal and harvest share the same availability. -/
def nextStock (stock : ℝ) (p : Profile n) : ℝ :=
  stock - G.availability stock * (harvest p - G.sustainableYield)

theorem stock_balance (stock : ℝ) (p : Profile n) :
    G.nextStock stock p = stock + G.renewal stock - ∑ i, G.realizedHarvest stock p i := by
  simp only [nextStock, renewal, realizedHarvest, ← Finset.mul_sum, harvest, sustainableYield]
  ring

theorem nextStock_nonneg {stock : ℝ} (hx : 0 ≤ stock) (p : Profile n) :
    0 ≤ G.nextStock stock p := by
  have hc : harvest p ≤ harvest intensive := Finset.sum_le_sum fun i _ ↦ (p i).property.2
  have hav := (G.availability_mem_Icc stock).1
  have hb := mul_le_mul_of_nonneg_left (sub_le_sub_right hc G.sustainableYield) hav
  change G.availability stock * (harvest p - G.sustainableYield) ≤ G.availability stock * G.overdraft at hb
  rw [G.availability_budget, max_eq_right hx] at hb
  exact sub_nonneg.mpr (hb.trans (min_le_left ..))

def stockPath (p : Profile n) (initial : ℝ) : ℕ → ℝ
  | 0 => initial
  | t + 1 => G.nextStock (stockPath p initial t) p

theorem cooperative_stock (initial : ℝ) (t : ℕ) (hbudget : harvest G.quota = G.renewableYield) :
    G.stockPath G.quota initial t = initial := by
  induction t with
  | zero => rfl
  | succ t ih => simp [stockPath, nextStock, hbudget, ih]

theorem quota_stock_constant_iff {initial : ℝ} (hx : 0 < initial) :
    (∀ t, G.stockPath G.quota initial t = initial) ↔ harvest G.quota = G.renewableYield := by
  constructor
  · intro h
    have hstep := h 1
    change initial - G.availability initial * (harvest G.quota - G.renewableYield) = initial at hstep
    exact sub_eq_zero.mp ((mul_eq_zero.mp (sub_eq_self.mp hstep)).resolve_left (G.availability_pos hx).ne')
  · exact fun h t ↦ G.cooperative_stock initial t h

theorem quota_stock_drops_iff {stock : ℝ} (hx : 0 < stock) :
    G.nextStock stock G.quota < stock ↔ G.renewableYield < harvest G.quota := by
  change stock - G.availability stock * (harvest G.quota - G.renewableYield) < stock ↔ _
  rw [sub_lt_self_iff, mul_pos_iff_of_pos_left (G.availability_pos hx), sub_pos]

theorem intensive_stock {initial : ℝ} (hx : 0 ≤ initial) (t : ℕ) :
    G.stockPath intensive initial t = max 0 (initial - t * G.overdraft) := by
  induction t with
  | zero => simp [stockPath, hx]
  | succ t ih =>
    have step (x : ℝ) (hx' : 0 ≤ x) : G.nextStock x intensive = max 0 (x - G.overdraft) := by
      change x - G.availability x * G.overdraft = _
      rw [G.availability_budget, max_eq_right hx']
      rcases le_total x G.overdraft with h | h
      · simp [min_eq_left h, max_eq_left (sub_nonpos.mpr h)]
      · simp [min_eq_right h, max_eq_right (sub_nonneg.mpr h)]
    rw [stockPath, ih, step _ (le_max_left ..), Nat.cast_succ, add_mul, one_mul]
    by_cases h : 0 ≤ initial - (t : ℝ) * G.overdraft
    · rw [max_eq_right h, sub_sub]
    · rw [max_eq_left (le_of_not_ge h), zero_sub, max_eq_left (neg_nonpos.mpr G.overdraft_pos.le),
        max_eq_left (by linarith [G.overdraft_pos])]

/-- The first season at or beyond the depletion horizon has zero stock, as does every later one. -/
theorem finite_collapse {initial : ℝ} (hx : 0 ≤ initial) :
    ∃ T : ℕ, ∀ t ≥ T, G.stockPath intensive initial t = 0 := by
  obtain ⟨T, hT⟩ := exists_nat_ge (initial / G.overdraft)
  refine ⟨T, fun t ht ↦ ?_⟩
  rw [G.intensive_stock hx, max_eq_left]
  exact sub_nonpos.mpr ((div_le_iff₀ G.overdraft_pos).mp (hT.trans (Nat.cast_le.mpr ht)))

/-- A positive private margin selects the unique open-access equilibrium at any live stock. -/
theorem open_access_equilibria {initial : ℝ} (hx : 0 < initial) (hm : ∀ i, 0 < G.privateGain i) :
    StrictNash (G.payoff 0 initial) intensive ∧
    ∀ p, Nash (G.payoff 0 initial) p ↔ p = intensive := by
  exact equilibria_of_dominance fun i ↦ G.intensive_dominates hx i (hm i)

/-- Every open-access Nash profile overdrafts the live resource. Stationary play exhausts it. -/
theorem open_access_tragedy {initial : ℝ} (hx : 0 < initial)
    (hm : ∀ i, 0 < G.privateGain i) {p : Profile n} (hp : Nash (G.payoff 0 initial) p) :
    G.renewal initial < ∑ i, G.realizedHarvest initial p i ∧
      ∃ T : ℕ, ∀ t ≥ T, G.stockPath p initial t = 0 := by
  obtain rfl := ((G.open_access_equilibria hx hm).2 p).mp hp
  refine ⟨?_, G.finite_collapse hx.le⟩
  simpa only [renewal, realizedHarvest, ← Finset.mul_sum, harvest] using
    mul_lt_mul_of_pos_left (sub_pos.mp G.overdraft_pos) (G.availability_pos hx)

/-- The limiting criterion averages actual seasonal payoffs along the induced stock path. -/
def periodWelfare (rate : Fin n → ℝ) (p : Profile n) (initial : ℝ) (i : Fin n) (t : ℕ) :=
  G.payoff rate (G.stockPath p initial t) i p

def meanWelfare (rate : Fin n → ℝ) (p : Profile n) (initial : ℝ) (i : Fin n) (T : ℕ) :=
  (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, G.periodWelfare rate p initial i t

def quotaIncome (initial : ℝ) (i : Fin n) :=
  G.availability initial * (G.price i * (G.quota i : ℝ))

/-- The finite transient preceding exhaustion contributes zero to limiting average welfare. -/
theorem open_mean_tends_to_zero {initial : ℝ} (hx : 0 ≤ initial) (i : Fin n) :
    Tendsto (G.meanWelfare 0 intensive initial i) atTop (𝓝 0) := by
  apply Filter.Tendsto.cesaro
  apply tendsto_const_nhds.congr'
  obtain ⟨T, hT⟩ := G.finite_collapse hx
  apply eventually_atTop.mpr ⟨T, fun t ht ↦ ?_⟩
  simp [periodWelfare, hT t ht, payoff, availability, G.overdraft_pos.le]

theorem quota_mean_tends_to_income (rate : Fin n → ℝ) (initial : ℝ) (i : Fin n)
    (hbudget : harvest G.quota = G.renewableYield) :
    Tendsto (G.meanWelfare rate G.quota initial i) atTop (𝓝 (G.quotaIncome initial i)) := by
  apply Filter.Tendsto.cesaro
  apply tendsto_const_nhds.congr
  intro t
  simp [periodWelfare, fun t ↦ G.cooperative_stock initial t hbudget, quotaIncome, payoff,
    sustainableYield, hbudget, excess]

end Commons

/-- The registry identifies every authorized user in an ambient population and assigns
exactly one competent local center to that user's extraction. -/
structure Registry (n : ℕ) (Resident Center : Type*) where
  holder : Fin n ↪ Resident
  home : Fin n → Center

namespace Registry

variable {n : ℕ} {Resident Center : Type*} (R : Registry n Resident Center)

/-- The ledger records the member profile's realized harvest under each holder's name. -/
def withdrawal (G : Commons n) (stock : ℝ) (p : Profile n) (r : Resident) : ℝ := by
  classical
  exact ∑ i, if R.holder i = r then G.realizedHarvest stock p i else 0

theorem member_withdrawal (G : Commons n) (stock : ℝ) (p : Profile n) (i : Fin n) :
    R.withdrawal G stock p (R.holder i) = G.realizedHarvest stock p i := by
  classical
  simp [withdrawal, R.holder.injective.eq_iff]

theorem outsider_booked_withdrawal (G : Commons n) (stock : ℝ) (p : Profile n) {r : Resident}
    (hr : r ∉ Set.range R.holder) : R.withdrawal G stock p r = 0 := by
  classical
  exact Finset.sum_eq_zero fun i _ ↦ ite_eq_right (fun e ↦ hr ⟨i, e⟩)

/-- The original name for the identity about registered accounts. -/
theorem outsider_withdrawal (G : Commons n) (stock : ℝ) (p : Profile n) {r : Resident}
    (hr : r ∉ Set.range R.holder) : R.withdrawal G stock p r = 0 :=
  R.outsider_booked_withdrawal G stock p hr

/-- Balanced quotas allocate the full renewal through registered accounts. -/
theorem quota_allocation (G : Commons n) (stock : ℝ) (hbudget : harvest G.quota = G.renewableYield) :
    (∑ i, R.withdrawal G stock G.quota (R.holder i)) = G.renewal stock ∧
      ∀ r ∉ Set.range R.holder, R.withdrawal G stock G.quota r = 0 := by
  constructor
  · simp only [R.member_withdrawal, Commons.realizedHarvest, ← Finset.mul_sum]
    exact congrArg (G.availability stock * ·) hbudget
  · exact fun _ hr ↦ R.outsider_booked_withdrawal G stock G.quota hr

def membersOnly (r : Resident) : Prop := r ∈ Set.range R.holder

/-- An outside request is served from the stock remaining after member harvest and
renewal. Registered harvest has already been charged to the member profile. -/
def outsideExtraction (G : Commons n) (access : Resident → Prop) (stock : ℝ)
    (p : Profile n) (r : Resident) (request : Action) : ℝ := by
  classical
  exact if r ∉ Set.range R.holder ∧ access r then
    min (request : ℝ) (max 0 (G.nextStock stock p)) else 0

def nextStockWithAccess (G : Commons n) (access : Resident → Prop) (stock : ℝ)
    (p : Profile n) (r : Resident) (request : Action) : ℝ :=
  G.nextStock stock p - R.outsideExtraction G access stock p r request

theorem stock_balance (G : Commons n) (access : Resident → Prop) (stock : ℝ)
    (p : Profile n) (r : Resident) (request : Action) :
    R.nextStockWithAccess G access stock p r request =
      stock + G.renewal stock - ∑ i, G.realizedHarvest stock p i -
        R.outsideExtraction G access stock p r request := by
  rw [nextStockWithAccess, G.stock_balance]

theorem nextStockWithAccess_nonneg (G : Commons n) (access : Resident → Prop) {stock : ℝ}
    (hx : 0 ≤ stock) (p : Profile n) (r : Resident) (request : Action) :
    0 ≤ R.nextStockWithAccess G access stock p r request := by
  have h := G.nextStock_nonneg hx p
  apply sub_nonneg.mpr
  unfold outsideExtraction
  split_ifs
  · simp [max_eq_right h]
  · exact h

theorem membersOnly_blocks (G : Commons n) (stock : ℝ) (p : Profile n) (r : Resident)
    (request : Action) : R.outsideExtraction G R.membersOnly stock p r request = 0 := by
  classical
  exact ite_eq_right (fun h ↦ h.1 h.2)

/-- Opening the gate to an outsider with positive demand strictly reduces live
stock even when the members exactly balance renewal. -/
theorem permitted_outsider_depletes (G : Commons n) {access : Resident → Prop} {stock : ℝ}
    (hx : 0 < stock) (hbudget : harvest G.quota = G.renewableYield) {r : Resident}
    (hr : r ∉ Set.range R.holder) (ha : access r) {request : Action} (hd : 0 < (request : ℝ)) :
    R.nextStockWithAccess G access stock G.quota r request < stock := by
  have h : G.nextStock stock G.quota = stock := G.cooperative_stock stock 1 hbudget
  simp only [nextStockWithAccess, outsideExtraction, hr, ha, h, max_eq_right hx.le]
  exact sub_lt_self _ (lt_min hd hx)

/-- A sequence of outside residents and requests can vary from season to season. -/
def stockPathWithAccess (G : Commons n) (access : Resident → Prop) (p : Profile n)
    (initial : ℝ) (r : ℕ → Resident) (request : ℕ → Action) : ℕ → ℝ
  | 0 => initial
  | t + 1 => R.nextStockWithAccess G access (stockPathWithAccess G access p initial r request t)
      p (r t) (request t)

theorem membersOnly_stockPath (G : Commons n) (p : Profile n) (initial : ℝ)
    (r : ℕ → Resident) (request : ℕ → Action) (t : ℕ) :
    R.stockPathWithAccess G R.membersOnly p initial r request t = G.stockPath p initial t := by
  induction t with
  | zero => rfl
  | succ t ih => simp [stockPathWithAccess, nextStockWithAccess, R.membersOnly_blocks, ih, Commons.stockPath]

end Registry

/-- An inspection probability and a per-unit fine increasing with prior violations. -/
structure LocalRule where
  inspection : Set.Icc (0 : ℝ) 1
  firstFine : ℝ
  first_nonneg : 0 ≤ firstFine
  increment : ℝ
  increment_pos : 0 < increment

namespace LocalRule

def sanction (L : LocalRule) (record : ℕ) : ℝ := L.firstFine + record * L.increment

/-- Positive inspection probability makes escalation strict in expected as well as nominal cost. -/
theorem expected_sanction_strictMono (L : LocalRule) (hq : 0 < (L.inspection : ℝ)) :
    StrictMono (fun k : ℕ ↦ (L.inspection : ℝ) * L.sanction k) := by
  intro k l h
  apply mul_lt_mul_of_pos_left _ hq
  exact add_lt_add_right (mul_lt_mul_of_pos_right (Nat.cast_lt.mpr h) L.increment_pos) _

end LocalRule

namespace Registry

variable {n : ℕ} {Resident Center : Type*} (R : Registry n Resident Center)

/-- Centers select rules locally. An individual's record sets the fine at their assigned center. -/
def rate (rules : Center → LocalRule) (record : Fin n → ℕ) (i : Fin n) : ℝ :=
  ((rules (R.home i)).inspection : ℝ) * (rules (R.home i)).sanction (record i)

end Registry

namespace Commons

variable {n : ℕ} {Resident Center : Type*} (G : Commons n)
  (R : Registry n Resident Center) (rules : Center → LocalRule)

/-- Effective local fines implement the quotas at every record. Ecological balance
and member-only access preserve stock even under repeated outside requests. -/
theorem ostrom_stabilization {initial : ℝ} (hx : 0 < initial)
    (hbudget : harvest G.quota = G.renewableYield)
    (hm : ∀ i, 0 < G.privateGain i)
    (hf : ∀ i, G.privateGain i < ((rules (R.home i)).inspection : ℝ) *
      (rules (R.home i)).firstFine) (record : Fin n → ℕ) :
    StrictNash (G.payoff (R.rate rules record) initial) G.quota ∧
    (∀ p, Nash (G.payoff (R.rate rules record) initial) p ↔ p = G.quota) ∧
    ((∑ i, R.withdrawal G initial G.quota (R.holder i)) = G.renewal initial ∧
      ∀ r ∉ Set.range R.holder, R.withdrawal G initial G.quota r = 0) ∧
    (∀ t, G.stockPath G.quota initial t = initial) ∧
    (∀ r request t, R.stockPathWithAccess G R.membersOnly G.quota initial r request t = initial) ∧
    ∀ i, 0 < G.quotaIncome initial i ∧
      Tendsto (G.meanWelfare 0 intensive initial i) atTop (𝓝 0) ∧
      Tendsto (G.meanWelfare (R.rate rules record) G.quota initial i)
        atTop (𝓝 (G.quotaIncome initial i)) := by
  have hr i : G.privateGain i < R.rate rules record i := by
    apply (hf i).trans_le
    apply mul_le_mul_of_nonneg_left _ (rules (R.home i)).inspection.property.1
    exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (rules (R.home i)).increment_pos.le)
  obtain ⟨hs, hu⟩ := equilibria_of_dominance fun i ↦ G.quota_dominates hx i (hm i) (hr i)
  refine ⟨hs, hu, R.quota_allocation G initial hbudget, fun t ↦ G.cooperative_stock initial t hbudget,
    fun r request t ↦ (R.membersOnly_stockPath G G.quota initial r request t).trans
      (G.cooperative_stock initial t hbudget),
    fun i ↦ ⟨?_, G.open_mean_tends_to_zero hx.le i, G.quota_mean_tends_to_income _ initial i hbudget⟩⟩
  have hcost : 0 ≤ G.depletionValue / n := div_nonneg G.depletion_nonneg (Nat.cast_nonneg _)
  have hprice := hcost.trans_lt (sub_pos.mp (hm i))
  exact mul_pos (G.availability_pos hx) (mul_pos hprice (G.quota_pos i))

end Commons

namespace TwoCenters

open Commons

/-- Two half-unit quotas, a unit price of three, and a common stock value of four. -/
def pool : Commons 2 where
  members_pos := by decide
  quota := fun _ ↦ ⟨1 / 2, by norm_num, by norm_num⟩
  quota_pos := by intro i; norm_num
  quota_lt_cap := by intro i; norm_num
  renewableYield := 1
  yield_nonneg := by norm_num
  yield_lt_capacity := by norm_num [harvest, intensive, capacity, Fin.sum_univ_two]
  price := fun _ ↦ 3
  depletionValue := 4
  depletion_nonneg := by norm_num

def registry : Registry 2 ℕ (Fin 2) := ⟨⟨Fin.val, Fin.val_injective⟩, id⟩

def west : LocalRule := ⟨⟨1 / 2, by norm_num, by norm_num⟩, 3, by norm_num, 1, by norm_num⟩
def east : LocalRule := ⟨⟨1 / 4, by norm_num, by norm_num⟩, 5, by norm_num, 2, by norm_num⟩

def rulesWith (westernRule : LocalRule) (center : Fin 2) : LocalRule :=
  if center = 0 then westernRule else east

private theorem margins (i : Fin 2) : 0 < pool.privateGain i := by
  norm_num [privateGain, pool]

private theorem balanced : harvest pool.quota = pool.renewableYield := by
  norm_num [harvest, pool, Fin.sum_univ_two]

/-- With the same quotas and half as much renewal, the first quota season loses half a unit. -/
theorem overallocated_quota_loss :
    let G : Commons 2 := { pool with
      renewableYield := 1 / 2
      yield_nonneg := by norm_num
      yield_lt_capacity := by norm_num [harvest, intensive, capacity, Fin.sum_univ_two] }
    G.nextStock 3 G.quota = 5 / 2 := by
  norm_num [nextStock, availability, overdraft, sustainableYield, harvest, intensive, capacity, pool,
    Fin.sum_univ_two]

/-- The same unbooked request consumes a unit at an open gate and none at a member-only gate. -/
theorem outside_request_changes_stock :
    registry.withdrawal pool 3 pool.quota 2 = 0 ∧
      registry.nextStockWithAccess pool (fun _ ↦ True) 3 pool.quota 2 capacity = 2 ∧
      registry.nextStockWithAccess pool registry.membersOnly 3 pool.quota 2 capacity = 3 := by
  have hr : 2 ∉ Set.range registry.holder := by
    rintro ⟨i, hi⟩
    change i.val = 2 at hi
    exact i.isLt.ne hi
  have h : pool.nextStock 3 pool.quota = 3 := pool.cooperative_stock 3 1 balanced
  refine ⟨registry.outsider_booked_withdrawal pool 3 pool.quota hr, ?_, ?_⟩
  · norm_num [Registry.nextStockWithAccess, Registry.outsideExtraction, hr, h, capacity]
  · rw [Registry.nextStockWithAccess, registry.membersOnly_blocks, h, sub_zero]

private theorem physical_gap : pool.overdraft = 1 := by
  norm_num [overdraft, sustainableYield, harvest, intensive, capacity, pool, Fin.sum_univ_two]

private theorem full_supply : pool.availability 3 = 1 := by
  norm_num [availability, physical_gap]

/-- From three units of stock, the commons is empty after three intensive seasons.
The two distinct centers sustain the initial stock and income of three halves per user. -/
theorem two_center_outcome (record : Fin 2 → ℕ) :
    StrictNash (pool.payoff 0 3) intensive ∧
    (∀ t : ℕ, pool.stockPath intensive 3 t = max 0 (3 - (t : ℝ))) ∧
    StrictNash (pool.payoff (registry.rate (rulesWith west) record) 3) pool.quota ∧
    (∀ t, pool.stockPath pool.quota 3 t = 3) ∧
    ∀ i, Tendsto (pool.meanWelfare 0 intensive 3 i) atTop (𝓝 0) ∧
      Tendsto (pool.meanWelfare (registry.rate (rulesWith west) record) pool.quota 3 i)
        atTop (𝓝 (3 / 2)) := by
  have hx : (0 : ℝ) < 3 := by norm_num
  obtain ⟨hs, _, _, hstock, _, hw⟩ := pool.ostrom_stabilization registry (rulesWith west) hx balanced margins
    (by intro i; fin_cases i <;> norm_num [privateGain, pool, registry, rulesWith, west, east,
                                          Fin.isValue]) record
  refine ⟨(pool.open_access_equilibria hx margins).1, fun t ↦ ?_, hs, hstock, fun i ↦ ?_⟩
  · simp [pool.intensive_stock hx.le, physical_gap]
  · have income : pool.quotaIncome 3 i = 3 / 2 := by
      rw [quotaIncome, full_supply]
      norm_num [pool]
    simpa only [income] using (hw i).2

/-- Weakening only the western center to exact indifference creates a tied deviation
at its first offense, although the eastern center still clears the threshold. -/
theorem threshold_tie :
    let rate := registry.rate (rulesWith {west with firstFine := 2, first_nonneg := by norm_num}) 0
    pool.privateGain 1 < rate 1 ∧
      pool.payoff rate 3 0 (Function.update pool.quota 0 capacity) = pool.payoff rate 3 0 pool.quota ∧
      ¬ StrictNash (pool.payoff rate 3) pool.quota := by
  dsimp only
  let rate := registry.rate (rulesWith {west with firstFine := 2, first_nonneg := by norm_num}) 0
  have hw : rate 0 = pool.privateGain 0 := by
    norm_num [rate, Registry.rate, registry, rulesWith, west, LocalRule.sanction, privateGain, pool]
  have he : pool.privateGain 1 < rate 1 := by
    norm_num [rate, Registry.rate, registry, rulesWith, east, LocalRule.sanction, privateGain, pool]
  refine ⟨he, ?_, fun hs ↦ hw.le.not_gt
    ((pool.strict_quota_iff (by norm_num : (0 : ℝ) < 3) margins).mp hs 0)⟩
  apply sub_eq_zero.mp
  have h := pool.unilateral_gain rate 3 pool.quota 0 (pool.quota 0) capacity
  rw [Function.update_eq_self, hw] at h
  norm_num [excess, capacity, pool, privateGain] at h ⊢
  exact h

/-- With zero local inspection the same deviation is strictly profitable even after
many recorded violations. The neighboring center cannot assess a western fine. -/
theorem unmonitored_center (record : Fin 2 → ℕ) :
    let rate := registry.rate (rulesWith {west with inspection := ⟨0, by norm_num, by norm_num⟩}) record
    pool.payoff rate 3 0 pool.quota < pool.payoff rate 3 0 (Function.update pool.quota 0 capacity) := by
  dsimp only
  let rate := registry.rate (rulesWith {west with inspection := ⟨0, by norm_num, by norm_num⟩}) record
  have hz : rate 0 = 0 := by simp [rate, Registry.rate, registry, rulesWith]
  exact pool.capacity_profitable_of_rate_lt (rate := rate) (by norm_num) 0 (hz.trans_lt (margins 0))

/-- Under home-center jurisdiction, covering both centers sustains quotas. With
inspection confined to the west, any western schedule leaves a profitable eastern deviation. -/
theorem local_jurisdiction_comparison (record : Fin 2 → ℕ) :
    registry.home 0 ≠ registry.home 1 ∧
      StrictNash (pool.payoff (registry.rate (rulesWith west) record) 3) pool.quota ∧
      ∀ limited : Fin 2 → LocalRule, ((limited (registry.home 1)).inspection : ℝ) = 0 →
        ¬ Nash (pool.payoff (registry.rate limited record) 3) pool.quota := by
  refine ⟨by decide, (two_center_outcome record).2.2.1, ?_⟩
  intro limited hzero hNash
  have hr : registry.rate limited record 1 = 0 := by simp [Registry.rate, hzero]
  exact (pool.capacity_profitable_of_rate_lt (by norm_num : (0 : ℝ) < 3) 1
    (hr.trans_lt (margins 1))).not_ge (hNash 1 capacity)

end TwoCenters

end

open Lean in
run_cmd do
  let root := `DDF.Economics.CommonsGovernanceAndPolycentricRules
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let owned := (← getEnv).constants.map₂.toList.filter fun (name, _) ↦
    root.isPrefixOf (privateToUserName name)
  unless owned.any (fun (name, _) ↦ name == ``Commons.ostrom_stabilization) do
    throwError "Expected the stabilization theorem in the dependency check"
  for (name, _) in owned do
    let extra := (← collectAxioms name).filter fun dep ↦ !allowed.contains dep
    unless extra.isEmpty do throwError "{name} depends on {extra}"

end DDF.Economics.CommonsGovernanceAndPolycentricRules
