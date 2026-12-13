import DDF.Foundations.DynamicalSystemsAndControl
import DDF.Foundations.ResourceAllocationAndFairness
import Mathlib

/-!
# Compound debt, sustainable repayment, and periodic principal relief

Interest accrues on the opening balance. A payment then comes out of the household's
capacity after living costs. The difference between capacity and payment is its cash
surplus for that period. Time is discrete, amounts are real, and there is no new borrowing.

At a positive rate, capacity divided by the rate is the balance on which an entire
period's capacity pays exactly the interest. Above it even the largest sustainable
payment leaves a growing shortfall. Below it a household can reserve cash in every
period and still finish paying the loan. Periodic relief is booked after the payment
at each positive multiple of the period, before interest accrues for the next period.
-/

namespace DDF.Economics.DebtUsuryAndJubileeResetDynamics

open Filter

noncomputable section

/-- Debt at the opening of period `t`, given the payments actually made. -/
def debt (r initial : ℝ) (pay : ℕ → ℝ) : ℕ → ℝ
  | 0 => initial
  | t + 1 => (1 + r) * debt r initial pay t - pay t

/-- The same sustainable capacity is available in each period. -/
def Feasible (capacity : ℝ) (pay : ℕ → ℝ) : Prop :=
  ∀ t, 0 ≤ pay t ∧ pay t ≤ capacity

/-- Cash left after living costs and the period's debt payment. -/
def surplus (capacity : ℝ) (pay : ℕ → ℝ) (t : ℕ) : ℝ :=
  capacity - pay t

/-- Increasing every payment, with the same rate and initial principal, lowers
the balance at every horizon. Only payments before the horizon matter. -/
theorem debt_comparison {r initial : ℝ} {p q : ℕ → ℝ} (hr : 0 ≤ 1 + r)
    (t : ℕ) (hpq : ∀ i < t, p i ≤ q i) : debt r initial q t ≤ debt r initial p t := by
  induction t with
  | zero => exact le_rfl
  | succ t ih =>
    exact sub_le_sub (mul_le_mul_of_nonneg_left
      (ih fun i hi => hpq i (Nat.lt_succ_of_lt hi)) hr) (hpq t (Nat.lt_succ_self t))

/-- The displacement from any fixed point compounds exactly at a constant payment. -/
theorem debt_fixed_payment (r initial fixed : ℝ) (t : ℕ) :
    debt r initial (fun _ => r * fixed) t =
      fixed + (1 + r) ^ t * (initial - fixed) := by
  induction t with
  | zero => simp [debt]
  | succ t ih => rw [debt, ih, pow_succ]; ring

/-- Paying the full capacity attains this geometric lower bound at every horizon. -/
theorem sharp_debt_lower_bound {r capacity initial : ℝ} {pay : ℕ → ℝ}
    (hr : 0 < r) (hp : Feasible capacity pay) (t : ℕ) :
    capacity / r + (1 + r) ^ t * (initial - capacity / r) ≤ debt r initial pay t := by
  rw [← debt_fixed_payment]
  apply debt_comparison (by linarith)
  intro i _
  simpa [mul_div_cancel₀ capacity hr.ne'] using (hp i).2

/-- At and above break-even, principal can never fall below its initial level. -/
theorem initial_le_debt {r capacity initial : ℝ} {pay : ℕ → ℝ}
    (hr : 0 < r) (hp : Feasible capacity pay) (h : capacity / r ≤ initial) (t : ℕ) :
    initial ≤ debt r initial pay t := by
  have hpow : (1 : ℝ) ≤ (1 + r) ^ t := one_le_pow₀ (by linarith)
  have hgap := mul_le_mul_of_nonneg_right hpow (sub_nonneg.mpr h)
  linarith [sharp_debt_lower_bound (initial := initial) hr hp t]

/-- Every feasible schedule leaves interest uncovered in every period, makes debt
strictly increase, and sends it to positive infinity. In particular it never pays off. -/
theorem debt_trap_escape_impossibility {r capacity initial : ℝ} {pay : ℕ → ℝ}
    (hr : 0 < r) (hp : Feasible capacity pay) (htrap : capacity < r * initial) :
    (∀ t, 0 < debt r initial pay t ∧ capacity < r * debt r initial pay t) ∧
      StrictMono (debt r initial pay) ∧ Tendsto (debt r initial pay) atTop atTop := by
  have hc := (hp 0).1.trans (hp 0).2
  have hfixed : 0 ≤ capacity / r := div_nonneg hc hr.le
  have hgap : capacity / r < initial := (div_lt_iff₀ hr).2 (by linarith)
  have floorAt := initial_le_debt hr hp hgap.le
  have uncovered (t : ℕ) : capacity < r * debt r initial pay t :=
    htrap.trans_le (mul_le_mul_of_nonneg_left (floorAt t) hr.le)
  refine ⟨fun t => ⟨(hfixed.trans_lt hgap).trans_le (floorAt t), uncovered t⟩, ?_, ?_⟩
  · apply strictMono_nat_of_lt_succ
    intro t
    rw [debt]
    linarith only [uncovered t, (hp t).2]
  · have power := tendsto_pow_atTop_atTop_of_one_lt (by linarith : 1 < 1 + r)
    have growth := power.atTop_mul_const (sub_pos.mpr hgap)
    apply tendsto_atTop_mono _ growth
    intro t
    linarith [sharp_debt_lower_bound (initial := initial) hr hp t]

/-! ## An amortization schedule that reserves household cash -/

/-- With principal at most `cap`, this amount can go to principal every period
while an equal amount of cash is kept in reserve. -/
def installment (r capacity cap : ℝ) : ℝ := (capacity - r * cap) / 2

/-- The final principal installment is truncated at the outstanding amount. -/
def remaining (principal step : ℝ) (t : ℕ) : ℝ := max 0 (principal - t * step)

/-- Pay interest on the current balance plus a principal installment. -/
def service (r principal step : ℝ) (t : ℕ) : ℝ :=
  r * remaining principal step t + min (remaining principal step t) step

theorem remaining_bounds {principal step : ℝ} (hd : 0 ≤ principal) (hs : 0 ≤ step)
    (t : ℕ) : 0 ≤ remaining principal step t ∧ remaining principal step t ≤ principal := by
  refine ⟨le_max_left .., max_le hd ?_⟩
  exact sub_le_self _ (mul_nonneg (Nat.cast_nonneg _) hs)

/-- The formula for the balance also accounts for a partial last payment. -/
theorem remaining_step {r principal step : ℝ} (hs : 0 ≤ step) (t : ℕ) :
    (1 + r) * remaining principal step t - service r principal step t =
      remaining principal step (t + 1) := by
  unfold service
  rw [show (1 + r) * remaining principal step t -
        (r * remaining principal step t + min (remaining principal step t) step) =
      remaining principal step t - min (remaining principal step t) step by ring]
  unfold remaining
  rw [Nat.cast_succ, add_mul, one_mul]
  rcases le_total (principal - t * step) 0 with h | h
  · rw [max_eq_left h, min_eq_left hs, max_eq_left (by linarith)]
    simp
  · rw [max_eq_right h]
    rcases le_total (principal - t * step) step with hlast | hfull
    · rw [min_eq_left hlast, max_eq_left (by linarith), sub_self]
    · rw [min_eq_right hfull, max_eq_right (by linarith)]
      ring

/-- The affine debt ledger realizes the proposed schedule without overpayment. -/
theorem debt_service_eq {r principal step : ℝ} (hd : 0 ≤ principal) (hs : 0 ≤ step)
    (t : ℕ) : debt r principal (service r principal step) t = remaining principal step t := by
  induction t with
  | zero => simp [debt, remaining, max_eq_right hd]
  | succ t ih => rw [debt, ih, remaining_step hs]

/-- Exact first payoff date, including immediate discharge of a zero balance. -/
theorem remaining_eq_zero_iff {principal step : ℝ} (hs : 0 < step) (t : ℕ) :
    remaining principal step t = 0 ↔ ⌈principal / step⌉₊ ≤ t := by
  rw [Nat.ceil_le, div_le_iff₀ hs]
  change max 0 (principal - t * step) = 0 ↔ _
  constructor
  · intro h
    have := le_max_right 0 (principal - t * step)
    linarith
  · exact fun h => max_eq_left (sub_nonpos.mpr h)

/-- Every smaller principal fits the same installment budget, with a uniform
cash reserve, even when the entire accrued balance is paid in the final period. -/
theorem service_budget {r capacity cap principal : ℝ} (hr : 0 < r) (hd : 0 ≤ principal)
    (hle : principal ≤ cap) (hcap : cap < capacity / r) :
    let s := installment r capacity cap
    0 < s ∧ Feasible capacity (service r principal s) ∧
      ∀ t, s ≤ surplus capacity (service r principal s) t := by
  let s := installment r capacity cap
  have hi := (lt_div_iff₀ hr).1 hcap
  have hs : 0 < s := by dsimp [s, installment]; linarith
  have reserve (t : ℕ) : service r principal s t ≤ capacity - s := by
    have bounds := remaining_bounds hd hs.le t
    have interest := mul_le_mul_of_nonneg_left (bounds.2.trans hle) hr.le
    have principalPart := min_le_right (remaining principal s t) s
    unfold service
    dsimp [s, installment] at *
    linarith
  refine ⟨hs, fun t => ⟨?_, (reserve t).trans (sub_le_self _ hs.le)⟩, fun t => ?_⟩
  · have hn := (remaining_bounds hd hs.le t).1
    exact add_nonneg (mul_nonneg hr.le hn) (le_min hn hs.le)
  · exact le_sub_comm.mp (reserve t)

/-- After the payoff date the scheduled transfer vanishes and the household
retains its entire sustainable capacity in every subsequent period. -/
theorem service_after_payoff {r principal step : ℝ} (hs : 0 < step) {t : ℕ}
    (ht : ⌈principal / step⌉₊ ≤ t) : service r principal step t = 0 := by
  rw [service, (remaining_eq_zero_iff hs t).2 ht, min_eq_left hs.le]
  ring

/-- For positive principal the strict interest test exactly characterizes the
existence of a feasible loan schedule that pays in full with positive cash left. -/
theorem finite_payoff_iff {r capacity principal : ℝ} (hr : 0 < r) (hd : 0 < principal) :
    (∃ pay, Feasible capacity pay ∧ (∀ t, 0 ≤ debt r principal pay t ∧ 0 < surplus capacity pay t) ∧
      ∃ N, ∀ t ≥ N, debt r principal pay t = 0 ∧ pay t = 0) ↔ principal < capacity / r := by
  constructor
  · rintro ⟨pay, hp, _, N, hN⟩
    by_contra! h
    have hfloor := initial_le_debt hr hp h N
    rw [(hN N le_rfl).1] at hfloor
    exact hd.not_ge hfloor
  · intro h
    let s := installment r capacity principal
    obtain ⟨hs, hp, hcash⟩ := service_budget hr hd.le le_rfl h
    have ledger := debt_service_eq (r := r) hd.le hs.le
    refine ⟨service r principal s, hp, fun t => ⟨?_, hs.trans_le (hcash t)⟩,
      ⌈principal / s⌉₊, fun t ht => ⟨?_, service_after_payoff hs ht⟩⟩
    · rw [ledger]
      exact (remaining_bounds hd.le hs.le t).1
    · rw [ledger, (remaining_eq_zero_iff hs t).2 ht]

/-! ## A scheduled cap on outstanding principal -/

/-- Each positive multiple of `period` caps the closing balance after that payment.
The initial balance at time zero is the original loan. -/
def jubileeDebt (r initial cap : ℝ) (period : ℕ) (pay : ℕ → ℝ) : ℕ → ℝ
  | 0 => initial
  | t + 1 =>
    let closing := (1 + r) * jubileeDebt r initial cap period pay t - pay t
    if period ∣ t + 1 then min closing cap else closing

/-- Continue any given payment history until the first relief date. -/
def resetSchedule (period : ℕ) (before after : ℕ → ℝ) (t : ℕ) : ℝ :=
  if t < period then before t else after (t - period)

/-- Up to the first relief date, both ledgers accumulate exactly the same debt. -/
theorem jubilee_before_first {r initial cap : ℝ} {period : ℕ} (before after : ℕ → ℝ)
    {t : ℕ} (ht : t < period) :
    jubileeDebt r initial cap period (resetSchedule period before after) t =
      debt r initial before t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have hearly : t < period := (Nat.lt_succ_self t).trans ht
    simp only [jubileeDebt, ite_eq_right (Nat.not_dvd_of_pos_of_lt (Nat.succ_pos t) ht),
      ih hearly, resetSchedule, ite_eq_left hearly, debt]

/-- The first write-down is the excess over the cap of the ordinary closing balance. -/
theorem jubilee_at_first {r initial cap : ℝ} {period : ℕ} (hperiod : 0 < period)
    (before after : ℕ → ℝ) :
    jubileeDebt r initial cap period (resetSchedule period before after) period =
      min (debt r initial before period) cap := by
  cases period with
  | zero => omega
  | succ k =>
    simp only [jubileeDebt, dvd_refl, ite_true, jubilee_before_first before after (Nat.lt_succ_self k),
      resetSchedule, ite_eq_left (Nat.lt_succ_self k), debt]

/-- Subsequent relief dates preserve the amortization formula because principal
payments already keep each closing balance within the cap. -/
theorem jubilee_amortization {r initial cap step : ℝ} {period : ℕ} (hperiod : 0 < period)
    (before : ℕ → ℝ) (hfirst : cap ≤ debt r initial before period)
    (hc : 0 ≤ cap) (hs : 0 ≤ step) (n : ℕ) :
    jubileeDebt r initial cap period (resetSchedule period before (service r cap step))
      (period + n) = remaining cap step n := by
  induction n with
  | zero => simp [jubilee_at_first hperiod, min_eq_right hfirst, remaining, max_eq_right hc]
  | succ n ih =>
    have hpay : resetSchedule period before (service r cap step) (period + n) =
        service r cap step n := by simp [resetSchedule]
    rw [Nat.add_succ, jubileeDebt, ih, hpay, remaining_step hs]
    simp [min_eq_left (remaining_bounds hc hs _).2]

/-- Any feasible history on a trapped loan may continue to the first Jubilee.
That date strictly writes down the loan. Thereafter an explicit feasible schedule
retains a positive cash reserve, pays off exactly on the stated date, and releases
the full capacity forever. The period may be shorter than the amortization time. -/
theorem periodic_jubilee_solvency_reset {r initial capacity cap : ℝ} {period : ℕ}
    (hr : 0 < r) (hperiod : 0 < period) (hc : 0 ≤ cap) (hcap : cap < capacity / r)
    {before : ℕ → ℝ} (hp : Feasible capacity before) (htrap : capacity < r * initial) :
    let s := installment r capacity cap
    let pay := resetSchedule period before (service r cap s)
    let balance := jubileeDebt r initial cap period pay
    Feasible capacity pay ∧ (∀ t < period, pay t = before t ∧ balance t = debt r initial before t) ∧
      (balance period = cap ∧ cap < debt r initial before period) ∧
      (∀ n, 0 < surplus capacity pay (period + n) ∧
        (balance (period + n) = 0 ↔ ⌈cap / s⌉₊ ≤ n)) ∧
      ∀ n ≥ ⌈cap / s⌉₊, pay (period + n) = 0 ∧ surplus capacity pay (period + n) = capacity := by
  let s := installment r capacity cap
  let pay := resetSchedule period before (service r cap s)
  have hlarge : capacity / r < initial := (div_lt_iff₀ hr).2 (by linarith)
  have hcut := (hcap.trans hlarge).trans_le (initial_le_debt hr hp hlarge.le period)
  obtain ⟨hs, hservice, hcash⟩ := service_budget hr hc le_rfl hcap
  have balanceAt := jubilee_amortization hperiod before hcut.le hc hs.le
  have payAt (n : ℕ) : pay (period + n) = service r cap s n := by simp [pay, resetSchedule]
  refine ⟨?_, fun t ht => ⟨ite_eq_left ht, jubilee_before_first before _ ht⟩,
    ⟨(jubilee_at_first hperiod before _).trans (min_eq_right hcut.le), hcut⟩, fun n => ⟨?_, ?_⟩,
    fun n hn => ?_⟩
  · intro t
    by_cases ht : t < period
    · simpa [resetSchedule, ht] using hp t
    · simpa [resetSchedule, ht] using hservice (t - period)
  · change 0 < capacity - pay (period + n)
    rw [payAt]
    exact hs.trans_le (hcash n)
  · rw [balanceAt, remaining_eq_zero_iff hs]
  · have hz := (payAt n).trans (service_after_payoff hs hn)
    exact ⟨hz, sub_eq_self.mpr hz⟩

/-! ## General time- and state-dependent scheduled debt resets -/

/-- Discrete compound debt with a general time- and state-dependent principal cap reset.
At step `t + 1`, given opening balance `prev` and closing balance `(1 + r) * prev - pay t`,
if `reset (t + 1) prev` holds then the closing balance is capped at `cap`; otherwise it
carries forward unchanged. -/
def scheduledResetDebt (r initial cap : ℝ) (pay : ℕ → ℝ) (reset : ℕ → ℝ → Prop)
    [∀ t x, Decidable (reset t x)] : ℕ → ℝ
  | 0 => initial
  | t + 1 =>
    let prev := scheduledResetDebt r initial cap pay reset t
    let closing := (1 + r) * prev - pay t
    if reset (t + 1) prev then min closing cap else closing

/-- State-independent gated debt controlled by a Boolean relief schedule `reset : ℕ → Bool`.
At step `t + 1`, the closing balance is capped at `cap` iff `reset (t + 1) = true`. -/
abbrev gatedDebt (r initial cap : ℝ) (pay : ℕ → ℝ) (reset : ℕ → Bool) : ℕ → ℝ :=
  scheduledResetDebt r initial cap pay (fun t _ => reset t = true)

/-- If no reset fires along the unchecked debt trajectory, `scheduledResetDebt` coincides
identically with ordinary unchecked `debt`. -/
theorem scheduledResetDebt_eq_debt_of_never {r initial cap : ℝ} {pay : ℕ → ℝ}
    {reset : ℕ → ℝ → Prop} [∀ t x, Decidable (reset t x)]
    (hNever : ∀ t, ¬ reset (t + 1) (debt r initial pay t)) (t : ℕ) :
    scheduledResetDebt r initial cap pay reset t = debt r initial pay t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [scheduledResetDebt, debt, ih, hNever t, ↓reduceIte]

/-- Two reset predicates that agree along the trajectory of the first ledger produce
identical debt trajectories at every horizon. -/
theorem scheduledResetDebt_congr {r initial cap : ℝ} {pay : ℕ → ℝ}
    {reset₁ reset₂ : ℕ → ℝ → Prop}
    [∀ t x, Decidable (reset₁ t x)] [∀ t x, Decidable (reset₂ t x)]
    (hEq : ∀ k, reset₁ (k + 1) (scheduledResetDebt r initial cap pay reset₁ k) ↔
                reset₂ (k + 1) (scheduledResetDebt r initial cap pay reset₁ k))
    (t : ℕ) :
    scheduledResetDebt r initial cap pay reset₁ t =
      scheduledResetDebt r initial cap pay reset₂ t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    dsimp only [scheduledResetDebt]
    rw [← ih]
    simp only [hEq t]

/-- Whenever initial principal and the reset cap both sit at or above `floor` and every
scheduled payment covers at most the interest `r * floor`, `scheduledResetDebt` never
falls below `floor` regardless of when resets fire. -/
theorem scheduledResetDebt_lower_bound {r initial cap floor : ℝ} {pay : ℕ → ℝ}
    {reset : ℕ → ℝ → Prop} [∀ t x, Decidable (reset t x)]
    (hr : 0 ≤ 1 + r) (hInit : floor ≤ initial) (hCap : floor ≤ cap)
    (hPay : ∀ k, pay k ≤ r * floor) (t : ℕ) :
    floor ≤ scheduledResetDebt r initial cap pay reset t := by
  induction t with
  | zero => exact hInit
  | succ t ih =>
    have hMul : (1 + r) * floor ≤ (1 + r) * scheduledResetDebt r initial cap pay reset t :=
      mul_le_mul_of_nonneg_left ih hr
    have hClose : floor ≤ (1 + r) * scheduledResetDebt r initial cap pay reset t - pay t := by
      linarith [hPay t]
    dsimp only [scheduledResetDebt]
    split_ifs
    · exact le_min hClose hCap
    · exact hClose

/-- Across any consecutive span of `m` steps after `g₀` with no reset firing along the
trajectory, `scheduledResetDebt` compounds at least as fast as unchecked `debt` started
from any lower bound `floor` at `g₀`. -/
theorem scheduledResetDebt_ge_unchecked_on_gap {r initial cap floor : ℝ} {pay : ℕ → ℝ}
    {reset : ℕ → ℝ → Prop} [∀ t x, Decidable (reset t x)]
    (hr : 0 ≤ 1 + r) (g₀ m : ℕ)
    (hStart : floor ≤ scheduledResetDebt r initial cap pay reset g₀)
    (hGap : ∀ k, k < m →
      ¬ reset (g₀ + k + 1) (scheduledResetDebt r initial cap pay reset (g₀ + k))) :
    debt r floor (fun k => pay (g₀ + k)) m ≤
      scheduledResetDebt r initial cap pay reset (g₀ + m) := by
  induction m with
  | zero => simpa [debt] using hStart
  | succ m ih =>
    have hPrev := ih (fun k hk => hGap k (Nat.lt_succ_of_lt hk))
    have hNo := hGap m (Nat.lt_succ_self m)
    change (1 + r) * debt r floor (fun k => pay (g₀ + k)) m - pay (g₀ + m) ≤
      if reset (g₀ + m + 1) (scheduledResetDebt r initial cap pay reset (g₀ + m)) then
        min ((1 + r) * scheduledResetDebt r initial cap pay reset (g₀ + m) - pay (g₀ + m)) cap
      else (1 + r) * scheduledResetDebt r initial cap pay reset (g₀ + m) - pay (g₀ + m)
    rw [ite_eq_right hNo]
    exact sub_le_sub_right (mul_le_mul_of_nonneg_left hPrev hr) (pay (g₀ + m))

/-- Ordinary unchecked `debt` is `scheduledResetDebt` with the always-false reset predicate. -/
theorem debt_eq_scheduledResetDebt (r initial cap : ℝ) (pay : ℕ → ℝ) (t : ℕ) :
    debt r initial pay t =
      scheduledResetDebt r initial cap pay (fun _ _ => False) t :=
  (scheduledResetDebt_eq_debt_of_never (fun _ => not_false) t).symm

/-- Periodic `jubileeDebt` is `scheduledResetDebt` with the divisibility reset predicate
`fun k _ => period ∣ k`. -/
theorem jubileeDebt_eq_scheduledResetDebt (r initial cap : ℝ) (period : ℕ) (pay : ℕ → ℝ)
    (t : ℕ) :
    jubileeDebt r initial cap period pay t =
      scheduledResetDebt r initial cap pay (fun k _ => period ∣ k) t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [jubileeDebt, scheduledResetDebt, ih]

/-! ## Sharpness and concrete loans -/

/-- At equality the full-capacity payer can service interest forever with fixed,
positive principal. This is a counterexample to divergence at the weak threshold. -/
theorem break_even_countermodel {r principal : ℝ} (hr : 0 < r) (hd : 0 < principal) :
    let capacity := r * principal
    let pay : ℕ → ℝ := fun _ => capacity
    Feasible capacity pay ∧ (∀ t, debt r principal pay t = principal ∧ surplus capacity pay t = 0) ∧
      ¬ Tendsto (debt r principal pay) atTop atTop := by
  have heq (t : ℕ) : debt r principal (fun _ => r * principal) t = principal := by
    simp [debt_fixed_payment]
  refine ⟨fun _ => ⟨(mul_pos hr hd).le, le_rfl⟩, fun t => ⟨heq t, sub_self _⟩, ?_⟩
  intro h
  obtain ⟨t, ht⟩ := (h.eventually_gt_atTop principal).exists
  exact (heq t).not_gt ht

/-- A positive subcritical loan can still diverge if the household elects to pay
nothing. Feasibility of a successful schedule requires a repayment decision. -/
theorem zero_payment_countermodel {r capacity principal : ℝ} (hr : 0 < r) (hd : 0 < principal)
    (hcap : principal < capacity / r) :
    Feasible capacity (fun _ => 0) ∧ Tendsto (debt r principal (fun _ => 0)) atTop atTop := by
  have hinterest := (lt_div_iff₀ hr).1 hcap
  have heq (t : ℕ) : debt r principal (fun _ => 0) t = (1 + r) ^ t * principal := by
    simpa using debt_fixed_payment r principal 0 t
  refine ⟨fun _ => ⟨le_rfl, ((mul_pos hd hr).trans hinterest).le⟩, ?_⟩
  simpa only [funext heq] using
    (tendsto_pow_atTop_atTop_of_one_lt (by linarith : 1 < 1 + r)).atTop_mul_const hd

/-- At ten percent and capacity ten, a loan of 120 grows even with payments of ten.
At date two, relief caps it at 20. Payments then retire four units of principal per
period until date seven, across two more scheduled relief dates. -/
theorem two_period_jubilee_example :
    let r : ℝ := 1 / 10
    let pay := resetSchedule 2 (fun _ => 10) (service r 20 (installment r 10 20))
    let balance := jubileeDebt r 120 20 2 pay
    debt r 120 (fun _ => 10) 2 = 621 / 5 ∧ balance 2 = 20 ∧
      surplus 10 pay 2 = 4 ∧ balance 6 = 4 ∧ balance 7 = 0 ∧ surplus 10 pay 7 = 10 := by
  norm_num [debt, jubileeDebt, resetSchedule, service, installment, remaining, surplus]

end

end DDF.Economics.DebtUsuryAndJubileeResetDynamics
