import DDF.Foundations.AgencyChoiceAndIncentives
import DDF.Reality.JusticeRedressAndFinality
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.PNat.Basic

/-!
# Iterated trust and institutional betrayal

A trustee can divert a private gain in any active round. Detection ends the relationship.
A review game determines whether an inspected breach enters the public record. A separate
screen prices requests for renewed access. An ordered record of services and breaches governs
restoration of access to a particular person after a particular incident.
-/

namespace DDF.Extensions.GameTheoryOfTrustAndBetrayal

open DDF.Foundations.AgencyChoiceAndIncentives
open DDF.Reality.JusticeRedressAndFinality
open Filter
open scoped BigOperators Topology

noncomputable section

inductive Move
  | honor | betray
  deriving DecidableEq

/-- A pure contingent plan along the unique still-active public history at each date.
The other public state, termination, is absorbing and pays zero. -/
abbrev Plan := ℕ → Move

def loyalty : Plan := fun _ => .honor

def serialBetrayal : Plan := fun _ => .betray

def singleBreach (date : ℕ) : Plan := fun t => if t = date then .betray else .honor

abbrev Probability := {q : ℝ // 0 ≤ q ∧ q ≤ 1}

def noAudit : Probability := ⟨0, by norm_num⟩

def fullAudit : Probability := ⟨1, by norm_num⟩

structure Contract where
  discount : ℝ
  rent : ℝ
  gain : ℝ
  discount_nonneg : 0 ≤ discount
  discount_lt_one : discount < 1
  rent_nonneg : 0 ≤ rent
  gain_nonneg : 0 ≤ gain

namespace Contract

variable (c : Contract) (q : Probability) (s : Plan)

/-- Present value of a perpetual stream of honest rents. -/
def franchise : ℝ := c.rent / (1 - c.discount)

/-- The discounted survival weight attaches to the start of the round. A breach earns
its immediate gain even if the relationship ends at the close of that round. -/
def weight : ℕ → ℝ
  | 0 => 1
  | n + 1 => weight n * c.discount * (if s n = .betray then 1 - q.val else 1)

def exposure (n : ℕ) : ℝ := if s n = .betray then c.weight q s n else 0

def receipt (n : ℕ) : ℝ :=
  c.weight q s n * (c.rent + if s n = .betray then c.gain else 0)

/-- Expected discounted receipts for the entire plan. -/
def value : ℝ := ∑' n, c.receipt q s n

theorem weight_bounds (n : ℕ) : 0 ≤ c.weight q s n ∧ c.weight q s n ≤ c.discount ^ n := by
  induction n with
  | zero => simp [weight]
  | succ n ih =>
    have hd := c.discount_nonneg
    have hf : 0 ≤ (if s n = .betray then 1 - q.val else 1) ∧
        (if s n = .betray then 1 - q.val else 1) ≤ 1 := by
      split <;> constructor <;> linarith [q.property.1, q.property.2]
    rw [weight, pow_succ]
    exact ⟨mul_nonneg (mul_nonneg ih.1 hd) hf.1,
      (mul_le_of_le_one_right (mul_nonneg ih.1 hd) hf.2).trans
        (mul_le_mul_of_nonneg_right ih.2 hd)⟩

private theorem exposure_bounds (n : ℕ) :
    0 ≤ c.exposure q s n ∧ c.exposure q s n ≤ c.discount ^ n := by
  unfold exposure
  split
  · exact c.weight_bounds q s n
  · exact ⟨le_rfl, pow_nonneg c.discount_nonneg _⟩

theorem exposure_summable : Summable (c.exposure q s) :=
  .of_nonneg_of_le (fun n => (c.exposure_bounds q s n).1)
    (fun n => (c.exposure_bounds q s n).2)
    (summable_geometric_of_lt_one c.discount_nonneg c.discount_lt_one)

/-- Finite accounting with the surviving franchise marked at the end of the horizon. -/
theorem prefix_accounting (n : ℕ) :
    (∑ t ∈ Finset.range n, c.receipt q s t) + c.weight q s n * c.franchise =
      c.franchise + (c.gain - c.discount * q.val * c.franchise) *
        ∑ t ∈ Finset.range n, c.exposure q s t := by
  have annuity : c.franchise * (1 - c.discount) = c.rent :=
    div_mul_cancel₀ _ (ne_of_gt (sub_pos.mpr c.discount_lt_one))
  induction n with
  | zero => simp [weight]
  | succ n ih =>
    have step : c.receipt q s n + c.weight q s (n+1) * c.franchise =
        c.weight q s n * c.franchise +
        (c.gain - c.discount * q.val * c.franchise) * c.exposure q s n := by
      cases hm : s n <;> simp [receipt, weight, exposure, hm, ← annuity] <;> ring
    rw [Finset.sum_range_succ, Finset.sum_range_succ, mul_add, add_assoc, step, ← add_assoc,
      ih, add_assoc]

/-- Infinite accounting for arbitrary deviations. This also certifies convergence of
the actual receipts, including schedules with infinitely many undetected breaches. -/
theorem receipts_hasSum : HasSum (c.receipt q s)
    (c.franchise + (c.gain - c.discount * q.val * c.franchise) * ∑' t, c.exposure q s t) := by
  have vanish : Tendsto (c.weight q s) atTop (𝓝 0) :=
    squeeze_zero (fun n => (c.weight_bounds q s n).1) (fun n => (c.weight_bounds q s n).2)
      (tendsto_pow_atTop_nhds_zero_of_lt_one c.discount_nonneg c.discount_lt_one)
  have accounting (n : ℕ) := eq_sub_of_add_eq (c.prefix_accounting q s n)
  apply (hasSum_iff_tendsto_nat_of_nonneg (fun n => ?_) _).2
  · simp_rw [accounting]
    simpa using ((tendsto_const_nhds.add (tendsto_const_nhds.mul
      (c.exposure_summable q s).hasSum.tendsto_sum_nat)).sub (vanish.mul_const c.franchise))
  · unfold receipt
    exact mul_nonneg (c.weight_bounds q s n).1
      (add_nonneg c.rent_nonneg (by split <;> first | exact c.gain_nonneg | rfl))

theorem value_decomposition : c.value q s =
    c.franchise + (c.gain - c.discount * q.val * c.franchise) * ∑' t, c.exposure q s t :=
  (c.receipts_hasSum q s).tsum_eq

@[simp] theorem loyalty_value : c.value q loyalty = c.franchise := by
  simp [value_decomposition, exposure, loyalty]

/-- Delaying a single breach multiplies its exact advantage by the discount power. -/
theorem single_breach_value (date : ℕ) : c.value q (singleBreach date) =
    c.franchise + (c.gain - c.discount * q.val * c.franchise) * c.discount ^ date := by
  have before (n : ℕ) (hn : n ≤ date) : c.weight q (singleBreach date) n = c.discount ^ n := by
    induction n with
    | zero => simp [weight]
    | succ n ih =>
      rw [weight, ih (by omega), pow_succ]
      simp [singleBreach, show n ≠ date by omega]
  rw [c.value_decomposition, tsum_eq_single date]
  · simp [exposure, singleBreach, before date le_rfl]
  · intro n hn
    simp [exposure, singleBreach, hn]

/-- Loyalty maximizes over all pure plans, with ties included. -/
def IncentiveCompatible : Prop := IsMaxOn (c.value q) Set.univ loyalty

theorem incentiveCompatible_iff : c.IncentiveCompatible q ↔
    c.gain ≤ c.discount * q.val * c.franchise := by
  constructor
  · intro h
    have h0 := isMaxOn_iff.mp h (singleBreach 0) (Set.mem_univ _)
    rw [c.single_breach_value, c.loyalty_value, pow_zero, mul_one] at h0
    linarith
  · intro h
    apply isMaxOn_iff.mpr
    intro plan _
    rw [c.loyalty_value, c.value_decomposition]
    exact add_le_of_nonpos_right (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h)
      (tsum_nonneg fun n => (c.exposure_bounds q plan n).1))

/-- At the exact threshold every contingent plan has the same value. -/
theorem all_plans_tie_iff : (∀ s, c.value q s = c.franchise) ↔
    c.gain = c.discount * q.val * c.franchise := by
  constructor
  · intro h
    have h0 := h (singleBreach 0)
    rw [c.single_breach_value, pow_zero, mul_one] at h0
    linarith
  · intro h plan
    simp [c.value_decomposition, h]

/-- Strict deterrence makes loyalty the unique optimum, even against a first breach
arbitrarily far in the future. Later behavior after certain termination is immaterial. -/
theorem strict_deterrence_unique (strict : c.gain < c.discount * q.val * c.franchise) :
    c.value q s = c.franchise ↔ s = loyalty := by
  constructor
  · intro eqv
    rw [c.value_decomposition] at eqv
    have zero : (∑' t, c.exposure q s t) = 0 :=
      (mul_eq_zero.mp (by linarith : (c.gain - c.discount * q.val * c.franchise) *
        (∑' t, c.exposure q s t) = 0)).resolve_left (sub_ne_zero.mpr strict.ne)
    have hd : 0 < c.discount := lt_of_le_of_ne c.discount_nonneg (by
      intro h
      rw [← h, zero_mul, zero_mul] at strict
      exact c.gain_nonneg.not_gt strict)
    have honors (n : ℕ) (hw : 0 < c.weight q s n) : s n = .honor := by
      cases act : s n with
      | honor => rfl
      | betray =>
        have le := (c.exposure_summable q s).le_tsum n fun i _ => (c.exposure_bounds q s i).1
        rw [zero] at le
        exact (hw.not_ge (by simpa [exposure, act] using le)).elim
    have active (n : ℕ) : 0 < c.weight q s n := by
      induction n with
      | zero => simp [weight]
      | succ n ih => simpa [weight, honors n ih] using mul_pos ih hd
    exact funext fun n => honors n (active n)
  · rintro rfl
    exact c.loyalty_value q

/-- Strict preference over every alternative plan characterizes the open compliance region. -/
theorem strict_loyalty_iff :
    (∀ plan ≠ loyalty, c.value q plan < c.value q loyalty) ↔
    c.gain < c.discount * q.val * c.franchise := by
  constructor
  · intro h
    have different : singleBreach 0 ≠ loyalty := fun e =>
      Move.noConfusion (congrFun e 0 : Move.betray = Move.honor)
    have lt := h (singleBreach 0) different
    rw [c.single_breach_value, pow_zero, mul_one, c.loyalty_value] at lt
    linarith
  · intro strict plan different
    have le := isMaxOn_iff.mp ((c.incentiveCompatible_iff q).2 strict.le) plan (Set.mem_univ _)
    refine lt_of_le_of_ne le ?_
    rw [c.loyalty_value]
    exact fun same => different ((c.strict_deterrence_unique q plan strict).1 same)

private theorem retention_lt_one : c.discount * (1 - q.val) < 1 :=
  (mul_le_of_le_one_right c.discount_nonneg (by linarith [q.property.1])).trans_lt c.discount_lt_one

/-- Detection consumes future opportunities. The geometric bound applies even to
plans that space out their breaches to conserve the relationship. -/
theorem cumulative_exposure_le : (∑' t, c.exposure q s t) ≤ 1 / (1 - c.discount * (1 - q.val)) := by
  let d := 1 - c.discount * (1 - q.val)
  have budget (n : ℕ) : d * (∑ t ∈ Finset.range n, c.exposure q s t) + c.weight q s n ≤ 1 := by
    induction n with
    | zero => simp [weight]
    | succ n ih =>
      have spend : d * c.exposure q s n + c.weight q s (n+1) ≤ c.weight q s n := by
        rw [weight]
        cases hm : s n with
        | honor =>
          simpa [exposure, hm] using
            mul_le_of_le_one_right (c.weight_bounds q s n).1 c.discount_lt_one.le
        | betray => simp [exposure, hm, d]; linarith
      rw [Finset.sum_range_succ, mul_add, add_assoc]
      exact (add_le_add_right spend _).trans ih
  apply (le_div_iff₀ (sub_pos.mpr (c.retention_lt_one q))).2
  apply le_of_tendsto' ((c.exposure_summable q s).hasSum.tendsto_sum_nat.mul_const d)
  intro n
  linarith [budget n, (c.weight_bounds q s n).1, mul_comm d (∑ t ∈ Finset.range n, c.exposure q s t)]

/-- Betraying in every active round attains the exposure bound, including under
certain detection when only the initial round can contribute. -/
theorem serial_exposure_eq : (∑' t, c.exposure q serialBetrayal t) =
    1 / (1 - c.discount * (1 - q.val)) := by
  have weights (n : ℕ) : c.weight q serialBetrayal n = (c.discount * (1 - q.val)) ^ n := by
    induction n with
    | zero => simp [weight]
    | succ n ih => rw [weight, ih, pow_succ]; simp [serialBetrayal, mul_assoc]
  simp only [exposure, serialBetrayal, ite_true, weights]
  rw [tsum_geometric_of_lt_one (mul_nonneg c.discount_nonneg (sub_nonneg.mpr q.property.2))
    (c.retention_lt_one q), one_div]

/-- Perpetual betrayal maximizes value over every pure plan precisely on the other
side of the same economic threshold, sharing the optimum at equality. -/
theorem serial_betrayal_optimal_iff : IsMaxOn (c.value q) Set.univ serialBetrayal ↔
    c.discount * q.val * c.franchise ≤ c.gain := by
  have positive : 0 < 1 / (1 - c.discount * (1 - q.val)) :=
    one_div_pos.mpr (sub_pos.mpr (c.retention_lt_one q))
  constructor
  · intro best
    have le := isMaxOn_iff.mp best loyalty (Set.mem_univ _)
    rw [c.loyalty_value, c.value_decomposition, c.serial_exposure_eq] at le
    by_contra! h
    linarith [mul_neg_of_neg_of_pos (sub_neg.mpr h) positive]
  · intro h
    apply isMaxOn_iff.mpr
    intro plan _
    simp only [c.value_decomposition, c.serial_exposure_eq, add_le_add_iff_left]
    exact mul_le_mul_of_nonneg_left (c.cumulative_exposure_le q plan) (sub_nonneg.mpr h)

end Contract

/-! ## Institutional control of adverse reports -/

/-- Physical inspection has probability `q`. An inspected breach terminates the
relationship only when the investigator's finding reaches the public record. -/
def effectiveAudit {Actor : Type*} (R : Review Actor) (q : Probability)
    (a : R.Policy) (f : Review.Filing) : Probability := if R.recorded a f then q else noAudit

/-- Against the adverse reporting profile (credit 2, effort 1, reprisal 2), loyalty
must be optimal under every available policy and every investigator best reply. -/
def AccountableTrust {Actor : Type*} (R : Review Actor) (c : Contract) (q : Probability) : Prop :=
  ∀ a f, IsMaxOn (R.investigatorPayoff 2 1 2 a) Set.univ f →
    c.IncentiveCompatible (effectiveAudit R q a f)

/-- The economic threshold and effective independence are jointly exact. A trustee
with zero diversion gain is the precise exception to independence. -/
theorem accountableTrust_iff {Actor : Type*} (R : Review Actor) (c : Contract) (q : Probability) :
    AccountableTrust R c q ↔ c.IncentiveCompatible q ∧ (c.gain = 0 ∨ R.controls = ∅) := by
  have best := (R.optimal_response_iff (credit := 2) (effort := 1) (reprisal := 2)
    (by norm_num) (by norm_num) (by norm_num) R.fileUnlessControlled).2 rfl
  constructor
  · intro h
    refine ⟨h none .file (best none), or_iff_not_imp_left.mpr ?_⟩
    intro positive
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro lever held
    let a : R.Policy := some ⟨lever, held⟩
    have silent : c.IncentiveCompatible noAudit := h a .withhold (best a)
    have bound := (c.incentiveCompatible_iff noAudit).1 silent
    simp [noAudit] at bound
    exact positive (le_antisymm bound c.gain_nonneg)
  · rintro ⟨honest, zero | independent⟩
    · intro a f _
      apply (c.incentiveCompatible_iff _).2
      rw [zero]
      exact mul_nonneg (mul_nonneg c.discount_nonneg (effectiveAudit R q a f).property.1)
        (div_nonneg c.rent_nonneg (sub_pos.mpr c.discount_lt_one).le)
    · intro a f optimal
      cases a with
      | none =>
        cases f with
        | file => exact honest
        | withhold =>
          have better := isMaxOn_iff.mp optimal .file (Set.mem_univ _)
          norm_num [Review.investigatorPayoff, Review.recordOpen, Review.threatens] at better
      | some lever => exact (Set.eq_empty_iff_forall_notMem.mp independent _ lever.property).elim

/-- Two distinct actors with precisely the specified intervention rights. -/
def reviewWith (rights : Set Lever) : Review Bool where
  principal := false
  investigator := true
  recused := by decide
  rights a b := if a = false ∧ b = true then rights else ∅

def referenceContract : Contract := ⟨1 / 2, 2, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- A single market has strict compliance at full detection, complete indifference
at half detection, and a strictly profitable delayed breach at every date without detection. -/
theorem audit_regimes_realized :
    (∀ s, referenceContract.value fullAudit s = referenceContract.franchise ↔ s = loyalty) ∧
    (∀ s, referenceContract.value ⟨1/2, by norm_num⟩ s = referenceContract.franchise) ∧
    (∀ n, referenceContract.franchise < referenceContract.value noAudit (singleBreach n)) := by
  refine ⟨fun s => referenceContract.strict_deterrence_unique fullAudit s (by
    norm_num [referenceContract, fullAudit, Contract.franchise]), ?_, ?_⟩
  · apply (referenceContract.all_plans_tie_iff _).2
    norm_num [referenceContract, Contract.franchise]
  · intro n
    rw [Contract.single_breach_value]
    simp [noAudit, referenceContract]

/-- Each individual lever permits a costly, individually optimal act of suppression.
Every backward-induction solution in the captured review destroys compliance, with
both roles optimizing and the investigator willing to file under ordinary review. -/
theorem each_lever_defeats_trust (lever : Lever) :
    AccountableTrust (reviewWith ∅) referenceContract fullAudit ∧
    let R := reviewWith {lever}
    let income : R.Policy → ℝ := fun a => if a.isSome then -1 else 0
    let solution := fun (a : R.Policy) (reply : R.Policy → Review.Filing) =>
      (∀ b, IsMaxOn (R.investigatorPayoff 2 1 2 b) Set.univ (reply b)) ∧
      IsMaxOn (fun b => R.principalPayoff income 2 b reply) Set.univ a
    (∃ a reply, solution a reply) ∧ ∀ a reply, solution a reply →
      income a < income none ∧ reply none = .file ∧ reply a = .withhold ∧
      ¬ referenceContract.IncentiveCompatible (effectiveAudit R fullAudit a (reply a)) := by
  constructor
  · apply (accountableTrust_iff ..).2
    exact ⟨(Contract.incentiveCompatible_iff ..).2 (by
      norm_num [referenceContract, fullAudit, Contract.franchise]), Or.inr (by simp [Review.controls, reviewWith])⟩
  · let R := reviewWith {lever}
    have available : lever ∈ R.controls := by simp [R, Review.controls, reviewWith]
    obtain ⟨existsPair, allPairs⟩ := R.costly_suppression_by_backward_induction ⟨lever, available⟩
      (credit := 2) (effort := 1) (reprisal := 2) (cost := 1) (liability := 2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    refine ⟨existsPair, fun a reply sol => ?_⟩
    obtain ⟨costly, files, silent, suppressed⟩ := allPairs a reply sol
    refine ⟨costly, files, silent, ?_⟩
    change ¬ referenceContract.IncentiveCompatible (effectiveAudit R fullAudit a (reply a))
    simp [effectiveAudit, suppressed, Contract.incentiveCompatible_iff, noAudit, referenceContract]

/-- With independent full reporting, changing only patience, rent, or windfall can
defeat deterrence. At zero diversion gain even complete capture permits weak compliance. -/
theorem economic_conditions_realized :
    let impatient := { referenceContract with
      discount := 1/4
      discount_nonneg := by norm_num
      discount_lt_one := by norm_num }
    let lowRent := { referenceContract with rent := 1/2, rent_nonneg := by norm_num }
    let windfall := { referenceContract with gain := 3, gain_nonneg := by norm_num }
    let noGain := { referenceContract with gain := 0, gain_nonneg := by norm_num }
    AccountableTrust (reviewWith ∅) referenceContract fullAudit ∧
    ¬ AccountableTrust (reviewWith ∅) impatient fullAudit ∧
    ¬ AccountableTrust (reviewWith ∅) lowRent fullAudit ∧
    ¬ AccountableTrust (reviewWith ∅) windfall fullAudit ∧
    AccountableTrust (reviewWith Set.univ) noGain noAudit := by
  norm_num [accountableTrust_iff, Contract.incentiveCompatible_iff, Contract.franchise,
    referenceContract, reviewWith, Review.controls, fullAudit, noAudit]

/-- A strictly profitable diversion under certain detection can have distinct optimal
plans. They agree on the initial breach and differ only after access has ended. -/
theorem termination_can_hide_plan_differences :
    let c := { referenceContract with gain := 3, gain_nonneg := by norm_num }
    c.discount * fullAudit.val * c.franchise < c.gain ∧ singleBreach 0 ≠ serialBetrayal ∧
    IsMaxOn (c.value fullAudit) Set.univ (singleBreach 0) ∧
    IsMaxOn (c.value fullAudit) Set.univ serialBetrayal := by
  let c := { referenceContract with gain := 3, gain_nonneg := by norm_num }
  have strict : c.discount * fullAudit.val * c.franchise < c.gain := by
    norm_num [c, Contract.franchise, referenceContract, fullAudit]
  have best := (c.serial_betrayal_optimal_iff fullAudit).2 strict.le
  have same : c.value fullAudit (singleBreach 0) = c.value fullAudit serialBetrayal := by
    rw [c.single_breach_value, c.value_decomposition, c.serial_exposure_eq]
    norm_num [fullAudit]
  refine ⟨strict, fun eq => Move.noConfusion (congrFun eq 1 : Move.honor = Move.betray), ?_, best⟩
  exact isMaxOn_iff.mpr fun plan _ => (isMaxOn_iff.mp best plan (Set.mem_univ _)).trans_eq same.symm

/-! ## Costly signaling by a candidate for renewed access -/

inductive Kind
  | reliable | opportunist
  deriving DecidableEq

inductive Message
  | certify | abstain
  deriving DecidableEq

inductive Decision
  | grant | protect
  deriving DecidableEq

structure Screen where
  /-- Private surplus from entry, relative to remaining outside. -/
  stake : Kind → ℝ
  unitCost : Kind → ℝ
  stake_pos : ∀ k, 0 < stake k
  cost_pos : ∀ k, 0 < unitCost k
  /-- The recipient gains this amount from granting access to a reliable candidate. -/
  upside : ℝ
  /-- The recipient loses this amount from granting access to an opportunist. -/
  downside : ℝ

def separatingMessage : Kind → Message
  | .reliable => .certify
  | .opportunist => .abstain

def grantCertified : Message → Decision
  | .certify => .grant
  | .abstain => .protect

namespace Screen

variable (g : Screen) (prior : Probability) (price : ℝ)

def senderPayoff (k : Kind) (m : Message) (d : Decision) : ℝ :=
  (if d = .grant then g.stake k else 0) -
    (if m = .certify then price * g.unitCost k else 0)

/-- Expected recipient utility times the probability of the observed message. This
uses both prior masses. An unreached message gives equal scores to both responses. -/
def recipientScore (send : Kind → Message) (m : Message) (d : Decision) : ℝ :=
  if d = .grant then
    (if send .reliable = m then prior.val * g.upside else 0) -
    (if send .opportunist = m then (1 - prior.val) * g.downside else 0)
  else 0

/-- Every type strictly prefers its own message, and the recipient strictly prefers
the prescribed response at each message under the beliefs induced by the sender. -/
def StrictEquilibrium (send : Kind → Message) (respond : Message → Decision) : Prop :=
  (∀ k m, m ≠ send k → g.senderPayoff price k m (respond m) <
    g.senderPayoff price k (send k) (respond (send k))) ∧
  (∀ m d, d ≠ respond m → g.recipientScore prior send m d <
    g.recipientScore prior send m (respond m))

def Separates : Prop := g.StrictEquilibrium prior price separatingMessage grantCertified

/-- This type's maximum affordable certification price under the admission rule. -/
def reservationPrice (k : Kind) : ℝ := g.stake k / g.unitCost k

/-- All four strategic comparisons are necessary. The prior must give both messages
positive mass for both recipient choices to be strict. -/
theorem separates_iff : g.Separates prior price ↔
    g.reservationPrice .opportunist < price ∧ price < g.reservationPrice .reliable ∧
    0 < prior.val ∧ prior.val < 1 ∧ 0 < g.upside ∧ 0 < g.downside := by
  have bad := div_lt_iff₀ (a := price) (b := g.stake .opportunist) (g.cost_pos .opportunist)
  have good := lt_div_iff₀ (a := price) (b := g.stake .reliable) (g.cost_pos .reliable)
  constructor
  · rintro ⟨send, reply⟩
    have b := send .opportunist .certify (by decide)
    have h := send .reliable .abstain (by decide)
    have u := reply .certify .protect (by decide)
    have d := reply .abstain .grant (by decide)
    simp [senderPayoff, recipientScore, separatingMessage, grantCertified] at b h u d
    have up := pos_of_mul_pos_right u prior.property.1
    have down := pos_of_mul_pos_right d (sub_nonneg.mpr prior.property.2)
    exact ⟨bad.mpr b, good.mpr h, pos_of_mul_pos_left u up.le,
      sub_pos.mp (pos_of_mul_pos_left d down.le), up, down⟩
  · rintro ⟨b, h, pin, pout, up, down⟩
    have hb := bad.mp b
    have hh := good.mp h
    constructor
    · intro k m ne
      cases k <;> cases m <;> simp_all [separatingMessage, senderPayoff, grantCertified]
    · intro m d ne
      cases m <;> cases d <;> simp_all [grantCertified, separatingMessage, recipientScore,
        mul_pos pin up, mul_pos (sub_pos.mpr pout) down]

/-- The feasible prices form an open interval. Its midpoint implements separation
with positive expense when the two reservation prices are ordered. -/
theorem exists_positive_price_iff : (∃ price > 0, g.Separates prior price) ↔
    g.reservationPrice .opportunist < g.reservationPrice .reliable ∧
    0 < prior.val ∧ prior.val < 1 ∧ 0 < g.upside ∧ 0 < g.downside := by
  constructor
  · rintro ⟨x, _, sep⟩
    obtain ⟨b, h, rest⟩ := (g.separates_iff prior x).1 sep
    exact ⟨b.trans h, rest⟩
  · rintro ⟨order, rest⟩
    let x := (g.reservationPrice .opportunist + g.reservationPrice .reliable) / 2
    have lo : g.reservationPrice .opportunist < x := by dsimp [x]; linarith
    have hi : x < g.reservationPrice .reliable := by dsimp [x]; linarith
    exact ⟨x, (div_pos (g.stake_pos _) (g.cost_pos _)).trans lo,
      (g.separates_iff prior x).2 ⟨lo, hi, rest⟩⟩

/-- An opportunist who values entry at least as highly and can certify just as cheaply
can imitate every certificate a reliable entrant strictly prefers to buy. -/
theorem affordable_imitation_blocks_separation (stake : g.stake .reliable ≤ g.stake .opportunist)
    (cheap : g.unitCost .opportunist ≤ g.unitCost .reliable) : ¬ g.Separates prior price := by
  intro sep
  obtain ⟨lo, hi, _⟩ := (g.separates_iff prior price).1 sep
  have positive := (div_pos (g.stake_pos _) (g.cost_pos _)).trans lo
  have b := (div_lt_iff₀ (g.cost_pos _)).mp lo
  have h := (lt_div_iff₀ (g.cost_pos _)).mp hi
  linarith [mul_le_mul_of_nonneg_left cheap positive.le]

/-- A competitive first breach suffices when the opportunist can exploit the deviation
and certify as cheaply. The honest and opportunist stakes may include other options. -/
theorem mimicry_blocks_separation (c : Contract) (q : Probability)
    (tempting : c.discount * q.val * c.franchise ≤ c.gain)
    (honestStake : g.stake .reliable ≤ c.franchise)
    (deviantStake : c.value q (singleBreach 0) ≤ g.stake .opportunist)
    (cheap : g.unitCost .opportunist ≤ g.unitCost .reliable) : ¬ g.Separates prior price := by
  apply g.affordable_imitation_blocks_separation prior price _ cheap
  rw [c.single_breach_value, pow_zero, mul_one] at deviantStake
  linarith

end Screen

/-- Stakes of two units, with a threefold certification cost for an opportunist. -/
def referenceScreen (upside downside : ℝ) : Screen where
  stake _ := 2
  unitCost
    | .reliable => 1
    | .opportunist => 3
  stake_pos _ := by norm_num
  cost_pos k := by cases k <;> norm_num
  upside := upside
  downside := downside

/-- A positive price strictly separates. At either endpoint one sender is indifferent.
Removing either type's prior mass or either recipient incentive also destroys strictness. -/
theorem signaling_boundaries_realized :
    let p : Probability := ⟨1/2, by norm_num⟩
    let g := referenceScreen 1 1
    g.Separates p 1 ∧ ¬ g.Separates p (2/3) ∧ ¬ g.Separates p 2 ∧
    ¬ g.Separates noAudit 1 ∧ ¬ g.Separates fullAudit 1 ∧
    ¬ (referenceScreen 0 1).Separates p 1 ∧ ¬ (referenceScreen 1 0).Separates p 1 := by
  norm_num [Screen.separates_iff, Screen.reservationPrice, referenceScreen, noAudit, fullAudit]

/-- Under the reference contract, a reliable entrant values the honest franchise.
An opportunist prices access at the return from diverting once on entry. -/
def deviationScreen (q : Probability) (mimicCost : ℕ+) : Screen where
  stake
    | .reliable => referenceContract.franchise
    | .opportunist => referenceContract.value q (singleBreach 0)
  unitCost
    | .reliable => 1
    | .opportunist => mimicCost.val
  stake_pos k := by
    cases k <;> norm_num [Contract.single_breach_value, Contract.franchise, referenceContract]
    linarith [q.property.2]
  cost_pos k := by
    cases k with
    | reliable => norm_num
    | opportunist =>
      change (0 : ℝ) < (mimicCost.val : ℝ)
      exact_mod_cast mimicCost.property
  upside := 1
  downside := 1

/-- With a first-breach type, changing the audit or the imitation cost can enable
separation. If the opportunist can also earn the honest franchise, full audit and equal
certification costs cannot separate the types. -/
theorem audit_or_cost_gap_restores_separation :
    let p : Probability := ⟨1/2, by norm_num⟩
    (∀ x, ¬ (deviationScreen noAudit 1).Separates p x) ∧
    (deviationScreen fullAudit 1).Separates p (7/2) ∧ (deviationScreen noAudit 2).Separates p 3 ∧
    (∀ g : Screen, g.stake .reliable = referenceContract.franchise →
      referenceContract.value fullAudit loyalty ≤ g.stake .opportunist →
      g.unitCost .opportunist = g.unitCost .reliable → ∀ x, ¬ g.Separates p x) := by
  dsimp only
  refine ⟨fun x => Screen.mimicry_blocks_separation _ _ x referenceContract noAudit
    (by norm_num [referenceContract, noAudit]) le_rfl le_rfl (by norm_num [deviationScreen]), ?_, ?_, ?_⟩
  · norm_num [Screen.separates_iff, Screen.reservationPrice, deviationScreen, fullAudit,
      Contract.single_breach_value, Contract.franchise, referenceContract]
  · norm_num [Screen.separates_iff, Screen.reservationPrice, deviationScreen, noAudit,
      Contract.single_breach_value, Contract.franchise, referenceContract]
  · intro g honest option costs x
    apply g.affordable_imitation_blocks_separation _ x _ costs.le
    simpa [honest] using option

/-! ## Forgiveness and incident-specific restoration -/

/-- An independently verified service, a detected breach, or an unverified statement.
Histories are chronological, with the oldest trial on the left. -/
inductive Trial
  | verified | breach | statement
  deriving DecidableEq

def advance (credit : ℕ) : Trial → ℕ
  | .verified => credit + 1
  | .breach => 0
  | .statement => credit

def trialCredit (initial : ℕ) (history : List Trial) : ℕ := history.foldl advance initial

theorem credit_on_clean_suffix (history : List Trial) (clean : .breach ∉ history) (initial : ℕ) :
    trialCredit initial history = initial + history.count .verified := by
  induction history generalizing initial with
  | nil => simp [trialCredit]
  | cons event rest ih =>
    have tailClean : Trial.breach ∉ rest := fun h => clean (List.mem_cons_of_mem _ h)
    change trialCredit (advance initial event) rest = _
    rw [ih tailClean]
    cases event <;> simp_all [advance, Nat.add_left_comm, Nat.add_comm]

/-- Only verified services strictly after the most recent breach count. Earlier
credit, however large, and fresh unsupported statements have no purchasing power. -/
theorem credit_after_last_breach (before after : List Trial) (clean : .breach ∉ after)
    (initial : ℕ) :
    trialCredit initial (before ++ .breach :: after) = after.count .verified := by
  simp only [trialCredit, List.foldl_append, List.foldl_cons, advance]
  simpa only [trialCredit, Nat.zero_add] using credit_on_clean_suffix after clean 0

variable {Person Event : Type*} {w : Wrongdoing Person Event}

/-- The trial recorder supplies complete chronological snapshots and attests each
new observation and its incident. The event identifier distinguishes repeated
wrongdoings involving the same parties. -/
abbrev TrialJournal (Person Event : Type*) := List (Wrongdoing Person Event × Trial)

def incidentTrials (w : Wrongdoing Person Event) (journal : TrialJournal Person Event) :
    List Trial := by
  classical
  exact journal.filterMap fun (j, trial) => if j = w then some trial else none

/-- The baseline supplies the relational evidence. Carry the accepted state into
each update and read current access through `reassess` at that state's journal. -/
structure RestorationState (w : Wrongdoing Person Event) where
  private mk ::
  baseline : RelationalResponse w
  journal : TrialJournal Person Event

namespace RestorationState

def start (r : RelationalResponse w) : RestorationState w := ⟨r, []⟩

/-- Ingest a complete snapshot from the trial recorder. Accept it only if it
preserves every entry already recorded, in order and with its original incident. -/
def receive (s : RestorationState w) (snapshot : TrialJournal Person Event) : RestorationState w := by
  classical
  exact if s.journal <+: snapshot then { s with journal := snapshot } else s

theorem journal_prefix_receive (s : RestorationState w) (snapshot : TrialJournal Person Event) :
    s.journal <+: (s.receive snapshot).journal := by
  classical
  unfold receive
  split <;> simp_all

theorem receive_of_shorter (s : RestorationState w) (snapshot : TrialJournal Person Event)
    (older : snapshot.length < s.journal.length) : s.receive snapshot = s := by
  classical
  have incompatible : ¬ s.journal <+: snapshot := fun h => older.not_ge h.length_le
  simp [receive, incompatible]

def forgive (s : RestorationState w) : RestorationState w :=
  { s with baseline := s.baseline.forgive }

end RestorationState

/-- Recompute the target's access from its current incident-specific trials,
consent and safety. Copy all other access decisions from the baseline. -/
def reassess (s : RestorationState w) (quota : ℕ+) : RelationalResponse w :=
  let r := s.baseline
  { r with evidence := { r.evidence with access := { j |
      (j = w ∧ w ∈ r.evidence.consent ∧ w ∈ r.evidence.safeContact ∧
        quota.val ≤ trialCredit 0 (incidentTrials w s.journal)) ∨
      (j ≠ w ∧ j ∈ r.evidence.access) } } }

/-- After an observed breach, only this incident's later verified services count.
The suffix may contain any number of breaches or services for other incidents. -/
theorem access_after_last_breach_iff (s : RestorationState w) (quota : ℕ+)
    (after : TrialJournal Person Event) (clean : .breach ∉ incidentTrials w after) :
    w ∈ (reassess (s.receive (s.journal ++ (w, .breach) :: after)) quota).evidence.access ↔
      w ∈ s.baseline.evidence.consent ∧ w ∈ s.baseline.evidence.safeContact ∧
      quota.val ≤ (incidentTrials w after).count .verified := by
  have history : incidentTrials w (s.journal ++ (w, .breach) :: after) =
      incidentTrials w s.journal ++ .breach :: incidentTrials w after := by
    simp [incidentTrials]
  simp [reassess, RestorationState.receive, history, credit_after_last_breach _ _ clean]

/-- A service observed solely for another incident cannot restore this one after
a breach, even when the parties coincide and both consent and safety hold. -/
theorem foreign_service_cannot_restore (s : RestorationState w) (quota : ℕ+)
    (other : Wrongdoing Person Event) (distinct : other ≠ w) :
    w ∉ (reassess (s.receive (s.journal ++ [(w, .breach), (other, .verified)])) quota).evidence.access := by
  rw [access_after_last_breach_iff s quota [(other, .verified)] (by simp [incidentTrials, distinct])]
  simp [incidentTrials, distinct]

/-- Renouncing vengeance commutes with revising access at the current journal.
The verdict, assessments of trust, offices and every other access entry survive. -/
theorem forgiveness_commutes_with_reassessment (s : RestorationState w) (quota : ℕ+) :
    (reassess s quota).forgive = reassess s.forgive quota ∧
    Forgiveness (reassess s.forgive quota) ∧
    (reassess s.forgive quota).evidence.verdict = s.baseline.evidence.verdict ∧
    (reassess s.forgive quota).evidence.trust = s.baseline.evidence.trust ∧
    (reassess s.forgive quota).evidence.office = s.baseline.evidence.office ∧
    ∀ j ≠ w, j ∈ (reassess s.forgive quota).evidence.access ↔ j ∈ s.baseline.evidence.access := by
  obtain ⟨forgiven, frame⟩ := forgiveness_preserves_truth_and_boundaries s.baseline
  exact ⟨rfl, forgiven, rfl, rfl, rfl, fun j hj => by simp [reassess, RestorationState.forgive, hj, frame]⟩

/-- From any current journal, a quota of fresh verified services can restore
access. A subsequent breach revokes it. Resubmitting the once-successful journal
leaves the revoked state intact, including its forgiveness and protected distance. -/
theorem restoration_and_relapse (s : RestorationState w) (quota : ℕ+)
    (agrees : w ∈ s.baseline.evidence.consent) (safe : w ∈ s.baseline.evidence.safeContact) :
    let current := s.forgive
    let recovered := current.receive
      (current.journal ++ (w, .breach) :: List.replicate quota.val (w, .verified))
    let revoked := recovered.receive (recovered.journal ++ [(w, .breach)])
    w ∈ (reassess recovered quota).evidence.access ∧
    w ∉ (reassess revoked quota).evidence.access ∧
    Forgiveness (reassess revoked quota) ∧ revoked.receive recovered.journal = revoked := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply (access_after_last_breach_iff ..).2
    · exact ⟨agrees, safe, by simp [incidentTrials]⟩
    · simp [incidentTrials]
  · rw [access_after_last_breach_iff _ quota [] (by simp [incidentTrials])]
    simp [incidentTrials]
  · simpa [reassess, RestorationState.receive, RestorationState.forgive, Forgiveness] using
      (forgiveness_preserves_truth_and_boundaries s.baseline).1
  · apply RestorationState.receive_of_shorter
    simp [RestorationState.receive]

/-- Concrete relational records with the same adverse finding and independent consent
and safety entries. The affected person initially seeks vengeance and withholds access. -/
def pendingResponse (w : Wrongdoing Person Event) (consents safe : Bool) : RelationalResponse w :=
  ⟨true, ⟨{w}, if consents then {w} else ∅, ∅, ∅, if safe then {w} else ∅, ∅, ∅, ∅, ∅⟩⟩

/-- All three restoration gates vary independently for the same parties and adverse
finding. Unsupported statements add no credit, regardless of their number. -/
theorem restoration_profiles (w : Wrongdoing Person Event) (consents safe : Bool) (quota : ℕ+)
    (services statements : ℕ) :
    let s := RestorationState.start (pendingResponse w consents safe).forgive
    let after := List.replicate services (w, Trial.verified) ++ List.replicate statements (w, Trial.statement)
    let updated := reassess (s.receive (s.journal ++ (w, .breach) :: after)) quota
    Forgiveness updated ∧ TruthfulCondemnation updated.evidence.verdict w ∧
    (w ∈ updated.evidence.access ↔ consents = true ∧ safe = true ∧ quota.val ≤ services) := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · simp [reassess, RestorationState.receive, RestorationState.start, Forgiveness, RelationalResponse.forgive]
  · simp [reassess, RestorationState.receive, RestorationState.start, pendingResponse,
      RelationalResponse.forgive, TruthfulCondemnation]
  · rw [access_after_last_breach_iff _ _ _ (by simp [incidentTrials])]
    cases consents <;> cases safe <;> simp [RestorationState.start, RelationalResponse.forgive,
      pendingResponse, incidentTrials, List.count_replicate]

/-- Two runs from the same baseline have the same tagged entries in different
orders. Only the run with enough service after the last breach restores access. -/
theorem counts_cannot_recover_boundary (w : Wrongdoing Person Event) (quota : ℕ+) :
    ∃ h k : TrialJournal Person Event, h.Perm k ∧
      let s := RestorationState.start (pendingResponse w true true).forgive
      let granted := reassess (s.receive h) quota
      let denied := reassess (s.receive k) quota
      w ∈ granted.evidence.access ∧ w ∉ denied.evidence.access ∧
      Forgiveness denied ∧ TruthfulCondemnation denied.evidence.verdict w := by
  let services := List.replicate quota.val (w, Trial.verified)
  refine ⟨(w, .breach) :: services, services ++ [(w, .breach)], ?_, ?_⟩
  · exact (List.perm_append_comm : ([(w, Trial.breach)] ++ services).Perm (services ++ [(w, .breach)]))
  dsimp only
  have earned : trialCredit 0 (.breach :: List.replicate quota.val .verified) = quota.val := by
    simpa using credit_after_last_breach [] (List.replicate quota.val .verified) (by simp) 0
  have lost := credit_after_last_breach (List.replicate quota.val .verified) [] (by simp) 0
  simp [reassess, RestorationState.receive, RestorationState.start, incidentTrials, services,
    earned, lost,
    pendingResponse, RelationalResponse.forgive, Forgiveness, TruthfulCondemnation]

/-- Successful screening, actual verified service, consent and forgiveness can all
coexist with continued protected distance when contact remains unsafe. -/
theorem successful_screen_with_protected_distance (w : Wrongdoing Person Event) :
    ∃ r : RelationalResponse w, ¬ Forgiveness r ∧ Forgiveness r.forgive ∧
      (referenceScreen 1 1).Separates ⟨1/2, by norm_num⟩ 1 ∧
      ∀ quota : ℕ+, let journal := (w, Trial.breach) :: List.replicate quota.val (w, Trial.verified)
        let s := (RestorationState.start r.forgive).receive journal
        let updated := reassess s quota
        trialCredit 0 (incidentTrials w s.journal) = quota.val ∧ w ∈ updated.evidence.consent ∧
        TruthfulCondemnation updated.evidence.verdict w ∧ w ∉ updated.evidence.access ∧
        ¬ SafeReconciliation updated := by
  let r := pendingResponse w true false
  refine ⟨r, Bool.noConfusion, (forgiveness_preserves_truth_and_boundaries r).1,
    signaling_boundaries_realized.1, fun quota => ?_⟩
  have credit := credit_after_last_breach [] (List.replicate quota.val .verified) (by simp) 0
  simp only [RestorationState.start, RestorationState.receive, List.nil_prefix, ite_true]
  refine ⟨by simpa [incidentTrials] using credit, rfl, rfl, ?_,
    unsafe_contact_precludes_reconciliation (by
      simp [r, pendingResponse, reassess, RelationalResponse.forgive])⟩
  simp [r, pendingResponse, reassess, RelationalResponse.forgive]

end

end DDF.Extensions.GameTheoryOfTrustAndBetrayal
