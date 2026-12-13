import DDF.Foundations.AgencyChoiceAndIncentives
import DDF.Reality.InstitutionsPowerAndAccountability
import Mathlib

/-!
# Hidden effort, limited liability, and independent auditing

A risk-neutral agent privately chooses effort. Contracts pay on publicly observed signals.
Low effort costs zero, high effort costs `c`, and the outside option is zero. Rent is the
agent's expected wage net of effort cost. Weak implementation permits indifference.

An audit supplies a second Bernoulli observation, independent of output conditional on
effort. The most favorable joint outcome has the smallest likelihood under shirking
relative to diligence. This yields a sharp rent bound over all four-state contracts.
-/

namespace DDF.Economics.PrincipalAgentMoralHazardAndMonitoring

open DDF.Reality.InstitutionsPowerAndAccountability (ReviewRoutes)

noncomputable section

inductive Effort
  | low | high
  deriving DecidableEq

def Effort.cost (c : ℝ) : Effort → ℝ
  | .low => 0
  | .high => c

/-- Probabilities of a favorable observation under each effort level. -/
structure Signal where
  low : ℝ
  high : ℝ
  low_nonneg : 0 ≤ low
  informative : low < high
  high_le_one : high ≤ 1

namespace Signal

variable (s : Signal)

def pass : Effort → ℝ
  | .low => s.low
  | .high => s.high

def mass (e : Effort) : Bool → ℝ
  | true => s.pass e
  | false => 1 - s.pass e

theorem high_pos : 0 < s.high := s.low_nonneg.trans_lt s.informative

theorem mass_nonneg (e : Effort) (b : Bool) : 0 ≤ s.mass e b := by
  cases e <;> cases b <;> simp only [mass, pass]
  · exact sub_nonneg.mpr (s.informative.le.trans s.high_le_one)
  · exact s.low_nonneg
  · exact sub_nonneg.mpr s.high_le_one
  · exact s.high_pos.le

/-- Cross multiplication also covers observations with zero high-effort probability. -/
theorem likelihood_bound (b : Bool) :
    s.low * s.mass .high b ≤ s.high * s.mass .low b := by
  cases b <;> simp only [mass, pass] <;> linarith [s.informative]

end Signal

/-- Posted wages for unfavorable and favorable output. Effort is never a contract input. -/
@[ext] structure Wage where
  failure : ℝ
  success : ℝ

def Wage.Limited (w : Wage) : Prop := 0 ≤ w.failure ∧ 0 ≤ w.success

def Wage.spread (w : Wage) : ℝ := w.success - w.failure

def Wage.mean (w : Wage) (p : ℝ) : ℝ := (1 - p) * w.failure + p * w.success

def utility (s : Signal) (c : ℝ) (w : Wage) (e : Effort) : ℝ :=
  w.mean (s.pass e) - e.cost c

def BestResponse (u : Effort → ℝ) (e : Effort) : Prop := ∀ other, u other ≤ u e

/-- In a binary choice, strict preference characterizes unique implementation. -/
theorem unique_high_iff (u : Effort → ℝ) :
    (∀ e, BestResponse u e ↔ e = .high) ↔ u .low < u .high := by
  constructor
  · intro h
    apply lt_of_not_ge
    intro hle
    have best : BestResponse u .low := by
      intro other
      cases other <;> first | exact le_rfl | exact hle
    exact Effort.noConfusion ((h .low).mp best)
  · intro h e
    cases e with
    | low => exact ⟨fun best => (h.not_ge (best .high)).elim, fun h' => nomatch h'⟩
    | high =>
      refine ⟨fun _ => rfl, fun _ other => ?_⟩
      cases other <;> first | exact le_rfl | exact h.le

namespace Signal

variable (s : Signal)

def minimumBonus (c : ℝ) : ℝ := c / (s.high - s.low)

def minimumRent (c : ℝ) : ℝ := s.low * c / (s.high - s.low)

def bonusOnly (b : ℝ) : Wage := ⟨0, b⟩

theorem incentive_compatible_iff (c : ℝ) (w : Wage) :
    BestResponse (utility s c w) .high ↔ s.minimumBonus c ≤ w.spread := by
  rw [minimumBonus, div_le_iff₀ (sub_pos.mpr s.informative)]
  have gap : utility s c w .high - utility s c w .low =
      w.spread * (s.high - s.low) - c := by
    unfold utility Wage.mean Wage.spread
    simp only [pass, Effort.cost]
    ring
  constructor
  · intro h
    linarith [h .low]
  · intro h other
    cases other with
    | low => linarith
    | high => exact le_rfl

/-- Excess rent separates into the failure wage and the return on excess spread. -/
theorem rent_decomposition (c : ℝ) (w : Wage) :
    utility s c w .high = s.minimumRent c + w.failure +
      s.high * (w.spread - s.minimumBonus c) := by
  dsimp [utility, Wage.mean, pass, Effort.cost, minimumRent, Wage.spread, minimumBonus]
  field_simp [ne_of_gt (sub_pos.mpr s.informative)]
  ring

theorem rent_bound {c : ℝ} {w : Wage} (hw : w.Limited)
    (ic : BestResponse (utility s c w) .high) :
    s.minimumRent c ≤ utility s c w .high := by
  rw [s.rent_decomposition]
  have excess := sub_nonneg.mpr ((s.incentive_compatible_iff c w).mp ic)
  linarith [hw.1, mul_nonneg s.high_pos.le excess]

/-- Equality characterizes the entire optimal wage schedule, including the wage on failure. -/
theorem rent_eq_iff {c : ℝ} {w : Wage} (hw : w.Limited)
    (ic : BestResponse (utility s c w) .high) :
    utility s c w .high = s.minimumRent c ↔ w = bonusOnly (s.minimumBonus c) := by
  rw [s.rent_decomposition]
  have excess := sub_nonneg.mpr ((s.incentive_compatible_iff c w).mp ic)
  constructor
  · intro h
    have prod := mul_nonneg s.high_pos.le excess
    have hf : w.failure = 0 := by linarith [hw.1]
    have hz : s.high * (w.spread - s.minimumBonus c) = 0 := by linarith
    have hb := sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left s.high_pos.ne')
    ext
    · exact hf
    · simpa [Wage.spread, hf, bonusOnly] using hb
  · rintro rfl
    simp [bonusOnly, Wage.spread]

/-- The exact spread and net rent are attained together. Both efforts are optimal there. -/
theorem exact_minimum_bonus_and_rent {c : ℝ} (hc : 0 < c) :
    let w := bonusOnly (s.minimumBonus c)
    w.Limited ∧ w.spread = s.minimumBonus c ∧ BestResponse (utility s c w) .high ∧
      utility s c w .low = utility s c w .high ∧ utility s c w .high = s.minimumRent c ∧
      IsLeast {r | ∃ v : Wage, v.Limited ∧ BestResponse (utility s c v) .high ∧
        utility s c v .high = r} (s.minimumRent c) := by
  dsimp only
  let w := bonusOnly (s.minimumBonus c)
  have ll : w.Limited := ⟨le_rfl, (div_pos hc (sub_pos.mpr s.informative)).le⟩
  have spread : w.spread = s.minimumBonus c := by simp [w, Wage.spread, bonusOnly]
  have ic := (s.incentive_compatible_iff c w).mpr spread.ge
  have rent := (s.rent_eq_iff ll ic).mpr rfl
  have tie : utility s c w .low = utility s c w .high := by
    rw [rent]
    simp [utility, w, bonusOnly, Wage.mean, pass, Effort.cost, minimumBonus, minimumRent,
      mul_div_assoc]
  exact ⟨ll, spread, ic, tie, rent, ⟨w, ll, ic, rent⟩,
    fun _ ⟨_, hv, hic, heq⟩ => heq ▸ s.rent_bound hv hic⟩

/-- Positive probability of a lucky success under shirking is exactly the strict-rent condition. -/
theorem minimumRent_pos_iff {c : ℝ} (hc : 0 < c) : 0 < s.minimumRent c ↔ 0 < s.low := by
  rw [minimumRent, div_pos_iff_of_pos_right (sub_pos.mpr s.informative),
    mul_pos_iff_of_pos_right hc]

/-- Any rent strictly above the floor purchases strict implementation. -/
theorem strict_at_rent {c r : ℝ} (hc : 0 < c) (hr : s.minimumRent c < r) :
    ∃ w : Wage, w.Limited ∧ utility s c w .high = r ∧
      ∀ e, BestResponse (utility s c w) e ↔ e = .high := by
  have gap := sub_pos.mpr s.informative
  have rpos : 0 < r := (div_nonneg (mul_nonneg s.low_nonneg hc.le) gap.le).trans_lt hr
  let w := bonusOnly ((r + c) / s.high)
  have high : utility s c w .high = r := by
    simp only [utility, w, bonusOnly, Wage.mean, pass, Effort.cost, mul_zero, zero_add]
    rw [mul_comm s.high, div_mul_cancel₀ _ s.high_pos.ne', add_sub_cancel_right]
  refine ⟨w, ⟨le_rfl, (div_pos (add_pos rpos hc) s.high_pos).le⟩, high,
    (unique_high_iff _).mpr ?_⟩
  rw [high]
  simp only [utility, w, bonusOnly, Wage.mean, pass, Effort.cost, mul_zero, zero_add, sub_zero]
  rw [← mul_div_assoc, div_lt_iff₀ s.high_pos]
  have h := (div_lt_iff₀ gap).mp hr
  linarith

end Signal

/-! ## Joint evidence and optimal wages -/

variable (s a : Signal)

/-- A favorable joint record requires both output success and a clean audit. -/
def confirmed : Signal where
  low := s.low * a.low
  high := s.high * a.high
  low_nonneg := mul_nonneg s.low_nonneg a.low_nonneg
  informative := calc
    s.low * a.low ≤ s.low * a.high := mul_le_mul_of_nonneg_left a.informative.le s.low_nonneg
    _ < s.high * a.high := mul_lt_mul_of_pos_right s.informative a.high_pos
  high_le_one := calc
    s.high * a.high ≤ 1 * a.high := mul_le_mul_of_nonneg_right s.high_le_one a.high_pos.le
    _ ≤ 1 := by simpa only [one_mul] using a.high_le_one

/-- Independence is imposed conditional on effort, by specifying the whole product law. -/
def jointMass (e : Effort) (z : Bool × Bool) : ℝ := s.mass e z.1 * a.mass e z.2

theorem joint_marginals (e : Effort) (b : Bool) :
    jointMass s a e (b, false) + jointMass s a e (b, true) = s.mass e b ∧
    jointMass s a e (false, b) + jointMass s a e (true, b) = a.mass e b := by
  constructor <;> simp only [jointMass, Signal.mass] <;> ring

/-- The posterior odds of shirking equal its prior odds times this likelihood ratio. -/
def shirkingLikelihood (s : Signal) : ℝ := s.low / s.high

theorem confirmation_reduces_likelihood (hnoise : 0 < s.low) :
    shirkingLikelihood (confirmed s a) < shirkingLikelihood s := by
  apply (div_lt_div_iff₀ (confirmed s a).high_pos s.high_pos).mpr
  change s.low * a.low * s.high < s.low * (s.high * a.high)
  nlinarith [mul_pos (mul_pos hnoise s.high_pos) (sub_pos.mpr a.informative)]

/-- Bayes' rule for the probability of shirking after a favorable observation,
given prior probability `q` of shirking. -/
def posteriorLow (s : Signal) (q : ℝ) : ℝ :=
  (q * s.low) / (q * s.low + (1 - q) * s.high)

theorem confirmation_reduces_posterior {q : ℝ} (hq : 0 < q) (hq' : q < 1)
    (hnoise : 0 < s.low) :
    posteriorLow (confirmed s a) q < posteriorLow s q := by
  have den (x : Signal) : 0 < q * x.low + (1 - q) * x.high :=
    add_pos_of_nonneg_of_pos (mul_nonneg hq.le x.low_nonneg)
      (mul_pos (sub_pos.mpr hq') x.high_pos)
  apply (div_lt_div_iff₀ (den _) (den _)).mpr
  have odds := (div_lt_div_iff₀ (confirmed s a).high_pos s.high_pos).mp
    (confirmation_reduces_likelihood s a hnoise)
  nlinarith only [mul_pos (mul_pos hq (sub_pos.mpr hq')) (sub_pos.mpr odds)]

theorem audit_lowers_minimum_rent {c : ℝ} (hc : 0 < c) (hnoise : 0 < s.low) :
    (confirmed s a).minimumRent c < s.minimumRent c := by
  apply (div_lt_div_iff₀ (sub_pos.mpr (confirmed s a).informative)
    (sub_pos.mpr s.informative)).mpr
  have odds := (div_lt_div_iff₀ (confirmed s a).high_pos s.high_pos).mp
    (confirmation_reduces_likelihood s a hnoise)
  nlinarith only [mul_pos hc (sub_pos.mpr odds)]

abbrev JointWage := Bool × Bool → ℝ

def JointLimited (w : JointWage) : Prop := ∀ z, 0 ≤ w z

def jointMean (w : JointWage) (e : Effort) : ℝ := ∑ z, jointMass s a e z * w z

def jointUtility (c : ℝ) (w : JointWage) (e : Effort) : ℝ :=
  jointMean s a w e - e.cost c

/-- Weighting the outcome likelihood bounds by nonnegative wages bounds the expected
wage from shirking in terms of the expected wage from diligence. -/
theorem joint_likelihood_bound (w : JointWage) (hw : JointLimited w) :
    (confirmed s a).low * jointMean s a w .high ≤
      (confirmed s a).high * jointMean s a w .low := by
  unfold jointMean
  simp only [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro z _
  have h := mul_le_mul (s.likelihood_bound z.1) (a.likelihood_bound z.2)
    (mul_nonneg a.low_nonneg (a.mass_nonneg .high z.2))
    (mul_nonneg s.high_pos.le (s.mass_nonneg .low z.1))
  dsimp [confirmed, jointMass]
  simpa only [mul_assoc, mul_left_comm, mul_comm] using mul_le_mul_of_nonneg_right h (hw z)

/-- Lower bound for an arbitrary nonnegative wage table on the full joint observation. -/
theorem joint_rent_bound {c : ℝ} {w : JointWage} (hw : JointLimited w)
    (ic : BestResponse (jointUtility s a c w) .high) :
    (confirmed s a).minimumRent c ≤ jointUtility s a c w .high := by
  apply (div_le_iff₀ (sub_pos.mpr (confirmed s a).informative)).mpr
  have h := ic .low
  simp only [jointUtility, Effort.cost, sub_zero] at h ⊢
  have bound := joint_likelihood_bound s a w hw
  nlinarith only [bound, mul_nonneg (confirmed s a).high_pos.le (sub_nonneg.mpr h)]

/-- Lift a binary wage schedule to the joint record by paying success only on double pass. -/
def onConfirmation (w : Wage) : JointWage := fun z =>
  if z.1 && z.2 then w.success else w.failure

theorem onConfirmation_limited {w : Wage} (hw : w.Limited) : JointLimited (onConfirmation w) := by
  rintro ⟨b, d⟩
  cases b <;> cases d <;> first | exact hw.1 | exact hw.2

theorem onConfirmation_utility (c : ℝ) (w : Wage) :
    jointUtility s a c (onConfirmation w) = utility (confirmed s a) c w := by
  funext e
  cases e <;>
    simp [jointUtility, jointMean, Fintype.sum_prod_type, jointMass,
      Signal.mass, Signal.pass, onConfirmation, utility, confirmed, Wage.mean, Effort.cost] <;> ring

/-- The full wage-design problem has a minimum. A single payment on double pass attains it. -/
theorem exact_audited_rent {c : ℝ} (hc : 0 < c) :
    IsLeast {r | ∃ w : JointWage, JointLimited w ∧ BestResponse (jointUtility s a c w) .high ∧
      jointUtility s a c w .high = r} ((confirmed s a).minimumRent c) := by
  obtain ⟨ll, _, ic, _, rent, _⟩ := (confirmed s a).exact_minimum_bonus_and_rent hc
  refine ⟨⟨onConfirmation _, onConfirmation_limited ll, ?_, ?_⟩,
    fun _ ⟨_, hw, hic, eq⟩ => eq ▸ joint_rent_bound s a hw hic⟩
  · rwa [onConfirmation_utility]
  · rwa [onConfirmation_utility]

/-- Choose the midpoint of the rent saving. High effort is the unique best response,
participation is strictly profitable, and rent stays below every output-only IC rent. -/
theorem strict_monitoring_value {c : ℝ} (hc : 0 < c) (hnoise : 0 < s.low) :
    ∃ w : JointWage, JointLimited w ∧ (∀ e, BestResponse (jointUtility s a c w) e ↔ e = .high) ∧
      0 < jointUtility s a c w .high ∧ jointUtility s a c w .high < s.minimumRent c := by
  have saving := audit_lowers_minimum_rent s a hc hnoise
  let r := ((confirmed s a).minimumRent c + s.minimumRent c) / 2
  have above : (confirmed s a).minimumRent c < r := by dsimp [r]; linarith
  have below : r < s.minimumRent c := by dsimp [r]; linarith
  have nonneg : 0 ≤ (confirmed s a).minimumRent c :=
    div_nonneg (mul_nonneg (confirmed s a).low_nonneg hc.le)
      (sub_nonneg.mpr (confirmed s a).informative.le)
  obtain ⟨w, hw, rent, unique⟩ := (confirmed s a).strict_at_rent hc above
  refine ⟨onConfirmation w, onConfirmation_limited hw, ?_⟩
  rw [onConfirmation_utility, rent]
  exact ⟨unique, nonneg.trans_lt above, below⟩

/-- An audit is usable exactly when its record can reach the contract. -/
def availableSignal {Route Gate : Type*} (routes : ReviewRoutes Route Gate)
    (closed : Set Gate) : Signal := by
  classical
  exact if routes.Available closed then confirmed s a else s

/-- Rent falls under every gate closure exactly when one eligible route is fully protected. -/
theorem robust_saving_iff_protected_route {Route Gate : Type*} (routes : ReviewRoutes Route Gate)
    {c : ℝ} (hc : 0 < c) (hnoise : 0 < s.low) :
    (∀ closed, (availableSignal s a routes closed).minimumRent c < s.minimumRent c) ↔
      ∃ i ∈ routes.eligible, routes.exposure i = ∅ := by
  rw [← routes.robust_iff_protected_route]
  unfold ReviewRoutes.Robust
  apply forall_congr'
  intro closed
  by_cases h : routes.Available closed <;>
    simp [availableSignal, h, audit_lowers_minimum_rent s a hc hnoise]

/-! ## Witnesses and limits -/

/-- A failure-state fine extracts the entire rent while preserving incentives.
The base salary is the negative of the exact limited-liability rent. -/
theorem failure_fine_extracts_rent {c : ℝ} (hc : 0 < c) (hnoise : 0 < s.low) :
    ∃ w : Wage, w.failure < 0 ∧ BestResponse (utility s c w) .high ∧
      utility s c w .high = 0 ∧ utility s c w .low = 0 := by
  let w : Wage := ⟨-s.minimumRent c, s.minimumBonus c - s.minimumRent c⟩
  have spread : w.spread = s.minimumBonus c := by dsimp [Wage.spread, w]; ring
  refine ⟨w, neg_lt_zero.mpr ((s.minimumRent_pos_iff hc).mpr hnoise),
    (s.incentive_compatible_iff c w).mpr spread.ge, ?_, ?_⟩
  · rw [s.rent_decomposition, spread]
    simp [w]
  · dsimp [utility, Wage.mean, Signal.pass, Effort.cost, w, Signal.minimumRent, Signal.minimumBonus]
    field_simp [(sub_pos.mpr s.informative).ne']
    ring

/-- Copying output into an audit field preserves the payoff of some output-only contract
for each effort. Even arbitrary payments on the two off-diagonal records cannot save rent. -/
theorem copied_output_cannot_save_rent {c : ℝ} (w : JointWage) (hw : JointLimited w) :
    let copied := fun e : Effort =>
      (1 - s.pass e) * w (false, false) + s.pass e * w (true, true) - e.cost c
    BestResponse copied .high → s.minimumRent c ≤ copied .high := by
  let v : Wage := ⟨w (false, false), w (true, true)⟩
  exact s.rent_bound (w := v) ⟨hw _, hw _⟩

/-- With no lucky successes, the output-only optimum pays zero rent despite positive cost. -/
theorem no_lucky_success_counterexample :
    ∃ (s : Signal) (w : Wage), s.high < 1 ∧ w.Limited ∧
      BestResponse (utility s 1 w) .high ∧ utility s 1 w .high = 0 := by
  let x : Signal := ⟨0, 1 / 2, by norm_num, by norm_num, by norm_num⟩
  obtain ⟨hw, _, ic, _, rent, _⟩ := x.exact_minimum_bonus_and_rent (c := 1) (by norm_num)
  exact ⟨x, _, by norm_num [x], hw, ic, by simpa [x, Signal.minimumRent] using rent⟩

/-- Requiring confirmation can increase the face value of the bonus while decreasing rent.
All four records have positive probability under both efforts in this example. -/
theorem noisy_audit_example :
    ∃ s a : Signal, (∀ e z, 0 < jointMass s a e z) ∧
      s.minimumBonus 1 = 2 ∧ (confirmed s a).minimumBonus 1 = 12 / 5 ∧
      s.minimumRent 1 = 1 / 2 ∧ (confirmed s a).minimumRent 1 = 1 / 5 ∧
      ∃ w : JointWage, JointLimited w ∧ jointUtility s a 1 w .high = 1 / 4 ∧
        ∀ e, BestResponse (jointUtility s a 1 w) e ↔ e = .high := by
  let x : Signal := ⟨1 / 4, 3 / 4, by norm_num, by norm_num, by norm_num⟩
  let y : Signal := ⟨1 / 3, 2 / 3, by norm_num, by norm_num, by norm_num⟩
  refine ⟨x, y, ?_, ?_, ?_, ?_, ?_, onConfirmation (Signal.bonusOnly (5 / 2)), ?_, ?_, ?_⟩
  · rintro e ⟨b, d⟩
    cases e <;> cases b <;> cases d <;> norm_num [jointMass, Signal.mass, Signal.pass, x, y]
  · norm_num [Signal.minimumBonus, x]
  · norm_num [Signal.minimumBonus, confirmed, x, y]
  · norm_num [Signal.minimumRent, x]
  · norm_num [Signal.minimumRent, confirmed, x, y]
  · apply onConfirmation_limited
    norm_num [Signal.bonusOnly, Wage.Limited]
  · rw [onConfirmation_utility]
    norm_num [utility, Wage.mean, Signal.pass, Effort.cost, Signal.bonusOnly, confirmed, x, y]
  · rw [unique_high_iff, onConfirmation_utility]
    norm_num [utility, Wage.mean, Signal.pass, Effort.cost, Signal.bonusOnly, confirmed, x, y]

end

end DDF.Economics.PrincipalAgentMoralHazardAndMonitoring
