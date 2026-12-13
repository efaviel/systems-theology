import DDF.Foundations.ProbabilityAndBayesianInference
import DDF.Reality.HumanBecomingAndDevelopment
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# Precision, attention, and affect

Each leaf of a hierarchy supplies a scalar estimate and a strictly positive precision.
Internal nodes pool disjoint collections of readings on a common scale. The two
sufficient statistics are total precision and the sum of precision times reading.

Attention is a finite allocation. One unit of attention can supply one unit of
observation precision against a unit prior. At zero allocation the prior survives.
The last model separates the accuracy of a loss forecast, the personal stakes of
the realized loss, and the change in an explicit expectation.
-/

namespace DDF.MindAndLanguage.PredictiveMindAndAttention

open scoped BigOperators NNReal
open DDF.Foundations.ProbabilityAndBayesianInference
open DDF.Reality.HumanBecomingAndDevelopment

noncomputable section

/-- A scalar reading on a common scale, with its precision. -/
@[ext] structure Estimate where
  mean : ℝ
  precision : ℝ
  positive : 0 < precision

def Estimate.moment (a : Estimate) : ℝ := a.precision * a.mean

/-- Independent contributions add both precision and precision-weighted readings. -/
def Estimate.pool (a b : Estimate) : Estimate where
  mean := (a.moment + b.moment) / (a.precision + b.precision)
  precision := a.precision + b.precision
  positive := add_pos a.positive b.positive

theorem Estimate.moment_pool (a b : Estimate) :
    (a.pool b).moment = a.moment + b.moment := by
  change (a.precision + b.precision) * (_ / _) = _
  field_simp [(add_pos a.positive b.positive).ne']

/-- Write the posterior as a function of the observation-to-prior precision ratio. -/
def ratioMean (m x r : ℝ) : ℝ := (m + r * x) / (1 + r)

theorem Estimate.pool_eq_ratioMean (a b : Estimate) :
    (a.pool b).mean = ratioMean a.mean b.mean (b.precision / a.precision) := by
  unfold pool moment ratioMean
  dsimp
  have h := (add_pos a.positive b.positive).ne'
  field_simp [a.positive.ne', h]

/-- The displacement is the forecast error times the observation's share of precision. -/
theorem ratioMean_sub_prior (m x : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    ratioMean m x r - m = r / (1 + r) * (x - m) := by
  unfold ratioMean
  field_simp [(by linarith : 1 + r ≠ 0)]
  ring

/-- The uncorrected part of the error is exactly the prior's share. -/
theorem observation_sub_ratioMean (m x : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    x - ratioMean m x r = (x - m) / (1 + r) := by
  unfold ratioMean
  field_simp [(by linarith : 1 + r ≠ 0)]
  ring

/-- Strict betweenness holds in either orientation of the discrepancy. -/
theorem Estimate.pool_strictly_between (a b : Estimate) (hne : a.mean ≠ b.mean) :
    min a.mean b.mean < (a.pool b).mean ∧ (a.pool b).mean < max a.mean b.mean := by
  let r := b.precision / a.precision
  have hr : 0 < r := div_pos b.positive a.positive
  have hd : 0 < 1 + r := by linarith
  rw [a.pool_eq_ratioMean b]
  change min _ _ < ratioMean _ _ r ∧ ratioMean _ _ r < max _ _
  have move := ratioMean_sub_prior a.mean b.mean hr.le
  have leftOver := observation_sub_ratioMean a.mean b.mean hr.le
  rcases lt_or_gt_of_ne hne with h | h
  · rw [min_eq_left h.le, max_eq_right h.le]
    exact ⟨sub_pos.mp (move ▸ mul_pos (div_pos hr hd) (sub_pos.mpr h)),
      sub_pos.mp (leftOver ▸ div_pos (sub_pos.mpr h) hd)⟩
  · rw [min_eq_right h.le, max_eq_left h.le]
    exact ⟨sub_neg.mp (leftOver ▸ div_neg_of_neg_of_pos (sub_neg.mpr h) hd),
      sub_neg.mp (move ▸ mul_neg_of_pos_of_neg (div_pos hr hd) (sub_neg.mpr h))⟩

/-- The sign of precision sensitivity follows the signed discrepancy.
Its magnitude decays with the square of one plus the ratio. -/
theorem hasDerivAt_ratioMean (m x : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    HasDerivAt (ratioMean m x) ((x - m) / (1 + r) ^ 2) r := by
  have num := ((hasDerivAt_id r).mul_const x).const_add m
  have den := (hasDerivAt_id r).const_add (1 : ℝ)
  have rule := num.fun_div den (by change 1 + r ≠ 0; linarith)
  have coeff : (1 * x * (1 + r) - (m + r * x) * 1) / (1 + r) ^ 2 =
      (x - m) / (1 + r) ^ 2 := by ring
  exact coeff ▸ rule

/-- Increasing the reciprocal ratio gives the opposite signed sensitivity. -/
theorem hasDerivAt_prior_ratio (m x : ℝ) {q : ℝ} (hq : 0 < q) :
    HasDerivAt (fun p => (p * m + x) / (p + 1)) ((m - x) / (q + 1) ^ 2) q := by
  have swap : (fun p : ℝ => (p * m + x) / (p + 1)) = ratioMean x m := by
    funext p
    simp only [ratioMean, add_comm x, add_comm (1 : ℝ)]
  rw [swap, add_comm q 1]
  exact hasDerivAt_ratioMean x m hq.le

/-- The normalized coefficients can also be realized as complementary likelihoods
whose Bayes factor is the original precision ratio. -/
theorem Estimate.likelihood_representation (a b : Estimate) :
    ∃ p q : Likelihood, p.val + q.val = 1 ∧
      BayesFactor p q p.property.1.le q.property.1 = b.precision / a.precision ∧
      (a.pool b).mean = q.val * a.mean + p.val * b.mean := by
  obtain ⟨p, q, _, _, hsum, hodds⟩ := positive_ratio_realizable
    ⟨b.precision / a.precision, div_pos b.positive a.positive⟩
  refine ⟨p, q, hsum, hodds, ?_⟩
  have hratio : p.val / q.val = b.precision / a.precision := hodds
  rw [a.pool_eq_ratioMean b, ← hratio, ratioMean]
  have hd : 0 < 1 + p.val / q.val := by positivity [p.property.1, q.property.1]
  apply (div_eq_iff hd.ne').mpr
  field_simp [q.property.1.ne']
  linear_combination -(q.val * a.mean + p.val * b.mean) * hsum

/-! ## Hierarchical pooling -/

/-- Each branch combines its children's messages. A leaf occurrence contributes once. -/
inductive Hierarchy where
  | reading (a : Estimate)
  | branch (lower upper : Hierarchy)

def Hierarchy.posterior : Hierarchy → Estimate
  | .reading a => a
  | .branch l r => l.posterior.pool r.posterior

def Hierarchy.readings : Hierarchy → List Estimate
  | .reading a => [a]
  | .branch l r => l.readings ++ r.readings

/-- Every finite nesting sends precisely the sufficient statistics of its leaves. -/
theorem Hierarchy.sufficient_statistics (h : Hierarchy) :
    h.posterior.precision = (h.readings.map Estimate.precision).sum ∧
    h.posterior.moment = (h.readings.map Estimate.moment).sum := by
  induction h with
  | reading a => simp [posterior, readings]
  | branch l r hl hr =>
    simp only [posterior, readings, List.map_append, List.sum_append, Estimate.moment_pool]
    exact ⟨congrArg₂ (· + ·) hl.1 hr.1, congrArg₂ (· + ·) hl.2 hr.2⟩

/-- Flattening the hierarchy gives the same weighted mean at the root. -/
theorem Hierarchy.posterior_mean (h : Hierarchy) :
    h.posterior.mean =
      (h.readings.map Estimate.moment).sum / (h.readings.map Estimate.precision).sum := by
  rw [← h.sufficient_statistics.1, ← h.sufficient_statistics.2, Estimate.moment]
  field_simp [h.posterior.positive.ne']

/-- Regrouping or permuting the same multiset of readings leaves the entire message fixed. -/
theorem Hierarchy.posterior_eq_of_perm {h k : Hierarchy} (hp : h.readings.Perm k.readings) :
    h.posterior = k.posterior := by
  have prec := (hp.map Estimate.precision).sum_eq
  have mom := (hp.map Estimate.moment).sum_eq
  ext
  · rw [h.posterior_mean, k.posterior_mean, prec, mom]
  · rw [h.sufficient_statistics.1, k.sufficient_statistics.1, prec]

/-- Summed weighted squared prediction error over the leaves. -/
def Hierarchy.energy (h : Hierarchy) (z : ℝ) : ℝ :=
  (h.readings.map fun a => a.precision * (z - a.mean) ^ 2).sum

/-- Completing the square at every level gives the exact excess error at the root. -/
theorem Hierarchy.energy_gap (h : Hierarchy) (z : ℝ) :
    h.energy z - h.energy h.posterior.mean =
      h.posterior.precision * (z - h.posterior.mean) ^ 2 := by
  induction h generalizing z with
  | reading a => simp [energy, readings, posterior]
  | branch l r hl hr =>
    let c := l.posterior.pool r.posterior
    have center : (l.posterior.precision + r.posterior.precision) * c.mean =
        l.posterior.precision * l.posterior.mean + r.posterior.precision * r.posterior.mean :=
      l.posterior.moment_pool r.posterior
    change (l.branch r).energy z - (l.branch r).energy c.mean =
      (l.posterior.precision + r.posterior.precision) * (z - c.mean) ^ 2
    have splitEnergy (u : ℝ) : (l.branch r).energy u = l.energy u + r.energy u := by
      simp [energy, readings]
    rw [splitEnergy, splitEnergy]
    linear_combination hl z + hr z - hl c.mean - hr c.mean + 2 * (z - c.mean) * center

/-- Every different prediction pays a strictly positive excess cost. -/
theorem Hierarchy.unique_minimum (h : Hierarchy) {z : ℝ} (hz : z ≠ h.posterior.mean) :
    h.energy h.posterior.mean < h.energy z := by
  apply sub_pos.mp
  rw [h.energy_gap]
  exact mul_pos h.posterior.positive (sq_pos_of_ne_zero (sub_ne_zero.mpr hz))

/-- Reconstruct the path to the root by pooling with each successive sibling subtree. -/
def Hierarchy.ascend (h : Hierarchy) (siblings : List Hierarchy) : Hierarchy :=
  siblings.foldl .branch h

/-- On a path of any depth, each sibling adds only its own precision and moment. -/
theorem Hierarchy.ascend_statistics (h : Hierarchy) (siblings : List Hierarchy) :
    (h.ascend siblings).posterior.precision =
        h.posterior.precision + (siblings.map fun s => s.posterior.precision).sum ∧
      (h.ascend siblings).posterior.moment =
        h.posterior.moment + (siblings.map fun s => s.posterior.moment).sum := by
  induction siblings generalizing h with
  | nil => simp [ascend]
  | cons s rest ih =>
    obtain ⟨hp, hm⟩ := ih (h.branch s)
    simp only [List.map_cons, List.sum_cons]
    constructor
    · exact hp.trans (add_assoc ..)
    · exact hm.trans (by rw [posterior, Estimate.moment_pool, add_assoc])

/-- Vary the local precision ratio with the node's total precision fixed.
At the root, the local derivative is attenuated by the node's share of all precision. -/
theorem hasDerivAt_root_ratio (v : Estimate) (x : ℝ) (siblings : List Hierarchy)
    {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun t =>
      ((Hierarchy.reading {v with mean := ratioMean v.mean x t}).ascend siblings).posterior.mean)
      (v.precision / (v.precision + (siblings.map fun s => s.posterior.precision).sum) *
        ((x - v.mean) / (1 + r) ^ 2)) r := by
  let p := (siblings.map fun s => s.posterior.precision).sum
  let n := (siblings.map fun s => s.posterior.moment).sum
  have atRoot (t : ℝ) :
      ((Hierarchy.reading {v with mean := ratioMean v.mean x t}).ascend siblings).posterior.mean =
        (v.precision * ratioMean v.mean x t + n) / (v.precision + p) := by
    let focus := Hierarchy.reading {v with mean := ratioMean v.mean x t}
    let root := (focus.ascend siblings).posterior
    obtain ⟨hp, hm⟩ := focus.ascend_statistics siblings
    change root.precision = v.precision + p at hp
    change root.moment = v.precision * ratioMean v.mean x t + n at hm
    change root.mean = _
    rw [← hp, ← hm, Estimate.moment]
    field_simp [root.positive.ne']
  simp_rw [atRoot]
  have localRate := hasDerivAt_ratioMean v.mean x hr.le
  have slope := ((localRate.const_mul v.precision).add_const n).div_const (v.precision + p)
  convert slope using 1
  change v.precision / (v.precision + p) * _ = v.precision * _ / (v.precision + p)
  ring

/-! ## A finite budget for attention -/

/-- Grants are nonnegative. Unspent budget is allowed. -/
structure Allocation (ι : Type*) [Fintype ι] (budget : ℝ) where
  grant : ι → ℝ
  nonneg : ∀ i, 0 ≤ grant i
  feasible : ∑ i, grant i ≤ budget

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {B ε : ℝ}

/-- All competitors together get at most the headroom left by the locked channel. -/
theorem Allocation.residual_bound (a : Allocation ι B) (t : ι) (lock : B - ε ≤ a.grant t) :
    ∑ i ∈ Finset.univ.erase t, a.grant i ≤ ε := by
  have balance := Finset.sum_erase_add Finset.univ a.grant (Finset.mem_univ t)
  linarith [a.feasible]

theorem Allocation.channel_bound (a : Allocation ι B) {t i : ι} (other : i ≠ t)
    (lock : B - ε ≤ a.grant t) : a.grant i ≤ ε := by
  apply le_trans _ (a.residual_bound t lock)
  exact Finset.single_le_sum (fun j _ => a.nonneg j) (Finset.mem_erase.mpr ⟨other, by simp⟩)

/-- Under full lock, even a discrepant observation leaves an unfunded expectation fixed. -/
theorem Allocation.no_update_at_full_lock (a : Allocation ι B) {t i : ι} (other : i ≠ t)
    (lock : B ≤ a.grant t) (m x : ℝ) : ratioMean m x (a.grant i) = m := by
  have h := a.channel_bound (ε := 0) other (by simpa using lock)
  simp [le_antisymm h (a.nonneg i), ratioMean]

/-- With one unit of prior precision and one unit of observation precision per grant,
the residual budget bounds the fraction of any forecast error that can be learned. -/
theorem Allocation.revision_bound (a : Allocation ι B) {t i : ι} (other : i ≠ t)
    (lock : B - ε ≤ a.grant t) (m x : ℝ) :
    |ratioMean m x (a.grant i) - m| ≤ ε / (1 + ε) * |x - m| := by
  have hi := a.nonneg i
  have hle := a.channel_bound other lock
  have hε := hi.trans hle
  have hd : 0 < 1 + a.grant i := by linarith
  rw [ratioMean_sub_prior m x hi, abs_mul, abs_of_nonneg (div_nonneg hi hd.le)]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  apply (div_le_div_iff₀ hd (by linarith)).mpr
  linarith only [hle]

inductive Channel where
  | threat | exploration | relationalNuance | executiveReflection
  deriving DecidableEq

instance : Fintype Channel where
  elems := {.threat, .exploration, .relationalNuance, .executiveReflection}
  complete i := by cases i <;> simp

/-- A threat allocation within ε of capacity leaves a single shared allowance
for exploration, relational nuance, and executive reflection. -/
theorem threat_lock_bounds_three (a : Allocation Channel B) (lock : B - ε ≤ a.grant .threat) :
    a.grant .exploration + a.grant .relationalNuance + a.grant .executiveReflection ≤ ε := by
  have channels : Finset.univ.erase Channel.threat =
      {.exploration, .relationalNuance, .executiveReflection} := by decide
  simpa [channels, add_assoc] using a.residual_bound .threat lock

/-- A sharp allocation puts the entire residual into exploration. -/
def explorationPlan (B ε : ℝ) (hε : 0 ≤ ε) (hB : ε ≤ B) : Allocation Channel B where
  grant
    | .threat => B - ε
    | .exploration => ε
    | .relationalNuance | .executiveReflection => 0
  nonneg i := by cases i <;> simp_all
  feasible := by
    have channels : (Finset.univ : Finset Channel) =
        {.threat, .exploration, .relationalNuance, .executiveReflection} := by decide
    simp [channels]

/-- Every residual size from zero through the full budget is attained. -/
theorem sharp_threat_bound (hε : 0 ≤ ε) (hB : ε ≤ B) (m x : ℝ) :
    ∃ a : Allocation Channel B, a.grant .threat = B - ε ∧ a.grant .exploration = ε ∧
      |ratioMean m x (a.grant .exploration) - m| = ε / (1 + ε) * |x - m| := by
  refine ⟨explorationPlan B ε hε hB, rfl, rfl, ?_⟩
  change |ratioMean m x ε - m| = _
  rw [ratioMean_sub_prior m x hε, abs_mul, abs_of_nonneg (by positivity : 0 ≤ ε / (1 + ε))]

/-- Attention remaining after the window's external demands are paid. -/
def attentionReserve (w : PracticeWindow) (s : FormationState) : ℕ :=
  s.regulatoryBandwidth + w.rest - w.demands

/-- A threat policy encumbers the trauma load up to the remaining reserve. -/
def threatReserve (w : PracticeWindow) (s : FormationState) : ℕ :=
  min s.traumaLoad (attentionReserve w s)

/-- Integer feasibility of the developmental spending plan agrees exactly with
fundability of exploration in a real allocation respecting the threat reserve. -/
theorem bandwidthPlan_iff_allocation (w : PracticeWindow) (s : FormationState) (k : ℕ) :
    w.bandwidthPlan s k ↔ ∃ a : Allocation Channel (attentionReserve w s : ℝ),
      (threatReserve w s : ℝ) ≤ a.grant .threat ∧ (k : ℝ) ≤ a.grant .exploration := by
  have splitNat : threatReserve w s + w.availableBandwidth s = attentionReserve w s := by
    unfold threatReserve attentionReserve PracticeWindow.availableBandwidth
    omega
  have balance : (threatReserve w s : ℝ) + (w.availableBandwidth s : ℝ) =
      (attentionReserve w s : ℝ) := by exact_mod_cast splitNat
  rw [w.bandwidthPlan_iff]
  constructor
  · intro hk
    have cap : (w.availableBandwidth s : ℝ) ≤ (attentionReserve w s : ℝ) := by
      linarith [Nat.cast_nonneg (α := ℝ) (threatReserve w s)]
    refine ⟨explorationPlan _ _ (Nat.cast_nonneg _) cap, ?_, ?_⟩
    · change _ ≤ (attentionReserve w s : ℝ) - (w.availableBandwidth s : ℝ)
      linarith
    · change (k : ℝ) ≤ (w.availableBandwidth s : ℝ)
      exact_mod_cast hk
  · rintro ⟨a, ht, hk⟩
    have he := a.channel_bound (t := .threat) (i := .exploration) (by decide)
      (ε := (w.availableBandwidth s : ℝ)) (by linarith)
    exact_mod_cast hk.trans he

/-! ## Forecasts, felt pressure, and successive encounters -/

/-- Loss is realized severity on the forecast's scale. Stakes measure the value at
risk. Support attenuates the pressure of both the loss and its unexpected component. -/
structure Encounter where
  expectation : ℝ
  loss : ℝ≥0
  stakes : ℝ≥0
  support : ℝ≥0
  precisionRatio : PositiveOdds

def Encounter.forecastError (e : Encounter) : ℝ := (e.loss : ℝ) - e.expectation

def Encounter.pressure (e : Encounter) : ℝ :=
  ((e.stakes : ℝ) * e.loss + |e.forecastError|) / (1 + (e.support : ℝ))

def Encounter.nextExpectation (e : Encounter) : ℝ :=
  ratioMean e.expectation e.loss e.precisionRatio

/-- The explicit forecast at a later visit inherits the earlier update. -/
def Encounter.Follows (later earlier : Encounter) : Prop :=
  later.expectation = earlier.nextExpectation

/-- With positive observation precision, the expectation stays fixed precisely
when the explicit error vanishes. The pressure can still vary in this case. -/
theorem Encounter.no_revision_iff (e : Encounter) :
    e.nextExpectation = e.expectation ↔ e.forecastError = 0 := by
  have hr := e.precisionRatio.property
  have share : 0 < e.precisionRatio.val / (1 + e.precisionRatio.val) :=
    div_pos hr (by linarith)
  rw [← sub_eq_zero, nextExpectation, ratioMean_sub_prior _ _ hr.le, mul_eq_zero]
  simp [share.ne', forecastError]

/-- Anticipated bereavement has unit forecast and realized loss. Its stakes and
the support available to the person can vary independently. -/
def anticipatedLoss (stakes support : ℝ≥0) : Encounter :=
  ⟨1, 1, stakes, support, ⟨1, zero_lt_one⟩⟩

/-- At zero explicit error, the pressure of a unit loss can exceed any proposed ceiling. -/
theorem arbitrarily_high_pressure_at_zero_error (ceiling : ℝ≥0) :
    ∃ e : Encounter, e.forecastError = 0 ∧ e.nextExpectation = e.expectation ∧
      (ceiling : ℝ) < e.pressure := by
  refine ⟨anticipatedLoss (ceiling + 1) 0, ?_, ?_, ?_⟩
  · simp [anticipatedLoss, Encounter.forecastError]
  · apply (Encounter.no_revision_iff _).mpr
    simp [anticipatedLoss, Encounter.forecastError]
  · simp [anticipatedLoss, Encounter.pressure, Encounter.forecastError]

/-- Increasing support after an anticipated loss relieves symptoms while the
forecast, the posterior, the stakes, and the realized loss all stay fixed. -/
theorem relief_without_revision (v u u' : ℝ≥0) (hv : 0 < v) (hu : u < u') :
    let a := anticipatedLoss v u
    let b := anticipatedLoss v u'
    b.Follows a ∧ a.nextExpectation = a.expectation ∧ b.nextExpectation = a.expectation ∧
      b.pressure < a.pressure := by
  dsimp only
  have update (t : ℝ≥0) : (anticipatedLoss v t).nextExpectation = 1 := by
    norm_num [anticipatedLoss, Encounter.nextExpectation, ratioMean]
  refine ⟨(update u).symm, update u, update u', ?_⟩
  simp only [Encounter.pressure, anticipatedLoss, Encounter.forecastError, NNReal.coe_one,
    sub_self, abs_zero, add_zero, mul_one]
  apply (div_lt_div_iff₀ (by positivity) (by positivity)).mpr
  have hv' : (0 : ℝ) < v := hv
  have hu' : (u : ℝ) < u' := hu
  exact mul_lt_mul_of_pos_left (by linarith) hv'

/-- A unit-stakes loss with equal prior and observation precisions and no support. -/
def unbufferedLoss (forecast : ℝ) (observed : ℝ≥0) : Encounter :=
  ⟨forecast, observed, 1, 0, ⟨1, zero_lt_one⟩⟩

/-- The first update cuts its error in half. At the second visit a larger realized
loss exactly offsets the smaller surprise. Pressure is constant through a genuine
change of expectation, with identical stakes, support, and precision ratio. -/
theorem revision_at_constant_pressure (d : ℝ≥0) (hd : 0 < d) :
    let a := unbufferedLoss 0 (4 * d)
    let b := unbufferedLoss a.nextExpectation (5 * d)
    b.Follows a ∧ a.expectation < b.expectation ∧ b.expectation < b.nextExpectation ∧
      b.forecastError < a.forecastError ∧ a.pressure = 8 * (d : ℝ) ∧ b.pressure = a.pressure := by
  have hd' : (0 : ℝ) < d := hd
  have first : (unbufferedLoss 0 (4 * d)).nextExpectation = 2 * (d : ℝ) := by
    norm_num [unbufferedLoss, Encounter.nextExpectation, ratioMean]
    ring
  have earlier : |4 * (d : ℝ)| = 4 * d := abs_of_nonneg (by positivity)
  have later : |5 * (d : ℝ) - 2 * d| = 5 * d - 2 * d := abs_of_nonneg (by linarith)
  dsimp only
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    try rw [first]
    norm_num [unbufferedLoss, Encounter.nextExpectation, Encounter.forecastError,
      Encounter.pressure, ratioMean, earlier, later]
    first | assumption | linarith

/-- Even exact pressure readings at two successive visits cannot identify whether
the explicit forecast changed. Two histories present the identical pair (8, 8). -/
theorem pressure_pair_cannot_identify_revision :
    ¬ ∃ classify : ℝ → ℝ → Prop, ∀ a b : Encounter, b.Follows a →
      (classify a.pressure b.pressure ↔ a.expectation ≠ b.expectation) := by
  rintro ⟨classify, correct⟩
  let steady := anticipatedLoss 8 0
  have repeats : steady.Follows steady := by
    norm_num [steady, anticipatedLoss, Encounter.Follows, Encounter.nextExpectation, ratioMean]
  have eight : steady.pressure = 8 := by
    norm_num [steady, anticipatedLoss, Encounter.pressure, Encounter.forecastError]
  obtain ⟨linked, rises, _, _, level, flat⟩ := revision_at_constant_pressure 1 (by norm_num)
  have signal := (correct _ _ linked).mpr rises.ne
  rw [flat, level] at signal
  have fixed := (correct steady steady repeats).mp
  rw [eight] at fixed
  exact fixed (by simpa using signal) rfl

end

end DDF.MindAndLanguage.PredictiveMindAndAttention
