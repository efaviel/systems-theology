import DDF.Foundations.DynamicalSystemsAndControl
import DDF.Reality.HumanBecomingAndDevelopment
import Mathlib.Analysis.Convex.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Embodied habit and will formation

The fast coordinate `x` describes action readiness during one encounter. The slow
coordinate `b` records the signed balance of past practice. At fixed bias the two
quadratic branches meet at a movable ridge. Crossing costs use the highest
energy between the two sites, including when the ridge lies beyond them.
A neutral cue follows its basin. At a tie the impulsive fallback is destructive.

Reflective values, available energy and the record of an encounter are separate
inputs. Environmental changes lower the cost of crossing, a companion can supply
executive support, and accurate actionable feedback allows a voluntary act to be
retained. The scales and learning rates are parameters of the model.
-/

namespace DDF.MindAndLanguage.EmbodiedHabitAndWillFormation

open Set Filter
open scoped Topology NNReal
open DDF.Foundations.DynamicalSystemsAndControl (relax decay hasDerivAt_relax tendsto_relax_atTop)
open DDF.Reality.HumanBecomingAndDevelopment (FormationState PracticeWindow)

noncomputable section

inductive Choice where
  | destructive | virtuous
  deriving DecidableEq, Repr

def Choice.site : Choice → ℝ
  | .destructive => -1
  | .virtuous => 1

def Choice.opposite : Choice → Choice
  | .destructive => .virtuous
  | .virtuous => .destructive

theorem Choice.site_mem (a : Choice) : a.site ∈ Icc (-1 : ℝ) 1 := by
  cases a <;> norm_num [Choice.site]

/-- The lower envelope of two wells with opposite bias offsets. -/
def V (b x : ℝ) : ℝ := min ((x + 1) ^ 2 + 2 * b) ((x - 1) ^ 2 - 2 * b)

theorem landscape_branches (b x : ℝ) :
    (x ≤ -b → V b x = (x + 1) ^ 2 + 2 * b) ∧
    (-b ≤ x → V b x = (x - 1) ^ 2 - 2 * b) :=
  ⟨fun h => min_eq_left (by nlinarith), fun h => min_eq_right (by nlinarith)⟩

/-- Squared displacement from the bias to the target site. This algebraic
quantity scales under practice for all real inputs. It gives the work from
the opposite site when the ridge lies between the sites. -/
def barrier (b : ℝ) : Choice → ℝ
  | .virtuous => (1 - b) ^ 2
  | .destructive => (1 + b) ^ 2

theorem ridge_barriers {b : ℝ} (hb : b ∈ Icc (-1) 1) :
    V b (-b) - V b (-1) = barrier b .virtuous ∧
    V b (-b) - V b 1 = barrier b .destructive := by
  obtain ⟨lo, hi⟩ := hb
  rw [(landscape_branches b (-b)).1 le_rfl,
    (landscape_branches b (-1)).1 (by linarith), (landscape_branches b 1).2 (by linarith)]
  constructor <;> dsimp [barrier] <;> ring

/-- The ridge is unavoidable on every continuous crossing. A straight crossing
attains this lower bound since the entire interval stays below ridge height. -/
theorem sharp_crossing_barrier {b : ℝ} (hb : b ∈ Icc (-1) 1) :
    (∀ p : ℝ → ℝ, ContinuousOn p (Icc 0 1) → p 0 = -1 → p 1 = 1 →
      ∃ t ∈ Icc (0 : ℝ) 1, V b (p t) - V b (-1) = barrier b .virtuous) ∧
    IsMaxOn (V b) (Icc (-1) 1) (-b) := by
  obtain ⟨lo, hi⟩ := hb
  constructor
  · intro p hp h₀ h₁
    have between : -b ∈ Icc (p 0) (p 1) := by rw [h₀, h₁]; constructor <;> linarith
    obtain ⟨t, ht, he⟩ := intermediate_value_Icc zero_le_one hp between
    exact ⟨t, ht, he ▸ (ridge_barriers ⟨lo, hi⟩).1⟩
  · intro x hx
    obtain ⟨xl, xu⟩ := hx
    change V b x ≤ V b (-b)
    rcases le_total x (-b) with left | right
    · rw [(landscape_branches b x).1 left, (landscape_branches b (-b)).1 le_rfl]
      nlinarith [sq_le_sq' (by linarith : -(-b + 1) ≤ x + 1) (by linarith : x + 1 ≤ -b + 1)]
    · rw [(landscape_branches b x).2 right, (landscape_branches b (-b)).2 le_rfl]
      nlinarith [sq_le_sq' (by linarith : -(1 + b) ≤ x - 1) (by linarith : x - 1 ≤ 1 + b)]

/-- The negative of this projection is the reachable peak between the sites. -/
def clippedBias (b : ℝ) : ℝ := max (-1) (min b 1)

theorem clippedBias_mem (b : ℝ) : clippedBias b ∈ Icc (-1 : ℝ) 1 :=
  ⟨le_max_left .., max_le (by norm_num) (min_le_right ..)⟩

theorem clippedBias_eq {b : ℝ} (hb : b ∈ Icc (-1) 1) : clippedBias b = b := by
  simp [clippedBias, min_eq_left hb.2, max_eq_right hb.1]

/-- Maximum energy rise from the opposite site along the interval of traversal. -/
def crossingBarrier (b : ℝ) (a : Choice) : ℝ := barrier (clippedBias b) a

theorem crossingBarrier_eq_of_mem {b : ℝ} (hb : b ∈ Icc (-1) 1) (a : Choice) :
    crossingBarrier b a = barrier b a := by rw [crossingBarrier, clippedBias_eq hb]

@[simp] theorem crossingBarrier_neg_one (a : Choice) : crossingBarrier (-1) a = barrier (-1) a :=
  crossingBarrier_eq_of_mem ⟨le_rfl, by norm_num⟩ a

/-- Once the ridge leaves the interval, changing the bias shifts every
energy on the interval by the same constant. -/
private theorem rise_eq_clipped (b : ℝ) {x y : ℝ} (hx : x ∈ Icc (-1) 1)
    (hy : y ∈ Icc (-1) 1) :
    V b x - V b y = V (clippedBias b) x - V (clippedBias b) y := by
  rcases lt_or_ge b (-1) with below | lo
  · have clip : clippedBias b = -1 := by
      simp [clippedBias, min_eq_left (show b ≤ 1 by linarith), max_eq_left below.le]
    rw [clip, (landscape_branches b x).1 (by linarith [hx.2]),
      (landscape_branches b y).1 (by linarith [hy.2]),
      (landscape_branches (-1) x).1 (by linarith [hx.2]),
      (landscape_branches (-1) y).1 (by linarith [hy.2])]
    ring
  rcases le_or_gt b 1 with hi | above
  · rw [clippedBias_eq ⟨lo, hi⟩]
  · have clip : clippedBias b = 1 := by simp [clippedBias, min_eq_right above.le]
    rw [clip, (landscape_branches b x).2 (by linarith [hx.1]),
      (landscape_branches b y).2 (by linarith [hy.1]),
      (landscape_branches 1 x).2 (by linarith [hx.1]),
      (landscape_branches 1 y).2 (by linarith [hy.1])]
    ring

theorem crossing_peak (b : ℝ) (a : Choice) :
    let peak := -(clippedBias b)
    peak ∈ Icc (-1 : ℝ) 1 ∧ IsMaxOn (V b) (Icc (-1) 1) peak ∧
      V b peak - V b a.opposite.site = crossingBarrier b a := by
  have bounds := clippedBias_mem b
  have inside : -(clippedBias b) ∈ Icc (-1 : ℝ) 1 :=
    ⟨by linarith [bounds.2], by linarith [bounds.1]⟩
  refine ⟨inside, ?_, ?_⟩
  · intro x hx
    have top : V (clippedBias b) x ≤ V (clippedBias b) (-(clippedBias b)) :=
      (sharp_crossing_barrier bounds).2 hx
    exact sub_nonpos.mp ((rise_eq_clipped b hx inside).trans_le (sub_nonpos.mpr top))
  · rw [rise_eq_clipped b inside a.opposite.site_mem]
    cases a with
    | virtuous => exact (ridge_barriers bounds).1
    | destructive => exact (ridge_barriers bounds).2

def basin (b : ℝ) : Choice → Set ℝ
  | .destructive => Iio (-b)
  | .virtuous => Ioi (-b)

/-- Away from the ridge the force is linear in displacement from the well. -/
theorem slope_in_basin {b x : ℝ} {a : Choice} (hx : x ∈ basin b a) :
    HasDerivAt (V b) (2 * (x - a.site)) x := by
  cases a with
  | destructive =>
    have h := ((((hasDerivAt_id' x).add_const 1).pow 2).add_const (2 * b))
    apply (h.congr_deriv (by simp [Choice.site])).congr_of_eventuallyEq
    filter_upwards [eventually_lt_nhds (show x < -b from hx)] with y hy
    exact (landscape_branches b y).1 hy.le
  | virtuous =>
    have h := ((((hasDerivAt_id' x).sub_const 1).pow 2).sub_const (2 * b))
    apply (h.congr_deriv (by simp [Choice.site])).congr_of_eventuallyEq
    filter_upwards [eventually_gt_nhds (show -b < x from hx)] with y hy
    exact (landscape_branches b y).2 hy.le

/-- The fixed-bias trajectory stays on its smooth branch, follows the negative
energy gradient there, and tends to the well from every point of that basin. -/
theorem basin_attraction {b x : ℝ} {a : Choice} (ha : a.site ∈ basin b a)
    (hx : x ∈ basin b a) :
    let flow := relax 2 a.site x
    (∀ t : ℝ, 0 ≤ t → flow t ∈ basin b a ∧
      HasDerivAt flow (-deriv (V b) (flow t)) t) ∧ Tendsto flow atTop (𝓝 a.site) := by
  dsimp only
  refine ⟨?_, tendsto_relax_atTop _ _ (by norm_num)⟩
  intro t ht
  have cv : Convex ℝ (basin b a) := by
    cases a
    · exact convex_Iio _
    · exact convex_Ioi _
  have weight : Real.exp (-2 * t) ∈ Icc (0 : ℝ) 1 :=
    ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (by linarith)⟩
  have inside : relax 2 a.site x t ∈ basin b a := by
    simpa [relax, decay, smul_eq_mul, mul_comm] using cv.add_smul_sub_mem ha hx weight
  refine ⟨inside, (hasDerivAt_relax 2 a.site x t).congr_deriv ?_⟩
  rw [(slope_in_basin inside).deriv]
  ring

/-! ## Choice histories and consolidation -/

/-- A fraction `q` of the old displacement from the enacted target is retained. -/
def habituation_update (q b : ℝ) (a : Choice) : ℝ := a.site + q * (b - a.site)

def practice (q b : ℝ) (acts : ℕ → Choice) : ℕ → ℝ
  | 0 => b
  | n + 1 => habituation_update q (practice q b acts n) (acts n)

theorem update_bounds {q b : ℝ} (hq : q ∈ Icc 0 1) (hb : b ∈ Icc (-1) 1) (a : Choice) :
    habituation_update q b a ∈ Icc (-1) 1 := by
  exact (convex_Icc (-1 : ℝ) 1).add_smul_sub_mem a.site_mem hb hq

theorem constant_practice (q b : ℝ) (a : Choice) (n : ℕ) :
    practice q b (fun _ => a) n = a.site + q ^ n * (b - a.site) := by
  induction n with
  | zero => simp [practice]
  | succ n ih => rw [practice, ih, habituation_update, pow_succ]; ring

/-- For a mixed history, the weight on an individual act depends on how many
subsequent updates have occurred. The initial bias has its own residual weight. -/
theorem practice_weighted_sum (q b : ℝ) (acts : ℕ → Choice) (n : ℕ) :
    practice q b acts n = q ^ n * b +
      (1 - q) * ∑ j ∈ Finset.range n, q ^ (n - 1 - j) * (acts j).site := by
  induction n with
  | zero => simp [practice]
  | succ n ih =>
    have older : (∑ j ∈ Finset.range n, q ^ (n + 1 - 1 - j) * (acts j).site) =
        q * ∑ j ∈ Finset.range n, q ^ (n - 1 - j) * (acts j).site := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      have before := Finset.mem_range.mp hj
      rw [show n + 1 - 1 - j = (n - 1 - j) + 1 by omega, pow_succ]
      ring
    rw [practice, ih, Finset.sum_range_succ, older, pow_succ]
    simp [habituation_update]
    ring

/-- Recency matters even when the counts and the initial bias agree. -/
theorem order_effect {q : ℝ} (hq : q < 1) (b : ℝ) :
    habituation_update q (habituation_update q b .virtuous) .destructive <
    habituation_update q (habituation_update q b .destructive) .virtuous := by
  dsimp [habituation_update, Choice.site]
  nlinarith [sq_pos_of_pos (sub_pos.mpr hq)]

/-- Repeating the same act scales the squared displacement to its site. -/
theorem practiced_barrier (q b : ℝ) (a : Choice) (n : ℕ) :
    barrier (practice q b (fun _ => a) n) a = (q ^ n) ^ 2 * barrier b a := by
  rw [constant_practice]
  cases a <;> dsimp [barrier, Choice.site] <;> ring

/-- For admissible practice, the scaling law holds for the actual crossing work. -/
theorem practiced_crossingBarrier {q b : ℝ} (hq : q ∈ Icc 0 1) (hb : b ∈ Icc (-1) 1)
    (a : Choice) (n : ℕ) :
    crossingBarrier (practice q b (fun _ => a) n) a = (q ^ n) ^ 2 * crossingBarrier b a := by
  have bounds : practice q b (fun _ => a) n ∈ Icc (-1) 1 := by
    induction n with
    | zero => exact hb
    | succ k ih => exact update_bounds hq ih a
  rw [crossingBarrier_eq_of_mem bounds, crossingBarrier_eq_of_mem hb, practiced_barrier]

/-- From a distinct starting state, constant practice with partial retention
approaches the target indefinitely while missing it at every finite encounter. -/
theorem asymptotic_formation {q b : ℝ} (hq : q ∈ Ioo 0 1) (a : Choice) (hb : b ≠ a.site) :
    Tendsto (practice q b (fun _ => a)) atTop (𝓝 a.site) ∧
      ∀ n, practice q b (fun _ => a) n ≠ a.site := by
  have lim := tendsto_pow_atTop_nhds_zero_of_lt_one hq.1.le hq.2
  constructor
  · rw [show practice q b (fun _ => a) = _ from funext (constant_practice q b a)]
    simpa using (lim.mul_const (b - a.site)).const_add a.site
  · intro n
    rw [constant_practice]
    have nz := mul_ne_zero (pow_ne_zero n hq.1.ne') (sub_ne_zero.mpr hb)
    exact fun eqn => nz (by linarith)

/-- Retained habit on the developmental unit scale, centered on indecision. -/
def signedHabit (s : FormationState) : ℝ := 2 * s.enactedHabit - 1

/-- This change of coordinates intertwines the two practice updates at every
dose, including windows with no eligible voluntary or accurately reported act. -/
theorem practice_window_update (w : PracticeWindow) (s : FormationState) :
    signedHabit (w.advance s) =
      habituation_update (1 / ((w.consolidated s : ℝ) + 1)) (signedHabit s) .virtuous := by
  simp only [signedHabit, PracticeWindow.advance_habit, habituation_update, Choice.site]
  ring

/-- An opportunity is exactly what makes the entry barrier fall strictly
at an unsaturated developmental state. -/
theorem developmental_barrier_falls_iff (w : PracticeWindow) (s : FormationState)
    (hs : s.enactedHabit < 1) :
    barrier (signedHabit (w.advance s)) .virtuous < barrier (signedHabit s) .virtuous ↔
      w.Opportunity s := by
  rw [← w.growth_iff s hs]
  have old := s.habit_bounds.2
  have new := (w.advance s).habit_bounds.2
  dsimp [barrier, signedHabit]
  constructor
  · intro h
    by_contra! rev
    have := sq_le_sq' (by linarith : -(1 - (2 * (w.advance s).enactedHabit - 1)) ≤
      1 - (2 * s.enactedHabit - 1)) (by linarith : 1 - (2 * s.enactedHabit - 1) ≤
      1 - (2 * (w.advance s).enactedHabit - 1))
    linarith
  · intro h
    exact sq_lt_sq' (by linarith) (by linarith)

/-! ## Reflective evaluation and executive control -/

abbrev Evaluation := Choice → ℝ

def ValueGood (v : Evaluation) : Prop := v .destructive < v .virtuous

def endorsed (v : Evaluation) : Choice :=
  if v .destructive < v .virtuous then .virtuous else .destructive

/-- Strict preference in immediate activation costs. -/
def ImpulsePull (b : ℝ) (a : Choice) : Prop := crossingBarrier b a < crossingBarrier b a.opposite

theorem impulse_iff_bias (b : ℝ) :
    (ImpulsePull b .destructive ↔ b < 0) ∧ (ImpulsePull b .virtuous ↔ 0 < b) := by
  have neg : clippedBias b < 0 ↔ b < 0 := by
    norm_num [clippedBias, max_lt_iff, min_lt_iff]
  have pos : 0 < clippedBias b ↔ 0 < b := by
    norm_num [clippedBias, lt_max_iff, lt_min_iff]
  rw [← neg, ← pos]
  dsimp [ImpulsePull, crossingBarrier, Choice.opposite, barrier]
  constructor <;> constructor <;> intro h <;> nlinarith

def impulse (b : ℝ) : Choice := if 0 < b then .virtuous else .destructive

structure Encounter where
  energy : ℝ≥0
  fatigue : ℝ≥0
  relief : ℝ≥0
  support : ℝ≥0
  voluntary : Bool
  /-- An actionable report about the enacted choice, or no usable report. -/
  feedback : Choice → Option Choice

/-- Relief removes environmental cost down to zero. Support adds to executive
energy. The fatigue charge still applies after all removable cost is gone. -/
def demand (c : Encounter) (b : ℝ) (a : Choice) : ℝ :=
  max 0 (crossingBarrier b a - c.relief) + c.fatigue

def capacity (c : Encounter) : ℝ := (c.energy : ℝ) + c.support

/-- A continuous traversal charges the energy rise above its own starting coordinate. -/
def CanCrossFrom (c : Encounter) (b start : ℝ) (a : Choice) : Prop :=
  ∃ p : ℝ → ℝ, ContinuousOn p (Icc 0 1) ∧ p 0 = start ∧ p 1 = a.site ∧
    ∀ t ∈ Icc (0 : ℝ) 1,
      max 0 (V b (p t) - V b start - c.relief) + c.fatigue ≤ capacity c

/-- Every path visits the entire interval between its endpoints. The straight
path visits only that interval, so its pointwise budget is also sufficient. -/
theorem canCrossFrom_iff_segment (c : Encounter) (b start : ℝ) (a : Choice) :
    CanCrossFrom c b start a ↔ ∀ x ∈ uIcc start a.site,
      max 0 (V b x - V b start - c.relief) + c.fatigue ≤ capacity c := by
  constructor
  · rintro ⟨p, hp, first, last, budget⟩ x hx
    have times : uIcc (0 : ℝ) 1 = Icc 0 1 := uIcc_of_le zero_le_one
    have covered := intermediate_value_uIcc (times ▸ hp)
    rw [first, last, times] at covered
    obtain ⟨t, ht, rfl⟩ := covered hx
    exact budget t ht
  · intro budget
    refine ⟨AffineMap.lineMap start a.site, ?_, by simp, by simp, ?_⟩
    · exact AffineMap.lineMap_continuous.continuousOn
    · intro t ht
      exact budget _ (segment_eq_uIcc start a.site ▸ lineMap_mem_segment ℝ start a.site ht)

/-- The executive budget solves the path problem from either opposite site
for every real bias, including when the peak is an endpoint. -/
theorem opposite_crossing_budget_iff (c : Encounter) (b : ℝ) (a : Choice) :
    CanCrossFrom c b a.opposite.site a ↔ demand c b a ≤ capacity c := by
  have sites : uIcc a.opposite.site a.site = Icc (-1 : ℝ) 1 := by
    cases a <;> norm_num [Choice.opposite, Choice.site, uIcc]
  rw [canCrossFrom_iff_segment, sites]
  obtain ⟨inside, top, rise⟩ := crossing_peak b a
  constructor
  · intro budget
    simpa only [demand, rise] using budget _ inside
  · intro fits x hx
    have bound : V b x - V b a.opposite.site ≤ crossingBarrier b a := by
      rw [← rise]
      exact sub_le_sub_right (top hx) _
    exact (add_le_add_left (max_le_max_left 0 (sub_le_sub_right bound _)) _).trans fits

/-- Crossing to the virtuous site when the encounter starts at the destructive site. -/
def CanCross (c : Encounter) (b : ℝ) : Prop := CanCrossFrom c b Choice.destructive.site .virtuous

/-- The original bounded statement for callers with an admissible starting bias. -/
theorem crossing_budget_iff (c : Encounter) {b : ℝ} (_hb : b ∈ Icc (-1) 1) :
    CanCross c b ↔ demand c b .virtuous ≤ capacity c :=
  opposite_crossing_budget_iff c b .virtuous

/-- From a neutral cue at nonnegative bias, the path to the virtuous site
is downhill. Its only remaining charge is fatigue. -/
theorem neutral_crossing_budget_iff (c : Encounter) {b : ℝ} (hb : 0 ≤ b) :
    CanCrossFrom c b 0 .virtuous ↔ (c.fatigue : ℝ) ≤ capacity c := by
  rw [canCrossFrom_iff_segment]
  change (∀ x ∈ uIcc (0 : ℝ) 1, _) ↔ _
  rw [uIcc_of_le zero_le_one]
  constructor
  · intro budget
    simpa using budget 0 (left_mem_Icc.mpr zero_le_one)
  · intro fits x hx
    have downhill : V b x ≤ V b 0 := by
      rw [(landscape_branches b x).2 (by linarith [hx.1]), (landscape_branches b 0).2 (by linarith)]
      nlinarith [mul_nonneg hx.1 (sub_nonneg.mpr hx.2)]
    rw [max_eq_left (by linarith [c.relief.coe_nonneg] : V b x - V b 0 - c.relief ≤ 0), zero_add]
    exact fits

def execute (v : Evaluation) (c : Encounter) (b : ℝ) : Choice :=
  if demand c b (endorsed v) ≤ capacity c then endorsed v else impulse b

/-- Under a contrary pull, sincere endorsement fails exactly at strict
overload. Equality at the executive threshold permits the endorsed act. -/
theorem akrasia_iff {v : Evaluation} {b : ℝ} (good : ValueGood v)
    (pull : ImpulsePull b .destructive) (c : Encounter) :
    execute v c b = .destructive ↔ capacity c < demand c b .virtuous := by
  have hb := (impulse_iff_bias b).1.mp pull
  change v .destructive < v .virtuous at good
  by_cases fits : demand c b .virtuous ≤ capacity c
  · simp [execute, endorsed, good, fits, not_lt.mpr fits]
  · simp [execute, endorsed, good, fits, impulse, not_lt.mpr hb.le, lt_of_not_ge fits]

/-- Only a voluntary enactment with matching feedback counts as a practice
step. A missing report and an inaccurate report both leave the bias in place. -/
def encounterStep (q : ℝ) (v : Evaluation) (c : Encounter) (b : ℝ) : ℝ :=
  let a := execute v c b
  if c.voluntary = true ∧ c.feedback a = some a then habituation_update q b a else b

def history (q : ℝ) (v : Evaluation) (schedule : ℕ → Encounter) (b : ℝ) : ℕ → ℝ
  | 0 => b
  | n + 1 => encounterStep q v (schedule n) (history q v schedule b n)

/-- Voluntary updates and skipped encounters both preserve the physical bias interval. -/
theorem history_bounds {q b : ℝ} (hq : q ∈ Icc 0 1) (hb : b ∈ Icc (-1) 1)
    (v : Evaluation) (schedule : ℕ → Encounter) (n : ℕ) :
    history q v schedule b n ∈ Icc (-1) 1 := by
  induction n with
  | zero => exact hb
  | succ k ih =>
    simp only [history, encounterStep]
    split
    · exact update_bounds hq ih _
    · exact ih

/-- With positive bias, impulse and endorsement agree. With contrary bias,
sufficient energy can still fund the endorsed response. -/
theorem executes_good {v : Evaluation} (good : ValueGood v) (c : Encounter) (b : ℝ)
    (access : 0 < b ∨ demand c b .virtuous ≤ capacity c) : execute v c b = .virtuous := by
  have pref : endorsed v = .virtuous := by
    change v .destructive < v .virtuous at good
    simp [endorsed, good]
  rcases access with pos | fits
  · simp [execute, pref, impulse, pos]
  · simp [execute, pref, fits]

theorem virtuous_demand_antitone (c : Encounter) : Antitone (fun b => demand c b .virtuous) := by
  intro b d hbd
  have ordered : clippedBias b ≤ clippedBias d := max_le_max_left _ (min_le_min_right _ hbd)
  have upper := (clippedBias_mem d).2
  have h : crossingBarrier d .virtuous ≤ crossingBarrier b .virtuous :=
    sq_le_sq' (by linarith) (by linarith)
  exact add_le_add_left (max_le_max_left 0 (sub_le_sub_right h _)) _

theorem demand_antitone {b d : ℝ} (hbd : b ≤ d) (_hd : d ≤ 1) (c : Encounter) :
    demand c d .virtuous ≤ demand c b .virtuous :=
  virtuous_demand_antitone c hbd

/-! ## Finite assisted escape -/

private theorem practiced_interval {q b : ℝ} (hq : q ∈ Icc 0 1) (hb : b ≤ 1) (n : ℕ) :
    practice q b (fun _ => .virtuous) n ∈ Icc b 1 := by
  rw [constant_practice]
  exact (convex_Icc b 1).add_smul_sub_mem (right_mem_Icc.mpr hb) (left_mem_Icc.mpr hb)
    ⟨pow_nonneg hq.1 n, pow_le_one₀ hq.1 hq.2⟩

/-- Conditions on one encounter assessed at the original bias. As good
practice lowers its own barrier, this initial energy budget suffices later. -/
def AssistedAt (c : Encounter) (b : ℝ) : Prop :=
  demand c b .virtuous ≤ capacity c ∧ c.voluntary = true ∧ c.feedback .virtuous = some .virtuous

private theorem funded_act {q b : ℝ} {v : Evaluation} (hq : q ∈ Icc 0 1)
    (hb : b ≤ 1) (good : ValueGood v) {c : Encounter} (h : AssistedAt c b) (k : ℕ) :
    execute v c (practice q b (fun _ => .virtuous) k) = .virtuous := by
  have bounds := practiced_interval hq hb k
  exact executes_good good _ _ (Or.inr ((virtuous_demand_antitone c bounds.1).trans h.1))

theorem assisted_prefix {q b : ℝ} {v : Evaluation} (hq : q ∈ Icc 0 1)
    (hb : b ≤ 1) (good : ValueGood v) (schedule : ℕ → Encounter) (n : ℕ)
    (assisted : ∀ k < n, AssistedAt (schedule k) b) :
    history q v schedule b n = practice q b (fun _ => .virtuous) n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    have past := ih fun j hj => assisted j (Nat.lt_succ_of_lt hj)
    have now := assisted k (Nat.lt_succ_self k)
    rw [history, past]
    simp [encounterStep, funded_act hq hb good now k, now.2.1, now.2.2, practice]

/-- Strict threshold crossing has an exact finite certificate. In particular
a positive retention fraction never gives exact mastery from below in finite time. -/
theorem assisted_threshold_iff {q b θ : ℝ} {v : Evaluation} (hq : q ∈ Icc 0 1)
    (hb : b ≤ 1) (good : ValueGood v) (schedule : ℕ → Encounter) (n : ℕ)
    (assisted : ∀ k < n, AssistedAt (schedule k) b) :
    θ < history q v schedule b n ↔ q ^ n * (1 - b) < 1 - θ := by
  rw [assisted_prefix hq hb good schedule n assisted, constant_practice]
  dsimp [Choice.site]
  constructor <;> intro h <;> linarith

/-- Returning control to any sequence of encounters preserves a positive bias.
If an act is retained it moves toward the virtuous site. Otherwise the existing
bias persists. Thus support can be withdrawn even if fatigue later rises. -/
theorem release_preserves_choice {q b : ℝ} {v : Evaluation} (hq : q ∈ Icc 0 1)
    (hb : b ∈ Ioc 0 1) (good : ValueGood v) (later : ℕ → Encounter) (k : ℕ) :
    history q v later b k ∈ Icc b 1 ∧ execute v (later k) (history q v later b k) = .virtuous := by
  have bounds : history q v later b k ∈ Icc b 1 := by
    induction k with
    | zero => exact ⟨le_rfl, hb.2⟩
    | succ k ih =>
      have act := executes_good good (later k) _ (Or.inl (hb.1.trans_le ih.1))
      rw [history]
      simp only [encounterStep, act]
      split
      · exact (convex_Icc b 1).add_smul_sub_mem (right_mem_Icc.mpr hb.2) ih hq
      · exact ih
  exact ⟨bounds, executes_good good _ _ (Or.inl (hb.1.trans_le bounds.1))⟩

theorem history_restart (q b : ℝ) (v : Evaluation) (schedule : ℕ → Encounter) (n k : ℕ) :
    history q v schedule b (n + k) =
      history q v (fun i => schedule (n + i)) (history q v schedule b n) k := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg (encounterStep q v (schedule (n + k))) ih

/-- Releasing the fast coordinate at a neutral cue leads into this basin
and follows its negative gradient for the entire forward trajectory. -/
def CapturesCue (b : ℝ) (a : Choice) : Prop :=
  let flow := relax 2 a.site 0
  (∀ t : ℝ, 0 ≤ t → flow t ∈ basin b a ∧ HasDerivAt flow (-deriv (V b) (flow t)) t) ∧
    Tendsto flow atTop (𝓝 a.site)

theorem capture_of_signed_bias {b : ℝ} :
    (b < 0 → CapturesCue b .destructive) ∧ (0 < b → CapturesCue b .virtuous) := by
  constructor
  · intro neg
    apply basin_attraction
    · change (-1 : ℝ) < -b
      linarith
    · change (0 : ℝ) < -b
      linarith
  · intro pos
    apply basin_attraction
    · change -b < (1 : ℝ)
      linarith
    · change -b < (0 : ℝ)
      linarith

/-- At every visit after release, the neutral cue is captured and the
endorsed act is selected. A neutral start costs only fatigue. A start at
the destructive site must also fund the remaining climb. -/
theorem release_from_neutral_and_opposite {q b : ℝ} {v : Evaluation} (hq : q ∈ Icc 0 1)
    (hb : b ∈ Ioc 0 1) (good : ValueGood v) (later : ℕ → Encounter) (k : ℕ) :
    let bias := history q v later b k
    let c := later k
    CapturesCue bias .virtuous ∧ execute v c bias = .virtuous ∧
      (CanCrossFrom c bias 0 .virtuous ↔ (c.fatigue : ℝ) ≤ capacity c) ∧
      (CanCrossFrom c bias (-1) .virtuous ↔ demand c bias .virtuous ≤ capacity c) := by
  obtain ⟨bounds, chosen⟩ := release_preserves_choice hq hb good later k
  have positive := hb.1.trans_le bounds.1
  exact ⟨capture_of_signed_bias.2 positive, chosen, neutral_crossing_budget_iff _ positive.le,
    opposite_crossing_budget_iff _ _ .virtuous⟩

/-- A neutral cue can flow to the lower virtuous well while the destructive
site retains a local minimum. Cue capture and loss of a well are distinct events. -/
theorem cue_capture_with_residual_well {b : ℝ} (hb : b ∈ Ioo 0 1) :
    CapturesCue b .virtuous ∧ IsLocalMin (V b) (-1) ∧ V b 1 < V b (-1) := by
  have left : (-1 : ℝ) < -b := by linarith [hb.2]
  have right : -b < (1 : ℝ) := by linarith [hb.1]
  refine ⟨capture_of_signed_bias.2 hb.1, ?_, ?_⟩
  · change ∀ᶠ x in 𝓝 (-1 : ℝ), V b (-1) ≤ V b x
    filter_upwards [eventually_lt_nhds left] with x hx
    rw [(landscape_branches b (-1)).1 left.le, (landscape_branches b x).1 hx.le]
    nlinarith [sq_nonneg (x + 1)]
  · rw [(landscape_branches b (-1)).1 left.le, (landscape_branches b 1).2 right.le]
    linarith [hb.1]

/-- Even from maximal destructive bias a finite supported prefix suffices for
any target below mastery. The fast cue then flows to the virtuous site and all
subsequent choices agree with reflection under arbitrary later budgets. -/
theorem finite_assisted_escape {q b θ : ℝ} {v : Evaluation} (hq : q ∈ Ico 0 1)
    (hb : b ∈ Icc (-1) 1) (target : θ ∈ Ico 0 1) (good : ValueGood v) :
    ∃ N : ℕ, ∀ schedule : ℕ → Encounter, (∀ k < N, AssistedAt (schedule k) b) →
      (∀ k < N, execute v (schedule k) (history q v schedule b k) = .virtuous ∧
        CanCross (schedule k) (history q v schedule b k)) ∧
      θ < history q v schedule b N ∧ CapturesCue (history q v schedule b N) .virtuous ∧
      ∀ k, execute v (schedule (N + k)) (history q v schedule b (N + k)) = .virtuous := by
  have closed : q ∈ Icc (0 : ℝ) 1 := ⟨hq.1, hq.2.le⟩
  obtain ⟨N, small⟩ := exists_pow_lt_of_lt_one (show 0 < (1 - θ) / 2 by linarith [target.2]) hq.2
  refine ⟨N, fun schedule assisted => ?_⟩
  have reach : θ < history q v schedule b N := by
    apply (assisted_threshold_iff closed hb.2 good schedule N assisted).mpr
    have bound := mul_le_mul_of_nonneg_left (show 1 - b ≤ 2 by linarith [hb.1]) (pow_nonneg hq.1 N)
    linarith
  have pos := target.1.trans_lt reach
  have upper := (history_bounds closed hb v schedule N).2
  refine ⟨?_, reach, capture_of_signed_bias.2 pos, ?_⟩
  · intro k hk
    rw [assisted_prefix closed hb.2 good schedule k (fun j hj => assisted j (hj.trans hk))]
    have bounds := practiced_interval closed hb.2 k
    refine ⟨funded_act closed hb.2 good (assisted k hk) k, ?_⟩
    apply (opposite_crossing_budget_iff _ _ .virtuous).mpr
    exact (virtuous_demand_antitone _ bounds.1).trans (assisted k hk).1
  · intro k
    rw [history_restart q b v schedule N k]
    exact (release_preserves_choice closed ⟨pos, upper⟩ good (fun i => schedule (N + i)) k).2

/-! ## Witnesses at the limiting destructive bias -/

namespace Witnesses

def values : Evaluation := fun a => a.site

/-- Relief and support together meet the initial demand exactly. -/
def supported : Encounter where
  energy := 1
  fatigue := 1
  relief := 1
  support := 3
  voluntary := true
  feedback := some

def unassisted : Encounter := { supported with relief := 0, support := 0 }

/-- With the ridge beyond the virtuous site, four units pay for the full
crossing at equality. Reflection can therefore overcome the destructive pull. -/
theorem affordable_crossing_with_exterior_ridge :
    let c := { unassisted with energy := 4, fatigue := 0 }
    demand c (-2) .virtuous = 4 ∧ capacity c = 4 ∧ CanCross c (-2) ∧
      execute values c (-2) = .virtuous := by
  dsimp only
  refine ⟨?_, ?_, (opposite_crossing_budget_iff _ (-2) .virtuous).2 ?_, ?_⟩ <;>
    norm_num [execute, endorsed, values, demand, capacity, unassisted, supported, Choice.site,
      crossingBarrier, clippedBias, barrier]

/-- Either resource alone leaves the original act out of reach. Their combination
crosses at equality while preserving the same evaluation, fatigue and initial cue. -/
theorem both_resources_bind :
    ValueGood values ∧ ImpulsePull (-1) .destructive ∧ CapturesCue (-1) .destructive ∧
    execute values { supported with relief := 0 } (-1) = .destructive ∧
    execute values { supported with support := 0 } (-1) = .destructive ∧
    demand supported (-1) .virtuous = capacity supported ∧ execute values supported (-1) = .virtuous := by
  have values_good : ValueGood values := by norm_num [ValueGood, values, Choice.site]
  have pull := (impulse_iff_bias (-1)).1.mpr (by norm_num)
  refine ⟨values_good, pull, capture_of_signed_bias.1 (by norm_num), ?_, ?_, ?_, ?_⟩
  · apply (akrasia_iff values_good pull _).mpr
    norm_num [demand, capacity, supported, barrier]
  · apply (akrasia_iff values_good pull _).mpr
    norm_num [demand, capacity, supported, barrier]
  · norm_num [demand, capacity, supported, barrier]
  · apply executes_good values_good _ _ (Or.inr ?_)
    norm_num [demand, capacity, supported, barrier]

/-- Two supported enactments change the neutral cue's basin. One reaches only
the tie, where withdrawing support still elicits the destructive default. -/
theorem two_encounters_suffice :
    let b := history (1 / 2) values (fun _ => supported) (-1)
    b 1 = 0 ∧ execute values unassisted (b 1) = .destructive ∧
    b 2 = 1 / 2 ∧ CapturesCue (b 2) .virtuous ∧
    ∀ k, execute values unassisted (history (1 / 2) values (fun _ => unassisted) (b 2) k) = .virtuous := by
  dsimp only
  have values_good := both_resources_bind.1
  have rate : (1 / 2 : ℝ) ∈ Icc 0 1 := ⟨by norm_num, by norm_num⟩
  have help : AssistedAt supported (-1) := by
    refine ⟨?_, rfl, rfl⟩
    norm_num [demand, capacity, supported, barrier]
  have law (k : ℕ) := (assisted_prefix rate (by norm_num : (-1 : ℝ) ≤ 1) values_good
    (fun _ => supported) k (fun _ _ => help)).trans (constant_practice _ _ _ _)
  have first : history (1 / 2) values (fun _ => supported) (-1) 1 = 0 := by
    rw [law 1]
    norm_num [Choice.site]
  have second : history (1 / 2) values (fun _ => supported) (-1) 2 = 1 / 2 := by
    rw [law 2]
    norm_num [Choice.site]
  rw [first, second]
  refine ⟨rfl, ?_, rfl, capture_of_signed_bias.2 (by norm_num), ?_⟩
  · norm_num [execute, values, endorsed, demand, capacity, unassisted, supported,
      Choice.site, crossingBarrier, clippedBias, barrier, impulse]
  · intro k
    exact (release_preserves_choice rate ⟨by norm_num, by norm_num⟩ values_good
      (fun _ => unassisted) k).2

/-- At the first unassisted visit after two supported encounters, the neutral
start is affordable. The same budget falls short from the destructive site. -/
theorem release_starts_differ :
    let b := history (1 / 2) values (fun _ => supported) (-1) 2
    execute values unassisted b = .virtuous ∧ CanCrossFrom unassisted b 0 .virtuous ∧
      ¬ CanCrossFrom unassisted b (-1) .virtuous ∧ demand unassisted b .virtuous = 5 / 4 := by
  dsimp only
  rw [two_encounters_suffice.2.2.1]
  have positive : (0 : ℝ) < 1 / 2 := by norm_num
  refine ⟨executes_good both_resources_bind.1 _ _ (Or.inl positive),
    (neutral_crossing_budget_iff _ positive.le).2 ?_, ?_, ?_⟩
  · norm_num [unassisted, supported, capacity]
  · intro path
    have fits := (opposite_crossing_budget_iff unassisted (1 / 2) .virtuous).1 path
    norm_num [demand, capacity, unassisted, supported, crossingBarrier, clippedBias, barrier] at fits
  · norm_num [demand, unassisted, supported, crossingBarrier, clippedBias, barrier]

/-- Without aid the endorsed response is never enacted. With aid and false
reports it is always enacted, yet the bias in both histories stays at the left well. -/
theorem enactment_without_retraining (q : ℝ) (n : ℕ) :
    let falseReport := { supported with feedback := fun _ => some .destructive }
    let stuck := history q values (fun _ => unassisted) (-1)
    let unretained := history q values (fun _ => falseReport) (-1)
    stuck n = -1 ∧ unretained n = -1 ∧
      execute values unassisted (stuck n) = .destructive ∧
      execute values falseReport (unretained n) = .virtuous := by
  let missed := { supported with feedback := fun _ => some Choice.destructive }
  obtain ⟨good, pull, _, _, _, _, funded⟩ := both_resources_bind
  have noAid : execute values unassisted (-1) = .destructive := by
    apply (akrasia_iff good pull _).mpr
    norm_num [demand, capacity, unassisted, supported, barrier]
  have aided : execute values missed (-1) = .virtuous := funded
  have fixed : history q values (fun _ => unassisted) (-1) n = -1 ∧
      history q values (fun _ => missed) (-1) n = -1 := by
    induction n with
    | zero => exact ⟨rfl, rfl⟩
    | succ k ih =>
      simp only [history, ih.1, ih.2, encounterStep, noAid, aided]
      simp [unassisted, supported, missed, habituation_update, Choice.site]
  refine ⟨fixed.1, fixed.2, ?_, ?_⟩
  · rw [fixed.1]
    exact noAid
  · change execute values missed (history q values (fun _ => missed) (-1) n) = .virtuous
    rw [fixed.2]
    exact aided

end Witnesses

end

end DDF.MindAndLanguage.EmbodiedHabitAndWillFormation
