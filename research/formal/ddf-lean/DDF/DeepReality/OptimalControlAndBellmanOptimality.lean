import DDF.Foundations.DynamicalSystemsAndControl
import DDF.Foundations.AgencyChoiceAndIncentives
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.Positivity

/-!
# Finite-horizon optimal control and renewable harvest

Time is measured in decisions remaining. A deterministic transition makes the
realized actions of a feedback policy comparable with every open-loop action
list of the same length. The state space can be infinite. Only the action menu
must be finite and nonempty for the Bellman maximum to exist.

In the harvest example the terminal payoff is zero. This makes the last harvest
different from the earlier ones and lets us compare policies using harvest alone.
-/

namespace DDF.DeepReality.OptimalControlAndBellmanOptimality

noncomputable section

structure ControlSystem (S A : Type*) where
  step : S → A → S
  reward : S → A → ℝ
  terminal : S → ℝ

/-- With `k + 1` decisions available, the controller receives `k` and the current state. -/
abbrev Policy (S A : Type*) := ℕ → S → A

namespace ControlSystem

variable {S A : Type*} (M : ControlSystem S A)

/-- The terminal payoff receives one factor of the discount for each action. -/
def payoff (β : ℝ) (s : S) : List A → ℝ
  | [] => M.terminal s
  | a :: tail => M.reward s a + β * payoff β (M.step s a) tail

def endpoint (s : S) : List A → S
  | [] => s
  | a :: tail => endpoint (M.step s a) tail

/-- The open-loop list actually produced by a feedback policy from a given state. -/
def rollout (π : Policy S A) : ℕ → S → List A
  | 0, _ => []
  | k + 1, s => π k s :: rollout π k (M.step s (π k s))

@[simp] theorem length_rollout (π : Policy S A) (k : ℕ) (s : S) :
    (M.rollout π k s).length = k := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih => simp [rollout, ih]

/-- Changing a continuation affects the initial return by its discounted difference
at the state reached by the common prefix. This includes its terminal payoff. -/
theorem payoff_splice (β : ℝ) (s : S) (pre xs ys : List A) :
    M.payoff β s (pre ++ xs) - M.payoff β s (pre ++ ys) =
      β ^ pre.length *
        (M.payoff β (M.endpoint s pre) xs - M.payoff β (M.endpoint s pre) ys) := by
  induction pre generalizing s with
  | nil => simp [endpoint]
  | cons a pre ih =>
    simp only [List.cons_append, payoff, List.length_cons, endpoint, pow_succ]
    rw [show ∀ r x y : ℝ, (r + β * x) - (r + β * y) = β * (x - y) by
      intros; ring, ih]
    ring

/-- A globally optimal plan admits no improving replacement for any suffix of
the same length when discounting gives that suffix positive weight. -/
theorem optimal_suffix {β : ℝ} (hβ : 0 < β) (s : S) (pre tail : List A)
    (h : ∀ xs : List A, xs.length = (pre ++ tail).length →
      M.payoff β s xs ≤ M.payoff β s (pre ++ tail)) :
    ∀ ys : List A, ys.length = tail.length →
      M.payoff β (M.endpoint s pre) ys ≤ M.payoff β (M.endpoint s pre) tail := by
  intro ys hlen
  have bound := sub_nonpos.mpr (h (pre ++ ys) (by simp [hlen]))
  rw [M.payoff_splice] at bound
  exact sub_nonpos.mp (nonpos_of_mul_nonpos_right bound (pow_pos hβ _))

variable [Fintype A] [Nonempty A]

/-- The one-action return when the remaining decisions are valued by `w`. -/
def score (β : ℝ) (w : S → ℝ) (s : S) (a : A) : ℝ :=
  M.reward s a + β * w (M.step s a)

def backup (β : ℝ) (w : S → ℝ) (s : S) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (M.score β w s)

/-- Backward induction starts with the supplied terminal payoff. -/
def value (β : ℝ) : ℕ → S → ℝ
  | 0 => M.terminal
  | k + 1 => M.backup β (value β k)

theorem score_le_value (β : ℝ) (k : ℕ) (s : S) (a : A) :
    M.score β (M.value β k) s a ≤ M.value β (k + 1) s :=
  Finset.le_sup' _ (Finset.mem_univ a)

theorem exists_maximizer (β : ℝ) (k : ℕ) (s : S) :
    ∃ a, M.score β (M.value β k) s a = M.value β (k + 1) s := by
  obtain ⟨a, _, ha⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (M.score β (M.value β k) s)
  exact ⟨a, ha.symm⟩

theorem attains_iff (β : ℝ) (k : ℕ) (s : S) (a : A) :
    M.score β (M.value β k) s a = M.value β (k + 1) s ↔
      ∀ b, M.score β (M.value β k) s b ≤ M.score β (M.value β k) s a := by
  constructor
  · intro ha b
    rw [ha]
    exact M.score_le_value β k s b
  · intro ha
    obtain ⟨b, hb⟩ := M.exists_maximizer β k s
    exact le_antisymm (M.score_le_value β k s a) (hb ▸ ha b)

/-- The ranking of immediate rewards alone certifies a move at discount zero. -/
theorem attains_zero_iff (k : ℕ) (s : S) (a : A) :
    M.score 0 (M.value 0 k) s a = M.value 0 (k + 1) s ↔
      ∀ b, M.reward s b ≤ M.reward s a := by
  rw [M.attains_iff]
  simp [score]

def AttainsBellman (β : ℝ) (π : Policy S A) : Prop :=
  ∀ k s, M.score β (M.value β k) s (π k s) = M.value β (k + 1) s

/-- One policy simultaneously attains all the statewise finite maxima. -/
theorem exists_bellman_policy (β : ℝ) : ∃ π, M.AttainsBellman β π :=
  ⟨fun k s => (M.exists_maximizer β k s).choose,
    fun k s => (M.exists_maximizer β k s).choose_spec⟩

/-- Backward induction bounds the return of every action list. -/
theorem payoff_le_value {β : ℝ} (hβ : 0 ≤ β) (s : S) (xs : List A) :
    M.payoff β s xs ≤ M.value β xs.length s := by
  induction xs generalizing s with
  | nil => exact le_rfl
  | cons a xs ih =>
    refine le_trans ?_ (M.score_le_value β xs.length s a)
    exact add_le_add_right (mul_le_mul_of_nonneg_left (ih (M.step s a)) hβ) _

theorem payoff_eq_value_of_attains {β : ℝ} {π : Policy S A}
    (hπ : M.AttainsBellman β π) (k : ℕ) (s : S) :
    M.payoff β s (M.rollout π k s) = M.value β k s := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih =>
    simp only [rollout, payoff, ih]
    exact hπ k s

/-- Verification gives both an attainable total return and a bound on all
competing sequences, including those chosen independently of the policy. -/
theorem bellman_verification {β : ℝ} (hβ : 0 ≤ β) {π : Policy S A}
    (hπ : M.AttainsBellman β π) (k : ℕ) (s : S) :
    IsGreatest {v : ℝ | ∃ xs : List A, xs.length = k ∧ M.payoff β s xs = v}
      (M.payoff β s (M.rollout π k s)) := by
  refine ⟨⟨M.rollout π k s, M.length_rollout π k s, rfl⟩, ?_⟩
  rintro _ ⟨xs, rfl, rfl⟩
  rw [M.payoff_eq_value_of_attains hπ]
  exact M.payoff_le_value hβ s xs

theorem value_isGreatest {β : ℝ} (hβ : 0 ≤ β) (k : ℕ) (s : S) :
    IsGreatest {v : ℝ | ∃ xs : List A, xs.length = k ∧ M.payoff β s xs = v}
      (M.value β k s) := by
  obtain ⟨π, hπ⟩ := M.exists_bellman_policy β
  rw [← M.payoff_eq_value_of_attains hπ]
  exact M.bellman_verification hβ hπ k s

/-- At positive discount both inequalities in the verification argument must
be equalities. This characterizes every optimal list, including tied actions. -/
theorem optimal_cons_iff {β : ℝ} (hβ : 0 < β) (s : S) (a : A) (xs : List A) :
    M.payoff β s (a :: xs) = M.value β (xs.length + 1) s ↔
      M.score β (M.value β xs.length) s a = M.value β (xs.length + 1) s ∧
      M.payoff β (M.step s a) xs = M.value β xs.length (M.step s a) := by
  have tail_le := M.payoff_le_value hβ.le (M.step s a) xs
  have first_le : M.payoff β s (a :: xs) ≤ M.score β (M.value β xs.length) s a :=
    add_le_add_right (mul_le_mul_of_nonneg_left tail_le hβ.le) _
  have last_le := M.score_le_value β xs.length s a
  constructor
  · intro h
    have equal := le_antisymm first_le (last_le.trans h.ge)
    refine ⟨equal.symm.trans h, ?_⟩
    exact mul_left_cancel₀ hβ.ne' (add_left_cancel equal)
  · rintro ⟨head_eq, tail_eq⟩
    simpa only [payoff, tail_eq, score] using head_eq

end ControlSystem

namespace RenewableStock

inductive Stock | productive | depleted
  deriving DecidableEq

inductive Harvest | tend | strip
  deriving DecidableEq, Inhabited

open Stock Harvest ControlSystem

instance : Fintype Stock :=
  ⟨{productive, depleted}, by intro s; cases s <;> simp⟩

instance : Fintype Harvest :=
  ⟨{tend, strip}, by intro a; cases a <;> simp⟩

/-- A sustainable harvest leaves enough breeding stock to replenish the yield.
Stripping the stock pays a one-time premium and makes depletion absorbing. -/
def fishery : ControlSystem Stock Harvest where
  step
    | productive, tend => productive
    | _, _ => depleted
  reward
    | productive, tend => 2
    | productive, strip => 3
    | depleted, _ => 0
  terminal _ := 0

def greedy : Policy Stock Harvest := fun _ _ => strip
def steward : Policy Stock Harvest := fun _ _ => tend

/-- With no terminal salvage, a patient finite-horizon planner can take the
liquidation premium on the final decision after tending at all earlier dates. -/
def patient : Policy Stock Harvest
  | 0, _ => strip
  | _ + 1, _ => tend

theorem depleted_value (β : ℝ) (k : ℕ) : fishery.value β k depleted = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    obtain ⟨a, ha⟩ := fishery.exists_maximizer β k depleted
    rw [← ha]
    change 0 + β * fishery.value β k depleted = 0
    rw [ih]
    ring

theorem strip_score (β : ℝ) (k : ℕ) :
    fishery.score β (fishery.value β k) productive strip = 3 := by
  change 3 + β * fishery.value β k depleted = 3
  rw [depleted_value]
  ring

theorem productive_value_ge_three (β : ℝ) (k : ℕ) :
    3 ≤ fishery.value β (k + 1) productive := by
  rw [← strip_score β k]
  exact fishery.score_le_value β k productive strip

/-- Stripping is the unique greedy action on a productive stock at every horizon. -/
theorem greedy_unique (k : ℕ) (a : Harvest) :
    fishery.score 0 (fishery.value 0 k) productive a = fishery.value 0 (k + 1) productive ↔
      a = strip := by
  rw [fishery.attains_zero_iff]
  constructor
  · intro h
    cases a with
    | strip => rfl
    | tend =>
      have impossible : (3 : ℝ) ≤ 2 := h strip
      norm_num at impossible
  · rintro rfl b
    cases b <;> norm_num [fishery]

private theorem depleted_attains (β : ℝ) (k : ℕ) (a : Harvest) :
    fishery.score β (fishery.value β k) depleted a = fishery.value β (k + 1) depleted := by
  change 0 + β * fishery.value β k depleted = _
  rw [depleted_value, depleted_value]
  ring

private theorem final_strip (β : ℝ) :
    fishery.score β (fishery.value β 0) productive strip = fishery.value β 1 productive := by
  apply (fishery.attains_iff β 0 productive strip).2
  intro a
  cases a <;> norm_num [score, value, fishery]

/-- Below the patience threshold, no number of extra decisions changes the
productive stock's value. At the threshold both first actions can tie. -/
theorem impatient_value {β : ℝ} (hβ : β ≤ 1 / 3) (k : ℕ) :
    fishery.value β (k + 1) productive = 3 := by
  induction k with
  | zero => exact (final_strip β).symm.trans (strip_score β 0)
  | succ k ih =>
    rw [← strip_score β (k + 1)]
    symm
    apply (fishery.attains_iff ..).2
    intro a
    cases a with
    | strip => rfl
    | tend =>
      rw [strip_score]
      change 2 + β * fishery.value β (k + 1) productive ≤ 3
      rw [ih]
      linarith

theorem greedy_attains {β : ℝ} (hβ : β ≤ 1 / 3) : fishery.AttainsBellman β greedy := by
  intro k s
  cases s with
  | productive => exact (strip_score β k).trans (impatient_value hβ k).symm
  | depleted => exact depleted_attains β k strip

/-- Above the threshold, a productive stock with another harvest ahead is
strictly more valuable tended than stripped. -/
theorem tend_strictly_better {β : ℝ} (hβ : 1 / 3 < β) (k : ℕ) :
    fishery.score β (fishery.value β (k + 1)) productive strip <
      fishery.score β (fishery.value β (k + 1)) productive tend := by
  rw [strip_score]
  change 3 < 2 + β * fishery.value β (k + 1) productive
  have h := mul_le_mul_of_nonneg_left (productive_value_ge_three β k) (by linarith : 0 ≤ β)
  linarith

theorem patient_attains {β : ℝ} (hβ : 1 / 3 ≤ β) : fishery.AttainsBellman β patient := by
  intro k s
  cases s with
  | depleted => exact depleted_attains β k _
  | productive =>
    cases k with
    | zero => exact final_strip β
    | succ k =>
      apply (fishery.attains_iff β (k + 1) productive tend).2
      intro a
      cases a with
      | tend => rfl
      | strip =>
        rw [strip_score]
        change 3 ≤ 2 + β * fishery.value β (k + 1) productive
        have h := mul_le_mul_of_nonneg_left (productive_value_ge_three β k) (by linarith : 0 ≤ β)
        linarith

theorem patient_optimal {β : ℝ} (hβ : 1 / 3 ≤ β) (k : ℕ) (s : Stock) :
    IsGreatest {v : ℝ | ∃ xs : List Harvest, xs.length = k ∧ fishery.payoff β s xs = v}
      (fishery.payoff β s (fishery.rollout patient k s)) :=
  fishery.bellman_verification (by linarith) (patient_attains hβ) k s

theorem depleted_outcome (β : ℝ) (xs : List Harvest) :
    fishery.endpoint depleted xs = depleted ∧ fishery.payoff β depleted xs = 0 := by
  induction xs with
  | nil => exact ⟨rfl, rfl⟩
  | cons a xs ih =>
    change fishery.endpoint depleted xs = depleted ∧ 0 + β * fishery.payoff β depleted xs = 0
    simp [ih]

theorem greedy_outcome (β : ℝ) (k : ℕ) :
    fishery.endpoint productive (fishery.rollout greedy (k + 1) productive) = depleted ∧
      fishery.payoff β productive (fishery.rollout greedy (k + 1) productive) = 3 := by
  obtain ⟨hs, hv⟩ := depleted_outcome β (fishery.rollout greedy k depleted)
  refine ⟨hs, ?_⟩
  change 3 + β * fishery.payoff β depleted (fishery.rollout greedy k depleted) = 3
  rw [hv]
  ring

theorem steward_preserves (k : ℕ) :
    fishery.endpoint productive (fishery.rollout steward k productive) = productive := by
  induction k with
  | zero => rfl
  | succ k ih => exact ih

/-- Each sustainable harvest yields two units. There is no terminal bonus. -/
theorem steward_return (β : ℝ) (k : ℕ) :
    fishery.payoff β productive (fishery.rollout steward k productive) =
      2 * ∑ i ∈ Finset.range k, β ^ i := by
  induction k with
  | zero => simp [rollout, payoff, fishery]
  | succ k ih =>
    change 2 + β * fishery.payoff β productive (fishery.rollout steward k productive) = _
    rw [ih, Finset.sum_range_succ', pow_zero]
    simp_rw [pow_succ']
    rw [← Finset.mul_sum]
    ring

/-- Both policies are evaluated at the same discount. For two or more decisions
and discount above one half, even permanent stewardship beats immediate liquidation. -/
theorem stewardship_divergence {β : ℝ} (hβ : 1 / 2 < β) (k : ℕ) :
    fishery.AttainsBellman 0 greedy ∧
    fishery.endpoint productive (fishery.rollout greedy (k + 2) productive) = depleted ∧
    fishery.endpoint productive (fishery.rollout steward (k + 2) productive) = productive ∧
    fishery.payoff β productive (fishery.rollout greedy (k + 2) productive) <
      fishery.payoff β productive (fishery.rollout steward (k + 2) productive) := by
  obtain ⟨hs, hv⟩ := greedy_outcome β (k + 1)
  refine ⟨greedy_attains (by norm_num), hs, steward_preserves _, ?_⟩
  rw [hv]
  have h₀ : 0 ≤ β := by linarith
  have tail : 0 ≤ fishery.payoff β productive (fishery.rollout steward k productive) := by
    rw [steward_return]
    positivity
  change 3 < 2 + β * (2 + β * fishery.payoff β productive (fishery.rollout steward k productive))
  nlinarith [mul_nonneg h₀ (mul_nonneg h₀ tail)]

/-- At discount nine tenths, two sustainable harvests yield 3.8, while the
optimal finite plan yields 4.7 by stripping on its last move. -/
theorem two_harvests :
    fishery.payoff (9 / 10) productive (fishery.rollout greedy 2 productive) = 3 ∧
    fishery.payoff (9 / 10) productive (fishery.rollout steward 2 productive) = 19 / 5 ∧
    fishery.value (9 / 10) 2 productive = 47 / 10 := by
  rw [← fishery.payoff_eq_value_of_attains (patient_attains (β := 9 / 10) (by norm_num))]
  norm_num [rollout, payoff, fishery, greedy, steward, patient]

end RenewableStock

namespace MaturingStock

inductive Stand | young | mature | barren
  deriving DecidableEq

inductive ForestryAction | wait | harvest
  deriving DecidableEq, Inhabited

open Stand ForestryAction ControlSystem

instance : Fintype Stand :=
  ⟨{young, mature, barren}, by intro s; cases s <;> simp⟩

instance : Fintype ForestryAction :=
  ⟨{wait, harvest}, by intro a; cases a <;> simp⟩

/-- Waiting lets a young stand mature. A mature harvest leaves a regenerating
stand, whereas premature harvest destroys it before it can reseed. -/
def forest : ControlSystem Stand ForestryAction where
  step
    | young, wait => mature
    | young, harvest => barren
    | mature, wait => mature
    | mature, harvest => young
    | barren, _ => barren
  reward
    | young, harvest => 1
    | mature, harvest => 4
    | _, _ => 0
  terminal _ := 0

def immediate : Policy Stand ForestryAction := fun _ _ => harvest

def rotation : Policy Stand ForestryAction
  | _, mature => harvest
  | _, _ => wait

theorem immediate_attains : forest.AttainsBellman 0 immediate := by
  intro k s
  apply (forest.attains_zero_iff ..).2
  intro a
  cases s <;> cases a <;> norm_num [forest, immediate]

theorem barren_outcome (β : ℝ) (xs : List ForestryAction) :
    forest.endpoint barren xs = barren ∧ forest.payoff β barren xs = 0 := by
  induction xs with
  | nil => exact ⟨rfl, rfl⟩
  | cons a xs ih =>
    cases a <;>
      change forest.endpoint barren xs = barren ∧ 0 + β * forest.payoff β barren xs = 0 <;>
      simp [ih]

theorem premature_harvest (β : ℝ) (k : ℕ) :
    forest.endpoint young (forest.rollout immediate (k + 1) young) = barren ∧
    forest.payoff β young (forest.rollout immediate (k + 1) young) = 1 := by
  obtain ⟨hs, hv⟩ := barren_outcome β (forest.rollout immediate k barren)
  refine ⟨hs, ?_⟩
  change 1 + β * forest.payoff β barren (forest.rollout immediate k barren) = 1
  simp [hv]

/-- Each two-season rotation restores the initial stand and pays four units
at the end of its growing season. -/
theorem rotation_cycles (β : ℝ) (n : ℕ) :
    forest.endpoint young (forest.rollout rotation (2 * n) young) = young ∧
    forest.payoff β young (forest.rollout rotation (2 * n) young) =
      4 * β * ∑ i ∈ Finset.range n, (β ^ 2) ^ i := by
  induction n with
  | zero => simp [rollout, endpoint, payoff, forest]
  | succ n ih =>
    rw [Nat.mul_succ]
    refine ⟨ih.1, ?_⟩
    change 0 + β * (4 + β * forest.payoff β young (forest.rollout rotation (2 * n) young)) = _
    rw [ih.2, Finset.sum_range_succ', pow_zero]
    simp_rw [pow_succ']
    rw [← Finset.mul_sum]
    ring

/-- At any nonzero number of full rotations, even the first mature harvest
already repays the foregone unit when the discount exceeds one quarter. -/
theorem rotation_beats_immediate {β : ℝ} (hβ : 1 / 4 < β) (n : ℕ) :
    forest.payoff β young (forest.rollout immediate (2 * (n + 1)) young) <
      forest.payoff β young (forest.rollout rotation (2 * (n + 1)) young) := by
  rw [(rotation_cycles β (n + 1)).2, Nat.mul_succ, (premature_harvest β (2 * n + 1)).2,
    Finset.sum_range_succ', pow_zero]
  have hsum : 0 ≤ ∑ i ∈ Finset.range n, (β ^ 2) ^ (i + 1) := by positivity
  have hweight : 0 ≤ 4 * β := by linarith
  nlinarith [mul_nonneg hweight hsum]

/-- Positive discount in the suffix theorem is essential. At zero discount,
an optimal two-action list can end with a strictly suboptimal action. -/
theorem zero_discount_suffix_counterexample :
    forest.payoff 0 mature [harvest, wait] = forest.value 0 2 mature ∧
    forest.payoff 0 (forest.step mature harvest) [wait] <
      forest.payoff 0 (forest.step mature harvest) [harvest] := by
  constructor
  · calc
      forest.payoff 0 mature [harvest, wait] =
          forest.payoff 0 mature (forest.rollout immediate 2 mature) := by
            norm_num [payoff, rollout, forest, immediate]
      _ = _ := forest.payoff_eq_value_of_attains immediate_attains 2 mature
  · norm_num [payoff, forest]

end MaturingStock

end

end DDF.DeepReality.OptimalControlAndBellmanOptimality
