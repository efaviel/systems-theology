import DDF.Foundations.AgencyChoiceAndIncentives
import Mathlib

/-!
# Selfish routing with affine delays

A unit mass of infinitesimal travelers chooses among finitely many routes.
An individual deviation leaves edge loads fixed. Social cost counts the time
of all travelers, including the congestion they impose on one another.
-/

namespace DDF.DeepReality.AlgorithmicGameTheoryPriceOfAnarchy

open scoped BigOperators

noncomputable section

structure AffineLatency where
  slope : ℝ
  intercept : ℝ
  slope_nonneg : 0 ≤ slope
  intercept_nonneg : 0 ≤ intercept

namespace AffineLatency

def time (d : AffineLatency) (x : ℝ) : ℝ := d.slope * x + d.intercept

def linear : AffineLatency := ⟨1, 0, zero_le_one, le_rfl⟩
def fixed : AffineLatency := ⟨0, 1, le_rfl, zero_le_one⟩
def free : AffineLatency := ⟨0, 0, le_rfl, le_rfl⟩

/-- Completing the square bounds the time paid by load `y` at the prices of load `x`. -/
theorem smoothness (d : AffineLatency) (x y : ℝ) (hx : 0 ≤ x) :
    y * d.time x ≤ y * d.time y + x * d.time x / 4 := by
  unfold time
  nlinarith [mul_nonneg d.slope_nonneg (sq_nonneg (x - 2 * y)),
    mul_nonneg d.intercept_nonneg hx]

end AffineLatency

/-- A route uses each of its edges once. Parallel edges can have distinct labels. -/
structure Network (R E : Type*) where
  path : R → Finset E
  delay : E → AffineLatency

structure Feasible {R : Type*} [Fintype R] (allowed : Set R) (f : R → ℝ) : Prop where
  nonneg : ∀ r, 0 ≤ f r
  unitMass : ∑ r, f r = 1
  closed : ∀ r, r ∉ allowed → f r = 0

namespace Network

variable {R E : Type*} [Fintype R] [DecidableEq E] (N : Network R E)

def load (f : R → ℝ) (e : E) : ℝ := ∑ r, if e ∈ N.path r then f r else 0

def routeTime (f : R → ℝ) (r : R) : ℝ := ∑ e ∈ N.path r, (N.delay e).time (N.load f e)

def socialCost (f : R → ℝ) : ℝ := ∑ r, f r * N.routeTime f r

/-- Each route carrying traffic minimizes travel time among the open routes. -/
structure Wardrop (allowed : Set R) (f : R → ℝ) extends Feasible allowed f where
  cheapest : ∀ r, 0 < f r → ∀ s ∈ allowed, N.routeTime f r ≤ N.routeTime f s

structure Optimum (allowed : Set R) (g : R → ℝ) extends Feasible allowed g where
  minimizes : ∀ f, Feasible allowed f → N.socialCost g ≤ N.socialCost f

/-- The worst attained ratio over equilibria and positive-cost social optima. -/
def ExactPoA (allowed : Set R) (ratio : ℝ) : Prop :=
  IsGreatest {q | ∃ f g, N.Wardrop allowed f ∧ N.Optimum allowed g ∧
    0 < N.socialCost g ∧ q = N.socialCost f / N.socialCost g} ratio

theorem load_nonneg {f : R → ℝ} (hf : ∀ r, 0 ≤ f r) (e : E) : 0 ≤ N.load f e := by
  apply Finset.sum_nonneg
  intro r _
  split <;> simp [hf]

/-- At fixed edge prices, weighting route times by another flow charges each edge
once for each traveler using it in that other flow. -/
theorem weighted_time_eq [Fintype E] (f g : R → ℝ) :
    ∑ r, g r * N.routeTime f r = ∑ e, N.load g e * (N.delay e).time (N.load f e) := by
  classical
  unfold routeTime load
  simp_rw [Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r _
  rw [Finset.mul_sum, ← Finset.sum_filter]
  simp

/-- Summing the individual deviations gives the variational inequality for a
Wardrop equilibrium. The comparison flow can redistribute the whole unit mass. -/
theorem variational_inequality {A : Set R} {f g : R → ℝ}
    (hf : N.Wardrop A f) (hg : Feasible A g) :
    N.socialCost f ≤ ∑ s, g s * N.routeTime f s := by
  let avg := ∑ s, g s * N.routeTime f s
  have used (r : R) (hr : 0 < f r) : N.routeTime f r ≤ avg := by
    calc
      N.routeTime f r = ∑ s, g s * N.routeTime f r := by rw [← Finset.sum_mul, hg.unitMass, one_mul]
      _ ≤ avg := by
        apply Finset.sum_le_sum
        intro s _
        by_cases hs : s ∈ A
        · exact mul_le_mul_of_nonneg_left (hf.cheapest r hr s hs) (hg.nonneg s)
        · simp [hg.closed s hs]
  calc
    N.socialCost f ≤ ∑ r, f r * avg := by
      apply Finset.sum_le_sum
      intro r _
      rcases (hf.nonneg r).eq_or_lt with hz | hp
      · simp [← hz]
      · exact mul_le_mul_of_nonneg_left (used r hp) hp.le
    _ = avg := by rw [← Finset.sum_mul, hf.unitMass, one_mul]

/-- Every finite affine routing game satisfies the bound that Pigou's network attains. -/
theorem affine_cost_bound [Fintype E] {A : Set R} {f g : R → ℝ}
    (hf : N.Wardrop A f) (hg : Feasible A g) :
    N.socialCost f ≤ (4 / 3 : ℝ) * N.socialCost g := by
  have hv := N.variational_inequality hf hg
  rw [N.weighted_time_eq] at hv
  have edgeBound := Finset.sum_le_sum (s := Finset.univ) (fun e _ =>
    (N.delay e).smoothness (N.load f e) (N.load g e) (N.load_nonneg hf.nonneg e))
  rw [Finset.sum_add_distrib, ← Finset.sum_div, ← N.weighted_time_eq g g,
    ← N.weighted_time_eq f f] at edgeBound
  change _ ≤ N.socialCost g + N.socialCost f / 4 at edgeBound
  linarith

end Network

namespace Pigou

/-- Two parallel links join the same origin and destination. -/
inductive Link | congestible | constant
  deriving DecidableEq

open Link

instance : Fintype Link where
  elems := {congestible, constant}
  complete r := by cases r <;> simp

@[simp] theorem sum_links (v : Link → ℝ) : ∑ r, v r = v congestible + v constant := by
  change ∑ r ∈ ({congestible, constant} : Finset Link), v r = _
  simp

def network : Network Link Link where
  path r := {r}
  delay
    | congestible => .linear
    | constant => .fixed

@[simp] theorem congestible_time (f : Link → ℝ) :
    network.routeTime f congestible = f congestible := by
  simp [Network.routeTime, Network.load, network, AffineLatency.time, AffineLatency.linear]

@[simp] theorem constant_time (f : Link → ℝ) : network.routeTime f constant = 1 := by
  simp [Network.routeTime, network, AffineLatency.time, AffineLatency.fixed]

def splitFlow (x : ℝ) : Link → ℝ
  | congestible => x
  | constant => 1 - x

theorem split_feasible {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) :
    Feasible Set.univ (splitFlow x) where
  nonneg r := by cases r <;> simp [splitFlow, hx, hx']
  unitMass := by simp [splitFlow]
  closed := by simp

theorem wardrop_iff (f : Link → ℝ) :
    network.Wardrop Set.univ f ↔ f = splitFlow 1 := by
  constructor
  · intro h
    have mass := h.unitMass
    rw [sum_links] at mass
    have hc : f constant = 0 := by
      by_contra hn
      have hp := lt_of_le_of_ne (h.nonneg constant) (Ne.symm hn)
      have ht := h.cheapest constant hp congestible (Set.mem_univ _)
      simp only [constant_time, congestible_time] at ht
      linarith
    funext r
    cases r <;> simp [splitFlow, hc]
    linarith
  · rintro rfl
    refine ⟨split_feasible zero_le_one le_rfl, ?_⟩
    intro r _ s _
    cases r <;> cases s <;> simp [splitFlow]

theorem cost_of_split (x : ℝ) :
    network.socialCost (splitFlow x) = 3 / 4 + (x - 1 / 2) ^ 2 := by
  simp [Network.socialCost, splitFlow]
  ring

theorem split_of_feasible {f : Link → ℝ} (h : Feasible Set.univ f) :
    f = splitFlow (f congestible) := by
  have mass := h.unitMass
  rw [sum_links] at mass
  funext r
  cases r <;> dsimp [splitFlow]
  linarith

theorem optimum_iff (g : Link → ℝ) :
    network.Optimum Set.univ g ↔ g = splitFlow (1 / 2) := by
  have half : Feasible Set.univ (splitFlow (1 / 2)) := split_feasible (by norm_num) (by norm_num)
  constructor
  · intro h
    have ht := h.minimizes _ half
    have heq := split_of_feasible h.toFeasible
    conv at ht => lhs; rw [heq, cost_of_split]
    rw [cost_of_split] at ht
    have hx : g congestible = 1 / 2 := by nlinarith [sq_nonneg (g congestible - 1 / 2)]
    exact heq.trans (congrArg splitFlow hx)
  · rintro rfl
    refine ⟨half, ?_⟩
    intro f hf
    conv_rhs => rw [split_of_feasible hf, cost_of_split]
    rw [cost_of_split]
    nlinarith [sq_nonneg (f congestible - 1 / 2)]

theorem equilibrium_cost : network.socialCost (splitFlow 1) = 1 := by
  rw [cost_of_split]
  norm_num

theorem optimal_cost : network.socialCost (splitFlow (1 / 2)) = 3 / 4 := by
  rw [cost_of_split]
  norm_num

/-- The equilibrium attains the affine upper bound, with a strictly positive denominator. -/
theorem exact_price_of_anarchy : network.ExactPoA Set.univ (4 / 3) := by
  constructor
  · refine ⟨splitFlow 1, splitFlow (1 / 2), (wardrop_iff _).2 rfl,
      (optimum_iff _).2 rfl, ?_, ?_⟩ <;> norm_num [equilibrium_cost, optimal_cost]
  · rintro q ⟨f, g, hf, hg, hpos, rfl⟩
    exact (div_le_iff₀ hpos).2 (network.affine_cost_bound hf hg.toFeasible)

end Pigou

namespace Braess

inductive Node | source | top | bottom | sink
  deriving DecidableEq

inductive Route | upper | lower | shortcut
  deriving DecidableEq

open Node Route

instance : Fintype Node where
  elems := {source, top, bottom, sink}
  complete v := by cases v <;> simp

instance : Fintype Route where
  elems := {upper, lower, shortcut}
  complete r := by cases r <;> simp

@[simp] theorem sum_routes (v : Route → ℝ) : ∑ r, v r = v upper + (v lower + v shortcut) := by
  change ∑ r ∈ ({upper, lower, shortcut} : Finset Route), v r = _
  simp

/-- Endpoints distinguish the four original directed roads and the new top-to-bottom road. -/
def network : Network Route (Node × Node) where
  path
    | upper => {(source, top), (top, sink)}
    | lower => {(source, bottom), (bottom, sink)}
    | shortcut => {(source, top), (top, bottom), (bottom, sink)}
  delay
    | (source, top) | (bottom, sink) => .linear
    | (source, bottom) | (top, sink) => .fixed
    | _ => .free

/-- Closing the middle road removes exactly the routes that use it. -/
def original : Set Route := {r | (top, bottom) ∉ network.path r}

@[simp] theorem original_iff (r : Route) : r ∈ original ↔ r ≠ shortcut := by
  cases r <;> simp [original, network]

theorem shortcut_is_free (x : ℝ) : (network.delay (top, bottom)).time x = 0 := by
  simp [network, AffineLatency.free, AffineLatency.time]

@[simp] theorem upper_time (f : Route → ℝ) :
    network.routeTime f upper = f upper + f shortcut + 1 := by
  simp [Network.routeTime, Network.load, network, AffineLatency.time, AffineLatency.linear,
    AffineLatency.fixed]

@[simp] theorem lower_time (f : Route → ℝ) :
    network.routeTime f lower = 1 + (f lower + f shortcut) := by
  simp [Network.routeTime, Network.load, network, AffineLatency.time, AffineLatency.linear,
    AffineLatency.fixed]

@[simp] theorem shortcut_time (f : Route → ℝ) :
    network.routeTime f shortcut = (f upper + f shortcut) + (f lower + f shortcut) := by
  simp [Network.routeTime, Network.load, network, AffineLatency.time, AffineLatency.linear,
    AffineLatency.free]

def balanced : Route → ℝ
  | upper | lower => 1 / 2
  | shortcut => 0

def allShortcut : Route → ℝ
  | upper | lower => 0
  | shortcut => 1

theorem balanced_feasible (A : Set Route) (hu : upper ∈ A) (hl : lower ∈ A) :
    Feasible A balanced where
  nonneg r := by cases r <;> norm_num [balanced]
  unitMass := by norm_num [balanced]
  closed r := by cases r <;> simp [hu, hl, balanced]

theorem balanced_equilibrium : network.Wardrop original balanced := by
  refine ⟨balanced_feasible _ (by simp) (by simp), ?_⟩
  intro r hr s hs
  cases r <;> cases s <;> norm_num [balanced] at *

theorem original_wardrop_iff (f : Route → ℝ) :
    network.Wardrop original f ↔ f = balanced := by
  refine ⟨fun h => ?_, fun heq => heq ▸ balanced_equilibrium⟩
  have hz := h.closed shortcut (by simp)
  have mass := h.unitMass
  rw [sum_routes, hz, add_zero] at mass
  have order (r s : Route) (hs : s ∈ original)
      (hrTime : network.routeTime f r = f r + 1)
      (hsTime : network.routeTime f s = f s + 1) : f r ≤ f s := by
    rcases (h.nonneg r).eq_or_lt with hr | hr
    · exact hr ▸ h.nonneg s
    · have ht := h.cheapest r hr s hs
      linarith
  have hu : network.routeTime f upper = f upper + 1 := by simp [hz]
  have hl : network.routeTime f lower = f lower + 1 := by simp [hz, add_comm]
  have heq := le_antisymm (order upper lower (by simp) hu hl) (order lower upper (by simp) hl hu)
  funext r
  cases r <;> dsimp [balanced] <;> linarith

theorem allShortcut_equilibrium : network.Wardrop Set.univ allShortcut := by
  constructor
  · exact ⟨fun r => by cases r <;> norm_num [allShortcut], by norm_num [allShortcut], by simp⟩
  · intro r _ s _
    cases r <;> cases s <;> norm_num [allShortcut]

/-- Any positive mass on an outer route makes a deviation to the middle road
strictly profitable. With all mass on the shortcut the three route times tie. -/
theorem expanded_wardrop_iff (f : Route → ℝ) :
    network.Wardrop Set.univ f ↔ f = allShortcut := by
  refine ⟨fun h => ?_, fun heq => heq ▸ allShortcut_equilibrium⟩
  have mass := h.unitMass
  rw [sum_routes] at mass
  have outer_zero (r : Route) (hr : r ≠ shortcut) : f r = 0 := by
    by_contra hn
    have hp := lt_of_le_of_ne (h.nonneg r) (Ne.symm hn)
    have ht := h.cheapest r hp shortcut (Set.mem_univ _)
    cases r with
    | upper => simp only [upper_time, shortcut_time] at ht; linarith
    | lower => simp only [lower_time, shortcut_time] at ht; linarith
    | shortcut => exact hr rfl
  have hu := outer_zero upper (by decide)
  have hl := outer_zero lower (by decide)
  funext r
  cases r <;> dsimp [allShortcut] <;> linarith

/-- At the old split, the new route takes one unit of time. Its initial private
advantage explains why the old equilibrium fails after the road opens. -/
theorem opening_invites_deviation :
    Feasible Set.univ balanced ∧ network.routeTime balanced shortcut = 1 ∧
    network.routeTime balanced shortcut < network.routeTime balanced upper ∧
    ¬ network.Wardrop Set.univ balanced := by
  refine ⟨balanced_feasible _ (Set.mem_univ _) (Set.mem_univ _), ?_, ?_, ?_⟩
  · norm_num [balanced]
  · norm_num [balanced]
  · intro h
    have heq := congrFun ((expanded_wardrop_iff _).1 h) upper
    norm_num [balanced, allShortcut] at heq

/-- For every old traveler and every new route, travel time rises from 3/2 to 2.
This pointwise statement also covers travelers who switch routes. -/
theorem every_traveler_strictly_worse {f g : Route → ℝ}
    (hf : network.Wardrop original f) (hg : network.Wardrop Set.univ g)
    (r s : Route) (hr : 0 < f r) :
    network.routeTime f r = 3 / 2 ∧ network.routeTime g s = 2 ∧
    network.routeTime f r < network.routeTime g s := by
  obtain rfl := (original_wardrop_iff _).1 hf
  obtain rfl := (expanded_wardrop_iff _).1 hg
  cases r <;> cases s <;> norm_num [balanced, allShortcut] at *

/-- On the expanded network the excess over 3/2 is the sum of two squares.
The coordinated split still achieves the original travel time. -/
theorem expanded_cost_identity {f : Route → ℝ} (hf : Feasible Set.univ f) :
    network.socialCost f = 3 / 2 + (f upper - 1 / 2) ^ 2 + (f lower - 1 / 2) ^ 2 := by
  have mass := hf.unitMass
  rw [sum_routes] at mass
  have hz : f shortcut = 1 - f upper - f lower := by linarith
  simp only [Network.socialCost, sum_routes, upper_time, lower_time, shortcut_time, hz]
  ring

theorem coordination_after_opening : network.Optimum Set.univ balanced := by
  have hb := balanced_feasible _ (Set.mem_univ _) (Set.mem_univ _)
  refine ⟨hb, fun f hf => ?_⟩
  rw [expanded_cost_identity hb, expanded_cost_identity hf]
  dsimp [balanced]
  nlinarith [sq_nonneg (f upper - 1 / 2), sq_nonneg (f lower - 1 / 2)]

end Braess

end

end DDF.DeepReality.AlgorithmicGameTheoryPriceOfAnarchy
