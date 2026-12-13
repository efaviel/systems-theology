import DDF.Foundations.CausalGraphsAndProvenance
import DDF.Foundations.WeightedGraphLaplaciansAndFlows
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.LapMatrix
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Weighted graph Laplacians and trust averaging

Positive off-diagonal weights determine connectivity. Self-weights cancel from
the Laplacian, but positive self-confidence can prevent periodic averaging.
All weights, opinions, and variances in this file are real.
-/

namespace DDF.DeepReality.GraphLaplaciansAndTrustNetworks

open Finset Matrix Filter
open scoped BigOperators Matrix Topology

noncomputable section

variable {n : ℕ}

structure TrustGraph (n : ℕ) where
  weight : Matrix (Fin n) (Fin n) ℝ
  symm : ∀ i j, weight i j = weight j i
  nonneg : ∀ i j, 0 ≤ weight i j

namespace TrustGraph

open DDF.Foundations.WeightedGraphLaplaciansAndFlows

variable (G : TrustGraph n)

def support : SimpleGraph (Fin n) where
  Adj i j := i ≠ j ∧ 0 < G.weight i j
  symm := ⟨fun i j h => ⟨h.1.symm, G.symm i j ▸ h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

def degree (i : Fin n) : ℝ := ∑ j, G.weight i j

def laplacian : Matrix (Fin n) (Fin n) ℝ :=
  diagonal G.degree - G.weight

def ComponentConstant (x : Fin n → ℝ) : Prop :=
  ∀ i j, G.support.Reachable i j → x i = x j

theorem componentConstant_iff (x : Fin n → ℝ) :
    G.ComponentConstant x ↔ ∀ i j, 0 < G.weight i j → x i = x j := by
  constructor
  · intro h i j hij
    by_cases he : i = j
    · exact congrArg x he
    · exact h i j (show G.support.Adj i j from ⟨he, hij⟩).reachable
  · rintro h i j ⟨p⟩
    induction p with
    | nil => rfl
    | cons ha _ ih => exact (h _ _ ha.2).trans ih

private def toWeightedGraph : WeightedGraph (Fin n) :=
  WeightedGraph.ofSymmetricNonneg G.weight G.nonneg G.symm

private theorem toWeightedGraph_laplacian : G.toWeightedGraph.laplacian = G.laplacian :=
  WeightedGraph.ofSymmetricNonneg_laplacian_eq G.weight G.nonneg G.symm

private theorem toWeightedGraph_sum (i : Fin n) (f : Fin n → ℝ) (hi : f i = 0) :
    (∑ j, G.toWeightedGraph.w i j * f j) = ∑ j, G.weight i j * f j := by
  refine sum_congr rfl fun j _ => ?_
  by_cases hij : i = j
  · subst j
    simp only [hi, mul_zero]
  · simp only [toWeightedGraph, WeightedGraph.ofSymmetricNonneg, if_neg hij]

private theorem toWeightedGraph_constant_iff (x : Fin n → ℝ) :
    (∀ i j, 0 < G.toWeightedGraph.w i j → x i = x j) ↔ G.ComponentConstant x := by
  rw [G.componentConstant_iff]
  refine forall_congr' fun i => forall_congr' fun j => ?_
  by_cases hij : i = j
  · subst j
    simp
  · simp only [toWeightedGraph, WeightedGraph.ofSymmetricNonneg, if_neg hij]

theorem laplacian_mulVec (x : Fin n → ℝ) (i : Fin n) :
    (G.laplacian *ᵥ x) i = ∑ j, G.weight i j * (x i - x j) := by
  rw [← G.toWeightedGraph_laplacian, G.toWeightedGraph.laplacian_mulVec_apply]
  exact G.toWeightedGraph_sum i (fun j => x i - x j) (sub_self _)

/-- Each undirected edge contributes once after the two orientations are paired. -/
theorem quadratic_form (x : Fin n → ℝ) :
    x ⬝ᵥ (G.laplacian *ᵥ x) =
      (1 / 2 : ℝ) * ∑ i, ∑ j, G.weight i j * (x i - x j) ^ 2 := by
  rw [← G.toWeightedGraph_laplacian, G.toWeightedGraph.dirichlet_quadratic_form]
  exact congrArg ((1 / 2 : ℝ) * ·) (sum_congr rfl fun i _ =>
    G.toWeightedGraph_sum i (fun j => (x i - x j) ^ 2) (by simp))

theorem quadratic_nonneg (x : Fin n → ℝ) : 0 ≤ x ⬝ᵥ (G.laplacian *ᵥ x) := by
  simpa only [G.toWeightedGraph_laplacian] using G.toWeightedGraph.dirichlet_nonneg x

theorem laplacian_posSemidef : G.laplacian.PosSemidef := by
  simpa only [G.toWeightedGraph_laplacian] using G.toWeightedGraph.laplacian_posSemidef

theorem quadratic_zero_iff (x : Fin n → ℝ) :
    x ⬝ᵥ (G.laplacian *ᵥ x) = 0 ↔ G.ComponentConstant x := by
  rw [← G.toWeightedGraph_laplacian]
  exact (G.toWeightedGraph.dirichlet_eq_zero_iff x).trans (G.toWeightedGraph_constant_iff x)

theorem harmonic_iff (x : Fin n → ℝ) :
    G.laplacian *ᵥ x = 0 ↔ G.ComponentConstant x := by
  rw [← G.toWeightedGraph_laplacian]
  exact (G.toWeightedGraph.laplacian_mulVec_eq_zero_iff x).trans (G.toWeightedGraph_constant_iff x)

/-- The weighted and unweighted support Laplacians have the same kernel. -/
theorem nullity_eq_components :
    Module.finrank ℝ G.laplacian.toLin'.ker = Nat.card G.support.ConnectedComponent := by
  classical
  have hk : G.laplacian.toLin'.ker = (G.support.lapMatrix ℝ).toLin'.ker := by
    ext x
    simp only [LinearMap.mem_ker, toLin'_apply, G.harmonic_iff,
      SimpleGraph.lapMatrix_mulVec_eq_zero_iff_forall_reachable, ComponentConstant]
  rw [hk, ← SimpleGraph.card_connectedComponent_eq_finrank_ker_toLin'_lapMatrix,
    Nat.card_eq_fintype_card]

theorem nullity_one_iff_connected :
    Module.finrank ℝ G.laplacian.toLin'.ker = 1 ↔ G.support.Connected := by
  rw [G.nullity_eq_components, SimpleGraph.card_connectedComponent_eq_one_iff]

/-- Erasing an unordered pair drops both orientations of its weight. -/
def sever (e : Sym2 (Fin n)) : TrustGraph n where
  weight i j := if s(i, j) = e then 0 else G.weight i j
  symm i j := by rw [Sym2.eq_swap, G.symm i j]
  nonneg i j := by split <;> first | exact le_rfl | exact G.nonneg i j

theorem support_sever (e : Sym2 (Fin n)) :
    (G.sever e).support = G.support.deleteEdges {e} := by
  ext i j
  by_cases he : s(i, j) = e <;> simp [support, sever, SimpleGraph.deleteEdges_adj, he]

theorem nullity_ge_two_of_unreachable {u v : Fin n} (h : ¬ G.support.Reachable u v) :
    2 ≤ Module.finrank ℝ G.laplacian.toLin'.ker := by
  classical
  rw [G.nullity_eq_components, Nat.card_eq_fintype_card]
  exact Fintype.one_lt_card_iff.mpr ⟨_, _, fun he =>
    h (SimpleGraph.ConnectedComponent.exact (v := u) (w := v) he)⟩

theorem sever_bridge_nullity {u v : Fin n} (hb : G.support.IsBridge s(u, v)) :
    2 ≤ Module.finrank ℝ (G.sever s(u, v)).laplacian.toLin'.ker := by
  apply nullity_ge_two_of_unreachable (u := u) (v := v)
  rw [G.support_sever]
  exact SimpleGraph.isBridge_iff.mp hb

/-- Row normalization makes the weight matrix a DeGroot update. Positive
self-weights ensure that equality in row averaging includes the agent itself. -/
structure Averaging : Prop where
  row : ∀ i, G.degree i = 1
  self_pos : ∀ i, 0 < G.weight i i

def update (x : Fin n → ℝ) : Fin n → ℝ := G.weight *ᵥ x

def trajectory (x : Fin n → ℝ) : ℕ → Fin n → ℝ
  | 0 => x
  | t + 1 => G.update (trajectory x t)

theorem update_fixed_iff (P : G.Averaging) (x : Fin n → ℝ) :
    G.update x = x ↔ G.ComponentConstant x := by
  rw [← G.harmonic_iff]
  have h : G.laplacian *ᵥ x = x - G.update x := by
    ext i
    rw [laplacian, sub_mulVec, Pi.sub_apply, mulVec_diagonal, P.row, one_mul]
    rfl
  rw [h, sub_eq_zero, eq_comm]

theorem trajectory_fixed (P : G.Averaging) {x : Fin n → ℝ} (h : G.ComponentConstant x)
    (t : ℕ) : G.trajectory x t = x := by
  induction t with
  | zero => rfl
  | succ t ih => exact (congrArg G.update ih).trans ((G.update_fixed_iff P x).mpr h)

/-- A common scale strictly larger than every weighted degree. -/
def scale : ℝ := 1 + ∑ i, G.degree i

theorem degree_lt_scale (i : Fin n) : G.degree i < G.scale := by
  have h := single_le_sum (f := G.degree)
    (fun j _ => sum_nonneg fun k _ => G.nonneg j k) (mem_univ i)
  unfold scale
  linarith

theorem scale_pos : 0 < G.scale := by
  have h : 0 ≤ ∑ i, G.degree i := sum_nonneg fun i _ => sum_nonneg fun j _ => G.nonneg i j
  unfold scale
  linarith

/-- Rescale every edge equally and assign the remaining row mass to self-trust. -/
def lazyKernel : TrustGraph n where
  weight i j := G.weight i j / G.scale + if i = j then 1 - G.degree i / G.scale else 0
  symm i j := by
    by_cases h : i = j
    · subst j; rfl
    · simp [h, Ne.symm h, G.symm i j]
  nonneg i j := by
    apply add_nonneg (div_nonneg (G.nonneg i j) G.scale_pos.le)
    split
    · exact sub_nonneg.mpr ((div_lt_one G.scale_pos).mpr (G.degree_lt_scale i)).le
    · exact le_rfl

theorem lazyKernel_averaging : G.lazyKernel.Averaging where
  row i := by
    simp [degree, lazyKernel, sum_add_distrib, ← Finset.sum_div]
  self_pos i := by
    change 0 < G.weight i i / G.scale + (if i = i then 1 - G.degree i / G.scale else 0)
    simp only [↓reduceIte]
    exact add_pos_of_nonneg_of_pos (div_nonneg (G.nonneg i i) G.scale_pos.le)
      (sub_pos.mpr ((div_lt_one G.scale_pos).mpr (G.degree_lt_scale i)))

theorem support_lazyKernel : G.lazyKernel.support = G.support := by
  ext i j
  by_cases h : i = j
  · simp [support, h]
  · simp [support, lazyKernel, h, div_pos_iff_of_pos_right G.scale_pos]

/-- The stochastic update is one explicit time step of the Laplacian flow. -/
theorem lazyKernel_update (x : Fin n → ℝ) (i : Fin n) :
    G.lazyKernel.update x i = x i - (G.laplacian *ᵥ x) i / G.scale := by
  rw [laplacian, sub_mulVec, Pi.sub_apply, mulVec_diagonal]
  change (∑ j, (G.weight i j / G.scale +
    (if i = j then 1 - G.degree i / G.scale else 0)) * x j) = _
  simp only [add_mul, ite_mul, zero_mul, sum_add_distrib, sum_ite_eq, mem_univ, ↓reduceIte,
    div_mul_eq_mul_div, ← Finset.sum_div, mulVec, dotProduct]
  ring

/-- A vertex set that contains every positive-weight neighbor of each member. -/
def ClosedSet (s : Finset (Fin n)) : Prop :=
  ∀ i ∈ s, ∀ j, 0 < G.weight i j → j ∈ s

def component (a : Fin n) : Finset (Fin n) := by
  classical exact univ.filter (G.support.Reachable a)

@[simp] theorem mem_component {a i : Fin n} :
    i ∈ G.component a ↔ G.support.Reachable a i := by classical simp [component]

theorem component_closed (a : Fin n) : G.ClosedSet (G.component a) := by
  intro i hi j hp
  by_cases h : i = j
  · exact h ▸ hi
  · exact G.mem_component.mpr ((G.mem_component.mp hi).trans
      (show G.support.Adj i j from ⟨h, hp⟩).reachable)

private theorem sum_row_on {s : Finset (Fin n)} (hs : G.ClosedSet s) {i : Fin n}
    (hi : i ∈ s) (f : Fin n → ℝ) :
    ∑ j ∈ s, G.weight i j * f j = ∑ j, G.weight i j * f j := by
  apply sum_subset (subset_univ _)
  intro j _ hj
  have hz := le_antisymm (le_of_not_gt fun hp => hj (hs i hi j hp)) (G.nonneg i j)
  rw [hz, zero_mul]

theorem sum_update (P : G.Averaging) {s : Finset (Fin n)} (hs : G.ClosedSet s)
    (x : Fin n → ℝ) : ∑ i ∈ s, G.update x i = ∑ i ∈ s, x i := by
  calc
    _ = ∑ i ∈ s, ∑ j ∈ s, G.weight i j * x j :=
      sum_congr rfl fun _ hi => (G.sum_row_on hs hi x).symm
    _ = ∑ j ∈ s, ∑ i ∈ s, G.weight j i * x j := by
      rw [Finset.sum_comm]
      exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by rw [G.symm i j]
    _ = _ := by
      refine sum_congr rfl fun j hj => ?_
      rw [G.sum_row_on hs hj (fun _ => x j), ← Finset.sum_mul]
      change G.degree j * x j = x j
      rw [P.row, one_mul]

def mean (s : Finset (Fin n)) (x : Fin n → ℝ) : ℝ := (∑ i ∈ s, x i) / s.card

def spread (s : Finset (Fin n)) (x : Fin n → ℝ) (c : ℝ) : ℝ := ∑ i ∈ s, (x i - c) ^ 2

def variance (s : Finset (Fin n)) (x : Fin n → ℝ) : ℝ := spread s x (mean s x) / s.card

/-- Dispersion of the inputs to a single agent about its updated opinion. -/
def rowLoss (x : Fin n → ℝ) (i : Fin n) : ℝ :=
  ∑ j, G.weight i j * (x j - G.update x i) ^ 2

theorem rowLoss_nonneg (x : Fin n → ℝ) (i : Fin n) : 0 ≤ G.rowLoss x i :=
  sum_nonneg fun j _ => mul_nonneg (G.nonneg i j) (sq_nonneg _)

private theorem row_balance (P : G.Averaging) (x : Fin n → ℝ) (i : Fin n) (c : ℝ) :
    G.update (fun j => (x j - c) ^ 2) i =
      (G.update x i - c) ^ 2 + G.rowLoss x i := by
  let m := G.update x i
  have hmean : ∑ j, G.weight i j * (x j - m) = 0 := by
    simp only [mul_sub, sum_sub_distrib, ← Finset.sum_mul]
    change m - G.degree i * m = 0
    rw [P.row, one_mul, sub_self]
  have hsplit j : G.weight i j * (x j - c) ^ 2 =
      G.weight i j * (m - c) ^ 2 + G.weight i j * (x j - m) ^ 2 +
        (G.weight i j * (x j - m)) * (2 * (m - c)) := by ring
  change ∑ j, G.weight i j * (x j - c) ^ 2 = _
  simp only [hsplit, sum_add_distrib, ← Finset.sum_mul, hmean, zero_mul, add_zero]
  change G.degree i * (m - c) ^ 2 + G.rowLoss x i = _
  rw [P.row, one_mul]

/-- The exact loss of centered sum of squares on any closed set. -/
theorem spread_balance (P : G.Averaging) {s : Finset (Fin n)} (hs : G.ClosedSet s)
    (x : Fin n → ℝ) (c : ℝ) :
    spread s x c = spread s (G.update x) c + ∑ i ∈ s, G.rowLoss x i := by
  unfold spread
  rw [← G.sum_update P hs (fun j => (x j - c) ^ 2)]
  simp only [G.row_balance P, sum_add_distrib]

theorem variance_nonincreasing (P : G.Averaging) {s : Finset (Fin n)} (hs : G.ClosedSet s)
    (x : Fin n → ℝ) : variance s (G.update x) ≤ variance s x := by
  have hm : mean s (G.update x) = mean s x :=
    congrArg (fun z : ℝ => z / s.card) (G.sum_update P hs x)
  unfold variance
  rw [hm]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  linarith [G.spread_balance P hs x (mean s x), sum_nonneg (fun i (_ : i ∈ s) =>
    G.rowLoss_nonneg x i)]

private theorem equal_of_rowLoss_zero (P : G.Averaging) {x : Fin n → ℝ} {i j : Fin n}
    (hz : G.rowLoss x i = 0) (hp : 0 < G.weight i j) : x i = x j := by
  have h k (hk : 0 < G.weight i k) : x k = G.update x i := by
    have hterm := (sum_eq_zero_iff_of_nonneg (fun k _ =>
      mul_nonneg (G.nonneg i k) (sq_nonneg (x k - G.update x i)))).mp hz k (mem_univ k)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hterm).resolve_left hk.ne'))
  exact (h i (P.self_pos i)).trans (h j hp).symm

theorem variance_strict_on_component (P : G.Averaging) (x : Fin n → ℝ) (a : Fin n)
    (disagree : ∃ j ∈ G.component a, x a ≠ x j) :
    variance (G.component a) (G.update x) < variance (G.component a) x := by
  let s := G.component a
  have hs := G.component_closed a
  have ha : a ∈ s := G.mem_component.mpr SimpleGraph.Reachable.rfl
  have hpos : 0 < ∑ i ∈ s, G.rowLoss x i := by
    by_contra! hz
    have hall := (sum_eq_zero_iff_of_nonneg (fun i _ => G.rowLoss_nonneg x i)).mp
      (le_antisymm hz (sum_nonneg fun i _ => G.rowLoss_nonneg x i))
    obtain ⟨j, hj, hne⟩ := disagree
    apply hne
    obtain ⟨p⟩ := G.mem_component.mp hj
    suffices walkEq : ∀ {u v}, (q : G.support.Walk u v) → u ∈ s → x u = x v from walkEq p ha
    intro u v q
    induction q with
    | nil => exact fun _ => rfl
    | cons he _ ih =>
      exact fun hu => (G.equal_of_rowLoss_zero P (hall _ hu) he.2).trans (ih (hs _ hu _ he.2))
  have hm : mean s (G.update x) = mean s x :=
    congrArg (fun z : ℝ => z / s.card) (G.sum_update P hs x)
  change spread s (G.update x) (mean s (G.update x)) / _ < spread s x (mean s x) / _
  rw [hm]
  apply div_lt_div_of_pos_right _ (Nat.cast_pos.mpr (card_pos.mpr ⟨a, ha⟩))
  linarith [G.spread_balance P hs x (mean s x)]

theorem trajectory_mean (P : G.Averaging) {s : Finset (Fin n)} (hs : G.ClosedSet s)
    (x : Fin n → ℝ) (t : ℕ) : mean s (G.trajectory x t) = mean s x := by
  induction t with
  | zero => rfl
  | succ t ih => simpa only [trajectory, mean, G.sum_update P hs] using ih

/-- The total loss tends to zero since it is a successive difference of a
decreasing, bounded sequence of second moments. -/
private theorem totalLoss_tendsto (P : G.Averaging) (x : Fin n → ℝ) :
    Tendsto (fun t => ∑ i, G.rowLoss (G.trajectory x t) i) atTop (𝓝 0) := by
  let E := fun t => spread univ (G.trajectory x t) 0
  have hs : G.ClosedSet univ := fun _ _ _ _ => mem_univ _
  have hstep t : E t = E (t + 1) + ∑ i, G.rowLoss (G.trajectory x t) i :=
    G.spread_balance P hs (G.trajectory x t) 0
  have hanti : Antitone E := antitone_nat_of_succ_le fun t => by
    linarith [hstep t, sum_nonneg (fun i (_ : i ∈ univ) => G.rowLoss_nonneg (G.trajectory x t) i)]
  have hb : BddBelow (Set.range E) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨t, rfl⟩
    exact sum_nonneg fun i _ => sq_nonneg _
  have hlim := tendsto_atTop_ciInf hanti hb
  have hd : Tendsto (fun t => E t - E (t + 1)) atTop (𝓝 0) := by
    simpa only [sub_self, Function.comp_def] using hlim.sub (hlim.comp (tendsto_add_atTop_nat 1))
  exact hd.congr fun t => by linarith [hstep t]

private theorem residual_tendsto (P : G.Averaging) (x : Fin n → ℝ) {i j : Fin n}
    (hp : 0 < G.weight i j) :
    Tendsto (fun t => G.trajectory x t j - G.trajectory x (t + 1) i) atTop (𝓝 0) := by
  let d := fun t => G.trajectory x t j - G.trajectory x (t + 1) i
  have hbound t : G.weight i j * (d t) ^ 2 ≤ ∑ k, G.rowLoss (G.trajectory x t) k := by
    calc
      _ ≤ G.rowLoss (G.trajectory x t) i := single_le_sum (f := fun k =>
        G.weight i k * (G.trajectory x t k - G.update (G.trajectory x t) i) ^ 2)
        (fun k _ => mul_nonneg (G.nonneg i k) (sq_nonneg _)) (mem_univ j)
      _ ≤ _ := single_le_sum (f := G.rowLoss (G.trajectory x t))
        (fun k _ => G.rowLoss_nonneg _ k) (mem_univ i)
  have hsq : Tendsto (fun t => (d t) ^ 2) atTop (𝓝 0) := by
    apply squeeze_zero (fun t => sq_nonneg (d t)) (fun t =>
      (le_div_iff₀ hp).mpr (by simpa only [mul_comm (d t ^ 2)] using hbound t))
    simpa using (G.totalLoss_tendsto P x).div_const (G.weight i j)
  apply tendsto_iff_dist_tendsto_zero.mpr
  simpa only [Function.comp_def, Real.sqrt_sq_eq_abs, Real.sqrt_zero, Real.dist_eq, sub_zero, d]
    using (Real.continuous_sqrt.tendsto 0).comp hsq

theorem disagreement_tendsto (P : G.Averaging) (x : Fin n → ℝ) {i j : Fin n}
    (h : G.support.Reachable i j) :
    Tendsto (fun t => G.trajectory x t i - G.trajectory x t j) atTop (𝓝 0) := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => simp
  | @cons u v w he _ ih =>
    have hedge := (G.residual_tendsto P x (P.self_pos u)).sub (G.residual_tendsto P x he.2)
    simpa only [sub_sub_sub_cancel_right, sub_zero, sub_add_sub_cancel, add_zero] using hedge.add ih

/-- Each vertex converges to the initial arithmetic mean in its own component. -/
theorem trajectory_tendsto_component_mean (P : G.Averaging) (x : Fin n → ℝ) (a : Fin n) :
    Tendsto (fun t => G.trajectory x t a) atTop (𝓝 (mean (G.component a) x)) := by
  let s := G.component a
  have hcard : (s.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (card_ne_zero.mpr
    ⟨a, G.mem_component.mpr SimpleGraph.Reachable.rfl⟩)
  have hsum : Tendsto (fun t => ∑ j ∈ s, (G.trajectory x t a - G.trajectory x t j))
      atTop (𝓝 0) := by
    simpa using tendsto_finsetSum s (fun j hj => G.disagreement_tendsto P x (G.mem_component.mp hj))
  have hlim : Tendsto (fun t => (∑ j ∈ s, (G.trajectory x t a - G.trajectory x t j)) / s.card)
      atTop (𝓝 0) := by simpa using hsum.div_const (s.card : ℝ)
  apply tendsto_sub_nhds_zero_iff.mp
  apply hlim.congr
  intro t
  rw [← G.trajectory_mean P (G.component_closed a) x t]
  simp only [mean, sum_sub_distrib, sum_const, nsmul_eq_mul, s]
  field_simp [s, hcard]

/-- A two-valued fixed point after cutting a bridge. The whole component
containing the first endpoint keeps opinion one, the other components keep zero. -/
theorem sever_bridge_polarization {u v : Fin n} (hb : G.support.IsBridge s(u, v)) :
    ∃ x : Fin n → ℝ, x u = 1 ∧ x v = 0 ∧
      ∀ t, (G.sever s(u, v)).lazyKernel.trajectory x t = x := by
  classical
  let H := G.sever s(u, v)
  have huv : ¬ H.support.Reachable u v := by
    change ¬ (G.sever _).support.Reachable u v
    rw [G.support_sever]
    exact SimpleGraph.isBridge_iff.mp hb
  let x := fun j => if H.support.Reachable u j then (1 : ℝ) else 0
  refine ⟨x, by simp [x], by simp [x, huv], ?_⟩
  apply H.lazyKernel.trajectory_fixed H.lazyKernel_averaging
  intro i j hij
  rw [H.support_lazyKernel] at hij
  have he : H.support.Reachable u i ↔ H.support.Reachable u j :=
    ⟨fun hi => hi.trans hij, fun hj => hj.trans hij.symm⟩
  simp only [x, he]

end TrustGraph

namespace Examples

open TrustGraph

/-- Each member of this two-agent network copies the other's previous opinion. -/
def swapNetwork : TrustGraph 2 where
  weight i j := if i = j then 0 else 1
  symm i j := by simp [eq_comm]
  nonneg i j := by split <;> norm_num

theorem swap_connected : swapNetwork.support.Connected := by
  apply SimpleGraph.Connected.mk
  intro i j
  by_cases h : i = j
  · exact h ▸ SimpleGraph.Reachable.rfl
  · exact (show swapNetwork.support.Adj i j from ⟨h, by simp [swapNetwork, h]⟩).reachable

theorem swap_stochastic (i : Fin 2) : swapNetwork.degree i = 1 := by
  fin_cases i <;> norm_num [degree, swapNetwork, Fin.sum_univ_two]

/-- The connected stochastic swap has a nonconstant orbit of period two and
strictly positive variance that survives its first update. -/
theorem swap_counterexample :
    let x : Fin 2 → ℝ := ![0, 1]
    swapNetwork.update x ≠ x ∧ swapNetwork.trajectory x 2 = x ∧
      variance univ x = 1 / 4 ∧ variance univ (swapNetwork.update x) = 1 / 4 := by
  dsimp only
  have applySwap (y : Fin 2 → ℝ) : swapNetwork.update y = ![y 1, y 0] := by
    ext i
    fin_cases i <;> simp [update, mulVec, dotProduct, Fin.sum_univ_two, swapNetwork]
  simp [trajectory, applySwap, variance, spread, mean, Fin.sum_univ_two, funext_iff]
  norm_num

/-- Unit trust on the three successive links of a four-agent path. -/
def chain : TrustGraph 4 where
  weight := (SimpleGraph.pathGraph 4).adjMatrix ℝ
  symm i j := ((SimpleGraph.pathGraph 4).isSymm_adjMatrix (α := ℝ)).apply j i
  nonneg i j := by simp [SimpleGraph.adjMatrix_apply]; split <;> norm_num

theorem chain_support : chain.support = SimpleGraph.pathGraph 4 := by
  ext i j
  change (i ≠ j ∧ 0 < (SimpleGraph.pathGraph 4).adjMatrix ℝ i j) ↔ _
  by_cases h : (SimpleGraph.pathGraph 4).Adj i j
  · simp [SimpleGraph.adjMatrix_apply, h, h.ne]
  · simp [SimpleGraph.adjMatrix_apply, h]

theorem middle_is_bridge : chain.support.IsBridge s(1, 2) := by
  rw [chain_support]
  apply (SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp (SimpleGraph.isAcyclic_pathGraph 4))
  decide

theorem chain_fragmentation :
    chain.support.Connected ∧
    2 ≤ Module.finrank ℝ (chain.sever s(1, 2)).laplacian.toLin'.ker ∧
    ∃ x : Fin 4 → ℝ, x 1 = 1 ∧ x 2 = 0 ∧
      ∀ t, (chain.sever s(1, 2)).lazyKernel.trajectory x t = x :=
  ⟨chain_support ▸ SimpleGraph.connected_pathGraph_add_one 3,
    chain.sever_bridge_nullity middle_is_bridge, chain.sever_bridge_polarization middle_is_bridge⟩

/-- Both surviving pairs keep their internal links. Their opinions differ by
one forever, and the variance of the four opinions stays at one quarter. -/
theorem two_camps (t : ℕ) :
    let H := (chain.sever s(1, 2)).lazyKernel
    let x : Fin 4 → ℝ := ![1, 1, 0, 0]
    H.support.Adj 0 1 ∧ H.support.Adj 2 3 ∧
      H.trajectory x t = x ∧ variance univ (H.trajectory x t) = 1 / 4 := by
  let H := chain.sever s(1, 2)
  let x : Fin 4 → ℝ := ![1, 1, 0, 0]
  have hgraph : H.lazyKernel.support = (SimpleGraph.pathGraph 4).deleteEdges {s(1, 2)} := by
    rw [H.support_lazyKernel]
    exact (chain.support_sever _).trans (congrArg (fun g : SimpleGraph (Fin 4) =>
      g.deleteEdges {s(1, 2)}) chain_support)
  have fixed : H.lazyKernel.trajectory x t = x := by
    apply H.lazyKernel.trajectory_fixed H.lazyKernel_averaging
    change ∀ i j, H.lazyKernel.support.Reachable i j → x i = x j
    rw [H.support_lazyKernel]
    apply (H.componentConstant_iff x).mpr
    intro i j
    fin_cases i <;> fin_cases j <;>
      norm_num [H, x, sever, chain, SimpleGraph.adjMatrix_apply, SimpleGraph.pathGraph_adj,
        Sym2.eq_iff]
  change H.lazyKernel.support.Adj 0 1 ∧ H.lazyKernel.support.Adj 2 3 ∧
    H.lazyKernel.trajectory x t = x ∧ variance univ (H.lazyKernel.trajectory x t) = _
  rw [fixed, hgraph]
  norm_num [SimpleGraph.deleteEdges_adj, SimpleGraph.pathGraph_adj, Sym2.eq_iff,
    variance, spread, mean, x, Fin.sum_univ_succ]

end Examples

end

end DDF.DeepReality.GraphLaplaciansAndTrustNetworks
