module

public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Order.ConditionallyCompleteLattice.Finset
public import Mathlib.Order.SaddlePoint
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Saddle values and the cost of individual floors

The decision maker maximizes surplus. A nonnegative multiplier prices the slack
`benefit - floor`, so its negative is the sensitivity to a higher floor.
The value is a real supremum. Every bound on a perturbed value carries a
feasibility witness, and a saddle certificate supplies the requisite upper bound.
-/

@[expose] public section

namespace DDF.DeepReality.ConvexOptimizationAndDuality

open Set Filter
open scoped BigOperators Topology

noncomputable section

section Minimax

variable {X Y A : Type*}

/-- Every cell lies between its row infimum and column supremum. -/
theorem weak_minimax_cell [CompleteLattice A] (L : X → Y → A) (x : X) (y : Y) :
    (⨅ v, L x v) ≤ ⨆ u, L u y :=
  (iInf_le (L x) y).trans (le_iSup (fun u ↦ L u y) x)

theorem weak_minimax [CompleteLattice A] (L : X → Y → A) :
    (⨆ x, ⨅ y, L x y) ≤ ⨅ y, ⨆ x, L x y :=
  iSup_le fun x ↦ le_iInf fun y ↦ weak_minimax_cell L x y

/-- For real payoffs, finite nonempty menus give ordinary real extrema. -/
theorem finite_weak_minimax [Finite X] [Finite Y] [Nonempty X] [Nonempty Y]
    (L : X → Y → ℝ) : (⨆ x, ⨅ y, L x y) ≤ ⨅ y, ⨆ x, L x y := by
  refine ciSup_le fun x ↦ le_ciInf fun y ↦ ?_
  exact (ciInf_le (finite_range (L x)).bddBelow y).trans
    (le_ciSup (finite_range (fun u ↦ L u y)).bddAbove x)

/-- At a saddle both orders of play have the same attained value.
The minimizing variable is the first argument of Mathlib's saddle predicate. -/
theorem saddle_values [CompleteLattice A] (L : X → Y → A) {x : X} {y : Y}
    (h : IsSaddlePointOn univ univ (fun v u ↦ L u v) y x) :
    (⨆ u, ⨅ v, L u v) = L x y ∧ (⨅ v, ⨆ u, L u v) = L x y := by
  have row : L x y ≤ ⨆ u, ⨅ v, L u v :=
    le_iSup_of_le x (le_iInf fun v ↦ h v trivial x trivial)
  have col : (⨅ v, ⨆ u, L u v) ≤ L x y :=
    iInf_le_of_le y (iSup_le fun u ↦ h y trivial u trivial)
  exact ⟨((weak_minimax L).trans col).antisymm row,
    col.antisymm (row.trans (weak_minimax L))⟩

/-- Matching bits has a strict pure minimax gap. -/
theorem matching_bits_gap :
    let L (x y : Bool) : Prop := x = y
    (⨆ x, ⨅ y, L x y) < ⨅ y, ⨆ x, L x y := by
  simp [iSup_bool_eq, iInf_bool_eq]
  exact bot_lt_top

end Minimax

section ScalarConstraint

variable {X : Type*} {S : Set X} {f g : X → ℝ} {x : X} {p : ℝ}

/-- The sign convention is maximization with feasibility written as `0 ≤ g x`. -/
def scalarLagrangian (f g : X → ℝ) (p : ℝ) (x : X) : ℝ := f x + p * g x

/-- Testing the price at zero and at one unit above the saddle price recovers
complementary slackness and feasibility, even on a nonconvex decision set. -/
theorem scalar_saddle_iff (hx : x ∈ S) (hp : 0 ≤ p) :
    IsSaddlePointOn (Ici 0) S (scalarLagrangian f g) p x ↔
      0 ≤ g x ∧ p * g x = 0 ∧
        ∀ z ∈ S, scalarLagrangian f g p z ≤ scalarLagrangian f g p x := by
  constructor
  · intro h
    have up := h (p + 1) (by change 0 ≤ p + 1; linarith) x hx
    have zero := h 0 le_rfl x hx
    unfold scalarLagrangian at up zero
    have hg : 0 ≤ g x := by linarith only [up]
    refine ⟨hg, le_antisymm ?_ (mul_nonneg hp hg), h p hp⟩
    linarith only [zero]
  · rintro ⟨hg, hslack, hmax⟩ q hq z hz
    refine (hmax z hz).trans ?_
    simpa [scalarLagrangian, hslack] using
      (le_add_of_nonneg_right (a := f x) (mul_nonneg (show 0 ≤ q from hq) hg))

/-- The saddle decision attains the largest feasible objective. -/
theorem scalar_saddle_global_optimum (hx : x ∈ S) (hp : 0 ≤ p)
    (h : IsSaddlePointOn (Ici 0) S (scalarLagrangian f g) p x) :
    IsGreatest (f '' {z | z ∈ S ∧ 0 ≤ g z}) (f x) := by
  obtain ⟨hg, hslack, hmax⟩ := (scalar_saddle_iff hx hp).mp h
  refine ⟨⟨x, ⟨hx, hg⟩, rfl⟩, ?_⟩
  rintro _ ⟨z, ⟨hz, hgz⟩, rfl⟩
  calc
    f z ≤ scalarLagrangian f g p z := le_add_of_nonneg_right (mul_nonneg hp hgz)
    _ ≤ scalarLagrangian f g p x := hmax z hz
    _ = f x := by simp [scalarLagrangian, hslack]

end ScalarConstraint

/-- The carrier encodes the physical decision set independently of the ethical
floors. Every individual has a separate benefit coordinate. -/
structure FloorProgram (X ι : Type*) where
  carrier : Set X
  surplus : X → ℝ
  benefit : X → ι → ℝ

namespace FloorProgram

variable {X ι : Type*} (P : FloorProgram X ι)

def feasible (r : ι → ℝ) : Set X := {x | x ∈ P.carrier ∧ r ≤ P.benefit x}

def value (r : ι → ℝ) : ℝ := sSup (P.surplus '' P.feasible r)

/-- Tightening floors removes choices in the pointwise order. -/
theorem feasible_antitone : Antitone P.feasible :=
  fun _ _ hrs _ hx ↦ ⟨hx.1, hrs.trans hx.2⟩

section Convexity

variable [AddCommMonoid X] [Module ℝ X]

/-- Mixing feasible plans delivers at least the same mixture of their floors. -/
theorem mix_feasible (hS : Convex ℝ P.carrier)
    (hb : ∀ i, ConcaveOn ℝ P.carrier (fun x ↦ P.benefit x i))
    {r s : ι → ℝ} {x y : X} (hx : x ∈ P.feasible r) (hy : y ∈ P.feasible s)
    {a b : ℝ} (ha : 0 ≤ a) (hb' : 0 ≤ b) (hab : a + b = 1) :
    a • x + b • y ∈ P.feasible (a • r + b • s) := by
  refine ⟨hS hx.1 hy.1 ha hb' hab, fun i ↦ ?_⟩
  exact (add_le_add (mul_le_mul_of_nonneg_left (hx.2 i) ha)
    (mul_le_mul_of_nonneg_left (hy.2 i) hb')).trans ((hb i).2 hx.1 hy.1 ha hb' hab)

/-- On a convex family of floors with attained optima, concave benefits and
concave surplus make the optimal surplus concave in the floor vector. -/
theorem concaveOn_value {R : Set (ι → ℝ)} (hR : Convex ℝ R)
    (hf : ConcaveOn ℝ P.carrier P.surplus)
    (hb : ∀ i, ConcaveOn ℝ P.carrier (fun x ↦ P.benefit x i))
    (hmax : ∀ r ∈ R, ∃ x ∈ P.feasible r,
      IsGreatest (P.surplus '' P.feasible r) (P.surplus x)) :
    ConcaveOn ℝ R P.value := by
  refine ⟨hR, ?_⟩
  intro r hr s hs a b ha hb' hab
  obtain ⟨x, hx, hopt⟩ := hmax r hr
  obtain ⟨y, hy, hopt'⟩ := hmax s hs
  obtain ⟨z, _, hmix⟩ := hmax _ (hR hr hs ha hb' hab)
  rw [value, value, value, hopt.csSup_eq, hopt'.csSup_eq, hmix.csSup_eq]
  exact (hf.2 hx.1 hy.1 ha hb' hab).trans
    (hmix.2 ⟨_, P.mix_feasible hf.1 hb hx hy ha hb' hab, rfl⟩)

end Convexity

/-- Adjust only the named individual's floor by the signed increment `t`. -/
def shift [DecidableEq ι] (r : ι → ℝ) (i : ι) (t : ℝ) : ι → ℝ :=
  fun j ↦ r j + if i = j then t else 0

@[simp] theorem shift_zero [DecidableEq ι] (r : ι → ℝ) (i : ι) : shift r i 0 = r := by
  funext j
  simp [shift]

variable [Fintype ι]

/-- The signed total at the specified individual prices. -/
def priceTotal (p d : ι → ℝ) : ℝ := ∑ i, p i * d i

def lagrangian (r p : ι → ℝ) (x : X) : ℝ :=
  P.surplus x + priceTotal p (P.benefit x - r)

theorem surplus_le_lagrangian {r p : ι → ℝ} {x : X}
    (hx : x ∈ P.feasible r) (hp : 0 ≤ p) : P.surplus x ≤ P.lagrangian r p x :=
  le_add_of_nonneg_right (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hp i) (sub_nonneg.2 (hx.2 i)))

/-- Each real dual bound covers the entire physical carrier at some admissible
price. This formulation also handles prices with unbounded priced surplus. -/
def dualBounds (r : ι → ℝ) : Set ℝ :=
  {b | ∃ p : ι → ℝ, 0 ≤ p ∧ ∀ z ∈ P.carrier, P.lagrangian r p z ≤ b}

theorem weak_duality {r : ι → ℝ} (hr : (P.feasible r).Nonempty)
    {b : ℝ} (hb : b ∈ P.dualBounds r) : P.value r ≤ b := by
  obtain ⟨p, hp, hb⟩ := hb
  apply csSup_le (hr.image P.surplus)
  rintro _ ⟨z, hz, rfl⟩
  exact (P.surplus_le_lagrangian hz hp).trans (hb z hz.1)

/-- The floor enters the Lagrangian affinely at a fixed price. -/
theorem lagrangian_shift (r s p : ι → ℝ) (x : X) :
    P.lagrangian s p x = P.lagrangian r p x - priceTotal p (s - r) := by
  simp only [lagrangian, priceTotal, Pi.sub_apply, mul_sub,
    Finset.sum_sub_distrib]
  ring

/-- Primal feasibility, dual feasibility, individual complementary slackness,
and a global maximizer of the priced objective on the physical carrier. -/
structure Certificate (r p : ι → ℝ) (x : X) : Prop where
  primal : x ∈ P.feasible r
  nonneg : 0 ≤ p
  slack : ∀ i, p i * (P.benefit x i - r i) = 0
  maximizes : ∀ z ∈ P.carrier, P.lagrangian r p z ≤ P.lagrangian r p x

namespace Certificate

variable {P} {r s p q : ι → ℝ} {x y : X} (h : P.Certificate r p x)

include h

theorem tight : P.lagrangian r p x = P.surplus x := by
  simp [lagrangian, priceTotal, h.slack, Pi.sub_apply]

theorem saddle : IsSaddlePointOn (Ici 0) P.carrier (P.lagrangian r) p x := by
  intro v hv z hz
  exact (h.maximizes z hz).trans (h.tight.le.trans (P.surplus_le_lagrangian h.primal hv))

theorem greatest : IsGreatest (P.surplus '' P.feasible r) (P.surplus x) := by
  refine ⟨⟨x, h.primal, rfl⟩, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  exact (P.surplus_le_lagrangian hz h.nonneg).trans ((h.maximizes z hz.1).trans h.tight.le)

theorem value_eq : P.value r = P.surplus x := h.greatest.csSup_eq

theorem least_dual_bound : IsLeast (P.dualBounds r) (P.surplus x) := by
  refine ⟨⟨p, h.nonneg, fun z hz ↦ (h.maximizes z hz).trans h.tight.le⟩, ?_⟩
  intro b hb
  rw [← h.value_eq]
  exact P.weak_duality ⟨x, h.primal⟩ hb

/-- The optimal surplus equals the infimum of all dual upper bounds, and
the certificate's price realizes the least such bound. -/
theorem strong_duality : P.value r = sInf (P.dualBounds r) :=
  h.value_eq.trans h.least_dual_bound.csInf_eq.symm

/-- The old multiplier gives a global supporting bound, including for new
floors at which the supremum is approached without being attained. -/
theorem value_le_support (hs : (P.feasible s).Nonempty) :
    P.value s ≤ P.value r - priceTotal p (s - r) := by
  rw [h.value_eq]
  apply csSup_le (hs.image P.surplus)
  rintro _ ⟨z, hz, rfl⟩
  calc
    P.surplus z ≤ P.lagrangian s p z := P.surplus_le_lagrangian hz h.nonneg
    _ = P.lagrangian r p z - priceTotal p (s - r) := P.lagrangian_shift ..
    _ ≤ P.surplus x - priceTotal p (s - r) := sub_le_sub_right
      ((h.maximizes z hz.1).trans h.tight.le) _

/-- The endpoint prices bracket the finite loss for an arbitrary vector change. -/
theorem loss_bounds (k : P.Certificate s q y) :
    priceTotal p (s - r) ≤ P.value r - P.value s ∧
      P.value r - P.value s ≤ priceTotal q (s - r) := by
  have old := h.value_le_support ⟨y, k.primal⟩
  have new := k.value_le_support ⟨x, h.primal⟩
  have flip : priceTotal q (r - s) = -priceTotal q (s - r) := by
    simp only [priceTotal, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
    ring
  rw [flip] at new
  constructor <;> linarith only [old, new]

end Certificate

theorem priceTotal_shift [DecidableEq ι] (p r : ι → ℝ) (i : ι) (t : ℝ) :
    priceTotal p (shift r i t - r) = p i * t := by
  simp [priceTotal, shift, mul_ite]

theorem lagrangian_price_shift [DecidableEq ι] (r p : ι → ℝ) (x : X) (i : ι) (t : ℝ) :
    P.lagrangian r (shift p i t) x = P.lagrangian r p x + t * (P.benefit x i - r i) := by
  simp [lagrangian, priceTotal, shift, add_mul, ite_mul, Finset.sum_add_distrib, add_assoc]

/-- Varying one price at a time recovers every individual's feasibility and
slackness from the saddle inequalities alone. -/
theorem certificate_iff_saddle {r p : ι → ℝ} {x : X} (hx : x ∈ P.carrier) (hp : 0 ≤ p) :
    P.Certificate r p x ↔ IsSaddlePointOn (Ici 0) P.carrier (P.lagrangian r) p x := by
  classical
  refine ⟨Certificate.saddle, fun h ↦ ?_⟩
  have test (i : ι) (t : ℝ) (ht : 0 ≤ p i + t) : 0 ≤ t * (P.benefit x i - r i) := by
    have hprice : 0 ≤ shift p i t := by
      intro j
      by_cases hij : i = j
      · subst j
        simpa [shift] using ht
      · simpa [shift, hij] using hp j
    have hstep := h (shift p i t) hprice x hx
    rw [P.lagrangian_price_shift] at hstep
    exact (le_add_iff_nonneg_right _).mp hstep
  have hfloor (i : ι) : r i ≤ P.benefit x i := by
    simpa using test i 1 (add_nonneg (hp i) zero_le_one)
  refine ⟨⟨hx, hfloor⟩, hp, fun i ↦ ?_, h p hp⟩
  have hzero := test i (-(p i)) (by simp)
  exact le_antisymm (by simpa using hzero) (mul_nonneg (hp i) (sub_nonneg.2 (hfloor i)))

namespace Certificate

variable [DecidableEq ι] {P} {r p q : ι → ℝ} {x y : X} (h : P.Certificate r p x)

include h

/-- Only the affected coordinate's endpoint prices enter the loss bounds. -/
theorem individual_loss_bounds (i : ι) (t : ℝ) (k : P.Certificate (shift r i t) q y) :
    p i * t ≤ P.value r - P.value (shift r i t) ∧
      P.value r - P.value (shift r i t) ≤ q i * t := by
  simpa only [priceTotal_shift] using h.loss_bounds k

/-- An unchanged supporting price on this individual gives the exact finite
loss. Other individual prices and the maximizing plan can change. -/
theorem exact_individual_loss (i : ι) (t : ℝ) (k : P.Certificate (shift r i t) q y)
    (hi : p i = q i) : P.value r - P.value (shift r i t) = p i * t := by
  obtain ⟨lo, hi'⟩ := h.individual_loss_bounds i t k
  rw [← hi] at hi'
  exact hi'.antisymm lo

/-- At a differentiable interior floor the marginal loss is exactly its
nonnegative multiplier. Only nearby feasible perturbations are needed. -/
theorem marginal_price (i : ι) {v : ℝ}
    (hne : ∀ᶠ t in 𝓝 (0 : ℝ), (P.feasible (shift r i t)).Nonempty)
    (hd : HasDerivAt (fun t ↦ P.value (shift r i t)) v 0) : v = -(p i) := by
  have hm : IsLocalMax (fun t ↦ P.value (shift r i t) + p i * t) 0 := by
    filter_upwards [hne] with t ht
    have bound := h.value_le_support ht
    rw [priceTotal_shift] at bound
    simpa only [shift_zero, mul_zero, add_zero] using (le_sub_iff_add_le.mp bound)
  have hz := hm.hasDerivAt_eq_zero (hd.add (hasDerivAt_const_mul (p i)))
  linarith only [hz]

end Certificate

section Examples

/-- Delivering vector `x` at heterogeneous unit costs leaves the residual
budget as surplus. The floor vector itself is an explicit optimal allocation. -/
def linearAllocation (budget : ℝ) (cost : ι → ℝ) : FloorProgram (ι → ℝ) ι where
  carrier := univ
  surplus x := budget - priceTotal cost x
  benefit x := x

theorem linear_certificate (budget : ℝ) {cost : ι → ℝ} (hc : 0 ≤ cost) (r : ι → ℝ) :
    (linearAllocation budget cost).Certificate r cost r := by
  refine ⟨⟨trivial, le_rfl⟩, hc, fun i ↦ by simp [linearAllocation], ?_⟩
  intro z _
  simp only [lagrangian, linearAllocation, priceTotal, Pi.sub_apply,
    mul_sub, Finset.sum_sub_distrib]
  linarith

/-- Any finite tightening in the linear allocation model has an exact bill. -/
theorem linear_floor_price [DecidableEq ι] (budget : ℝ) {cost : ι → ℝ} (hc : 0 ≤ cost)
    (r : ι → ℝ) (i : ι) (t : ℝ) :
    (linearAllocation budget cost).value r -
      (linearAllocation budget cost).value (shift r i t) = cost i * t :=
  (linear_certificate budget hc r).exact_individual_loss i t
    (linear_certificate budget hc (shift r i t)) rfl

/-- Swapping two deliveries preserves the pooled amount and violates one
individual floor. -/
theorem pooled_delivery_countermodel :
    let r : Fin 2 → ℝ := ![1, 0]
    let x : Fin 2 → ℝ := ![0, 1]
    (∑ i, x i) = (∑ i, r i) ∧ x ∉ (linearAllocation 2 (fun _ ↦ 1)).feasible r := by
  dsimp only
  constructor
  · norm_num [Fin.sum_univ_succ]
  · intro hx
    have h := hx.2 0
    norm_num [linearAllocation] at h

/-- A strictly curved objective with one individual and unrestricted delivery. -/
def quadraticAllocation : FloorProgram ℝ Unit where
  carrier := univ
  surplus x := -(x ^ 2)
  benefit x _ := x

theorem quadratic_certificate {r : ℝ} (hr : 0 ≤ r) :
    quadraticAllocation.Certificate (fun _ ↦ r) (fun _ ↦ 2 * r) r := by
  refine ⟨⟨trivial, fun _ ↦ le_rfl⟩, fun _ ↦ by dsimp; linarith, ?_, ?_⟩
  · intro i
    simp [quadraticAllocation]
  · intro z _
    simp [lagrangian, priceTotal, quadraticAllocation]
    nlinarith only [sq_nonneg (z - r)]

/-- From a nonnegative floor, tightening by `t > 0` costs the old price
times `t` plus exactly `t²`. Both endpoint decisions have saddle certificates. -/
theorem quadratic_finite_loss {r t : ℝ} (hr : 0 ≤ r) (ht : 0 < t) :
    let loss := quadraticAllocation.value (fun _ ↦ r) - quadraticAllocation.value (fun _ ↦ r + t)
    loss = (2 * r) * t + t ^ 2 ∧ (2 * r) * t < loss := by
  dsimp only
  rw [(quadratic_certificate hr).value_eq, (quadratic_certificate (add_nonneg hr ht.le)).value_eq]
  change -(r ^ 2) - -((r + t) ^ 2) = _ ∧ _ < -(r ^ 2) - -((r + t) ^ 2)
  constructor
  · ring
  · nlinarith only [sq_pos_of_pos ht]

end Examples

end FloorProgram

end

end DDF.DeepReality.ConvexOptimizationAndDuality
