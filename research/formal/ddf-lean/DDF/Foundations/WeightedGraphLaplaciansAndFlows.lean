import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Matrix.Block
import Mathlib.Data.Matrix.Diagonal
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue

/-!
# Weighted graph Laplacians, Dirichlet-to-Neumann maps, and dissipative flows

This module provides four foundational tools shared across network dynamics,
boundary inversion, mechanical dissipation, and double-well barrier crossing:

1. **Weighted graph Laplacians and pair-potential derivatives**: undirected
   loopless nonnegative weighted graphs, their symmetric positive semidefinite
   Laplacian matrices, the Dirichlet quadratic form identity and kernel
   characterization, and the exact edge-pairing chain rule for smooth
   odd-derivative pair potentials.
2. **Block Schur-complement Dirichlet-to-Neumann (DtN) operators**: block
   decomposition of a graph Laplacian over boundary and interior nodes
   `B ⊕ I`, the Schur-complement DtN map `L_BB - L_BI * L_II⁻¹ * L_IB`,
   reciprocity (symmetry), unique harmonic interior extension, boundary flux
   and Dirichlet energy identities, Kirchhoff conservation, and empty-interior
   reduction.
3. **Continuous dissipative Lyapunov flows and Gronwall decay**: global
   monotonicity, strict descent on convex domains, conservation under zero
   dissipation, damped second-order mechanical energy balance, and exponential
   Gronwall decay bounds.
4. **One-dimensional barrier crossing**: intermediate-value barrier attainment
   for continuous paths, necessary energy-budget bounds for crossing a saddle,
   and subthreshold basin confinement.
-/

namespace DDF.Foundations.WeightedGraphLaplaciansAndFlows

open Finset Set
open scoped BigOperators Matrix

noncomputable section

/-! ## Section 1: Weighted Graph Laplacian, Dirichlet Quadratic Form, and Pair-Potential Derivatives -/

/-- A finite undirected loopless graph with symmetric nonnegative real edge weights. -/
structure WeightedGraph (V : Type*) [Fintype V] [DecidableEq V] where
  w : V → V → ℝ
  nonneg : ∀ i j, 0 ≤ w i j
  symm : ∀ i j, w i j = w j i
  loopless : ∀ i, w i i = 0

/-- Edge-pairing chain rule for any symmetric coupling matrix `K` and smooth pair potential `ψ`
whose derivative `ψ'` is odd (`ψ' (-u) = -ψ' u`). -/
theorem hasDerivAt_pairPotential_sum_of_symm {V : Type*} [Fintype V]
    {K : V → V → ℝ} (hK : ∀ i j, K i j = K j i)
    {φ : ℝ → V → ℝ} {ω : V → ℝ} {t : ℝ}
    (hφ : ∀ i, HasDerivAt (fun s => φ s i) (ω i) t)
    {ψ ψ' : ℝ → ℝ} (hψ : ∀ u, HasDerivAt ψ (ψ' u) u) (hψ'_odd : ∀ u, ψ' (-u) = -ψ' u) :
    HasDerivAt (fun s => (1 / 2 : ℝ) * ∑ i, ∑ j, K i j * ψ (φ s i - φ s j))
      (∑ i, (∑ j, K i j * ψ' (φ t i - φ t j)) * ω i) t := by
  have hterm : ∀ i j : V,
      HasDerivAt (fun s => K i j * ψ (φ s i - φ s j))
        (K i j * (ψ' (φ t i - φ t j) * (ω i - ω j))) t := by
    intro i j
    have hdiff : HasDerivAt (fun s => φ s i - φ s j) (ω i - ω j) t :=
      (hφ i).fun_sub (hφ j)
    exact ((hψ (φ t i - φ t j)).comp t hdiff).const_mul (K i j)
  have hinner : ∀ i : V,
      HasDerivAt (fun s => ∑ j, K i j * ψ (φ s i - φ s j))
        (∑ j, K i j * (ψ' (φ t i - φ t j) * (ω i - ω j))) t :=
    fun i => HasDerivAt.fun_sum fun j _ => hterm i j
  have houter :
      HasDerivAt (fun s => ∑ i, ∑ j, K i j * ψ (φ s i - φ s j))
        (∑ i, ∑ j, K i j * (ψ' (φ t i - φ t j) * (ω i - ω j))) t :=
    HasDerivAt.fun_sum fun i _ => hinner i
  apply (houter.const_mul (1 / 2 : ℝ)).congr_deriv
  have hsplit :
      ∑ i, ∑ j, K i j * (ψ' (φ t i - φ t j) * (ω i - ω j)) =
        (∑ i, ∑ j, K i j * ψ' (φ t i - φ t j) * ω i) -
          ∑ i, ∑ j, K i j * ψ' (φ t i - φ t j) * ω j := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have hswap :
      ∑ i, ∑ j, K i j * ψ' (φ t i - φ t j) * ω j =
        -(∑ i, ∑ j, K i j * ψ' (φ t i - φ t j) * ω i) := by
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hodd : ψ' (φ t j - φ t i) = -ψ' (φ t i - φ t j) := by
      rw [← neg_sub (φ t i) (φ t j), hψ'_odd]
    rw [hK j i, hodd]
    ring
  have hfactor :
      ∑ i, ∑ j, K i j * ψ' (φ t i - φ t j) * ω i =
        ∑ i, (∑ j, K i j * ψ' (φ t i - φ t j)) * ω i := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul]
  rw [hsplit, hswap, hfactor]
  ring

namespace WeightedGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Construct a loopless `WeightedGraph` from any symmetric nonnegative weight function
by clearing self-loop diagonal entries. -/
def ofSymmetricNonneg (w : V → V → ℝ) (hnn : ∀ i j, 0 ≤ w i j)
    (hsymm : ∀ i j, w i j = w j i) : WeightedGraph V where
  w i j := if i = j then 0 else w i j
  nonneg i j := by
    by_cases h : i = j
    · rw [ite_eq_left h]
    · rw [ite_eq_right h]
      exact hnn i j
  symm i j := by
    by_cases h : i = j
    · subst h
      rfl
    · have hji : j ≠ i := Ne.symm h
      rw [ite_eq_right h, ite_eq_right hji, hsymm i j]
  loopless i := by
    rw [ite_eq_left (rfl : i = i)]

/-- Weighted degree of vertex `i`. -/
def deg (G : WeightedGraph V) (i : V) : ℝ := ∑ j, G.w i j

theorem deg_nonneg (G : WeightedGraph V) (i : V) : 0 ≤ G.deg i :=
  Finset.sum_nonneg fun j _ => G.nonneg i j

/-- Combinatorial weighted graph Laplacian `L = D - W`. -/
def laplacian (G : WeightedGraph V) : Matrix V V ℝ :=
  Matrix.of fun i j => (if i = j then G.deg i else 0) - G.w i j

theorem laplacian_apply (G : WeightedGraph V) (i j : V) :
    G.laplacian i j = (if i = j then G.deg i else 0) - G.w i j :=
  rfl

theorem laplacian_apply_self (G : WeightedGraph V) (i : V) :
    G.laplacian i i = G.deg i := by
  simp only [laplacian, Matrix.of_apply, ite_true, G.loopless i, sub_zero]

theorem laplacian_apply_of_ne (G : WeightedGraph V) {i j : V} (hij : i ≠ j) :
    G.laplacian i j = -G.w i j := by
  simp only [laplacian, Matrix.of_apply, ite_eq_right hij, zero_sub]

theorem laplacian_eq_diagonal_sub (G : WeightedGraph V) :
    G.laplacian = Matrix.diagonal G.deg - Matrix.of G.w := by
  ext i j
  simp only [laplacian, Matrix.sub_apply, Matrix.of_apply]
  by_cases hij : i = j
  · subst hij
    rw [ite_eq_left (rfl : i = i), Matrix.diagonal_apply_eq]
  · rw [ite_eq_right hij, Matrix.diagonal_apply_ne _ hij]

/-- Self-weights cancel identically from the combinatorial Laplacian. -/
theorem ofSymmetricNonneg_laplacian_eq (w : V → V → ℝ) (hnn : ∀ i j, 0 ≤ w i j)
    (hsymm : ∀ i j, w i j = w j i) :
    (ofSymmetricNonneg w hnn hsymm).laplacian =
      Matrix.of fun i j => (if i = j then ∑ k, w i k else 0) - w i j := by
  ext i j
  simp only [laplacian, deg, ofSymmetricNonneg, Matrix.of_apply]
  by_cases hij : i = j
  · subst hij
    simp only [ite_true, sub_zero]
    have hsplit :
        (∑ k : V, if i = k then 0 else w i k) + w i i = ∑ k : V, w i k := by
      have hdiag : w i i = ∑ k : V, if i = k then w i k else 0 :=
        (Fintype.sum_ite_eq i (fun k => w i k)).symm
      rw [hdiag, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hik : i = k
      · simp only [ite_eq_left hik, zero_add]
      · simp only [ite_eq_right hik, add_zero]
    linarith
  · simp only [ite_eq_right hij]

/-- The weighted graph Laplacian of any undirected graph is symmetric. -/
theorem laplacian_isSymm (G : WeightedGraph V) : G.laplacian.IsSymm := by
  apply Matrix.IsSymm.ext
  intro i j
  simp only [laplacian, Matrix.of_apply]
  by_cases hij : i = j
  · subst hij
    rfl
  · have hji : j ≠ i := Ne.symm hij
    rw [ite_eq_right hij, ite_eq_right hji, G.symm j i]

/-- Entrywise action of the weighted graph Laplacian on a potential vector `x`. -/
theorem laplacian_mulVec_apply (G : WeightedGraph V) (x : V → ℝ) (i : V) :
    (G.laplacian *ᵥ x) i = ∑ j, G.w i j * (x i - x j) := by
  rw [G.laplacian_eq_diagonal_sub, Matrix.sub_mulVec, Pi.sub_apply, Matrix.mulVec_diagonal]
  simp only [deg, Finset.sum_mul, mul_sub, Finset.sum_sub_distrib, Matrix.mulVec, dotProduct,
    Matrix.of_apply]

/-- Every constant potential vector lies in the kernel of the weighted graph Laplacian. -/
theorem laplacian_mulVec_const (G : WeightedGraph V) (c : ℝ) :
    G.laplacian *ᵥ (fun _ => c) = 0 := by
  ext i
  rw [G.laplacian_mulVec_apply]
  simp

/-- Kirchhoff zero-row-sum identity: the all-ones vector lies in the Laplacian kernel. -/
theorem laplacian_mulVec_ones (G : WeightedGraph V) :
    G.laplacian *ᵥ (fun _ => (1 : ℝ)) = 0 :=
  G.laplacian_mulVec_const 1

/-- Dirichlet quadratic form identity: `x ⬝ᵥ (L *ᵥ x)` equals half the weighted sum
of squared potential differences across all directed edges. -/
theorem dirichlet_quadratic_form (G : WeightedGraph V) (x : V → ℝ) :
    x ⬝ᵥ (G.laplacian *ᵥ x) =
      (1 / 2 : ℝ) * ∑ i, ∑ j, G.w i j * (x i - x j) ^ 2 := by
  let f : V → V → ℝ := fun i j => x i * (G.w i j * (x i - x j))
  have hfwd : x ⬝ᵥ (G.laplacian *ᵥ x) = ∑ i, ∑ j, f i j := by
    simp only [dotProduct, G.laplacian_mulVec_apply, Finset.mul_sum, f]
  have hrev : (∑ i, ∑ j, f j i) = ∑ i, ∑ j, f i j := Finset.sum_comm
  have hpair : (∑ i, ∑ j, G.w i j * (x i - x j) ^ 2) =
      (∑ i, ∑ j, f i j) + ∑ i, ∑ j, f j i := by
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    dsimp only [f]
    rw [G.symm j i]
    ring
  rw [hfwd, hpair, hrev]
  ring

/-- Nonnegativity of the Dirichlet quadratic form. -/
theorem dirichlet_nonneg (G : WeightedGraph V) (x : V → ℝ) :
    0 ≤ x ⬝ᵥ (G.laplacian *ᵥ x) := by
  rw [G.dirichlet_quadratic_form]
  exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ =>
    Finset.sum_nonneg fun j _ => mul_nonneg (G.nonneg i j) (sq_nonneg _))

/-- Positive semidefiniteness of the weighted graph Laplacian. -/
theorem laplacian_posSemidef (G : WeightedGraph V) : G.laplacian.PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr G.laplacian_isSymm) ?_
  intro x
  simpa only [star_trivial] using G.dirichlet_nonneg x

/-- Zero-energy characterization: the Dirichlet quadratic form vanishes if and only if
`x` takes equal values across every positive-weight edge. -/
theorem dirichlet_eq_zero_iff (G : WeightedGraph V) (x : V → ℝ) :
    x ⬝ᵥ (G.laplacian *ᵥ x) = 0 ↔ ∀ i j, 0 < G.w i j → x i = x j := by
  rw [G.dirichlet_quadratic_form]
  have hn : ∀ i j, 0 ≤ G.w i j * (x i - x j) ^ 2 := fun i j =>
    mul_nonneg (G.nonneg i j) (sq_nonneg _)
  have hhalf : (1 / 2 : ℝ) ≠ 0 := by norm_num
  rw [mul_eq_zero, or_iff_right hhalf,
    Finset.sum_eq_zero_iff_of_nonneg (fun i _ => Finset.sum_nonneg fun j _ => hn i j)]
  constructor
  · intro h i j hp
    have hi : ∑ k, G.w i k * (x i - x k) ^ 2 = 0 := h i (Finset.mem_univ i)
    have hij : G.w i j * (x i - x j) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => hn i k)).mp hi j (Finset.mem_univ j)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hij).resolve_left hp.ne'))
  · intro h i _
    apply Finset.sum_eq_zero
    intro j _
    rcases (G.nonneg i j).eq_or_lt with hz | hp
    · rw [← hz, zero_mul]
    · rw [h i j hp, sub_self, zero_pow two_ne_zero, mul_zero]

/-- Kernel characterization: a potential vector is harmonic (`L *ᵥ x = 0`) if and only if
it is constant across every positive-weight edge. -/
theorem laplacian_mulVec_eq_zero_iff (G : WeightedGraph V) (x : V → ℝ) :
    G.laplacian *ᵥ x = 0 ↔ ∀ i j, 0 < G.w i j → x i = x j := by
  constructor
  · intro h
    exact (G.dirichlet_eq_zero_iff x).mp (by rw [h, dotProduct_zero])
  · intro h
    ext i
    rw [G.laplacian_mulVec_apply]
    apply Finset.sum_eq_zero
    intro j _
    rcases (G.nonneg i j).eq_or_lt with hz | hp
    · rw [← hz, zero_mul]
    · rw [h i j hp, sub_self, mul_zero]

/-- Edge-pairing chain rule along any differentiable state trajectory on a weighted graph `G`
for any smooth pair potential `ψ` with odd derivative `ψ'`. -/
theorem hasDerivAt_pairPotential_sum (G : WeightedGraph V)
    {φ : ℝ → V → ℝ} {ω : V → ℝ} {t : ℝ}
    (hφ : ∀ i, HasDerivAt (fun s => φ s i) (ω i) t)
    {ψ ψ' : ℝ → ℝ} (hψ : ∀ u, HasDerivAt ψ (ψ' u) u) (hψ'_odd : ∀ u, ψ' (-u) = -ψ' u) :
    HasDerivAt (fun s => (1 / 2 : ℝ) * ∑ i, ∑ j, G.w i j * ψ (φ s i - φ s j))
      (∑ i, (∑ j, G.w i j * ψ' (φ t i - φ t j)) * ω i) t :=
  hasDerivAt_pairPotential_sum_of_symm G.symm hφ hψ hψ'_odd

/-- Exact time derivative of the Dirichlet quadratic form along a differentiable trajectory. -/
theorem hasDerivAt_dirichlet_quadratic_form (G : WeightedGraph V)
    {φ : ℝ → V → ℝ} {ω : V → ℝ} {t : ℝ}
    (hφ : ∀ i, HasDerivAt (fun s => φ s i) (ω i) t) :
    HasDerivAt (fun s => φ s ⬝ᵥ (G.laplacian *ᵥ φ s))
      (2 * ((G.laplacian *ᵥ φ t) ⬝ᵥ ω)) t := by
  have hsq : ∀ u : ℝ, HasDerivAt (fun y : ℝ => y ^ 2) (2 * u) u := fun u => by
    apply (hasDerivAt_pow 2 u).congr_deriv
    ring
  have hodd : ∀ u : ℝ, 2 * (-u) = -(2 * u) := fun u => by ring
  have h := G.hasDerivAt_pairPotential_sum hφ hsq hodd
  have heq : (fun s => φ s ⬝ᵥ (G.laplacian *ᵥ φ s)) =
      fun s => (1 / 2 : ℝ) * ∑ i, ∑ j, G.w i j * (φ s i - φ s j) ^ 2 :=
    funext fun s => G.dirichlet_quadratic_form (φ s)
  rw [heq]
  apply h.congr_deriv
  rw [dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [G.laplacian_mulVec_apply, Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

end WeightedGraph

/-! ## Section 2: Block Schur-Complement Dirichlet-to-Neumann (DtN) Operator -/

section DirichletToNeumann

variable {B I : Type*} [Fintype B] [DecidableEq B] [Fintype I] [DecidableEq I]

/-- Boundary-boundary block `L_BB` of the weighted graph Laplacian on `B ⊕ I`. -/
def laplacianBB (G : WeightedGraph (B ⊕ I)) : Matrix B B ℝ :=
  G.laplacian.toBlocks₁₁

/-- Boundary-interior coupling block `L_BI` of the weighted graph Laplacian on `B ⊕ I`. -/
def laplacianBI (G : WeightedGraph (B ⊕ I)) : Matrix B I ℝ :=
  G.laplacian.toBlocks₁₂

/-- Interior-boundary coupling block `L_IB` of the weighted graph Laplacian on `B ⊕ I`. -/
def laplacianIB (G : WeightedGraph (B ⊕ I)) : Matrix I B ℝ :=
  G.laplacian.toBlocks₂₁

/-- Interior-interior block `L_II` of the weighted graph Laplacian on `B ⊕ I`. -/
def laplacianII (G : WeightedGraph (B ⊕ I)) : Matrix I I ℝ :=
  G.laplacian.toBlocks₂₂

/-- Exact Schur-complement Dirichlet-to-Neumann (DtN) boundary operator
`Λ := L_BB - L_BI * L_II⁻¹ * L_IB`. -/
def dtnMap (G : WeightedGraph (B ⊕ I)) : Matrix B B ℝ :=
  laplacianBB G - laplacianBI G * (laplacianII G)⁻¹ * laplacianIB G

/-- Interior harmonic extension mapping a boundary potential `u_B` to the interior
potential `u_I = -(L_II⁻¹ *ᵥ (L_IB *ᵥ u_B))`. -/
def harmonicInterior (G : WeightedGraph (B ⊕ I)) (u_B : B → ℝ) : I → ℝ :=
  -((laplacianII G)⁻¹ *ᵥ (laplacianIB G *ᵥ u_B))

theorem laplacianBB_isSymm (G : WeightedGraph (B ⊕ I)) :
    (laplacianBB G).IsSymm := by
  have h := G.laplacian_isSymm
  rw [← Matrix.fromBlocks_toBlocks G.laplacian, Matrix.isSymm_fromBlocks_iff] at h
  exact h.1

theorem laplacianBI_transpose (G : WeightedGraph (B ⊕ I)) :
    (laplacianBI G)ᵀ = laplacianIB G := by
  have h := G.laplacian_isSymm
  rw [← Matrix.fromBlocks_toBlocks G.laplacian, Matrix.isSymm_fromBlocks_iff] at h
  exact h.2.1

theorem laplacianIB_transpose (G : WeightedGraph (B ⊕ I)) :
    (laplacianIB G)ᵀ = laplacianBI G := by
  have h := G.laplacian_isSymm
  rw [← Matrix.fromBlocks_toBlocks G.laplacian, Matrix.isSymm_fromBlocks_iff] at h
  exact h.2.2.1

theorem laplacianII_isSymm (G : WeightedGraph (B ⊕ I)) :
    (laplacianII G).IsSymm := by
  have h := G.laplacian_isSymm
  rw [← Matrix.fromBlocks_toBlocks G.laplacian, Matrix.isSymm_fromBlocks_iff] at h
  exact h.2.2.2

/-- Symmetry (reciprocity) of the Schur-complement Dirichlet-to-Neumann boundary operator. -/
theorem dtnMap_isSymm (G : WeightedGraph (B ⊕ I)) :
    (dtnMap G).IsSymm := by
  unfold dtnMap
  refine (laplacianBB_isSymm G).sub ?_
  show (laplacianBI G * (laplacianII G)⁻¹ * laplacianIB G)ᵀ =
    laplacianBI G * (laplacianII G)⁻¹ * laplacianIB G
  rw [Matrix.transpose_mul, Matrix.transpose_mul, laplacianIB_transpose,
    laplacianBI_transpose, Matrix.transpose_nonsing_inv, (laplacianII_isSymm G).eq,
    ← Matrix.mul_assoc]

/-- Unique solvability of the interior discrete Laplace equation when `L_II` is nonsingular:
`L_IB *ᵥ u_B + L_II *ᵥ u_I = 0` holds if and only if `u_I = harmonicInterior G u_B`. -/
theorem harmonicInterior_iff (G : WeightedGraph (B ⊕ I))
    (hII : IsUnit (laplacianII G).det) (u_B : B → ℝ) (u_I : I → ℝ) :
    laplacianIB G *ᵥ u_B + laplacianII G *ᵥ u_I = 0 ↔ u_I = harmonicInterior G u_B := by
  constructor
  · intro h
    have h0 : (laplacianII G)⁻¹ *ᵥ (laplacianIB G *ᵥ u_B + laplacianII G *ᵥ u_I) = 0 := by
      rw [h, Matrix.mulVec_zero]
    rw [Matrix.mulVec_add, Matrix.mulVec_mulVec u_I (laplacianII G)⁻¹ (laplacianII G),
      Matrix.nonsing_inv_mul _ hII, Matrix.one_mulVec] at h0
    funext i
    have hi := congrFun h0 i
    simp only [Pi.add_apply, Pi.zero_apply] at hi
    simp only [harmonicInterior, Pi.neg_apply]
    linarith
  · intro hu
    rw [hu]
    unfold harmonicInterior
    rw [Matrix.mulVec_neg,
      Matrix.mulVec_mulVec (laplacianIB G *ᵥ u_B) (laplacianII G) (laplacianII G)⁻¹,
      Matrix.mul_nonsing_inv _ hII, Matrix.one_mulVec, add_neg_cancel]

/-- Exact Schur-complement flux identity: evaluating the boundary current flux at
the harmonic interior extension `u_I = harmonicInterior G u_B` yields `dtnMap G *ᵥ u_B`. -/
theorem dtnMap_mulVec_eq_boundary_flux (G : WeightedGraph (B ⊕ I)) (u_B : B → ℝ) :
    laplacianBB G *ᵥ u_B + laplacianBI G *ᵥ harmonicInterior G u_B = dtnMap G *ᵥ u_B := by
  unfold dtnMap harmonicInterior
  rw [Matrix.sub_mulVec, Matrix.mulVec_neg,
    Matrix.mulVec_mulVec (laplacianIB G *ᵥ u_B) (laplacianBI G) (laplacianII G)⁻¹,
    Matrix.mulVec_mulVec, sub_eq_add_neg]

/-- Full block harmonic-extension identity: applying the global graph Laplacian
to `(u_B, harmonicInterior G u_B)` produces boundary flux `dtnMap G *ᵥ u_B`
and zero interior current. -/
theorem laplacian_harmonic_extension (G : WeightedGraph (B ⊕ I))
    (hII : IsUnit (laplacianII G).det) (u_B : B → ℝ) :
    G.laplacian *ᵥ Sum.elim u_B (harmonicInterior G u_B) =
      Sum.elim (dtnMap G *ᵥ u_B) 0 := by
  rw [← Matrix.fromBlocks_toBlocks G.laplacian, Matrix.fromBlocks_mulVec]
  have hL : Sum.elim u_B (harmonicInterior G u_B) ∘ Sum.inl = u_B := rfl
  have hR : Sum.elim u_B (harmonicInterior G u_B) ∘ Sum.inr = harmonicInterior G u_B := rfl
  rw [hL, hR]
  change Sum.elim (laplacianBB G *ᵥ u_B + laplacianBI G *ᵥ harmonicInterior G u_B)
      (laplacianIB G *ᵥ u_B + laplacianII G *ᵥ harmonicInterior G u_B) =
    Sum.elim (dtnMap G *ᵥ u_B) 0
  rw [dtnMap_mulVec_eq_boundary_flux, (harmonicInterior_iff G hII u_B _).mpr rfl]

/-- Dirichlet energy conservation across Schur elimination: the boundary quadratic form
of the DtN operator equals the full graph Dirichlet energy of the harmonic extension. -/
theorem dtnMap_dirichlet_eq_harmonic_dirichlet (G : WeightedGraph (B ⊕ I))
    (hII : IsUnit (laplacianII G).det) (u_B : B → ℝ) :
    u_B ⬝ᵥ (dtnMap G *ᵥ u_B) =
      Sum.elim u_B (harmonicInterior G u_B) ⬝ᵥ
        (G.laplacian *ᵥ Sum.elim u_B (harmonicInterior G u_B)) := by
  rw [laplacian_harmonic_extension G hII u_B, sumElim_dotProduct_sumElim, dotProduct_zero,
    add_zero]

/-- Nonnegativity of the DtN boundary quadratic form when `L_II` is nonsingular. -/
theorem dtnMap_dirichlet_nonneg (G : WeightedGraph (B ⊕ I))
    (hII : IsUnit (laplacianII G).det) (u_B : B → ℝ) :
    0 ≤ u_B ⬝ᵥ (dtnMap G *ᵥ u_B) := by
  rw [dtnMap_dirichlet_eq_harmonic_dirichlet G hII u_B]
  exact G.dirichlet_nonneg _

/-- Positive semidefiniteness of the DtN boundary operator when `L_II` is nonsingular. -/
theorem dtnMap_posSemidef (G : WeightedGraph (B ⊕ I))
    (hII : IsUnit (laplacianII G).det) :
    (dtnMap G).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr (dtnMap_isSymm G)) ?_
  intro u_B
  simpa only [star_trivial] using dtnMap_dirichlet_nonneg G hII u_B

/-- Boundary Kirchhoff conservation: the all-ones boundary potential lies in the kernel
of `dtnMap G` whenever `L_II` is nonsingular. -/
theorem dtnMap_mulVec_ones (G : WeightedGraph (B ⊕ I))
    (hII : IsUnit (laplacianII G).det) :
    dtnMap G *ᵥ (fun _ => (1 : ℝ)) = 0 := by
  let uB : B → ℝ := fun _ => 1
  let uI : I → ℝ := fun _ => 1
  have hones : Sum.elim uB uI = (fun _ : B ⊕ I => (1 : ℝ)) := by
    ext x
    rcases x with b | i <;> rfl
  have hL : G.laplacian *ᵥ Sum.elim uB uI = 0 := by
    rw [hones]
    exact G.laplacian_mulVec_ones
  rw [← Matrix.fromBlocks_toBlocks G.laplacian, Matrix.fromBlocks_mulVec] at hL
  have hL_in : Sum.elim uB uI ∘ Sum.inl = uB := rfl
  have hR_in : Sum.elim uB uI ∘ Sum.inr = uI := rfl
  rw [hL_in, hR_in] at hL
  have hInt : laplacianIB G *ᵥ uB + laplacianII G *ᵥ uI = 0 := by
    funext i
    have hi := congrFun hL (Sum.inr i)
    simpa [laplacianIB, laplacianII] using hi
  have hBnd : laplacianBB G *ᵥ uB + laplacianBI G *ᵥ uI = 0 := by
    funext b
    have hb := congrFun hL (Sum.inl b)
    simpa [laplacianBB, laplacianBI] using hb
  have huI : uI = harmonicInterior G uB := (harmonicInterior_iff G hII uB uI).mp hInt
  rw [← dtnMap_mulVec_eq_boundary_flux, ← huI]
  exact hBnd

/-- For any network with empty interior (`IsEmpty I`), the Schur correction vanishes
identically and `dtnMap G = laplacianBB G`. -/
theorem dtnMap_of_isEmpty_interior {B I : Type*} [Fintype B] [DecidableEq B]
    [Fintype I] [DecidableEq I] [IsEmpty I] (G : WeightedGraph (B ⊕ I)) :
    dtnMap G = laplacianBB G := by
  ext i j
  dsimp only [dtnMap]
  rw [Matrix.sub_apply, Matrix.mul_apply,
    Finset.sum_eq_zero fun k _ => (IsEmpty.false k).elim, sub_zero]

/-- For a boundary-only network (`I = Fin 0`), the Schur correction vanishes
identically and `dtnMap G = laplacianBB G`. -/
theorem dtnMap_empty_interior {B : Type*} [Fintype B] [DecidableEq B]
    (G : WeightedGraph (B ⊕ Fin 0)) :
    dtnMap G = laplacianBB G := by
  ext i j
  dsimp only [dtnMap]
  rw [Matrix.sub_apply, Matrix.mul_apply,
    Finset.sum_eq_zero fun k _ => k.elim0, sub_zero]

end DirichletToNeumann

/-! ## Section 3: Continuous Dissipative Lyapunov Flow Trichotomy and Gronwall Decay -/

section DissipativeFlows

/-- Global monotonicity of a dissipative Lyapunov function: if `V' = -D` with `D ≥ 0`
everywhere on `ℝ`, then `V` is antitone. -/
theorem dissipative_antitone {V D : ℝ → ℝ}
    (hV : ∀ t, HasDerivAt V (-D t) t) (hD : ∀ t, 0 ≤ D t) :
    Antitone V :=
  antitone_of_deriv_nonpos (fun t => (hV t).differentiableAt) fun t => by
    rw [(hV t).deriv]
    exact neg_nonpos.mpr (hD t)

/-- Convex-domain monotonicity of a dissipative Lyapunov function: if `V' = -D` on a convex
set `s` with `D ≥ 0` on `interior s`, then `V` is antitone on `s`. -/
theorem dissipative_antitoneOn {V D : ℝ → ℝ} {s : Set ℝ}
    (hV : ∀ t ∈ s, HasDerivAt V (-D t) t) (hs : Convex ℝ s)
    (hD : ∀ t ∈ interior s, 0 ≤ D t) :
    AntitoneOn V s := by
  refine antitoneOn_of_deriv_nonpos hs
    (fun t ht => (hV t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hV t (interior_subset ht)).differentiableAt.differentiableWithinAt)
    fun t ht => ?_
  rw [(hV t (interior_subset ht)).deriv]
  exact neg_nonpos.mpr (hD t ht)

/-- Strict descent on a convex set `s` when dissipation `D` is strictly positive on `interior s`.
This covers trajectories whose instantaneous dissipation vanishes at a boundary point of `s`. -/
theorem dissipative_strictAntiOn_of_interior_pos {V D : ℝ → ℝ} {s : Set ℝ}
    (hV : ∀ t ∈ s, HasDerivAt V (-D t) t) (hs : Convex ℝ s)
    (hD : ∀ t ∈ interior s, 0 < D t) :
    StrictAntiOn V s := by
  refine strictAntiOn_of_deriv_neg hs
    (fun t ht => (hV t ht).continuousAt.continuousWithinAt)
    fun t ht => ?_
  rw [(hV t (interior_subset ht)).deriv]
  exact neg_lt_zero.mpr (hD t ht)

/-- Strict descent of a dissipative Lyapunov function on a convex set `s` where `D > 0`. -/
theorem dissipative_strictAntiOn {V D : ℝ → ℝ} {s : Set ℝ}
    (hV : ∀ t ∈ s, HasDerivAt V (-D t) t) (hs : Convex ℝ s)
    (hD : ∀ t ∈ s, 0 < D t) :
    StrictAntiOn V s :=
  dissipative_strictAntiOn_of_interior_pos hV hs fun t ht => hD t (interior_subset ht)

/-- Global strict descent when `V' = -D` with `D > 0` everywhere on `ℝ`. -/
theorem dissipative_strictAnti {V D : ℝ → ℝ}
    (hV : ∀ t, HasDerivAt V (-D t) t) (hD : ∀ t, 0 < D t) :
    StrictAnti V :=
  strictAnti_of_deriv_neg fun t => by
    rw [(hV t).deriv]
    exact neg_lt_zero.mpr (hD t)

/-- Conservation under zero dissipation: if `V' = 0` everywhere on `ℝ`, then `V` is constant. -/
theorem dissipative_const_of_zero {V : ℝ → ℝ} (hV : ∀ t, HasDerivAt V 0 t) :
    ∀ s t, V s = V t :=
  is_const_of_deriv_eq_zero (fun t => (hV t).differentiableAt) fun t => (hV t).deriv

/-- Exact energy balance for a damped second-order mechanical system:
along `x' = v`, `v' = a`, `m * a = -V'(x) - γ * v`, the potential work cancels identically
and total mechanical energy `(1 / 2) * m * v² + V(x)` changes at rate `-γ * v²`. -/
theorem damped_mechanical_energy_hasDerivAt {m γ a g t : ℝ} {V x v : ℝ → ℝ}
    (hx : HasDerivAt x (v t) t) (hv : HasDerivAt v a t)
    (hV : HasDerivAt V g (x t)) (heq : m * a = -g - γ * v t) :
    HasDerivAt (fun s => (1 / 2 : ℝ) * m * (v s) ^ 2 + V (x s)) (-γ * (v t) ^ 2) t := by
  have hkin : HasDerivAt (fun s => (1 / 2 : ℝ) * m * (v s) ^ 2) (m * v t * a) t := by
    apply ((hv.fun_pow 2).const_mul ((1 / 2 : ℝ) * m)).congr_deriv
    ring
  have hpot : HasDerivAt (fun s => V (x s)) (g * v t) t := hV.comp t hx
  apply (hkin.fun_add hpot).congr_deriv
  linear_combination v t * heq

/-- Nonnegative viscous damping `γ ≥ 0` makes total mechanical energy globally antitone. -/
theorem damped_mechanical_energy_antitone {m γ : ℝ} {V x v a g : ℝ → ℝ}
    (hγ : 0 ≤ γ)
    (hx : ∀ t, HasDerivAt x (v t) t) (hv : ∀ t, HasDerivAt v (a t) t)
    (hV : ∀ t, HasDerivAt V (g t) (x t)) (heq : ∀ t, m * a t = -g t - γ * v t) :
    Antitone (fun t => (1 / 2 : ℝ) * m * (v t) ^ 2 + V (x t)) :=
  dissipative_antitone (D := fun t => γ * (v t) ^ 2)
    (fun t => (damped_mechanical_energy_hasDerivAt (hx t) (hv t) (hV t) (heq t)).congr_deriv
      (by ring))
    (fun t => mul_nonneg hγ (sq_nonneg _))

/-- Zero damping (`γ = 0`) conserves total mechanical energy identically across all times. -/
theorem undamped_mechanical_energy_const {m : ℝ} {V x v a g : ℝ → ℝ}
    (hx : ∀ t, HasDerivAt x (v t) t) (hv : ∀ t, HasDerivAt v (a t) t)
    (hV : ∀ t, HasDerivAt V (g t) (x t)) (heq : ∀ t, m * a t = -g t) :
    ∀ s t, (1 / 2 : ℝ) * m * (v s) ^ 2 + V (x s) = (1 / 2 : ℝ) * m * (v t) ^ 2 + V (x t) :=
  dissipative_const_of_zero fun t =>
    (damped_mechanical_energy_hasDerivAt (γ := 0) (hx t) (hv t) (hV t)
      (by rw [heq t]; ring)).congr_deriv (by ring)

/-- Positive viscous damping `γ > 0` with nonzero velocity on `interior s` forces strict
mechanical energy descent on any convex time interval `s`. -/
theorem damped_mechanical_energy_strictAntiOn {m γ : ℝ} {V x v a g : ℝ → ℝ} {s : Set ℝ}
    (hs : Convex ℝ s) (hγ : 0 < γ)
    (hx : ∀ t ∈ s, HasDerivAt x (v t) t) (hv : ∀ t ∈ s, HasDerivAt v (a t) t)
    (hV : ∀ t ∈ s, HasDerivAt V (g t) (x t)) (heq : ∀ t ∈ s, m * a t = -g t - γ * v t)
    (hvel : ∀ t ∈ interior s, v t ≠ 0) :
    StrictAntiOn (fun t => (1 / 2 : ℝ) * m * (v t) ^ 2 + V (x t)) s :=
  dissipative_strictAntiOn_of_interior_pos (D := fun t => γ * (v t) ^ 2)
    (fun t ht =>
      (damped_mechanical_energy_hasDerivAt (hx t ht) (hv t ht) (hV t ht) (heq t ht)).congr_deriv
        (by ring))
    hs (fun t ht => mul_pos hγ (sq_pos_of_ne_zero (hvel t ht)))

/-- Along the negative-Laplacian gradient flow `φ' = -(L *ᵥ φ)`, the Dirichlet quadratic
form dissipates at exact rate `-2 * ∑ i, (L *ᵥ φ t) i ^ 2`. -/
theorem WeightedGraph.hasDerivAt_dirichlet_along_laplacian_flow {V : Type*}
    [Fintype V] [DecidableEq V] (G : WeightedGraph V)
    {φ : ℝ → V → ℝ} {t : ℝ}
    (hode : ∀ i, HasDerivAt (fun s => φ s i) (-(G.laplacian *ᵥ φ t) i) t) :
    HasDerivAt (fun s => φ s ⬝ᵥ (G.laplacian *ᵥ φ s))
      (-(2 * ∑ i, (G.laplacian *ᵥ φ t) i ^ 2)) t := by
  apply (G.hasDerivAt_dirichlet_quadratic_form hode).congr_deriv
  rw [dotProduct, ← neg_mul, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-- Global monotonicity of the Dirichlet quadratic form along the negative-Laplacian flow. -/
theorem WeightedGraph.dirichlet_antitone_along_laplacian_flow {V : Type*}
    [Fintype V] [DecidableEq V] (G : WeightedGraph V)
    {φ : ℝ → V → ℝ}
    (hode : ∀ t i, HasDerivAt (fun s => φ s i) (-(G.laplacian *ᵥ φ t) i) t) :
    Antitone (fun t => φ t ⬝ᵥ (G.laplacian *ᵥ φ t)) :=
  dissipative_antitone (D := fun t => 2 * ∑ i, (G.laplacian *ᵥ φ t) i ^ 2)
    (fun t => G.hasDerivAt_dirichlet_along_laplacian_flow (hode t))
    (fun t => mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ => sq_nonneg _))

/-- Differential Gronwall decay bound from an arbitrary starting time `t₀`:
if `W' t ≤ -r * W t` for all `t ≥ t₀`, then `W t ≤ W t₀ * Real.exp (-r * (t - t₀))`
for all `t ≥ t₀`. Holds for any real rate `r` (positive, zero, or negative). -/
theorem gronwall_exp_decay_from {W W' : ℝ → ℝ} {r t₀ : ℝ}
    (hW : ∀ t ≥ t₀, HasDerivAt W (W' t) t)
    (hineq : ∀ t ≥ t₀, W' t ≤ -r * W t) :
    ∀ t ≥ t₀, W t ≤ W t₀ * Real.exp (-r * (t - t₀)) := by
  let F : ℝ → ℝ := fun s => W s * Real.exp (r * (s - t₀))
  let D : ℝ → ℝ := fun s => -((W' s + r * W s) * Real.exp (r * (s - t₀)))
  have hF : ∀ s ∈ Set.Ici t₀, HasDerivAt F (-D s) s := by
    intro s hs
    have harg : HasDerivAt (fun u : ℝ => r * (u - t₀)) r s := by
      apply (((hasDerivAt_id' s).sub_const t₀).const_mul r).congr_deriv
      ring
    have hexp : HasDerivAt (fun u : ℝ => Real.exp (r * (u - t₀)))
        (Real.exp (r * (s - t₀)) * r) s := harg.exp
    apply ((hW s hs).fun_mul hexp).congr_deriv
    dsimp only [D]
    ring
  have hanti : AntitoneOn F (Set.Ici t₀) :=
    dissipative_antitoneOn (D := D) hF (convex_Ici t₀) fun s hs => by
      have hs' : t₀ ≤ s := interior_subset hs
      have hle : W' s + r * W s ≤ 0 := by linarith [hineq s hs']
      exact neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg hle (Real.exp_pos _).le)
  intro t ht
  have hle : F t ≤ F t₀ := hanti (Set.mem_Ici.mpr le_rfl) ht ht
  have hF0 : F t₀ = W t₀ := by
    dsimp only [F]
    rw [sub_self, mul_zero, Real.exp_zero, mul_one]
  rw [hF0] at hle
  have hmul : F t * Real.exp (-r * (t - t₀)) ≤ W t₀ * Real.exp (-r * (t - t₀)) :=
    mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le
  have hcancel : F t * Real.exp (-r * (t - t₀)) = W t := by
    dsimp only [F]
    rw [mul_assoc, ← Real.exp_add]
    have hzero : r * (t - t₀) + -r * (t - t₀) = 0 := by ring
    rw [hzero, Real.exp_zero, mul_one]
  rwa [hcancel] at hmul

/-- Differential Gronwall exponential decay bound from `t = 0`:
if `W' t ≤ -r * W t` for all `t ≥ 0`, then `W t ≤ W 0 * Real.exp (-r * t)` for all `t ≥ 0`. -/
theorem gronwall_exp_decay {W W' : ℝ → ℝ} {r : ℝ}
    (hW : ∀ t ≥ 0, HasDerivAt W (W' t) t)
    (hineq : ∀ t ≥ 0, W' t ≤ -r * W t) :
    ∀ t ≥ 0, W t ≤ W 0 * Real.exp (-r * t) := by
  intro t ht
  simpa only [sub_zero] using gronwall_exp_decay_from hW hineq t ht

end DissipativeFlows

/-! ## Section 4: 1D Intermediate-Value Double-Well Barrier Crossing -/

section BarrierCrossing

/-- Any continuous path on `[a, b]` starting at or below a saddle `s₀` and ending at or above
`s₀` attains the exact barrier coordinate `s₀` at some intermediate time `t ∈ [a, b]`. -/
theorem continuous_path_hits_barrier_of_cross {x : ℝ → ℝ} {a b s₀ : ℝ}
    (hab : a ≤ b) (hx : ContinuousOn x (Set.Icc a b))
    (hlo : x a ≤ s₀) (hhi : s₀ ≤ x b) :
    ∃ t ∈ Set.Icc a b, x t = s₀ :=
  intermediate_value_Icc hab hx ⟨hlo, hhi⟩

/-- Reverse-direction barrier attainment: any continuous path on `[a, b]` moving from
at or above `s₀` to at or below `s₀` attains `s₀` at some intermediate time `t ∈ [a, b]`. -/
theorem continuous_path_hits_barrier_of_cross_rev {x : ℝ → ℝ} {a b s₀ : ℝ}
    (hab : a ≤ b) (hx : ContinuousOn x (Set.Icc a b))
    (hlo : x b ≤ s₀) (hhi : s₀ ≤ x a) :
    ∃ t ∈ Set.Icc a b, x t = s₀ :=
  intermediate_value_Icc' hab hx ⟨hlo, hhi⟩

/-- Bidirectional barrier attainment: any continuous path on `[a, b]` whose endpoints
straddle `s₀` in either direction must pass through `s₀`. -/
theorem continuous_path_hits_barrier_of_straddle {x : ℝ → ℝ} {a b s₀ : ℝ}
    (hab : a ≤ b) (hx : ContinuousOn x (Set.Icc a b))
    (hstraddle : (x a ≤ s₀ ∧ s₀ ≤ x b) ∨ (x b ≤ s₀ ∧ s₀ ≤ x a)) :
    ∃ t ∈ Set.Icc a b, x t = s₀ :=
  hstraddle.elim
    (fun h => continuous_path_hits_barrier_of_cross hab hx h.1 h.2)
    (fun h => continuous_path_hits_barrier_of_cross_rev hab hx h.1 h.2)

/-- Necessary energy-budget condition for crossing a 1D barrier `s₀` (weak bound):
if a continuous path on `[a, b]` crosses from `x a ≤ s₀` to `s₀ ≤ x b` while keeping
energy `E (x t) ≤ budget` throughout `[a, b]`, then `E s₀ ≤ budget`. -/
theorem barrier_energy_le_of_cross {x E : ℝ → ℝ} {a b s₀ budget : ℝ}
    (hab : a ≤ b) (hx : ContinuousOn x (Set.Icc a b))
    (hlo : x a ≤ s₀) (hhi : s₀ ≤ x b)
    (hbudget : ∀ t ∈ Set.Icc a b, E (x t) ≤ budget) :
    E s₀ ≤ budget := by
  obtain ⟨t, ht, hxt⟩ := continuous_path_hits_barrier_of_cross hab hx hlo hhi
  simpa only [hxt] using hbudget t ht

/-- Necessary energy-budget condition for crossing a 1D barrier `s₀` (strict bound):
if a continuous path on `[a, b]` crosses from `x a ≤ s₀` to `s₀ ≤ x b` while keeping
energy `E (x t) < budget` throughout `[a, b]`, then `E s₀ < budget`. -/
theorem barrier_energy_lt_of_cross {x E : ℝ → ℝ} {a b s₀ budget : ℝ}
    (hab : a ≤ b) (hx : ContinuousOn x (Set.Icc a b))
    (hlo : x a ≤ s₀) (hhi : s₀ ≤ x b)
    (hbudget : ∀ t ∈ Set.Icc a b, E (x t) < budget) :
    E s₀ < budget := by
  obtain ⟨t, ht, hxt⟩ := continuous_path_hits_barrier_of_cross hab hx hlo hhi
  simpa only [hxt] using hbudget t ht

/-- Bidirectional weak energy-budget bound for any path straddling `s₀`. -/
theorem barrier_energy_le_of_straddle {x E : ℝ → ℝ} {a b s₀ budget : ℝ}
    (hab : a ≤ b) (hx : ContinuousOn x (Set.Icc a b))
    (hstraddle : (x a ≤ s₀ ∧ s₀ ≤ x b) ∨ (x b ≤ s₀ ∧ s₀ ≤ x a))
    (hbudget : ∀ t ∈ Set.Icc a b, E (x t) ≤ budget) :
    E s₀ ≤ budget := by
  obtain ⟨t, ht, hxt⟩ := continuous_path_hits_barrier_of_straddle hab hx hstraddle
  simpa only [hxt] using hbudget t ht

/-- Bidirectional strict energy-budget bound for any path straddling `s₀`. -/
theorem barrier_energy_lt_of_straddle {x E : ℝ → ℝ} {a b s₀ budget : ℝ}
    (hab : a ≤ b) (hx : ContinuousOn x (Set.Icc a b))
    (hstraddle : (x a ≤ s₀ ∧ s₀ ≤ x b) ∨ (x b ≤ s₀ ∧ s₀ ≤ x a))
    (hbudget : ∀ t ∈ Set.Icc a b, E (x t) < budget) :
    E s₀ < budget := by
  obtain ⟨t, ht, hxt⟩ := continuous_path_hits_barrier_of_straddle hab hx hstraddle
  simpa only [hxt] using hbudget t ht

/-- Subthreshold basin confinement (left well): a continuous path starting strictly below
the barrier `s₀` whose energy stays strictly below `E s₀` throughout `[a, b]` remains
strictly below `s₀` at every time `t ∈ [a, b]`. -/
theorem subthreshold_path_stays_below_barrier {x E : ℝ → ℝ} {a b s₀ : ℝ}
    (hx : ContinuousOn x (Set.Icc a b)) (hstart : x a < s₀)
    (hsub : ∀ t ∈ Set.Icc a b, E (x t) < E s₀) :
    ∀ t ∈ Set.Icc a b, x t < s₀ := by
  intro t ht
  by_contra h
  have hge : s₀ ≤ x t := le_of_not_gt h
  have hx' : ContinuousOn x (Set.Icc a t) := hx.mono (Set.Icc_subset_Icc_right ht.2)
  have hlt : E s₀ < E s₀ :=
    barrier_energy_lt_of_cross ht.1 hx' hstart.le hge fun u hu =>
      hsub u ⟨hu.1, hu.2.trans ht.2⟩
  exact lt_irrefl _ hlt

/-- Subthreshold basin confinement (right well): a continuous path starting strictly above
the barrier `s₀` whose energy stays strictly below `E s₀` throughout `[a, b]` remains
strictly above `s₀` at every time `t ∈ [a, b]`. -/
theorem subthreshold_path_stays_above_barrier {x E : ℝ → ℝ} {a b s₀ : ℝ}
    (hx : ContinuousOn x (Set.Icc a b)) (hstart : s₀ < x a)
    (hsub : ∀ t ∈ Set.Icc a b, E (x t) < E s₀) :
    ∀ t ∈ Set.Icc a b, s₀ < x t := by
  intro t ht
  by_contra h
  have hle : x t ≤ s₀ := le_of_not_gt h
  have hx' : ContinuousOn x (Set.Icc a t) := hx.mono (Set.Icc_subset_Icc_right ht.2)
  obtain ⟨u, hu, hxu⟩ := continuous_path_hits_barrier_of_cross_rev ht.1 hx' hle hstart.le
  have hlt : E s₀ < E s₀ := by
    simpa only [hxu] using hsub u ⟨hu.1, hu.2.trans ht.2⟩
  exact lt_irrefl _ hlt

end BarrierCrossing

end

end DDF.Foundations.WeightedGraphLaplaciansAndFlows
