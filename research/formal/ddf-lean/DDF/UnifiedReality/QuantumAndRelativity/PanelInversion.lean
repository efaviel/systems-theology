module
public import Mathlib.Tactic.LinearCombination
public import DDF.UnifiedReality.QuantumAndRelativity.PanelReflection

/-!
# Inverting one lost output direction

The residual X² - tr(X)X vanishes for effects of rank at most one. Its
weighted sum recovers the missing operator in dimension above two and
its trace in dimension two. No assumption that the visible representative
is a positive measurement is required.
-/

@[expose] public section
set_option autoImplicit false
namespace DDF.UnifiedReality.QuantumAndRelativity.PanelRows
open Finset Module
open scoped InnerProductSpace
noncomputable section
open scoped Classical

namespace Inversion

variable {A : Type} [Ring A] [Algebra ℝ A] {ι : Type} [Fintype ι]
  (tr : A →ₗ[ℝ] ℝ) (s : ι → ℝ) (C : ι → A)

def residual (X : A) := X*X - tr X • X

def data := ∑ i, (s i)⁻¹ • residual tr (C i)

def image (H : A) := (tr 1 - 2) • H + tr H • (1 : A)

def scalar (D : A) := tr D / (2*(tr 1 - 1))

def solve (D : A) := (tr 1-2)⁻¹ • (D - scalar tr D • (1 : A))

def lift (H : A) (i : ι) := C i + s i • H

theorem expand (X H : A) (t : ℝ) (nt : t ≠ 0) :
    t⁻¹ • residual tr (X+t • H) = t⁻¹ • residual tr X +
      (X*H + H*X - tr X • H - tr H • X) + t • residual tr H := by
  have a : residual tr (X+t • H) = residual tr X +
      t • (X*H + H*X - tr X • H - tr H • X) + t • t • residual tr H := by
    simp only [residual,add_mul,mul_add,map_add,map_smul,smul_mul_assoc,mul_smul_comm,
      add_smul,smul_add,smul_sub,smul_eq_mul,mul_smul]
    rw [smul_comm (tr X) t H,smul_comm (tr H) t H]
    abel
  rw [a,smul_add,smul_add,inv_smul_smul₀ nt,inv_smul_smul₀ nt]

theorem identity (normal : ∑ i, C i = 1) (balance : ∑ i, s i = 0)
    (nz : ∀ i, s i ≠ 0) (H : A) :
    data tr s C = image tr H + data tr s (lift s C H) := by
  have q (i : ι) := expand tr (C i) H (s i) (nz i)
  unfold data lift
  simp_rw [q]
  rw [sum_add_distrib,sum_add_distrib,sum_sub_distrib,sum_sub_distrib,sum_add_distrib,
    ← sum_mul,← mul_sum,← sum_smul,← smul_sum,← sum_smul,← map_sum,normal,balance,
    zero_smul,one_mul,mul_one]
  unfold image
  rw [sub_smul,two_smul]
  abel

theorem trace_recovery (h : 1 < tr 1) (H : A) : scalar tr (image tr H) = tr H := by
  unfold scalar image
  have e : tr 1-1 ≠ 0 := by linarith
  simp only [map_add,map_smul,smul_eq_mul]
  field_simp
  ring

theorem recover (h : 2 < tr 1) (H : A) : solve tr (image tr H) = H := by
  unfold solve
  rw [trace_recovery tr (by linarith),image,add_sub_cancel_right,
    inv_smul_smul₀ (show tr 1 - 2 ≠ 0 by linarith)]

theorem pure_data (normal : ∑ i, C i = 1) (balance : ∑ i, s i = 0)
    (nz : ∀ i, s i ≠ 0) (H : A)
    (pure : ∀ i, residual tr (lift s C H i) = 0) : data tr s C = image tr H := by
  rw [identity tr s C normal balance nz H]
  simp [data,pure]

theorem inversion (normal : ∑ i, C i = 1) (balance : ∑ i, s i = 0)
    (nz : ∀ i, s i ≠ 0) (H : A) (pure : ∀ i, residual tr (lift s C H i) = 0)
    (h : 2 < tr 1) :
    lift s C (solve tr (data tr s C)) = lift s C H := by
  rw [pure_data tr s C normal balance nz H pure,recover tr h]

/-- In dimension two the scalar part is still observable. -/
theorem all_traces (normal : ∑ i, C i = 1) (balance : ∑ i, s i = 0)
    (nz : ∀ i, s i ≠ 0) (H : A)
    (pure : ∀ i, residual tr (lift s C H i) = 0) (h : 1 < tr 1) (i : ι) :
    tr (lift s C H i) = tr (C i) + s i * scalar tr (data tr s C) := by
  rw [pure_data tr s C normal balance nz H pure,trace_recovery tr h]
  simp [lift]

/-- For a nonideal table the entire inversion bias is the inverse
applied to the signed sum of the deviations from the rank-one identity. -/
theorem bias (normal : ∑ i, C i = 1) (balance : ∑ i, s i = 0)
    (nz : ∀ i, s i ≠ 0) (H : A) (h : 2 < tr 1) :
    solve tr (data tr s C) - H = solve tr (data tr s (lift s C H)) := by
  have add (x y : A) : solve tr (x+y) = solve tr x + solve tr y := by
    simp only [solve,scalar,map_add,add_div,add_smul,smul_sub,smul_add]
    abel
  rw [identity tr s C normal balance nz H,add,recover tr h,add_sub_cancel_left]

/-- Trace data plus a known weighted difference recover the Hilbert-Schmidt
overlap. This form allows unequal, nonzero kernel weights. -/
theorem overlap {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x y : E) (a b : ℝ) :
    2*a*b*⟪x,y⟫_ℝ = a^2*⟪x,x⟫_ℝ + b^2*⟪y,y⟫_ℝ - ⟪a • x-b • y,a • x-b • y⟫_ℝ := by
  simp only [inner_sub_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right]
  rw [real_inner_comm y x]
  ring
end Inversion
end
end DDF.UnifiedReality.QuantumAndRelativity.PanelRows
end
