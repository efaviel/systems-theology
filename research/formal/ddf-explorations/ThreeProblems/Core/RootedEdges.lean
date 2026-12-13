import Mathlib.LinearAlgebra.Matrix.BilinearForm

/-! Ordered edge totals on a spanning family of point functions determine
all comparisons after the values of those functions have been aligned. -/

namespace ThreeProblems.Core.RootedEdges

open scoped BigOperators

variable {n : ℕ} {I : Type*}

noncomputable def matrix (r : Fin n → Fin n → Prop) [DecidableRel r] :
    Matrix (Fin n) (Fin n) ℚ := fun x y => if r x y then 1 else 0

private theorem sum_matrix (r : Fin n → Fin n → Prop) [DecidableRel r] (f g : Fin n → ℚ) :
    Matrix.toBilin' (matrix r) f g =
      ∑ x, ∑ y, if r x y then f x * g y else 0 := by
  classical
  rw [Matrix.toBilin'_apply]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  by_cases h : r x y <;> simp [matrix, h]

private theorem sum_relabel (s : Fin n → Fin n → Prop) [DecidableRel s] (e : Fin n ≃ Fin n)
    (f g : Fin n → ℚ) :
    (∑ x, ∑ y, if s (e x) (e y) then f (e x) * g (e y) else 0) =
      ∑ x, ∑ y, if s x y then f x * g y else 0 := by
  classical
  calc
    _ = ∑ x, ∑ y, if s (e x) y then f (e x) * g y else 0 := by
      apply Finset.sum_congr rfl
      intro x _
      exact e.sum_comp (fun y => if s (e x) y then f (e x) * g y else 0)
    _ = _ := e.sum_comp (fun x => ∑ y, if s x y then f x * g y else 0)

theorem recover (r s : Fin n → Fin n → Prop) [DecidableRel r] [DecidableRel s]
    (A B : I → Fin n → ℚ) (e : Fin n ≃ Fin n)
    (spans : Submodule.span ℚ (Set.range A) = ⊤) (matched : ∀ i x, A i x = B i (e x))
    (edge : ∀ i j, (∑ x, ∑ y, if r x y then A i x * A j y else 0) =
      ∑ x, ∑ y, if s x y then B i x * B j y else 0) :
    ∀ x y, r x y ↔ s (e x) (e y) := by
  classical
  let t (x y : Fin n) := s (e x) (e y)
  have hpair (i j : I) :
      Matrix.toBilin' (matrix r) (A i) (A j) =
        Matrix.toBilin' (matrix t) (A i) (A j) := by
    rw [sum_matrix, sum_matrix, edge]
    simp only [t, matched]
    exact (sum_relabel s e (B i) (B j)).symm
  have forms : Matrix.toBilin' (matrix r) = Matrix.toBilin' (matrix t) :=
    LinearMap.ext_on_range spans (fun i => LinearMap.ext_on_range spans (hpair i))
  have hm : matrix r = matrix t := Matrix.toBilin'.injective forms
  intro x y
  have h := congrFun (congrFun hm x) y
  by_cases h₁ : r x y <;> by_cases h₂ : s (e x) (e y) <;> simp_all [matrix, t]

#print axioms recover

end ThreeProblems.Core.RootedEdges
