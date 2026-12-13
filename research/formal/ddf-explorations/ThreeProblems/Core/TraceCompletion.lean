import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic

/-! For two bases with the same Gram matrix, equal operator trace recovers
one missing diagonal entry of a paired observation matrix. -/

namespace ThreeProblems.Core.TraceCompletion

open Matrix
open scoped BigOperators

variable {n : ℕ}
abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℚ

private theorem sandwich (C A H : Mat n) :
    C * (A * H * A.transpose) * C.transpose =
      (C*A) * H * (C*A).transpose := by
  simp only [Matrix.transpose_mul, Matrix.mul_assoc]

/-- Two arbitrary rational operators are compared through bases A and B.
The last weighted entry is forced by the trace and the ordinary Gram data. -/
theorem one_missing (p : Fin n) (A B C H K : Mat n)
    (inverse : C*A=1) (gram : A*A.transpose = B*B.transpose) (traceEq : H.trace=K.trace)
    (except : ∀ i j, i≠p ∨ j≠p →
      (A*H*A.transpose) i j = (B*K*B.transpose) i j) :
    A*H*A.transpose = B*K*B.transpose := by
  classical
  let U := C*B
  have ortho : U*U.transpose=1 := by
    calc
      _ = C*(B*B.transpose)*C.transpose := by simp only [U,Matrix.transpose_mul,Matrix.mul_assoc]
      _ = C*(A*A.transpose)*C.transpose := by rw [gram]
      _ = (C*A)*(C*A).transpose := by simp only [Matrix.transpose_mul,Matrix.mul_assoc]
      _ = 1 := by simp [inverse]
  have invU : U.transpose*U=1 := mul_eq_one_comm.mp ortho
  have sameTrace : (U*K*U.transpose).trace=K.trace := by
    rw [Matrix.trace_mul_comm (U*K) U.transpose, ← Matrix.mul_assoc, invU, one_mul]
  let Z := A*H*A.transpose - B*K*B.transpose
  have smallTrace : (C*Z*C.transpose).trace=0 := by
    have mat : C*Z*C.transpose = H - U*K*U.transpose := by
      simp only [Z, mul_sub, sub_mul, sandwich, inverse, Matrix.transpose_one, one_mul, mul_one, U]
    rw [mat, Matrix.trace_sub, traceEq, sameTrace, sub_self]
  let z := Z p p
  have sparse (i j : Fin n) : Z i j = if i=p then (if j=p then z else 0) else 0 := by
    by_cases hi : i=p <;> by_cases hj : j=p
    · simp [hi,hj,z]
    · simp [Z,hi,hj,except p j (Or.inr hj)]
    · simp [Z,hi,hj,except i p (Or.inl hi)]
    · simp [Z,hi,except i j (Or.inl hi)]
  have diag (i : Fin n) : (C*Z*C.transpose) i i = C i p * C i p * z := by
    simp [Matrix.mul_apply, Matrix.transpose_apply, sparse, mul_ite, mul_assoc, mul_comm,
      mul_left_comm]
  have R : (∑ i, C i p * C i p) * z = 0 := by
    simpa only [Matrix.trace, Matrix.diag_apply, diag, Finset.sum_mul] using smallTrace
  have occupied : ∃ i, C i p ≠ 0 := by
    by_contra! empty
    have ac : A*C=1 := mul_eq_one_comm.mp inverse
    have hp := congrArg (fun M : Mat n => M p p) ac
    simp [Matrix.mul_apply, empty] at hp
  obtain ⟨i,hi⟩ := occupied
  have positive : 0 < ∑ j : Fin n, C j p * C j p :=
    Finset.sum_pos' (fun j _ => mul_self_nonneg (C j p))
      ⟨i, Finset.mem_univ i, mul_self_pos.mpr hi⟩
  have hz := (mul_eq_zero.mp R).resolve_left (ne_of_gt positive)
  ext i j
  have d0 : Z i j = 0 := by simp [sparse,hz]
  exact sub_eq_zero.mp d0

#print axioms one_missing

end ThreeProblems.Core.TraceCompletion
