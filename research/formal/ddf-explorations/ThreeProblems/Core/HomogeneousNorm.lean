import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Matrix.Notation
import Mathlib.Tactic

/-! A finite norm obstruction for the ordinary nine-card homogeneous set counts. -/

namespace ThreeProblems.HomogeneousNorm

private def col : Fin 13 → ℤ := ![1,-9,35,-75,90,-42,-42,90,-75,35,-9,1,0]
private def shifted : Fin 13 → ℤ := ![0,1,-9,35,-75,90,-42,-42,90,-75,35,-9,1]
private def plusSign : Fin 13 → ℤ := ![1,-1,1,-1,1,1,-1,1,1,-1,1,-1,1]
private def minusSign : Fin 13 → ℤ := ![1,-1,1,-1,1,-1,0,1,-1,1,-1,1,-1]

def coeffNorm (a b : ℤ) : ℤ := ∑ i, |a*col i+b*shifted i|

private theorem row_bound (s : Fin 13 → ℤ) (small : ∀ i, |s i| ≤ 1)
    (a b : ℤ) :
    |a*(∑ i, s i*col i)+b*(∑ i, s i*shifted i)| ≤ coeffNorm a b := by
  have eq : ∑ i, s i*(a*col i+b*shifted i) =
      a*(∑ i, s i*col i)+b*(∑ i, s i*shifted i) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [← eq]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  apply Finset.sum_le_sum
  intro i _
  rw [abs_mul]
  simpa using mul_le_mul_of_nonneg_right (small i) (abs_nonneg (a*col i+b*shifted i))

theorem nonzero_norm {a b : ℤ} (nz : a ≠ 0 ∨ b ≠ 0) : 360 ≤ coeffNorm a b := by
  have ha := row_bound plusSign (by decide +kernel) a b
  have hb := row_bound minusSign (by decide +kernel) a b
  have plusA : (∑ i, plusSign i*col i) = 180 := by decide +kernel
  have plusB : (∑ i, plusSign i*shifted i) = 180 := by decide +kernel
  have minusA : (∑ i, minusSign i*col i) = 462 := by decide +kernel
  have minusB : (∑ i, minusSign i*shifted i) = -462 := by decide +kernel
  rw [plusA,plusB,abs_le] at ha
  rw [minusA,minusB,abs_le] at hb
  omega

#print axioms nonzero_norm

end ThreeProblems.HomogeneousNorm
