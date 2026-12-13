import DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCDesign.SatelliteOrder

/-!
# Prefix areas for two disjoint classes of heavy triples

The first class has maximum degree three and uses at least five vertices
per three triples. The second has maximum degree two and uses at least
three vertices per two triples. The integrated second-vertex profile
has coefficient at most 33/68.
-/

namespace FCProjection

open Finset
open FCDesign.SatelliteOrder
open FCAsym (deg)

private theorem range_triangle (m : ℕ) : 2*(∑ j ∈ range m, j)+m = m^2 := by
  induction m with
  | zero => simp
  | succ k ih => rw [sum_range_succ]; nlinarith

private theorem repeat_seventeen (n : ℕ) (f : ℕ → ℕ) :
    (∑ j ∈ range (17*n), 17*f (j/17)) = 289*(∑ p ∈ range n, f p) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, sum_range_add, ih]
    have r : (∑ j ∈ range 17, 17*f ((17*k+j)/17)) = 289*f k := by
      calc
        _ = ∑ _j ∈ range 17, 17*f k := by
          apply sum_congr rfl
          intro j hj
          have h : (17*k+j)/17 = k := by have := mem_range.mp hj; omega
          rw [h]
        _ = _ := by simp; ring
    rw [r, sum_range_succ]
    ring

/-- Three prefix bounds with a common budget give the optimized integral
coefficient, with no rounding loss at finite order. -/
theorem mixed_area {n B D : ℕ} (f : ℕ → ℕ)
    (early : ∀ p < n, 2*f p ≤ 3*p)
    (middle : ∀ p < n, 3*f p ≤ 3*p+B)
    (late : ∀ p < n, f p ≤ B+D)
    (budget : 10*B+9*D ≤ 6*n) :
    68*(∑ p ∈ range n, f p) ≤ 33*n^2 := by
  let g := fun j => 17*f (j/17)
  let A := ∑ j ∈ range (5*n), g j
  let M := ∑ j ∈ range (3*n), g (5*n+j)
  let C := ∑ j ∈ range (9*n), g (8*n+j)
  let U := fun m => ∑ j ∈ range m, j
  have first : ∀ j < 17*n, 2*g j ≤ 3*j := by
    intro j hj
    have := early (j/17) (by omega)
    dsimp [g]
    omega
  have second : ∀ j < 17*n, 3*g j ≤ 3*j+17*B := by
    intro j hj
    have := middle (j/17) (by omega)
    dsimp [g]
    omega
  have third : ∀ j < 17*n, g j ≤ 17*(B+D) := by
    intro j hj
    have := late (j/17) (by omega)
    dsimp [g]
    omega
  have a : 2*A ≤ 3*U (5*n) := by
    simp only [A,U,mul_sum]
    apply sum_le_sum
    intro j hj
    exact first j (by have := mem_range.mp hj; omega)
  have m : 3*M ≤ 45*n^2+3*U (3*n)+51*n*B := by
    calc
      _ = ∑ j ∈ range (3*n), 3*g (5*n+j) := by rw [← mul_sum]
      _ ≤ ∑ j ∈ range (3*n), (3*(5*n+j)+17*B) := by
        apply sum_le_sum
        intro j hj
        exact second _ (by have := mem_range.mp hj; omega)
      _ = _ := by
        rw [show 3*U (3*n) = ∑ j ∈ range (3*n), 3*j from by simp only [U, mul_sum]]
        simp [mul_add, sum_add_distrib]
        ring
  have c : C ≤ 153*n*(B+D) := by
    calc
      _ ≤ ∑ _j ∈ range (9*n), 17*(B+D) := by
        apply sum_le_sum
        intro j hj
        exact third _ (by have := mem_range.mp hj; omega)
      _ = _ := by simp; ring
  have sp : (∑ j ∈ range (17*n), g j) = A+M+C := by
    calc
      _ = (∑ j ∈ range (8*n), g j)+C := by
        simp only [C, ← sum_range_add]
        congr 2
        omega
      _ = A+M+C := by
        simp only [A, M, ← sum_range_add]
        congr 4
        omega
  have u : 2*U (5*n)+5*n = (5*n)^2 := range_triangle _
  have v : 2*U (3*n)+3*n = (3*n)^2 := range_triangle _
  have w := Nat.mul_le_mul_left (17*n) budget
  have main : 4*(A+M+C)+21*n ≤ 561*n^2 := by
    nlinarith only [a,m,c,u,v,w]
  rw [← sp] at main
  change 4*(∑ j ∈ range (17*n), 17*f (j/17))+21*n ≤ _ at main
  rw [repeat_seventeen] at main
  omega

/-- Pointwise form of the degree and support budgets, with independent
counts for the two classes at every prefix. -/
theorem mixed_area_parts {n B D : ℕ} (a b u v : ℕ → ℕ)
    (size : ∀ p < n, u p+v p ≤ p)
    (frontA : ∀ p < n, 2*a p ≤ 3*u p)
    (frontB : ∀ p < n, b p ≤ v p)
    (totalA : ∀ p < n, a p ≤ B)
    (totalB : ∀ p < n, b p ≤ D)
    (budget : 10*B+9*D ≤ 6*n) :
    68*(∑ p ∈ range n, (a p+b p)) ≤ 33*n^2 := by
  apply mixed_area (B := B) (D := D) _ _ _ _ budget
  · intro p hp
    have := size p hp
    have := frontA p hp
    have := frontB p hp
    omega
  · intro p hp
    have := size p hp
    have := frontA p hp
    have := frontB p hp
    have := totalA p hp
    omega
  · intro p hp
    exact Nat.add_le_add (totalA p hp) (totalB p hp)


end FCProjection
