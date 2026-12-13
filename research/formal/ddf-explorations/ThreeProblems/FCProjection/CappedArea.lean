import FCProjection.MixedArea

/-!
# A prefix profile bounded by its argument and a fixed capacity

For heavy stars whose regular fibers contribute at most two triples,
the star and degree-two systems spend at most one triple per prefix
point. A positive density of stars improves the resulting coefficient.
-/

namespace FCProjection

open Finset

theorem capped_area {n t : ℕ} (f : ℕ → ℕ) (ht : t ≤ n)
    (front : ∀ p < n, f p ≤ p) (cap : ∀ p < n, f p ≤ t) :
    2*(∑ p ∈ range n, f p)+t*(t+1) ≤ 2*n*t := by
  let k := n-t
  have eq : t+k = n := by dsimp [k]; omega
  have split : (∑ p ∈ range n, f p) =
      (∑ p ∈ range t, f p)+∑ j ∈ range k, f (t+j) := by
    rw [← sum_range_add, eq]
  have early : (∑ p ∈ range t, f p) ≤ ∑ p ∈ range t, p :=
    sum_le_sum fun p hp => front p (lt_of_lt_of_le (mem_range.mp hp) ht)
  have late : (∑ j ∈ range k, f (t+j)) ≤ k*t := by
    calc
      _ ≤ ∑ _j ∈ range k, t := by
        apply sum_le_sum
        intro j hj
        exact cap _ (by have := mem_range.mp hj; omega)
      _ = _ := by simp
  have tri (m : ℕ) : 2*(∑ j ∈ range m, j)+m = m^2 := by
    induction m with
    | zero => simp
    | succ j ih => rw [sum_range_succ]; nlinarith
  rw [split, ← eq]
  nlinarith only [early,late,tri t]

/-- If X points belong to three-triple stars, their two-triple caps
give 15t+4X ≤ 10n. The explicit X terms quantify the improvement. -/
theorem capped_mixed_area {n t X : ℕ} (f : ℕ → ℕ)
    (front : ∀ p < n, f p ≤ p) (cap : ∀ p < n, f p ≤ t)
    (budget : 15*t+4*X ≤ 10*n) :
    225*(∑ p ∈ range n, f p)+20*n*X+8*X^2 ≤ 100*n^2 := by
  have a := capped_area f (show t ≤ n by omega) front cap
  zify at a budget ⊢
  have left : 0 ≤ 10*(n : ℤ)-4*X-15*t := by linarith only [budget]
  have right : 0 ≤ 20*(n : ℤ)+4*X-15*t := by
    have hx : 0 ≤ (X : ℤ) := by positivity
    have hn : 0 ≤ (n : ℤ) := by positivity
    linarith only [budget,hx,hn]
  have ht : 0 ≤ (t : ℤ) := by positivity
  nlinarith only [a, mul_nonneg left right, ht]

#print axioms capped_area
#print axioms capped_mixed_area

end FCProjection
