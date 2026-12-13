import FCDesign.Composition

namespace FCDesign

open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny

/-! ## The two residue classes of a fixed parity

Normalize by the quadratic whose four-step increment is exactly 2n + 1.
A six-step increment then loses at most ten units of this normalization.
This relates residue classes that the four-step recurrence alone separates.
-/

/-- Four times the excess above the baseline (n² - 3n)/4. -/
noncomputable def excess (n : ℕ) := 4 * fcFour n + 3 * n - n * n

private theorem baseline : ∀ n, n * n ≤ 4 * fcFour n + 3 * n
  | 0 => by omega
  | 1 => by omega
  | 2 => by omega
  | 3 => by omega
  | n+4 => by nlinarith only [baseline n, frankl_fc_four_threshold_recurrence n]

/-- The subtraction in the definition of excess is exact at every order. -/
theorem excess_eq (n : ℕ) : excess n + n * n = 4 * fcFour n + 3 * n :=
  Nat.sub_add_cancel (baseline n)

theorem excess_four (n : ℕ) : excess n ≤ excess (n+4) := by
  nlinarith only [excess_eq n,excess_eq (n+4),frankl_fc_four_threshold_recurrence n]

theorem excess_six (n : ℕ) : excess n ≤ excess (n+6) + 10 := by
  nlinarith only [excess_eq n,excess_eq (n+6),prepend_six n]

/-- A single improvement propagates to every larger order of that parity
from six points onward, at a uniformly bounded cost. -/
theorem propagate (n : ℕ) : ∀ m, excess n ≤ excess (n+6+2*m) + 10
  | 0 => by simpa using excess_six n
  | 1 => by
    have h := (excess_four n).trans (excess_four (n+4))
    change excess n ≤ excess (n+4+4) + 10
    omega
  | m+2 => by
    have h := propagate n m
    have step := excess_four (n+6+2*m)
    rw [show n+6+2*(m+2) = n+6+2*m+4 by omega]
    omega

private theorem plateau {g : ℕ → ℕ} (hg : Monotone g)
    {C : ℕ} (bd : ∀ j, g j ≤ C) :
    ∃ N, ∀ j ≥ N, g j = g N := by
  classical
  let P := fun v => ∃ j, g j = v
  let top := Nat.findGreatest P C
  have htop : P top := Nat.findGreatest_spec (bd 0) (show P (g 0) from ⟨0,rfl⟩)
  obtain ⟨N,hN⟩ := htop
  refine ⟨N,fun j hj => le_antisymm ?_ (hg hj)⟩
  rw [hN]
  exact Nat.le_findGreatest (bd j) (show P (g j) from ⟨j,rfl⟩)

private theorem stable_excess (r : ℕ) {C : ℕ} (bd : ∀ j, excess (r+2*j) ≤ C) :
    ∃ N, ∀ j ≥ N, excess (r+2*j+4) = excess (r+2*j) := by
  let g (j : ℕ) := excess (r+2*j) + excess (r+2*(j+1))
  have hg : Monotone g := by
    apply monotone_nat_of_le_succ
    intro j
    dsimp only [g]
    rw [show r+2*(j+1+1) = r+2*j+4 by omega]
    have step := excess_four (r+2*j)
    omega
  obtain ⟨N,hN⟩ := plateau hg (C := C+C) (fun j => Nat.add_le_add (bd j) (bd (j+1)))
  refine ⟨N,fun j hj => ?_⟩
  have eq := (hN (j+1) (by omega)).trans (hN j hj).symm
  dsimp only [g] at eq
  rw [show r+2*(j+1+1) = r+2*j+4 by omega] at eq
  omega

/-- For either parity separately, the four-step recurrence is eventually
exact with the two alternating excess values at distance at most ten, or
the excess tends to infinity throughout that parity. -/
theorem parity_dichotomy (r : ℕ) :
    (∃ N, ∀ j ≥ N,
      fcFour (r+2*j+4) = fcFour (r+2*j) + 2*(r+2*j) + 1 ∧
      excess (r+2*j) ≤ excess (r+2*j+2) + 10 ∧
      excess (r+2*j+2) ≤ excess (r+2*j) + 10) ∨
    (∀ b : ℕ, ∃ N, ∀ j ≥ N, b ≤ excess (r+2*j)) := by
  by_cases bounded : ∃ C, ∀ j, excess (r+2*j) ≤ C
  · obtain ⟨C,hC⟩ := bounded
    obtain ⟨N,hN⟩ := stable_excess r hC
    refine Or.inl ⟨N,fun j hj => ?_⟩
    have eq := hN j hj
    have eq1 := hN (j+1) (by omega)
    have eq2 := hN (j+2) (by omega)
    rw [show r+2*(j+1) = r+2*j+2 by omega] at eq1
    rw [show r+2*(j+2) = r+2*j+4 by omega] at eq2
    have pa := excess_six (r+2*j)
    have pb := excess_six (r+2*j+2)
    change excess (r+2*j+6) = excess (r+2*j+2) at eq1
    change excess (r+2*j+2+6) = excess (r+2*j+4) at eq2
    rw [eq1] at pa
    rw [eq2,eq] at pb
    refine ⟨?_,pa,pb⟩
    nlinarith only [eq,excess_eq (r+2*j),excess_eq (r+2*j+4)]
  · push Not at bounded
    refine Or.inr (fun b => ?_)
    obtain ⟨k,hk⟩ := bounded (b+10)
    refine ⟨k+3,fun j hj => ?_⟩
    have h := propagate (r+2*k) (j-(k+3))
    rw [show r+2*k+6+2*(j-(k+3)) = r+2*j by omega] at h
    omega

/-- Iteration with r identical mixed prefixes. The quadratic contribution
counts a triple in an earlier prefix extended by a point of a later one. -/
theorem iterate_mixed {k : ℕ} (A Q : Family (Fin k)) (n r : ℕ)
    (hA : ∀ p ∈ A, p.card = 3) (hQ : FourUniform Q)
    (hP : PoonenNonFC (A ∪ Q)) :
    fcFour n + r * (A.card * n + Q.card) + r.choose 2 * A.card * k ≤
      fcFour (n+r*k) := by
  induction r with
  | zero => simp
  | succ r ih =>
    have step := mixed_recurrence A Q (n+r*k) hA hQ hP
    rw [Nat.succ_mul r k,← Nat.add_assoc n (r*k) k,Nat.choose_succ_succ r 1,Nat.choose_one_right]
    nlinarith only [ih,step]

end FCDesign
