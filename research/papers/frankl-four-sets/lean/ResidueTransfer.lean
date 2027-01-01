import Transfer
import Mathlib.Tactic.Ring

/-! The four-divisibility of the actual integer excess improves the
abstract cutoff by one. This file uses the corrected unused-point cost. -/

namespace Paper7.Transfer

def FourSteps (E : ℕ → ℤ) : Prop :=
  ∀ n ≥ 4, ∃ z : ℤ, E n - E (n-4) = 4*z

theorem actualSteps (F : ℕ → ℕ) :
    FourSteps (fun n => 4*(F n : ℤ) - (n:ℤ)*((n:ℤ)-3)) := by
  intro n hn
  refine ⟨(F n : ℤ) - F (n-4) - (2*(n:ℤ)-7), ?_⟩
  have h : ((n-4 : ℕ) : ℤ) = (n:ℤ)-4 := by omega
  simp only [h]
  ring

theorem actualUnused (F : ℕ → ℕ) (grow : ∀ n, F n ≤ F (n+1)) (n : ℕ) :
    4*(F n : ℤ) - (n:ℤ)*((n:ℤ)-3) + 2 - 2*(n:ℤ) ≤
    4*(F (n+1) : ℤ) - ((n+1:ℕ):ℤ)*(((n+1:ℕ):ℤ)-3) := by
  have g : (F n : ℤ) ≤ (F (n+1) : ℤ) := by exact_mod_cast grow n
  have h : ((n+1 : ℕ) : ℤ) = (n:ℤ)+1 := by omega
  rw [h]
  linarith

theorem multiplesPermanent {E : ℕ → ℤ} {N : ℕ}
    (lift4 : ∀ n, E n ≤ E (n+4))
    (lift6 : ∀ n, E n - 10 ≤ E (n+6))
    (unused : ∀ n, E n + 2 - 2*(n:ℤ) ≤ E (n+1))
    (big : 9 ≤ N) (del : Deletes E N) (steps : FourSteps E)
    {n : ℕ} (hn : 2*N < n) :
    E n = E (n-4) := by
  have lower := lift4 (n-4)
  rw [show n-4+4=n by omega] at lower
  obtain ⟨z, hz⟩ := steps n (by omega)
  have cap := compare lift4 lift6 unused big del
    (show N+6 ≤ n-4 by omega)
  rcases del n (by omega) with h4 | h6 | ⟨t, _, h⟩
  · omega
  · rcases del (n-6) (by omega) with k4 | k6 | ⟨t, _, k⟩
    · have p := lift6 (n-6-4)
      rw [show n-6-4+6=n-4 by omega] at p
      omega
    · have p := stride E lift4 (t := n-6-6) (n := n-4) (by omega) (by omega)
      omega
    · have p := cap t
      omega
  · have p := cap t
    omega

theorem multiplesCutoff {E : ℕ → ℤ} {N : ℕ}
    (lift4 : ∀ n, E n ≤ E (n+4))
    (lift6 : ∀ n, E n - 10 ≤ E (n+6))
    (unused : ∀ n, E n + 2 - 2*(n:ℤ) ≤ E (n+1))
    (big : 9 ≤ N) (del : Deletes E N) (steps : FourSteps E) (n : ℕ) :
    ∃ t ≤ 2*N, t % 4 = n % 4 ∧ E t = E n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n ≤ 2*N
    · exact ⟨n, hn, rfl, rfl⟩
    obtain ⟨t, ht, same, eq⟩ := ih (n-4) (by omega)
    exact ⟨t, ht, by omega, eq.trans
      (multiplesPermanent lift4 lift6 unused big del steps (by omega : 2*N < n)).symm⟩

#print axioms actualSteps
#print axioms actualUnused
#print axioms multiplesPermanent
#print axioms multiplesCutoff

end Paper7.Transfer
