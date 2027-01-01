import Mathlib.Data.Nat.Find
import Mathlib.Tactic.Linarith

/-! Abstract transfer using integer-valued E(n) = 4F(n) - n(n-3).
An eight-point upper deletion is subsumed by the four-point alternative.
The hypothesis below permits an arbitrary positive ordinary deletion size. -/

namespace Paper7.Transfer

def Deletes (E : ℕ → ℤ) (N : ℕ) : Prop :=
  ∀ n ≥ N, E n ≤ E (n-4) ∨ E n ≤ E (n-6) - 10 ∨
    ∃ t < n, E n ≤ E t - 4 - 2 * ((n:ℤ) - N)

theorem descend {E : ℕ → ℤ} {N : ℕ}
    (big : 9 ≤ N) (del : Deletes E N) (n : ℕ) :
    ∃ t < N, E n ≤ E t := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n < N
    · exact ⟨n, hn, le_rfl⟩
    have aux : ∃ m < n, E n ≤ E m := by
      rcases del n (by omega) with h4 | h6 | ⟨m, hm, e⟩
      · exact ⟨n-4, by omega, h4⟩
      · exact ⟨n-6, by omega, by omega⟩
      · exact ⟨m, hm, by omega⟩
    obtain ⟨m, hm, e⟩ := aux
    obtain ⟨t, ht, h⟩ := ih m hm
    exact ⟨t, ht, e.trans h⟩

theorem stride (E : ℕ → ℤ) (lift4 : ∀ n, E n ≤ E (n+4))
    {t n : ℕ} (htn : t ≤ n) (same : t % 4 = n % 4) : E t ≤ E n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h : t = n
    · rw [h]
    have p := ih (n-4) (by omega) (by omega) (by omega)
    have q := lift4 (n-4)
    rw [show n-4+4=n by omega] at q
    exact p.trans q

theorem compare {E : ℕ → ℤ} {N : ℕ}
    (lift4 : ∀ n, E n ≤ E (n+4))
    (lift6 : ∀ n, E n - 10 ≤ E (n+6))
    (unused : ∀ n, E n + 2 - 2*(n:ℤ) ≤ E (n+1))
    (big : 9 ≤ N) (del : Deletes E N)
    {m : ℕ} (hm : N + 6 ≤ m) (n : ℕ) :
    E n - 2*(N:ℤ) - 6 ≤ E m := by
  obtain ⟨t, ht, hnt⟩ := descend big del n
  have u := unused t
  have a : t % 4 = m % 4 ∨ (t+1) % 4 = m % 4 ∨
      (t+6) % 4 = m % 4 ∨ (t+7) % 4 = m % 4 := by omega
  rcases a with a | a | a | a
  · exact le_trans (by omega : E n - 2*(N:ℤ) - 6 ≤ E t)
      (stride E lift4 (by omega) a)
  · exact le_trans (by omega : E n - 2*(N:ℤ) - 6 ≤ E (t+1))
      (stride E lift4 (by omega) a)
  · have v := lift6 t
    exact le_trans (by omega : E n - 2*(N:ℤ) - 6 ≤ E (t+6))
      (stride E lift4 (by omega) a)
  · have v : E (t+1) - 10 ≤ E (t+7) := lift6 (t+1)
    exact le_trans (by omega : E n - 2*(N:ℤ) - 6 ≤ E (t+7))
      (stride E lift4 (by omega) a)

theorem permanent {E : ℕ → ℤ} {N : ℕ}
    (lift4 : ∀ n, E n ≤ E (n+4))
    (lift6 : ∀ n, E n - 10 ≤ E (n+6))
    (unused : ∀ n, E n + 2 - 2*(n:ℤ) ≤ E (n+1))
    (big : 9 ≤ N) (del : Deletes E N)
    {n : ℕ} (hn : 2*N + 1 < n) :
    E n = E (n-4) := by
  have lower := lift4 (n-4)
  rw [show n-4+4=n by omega] at lower
  apply le_antisymm _ lower
  have cap := compare lift4 lift6 unused big del
    (show N+6 ≤ n-4 by omega)
  rcases del n (by omega) with h4 | h6 | ⟨t, _, h⟩
  · exact h4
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

theorem cutoff {E : ℕ → ℤ} {N : ℕ}
    (lift4 : ∀ n, E n ≤ E (n+4))
    (lift6 : ∀ n, E n - 10 ≤ E (n+6))
    (unused : ∀ n, E n + 2 - 2*(n:ℤ) ≤ E (n+1))
    (big : 9 ≤ N) (del : Deletes E N) (n : ℕ) :
    ∃ t ≤ 2*N + 1, t % 4 = n % 4 ∧ E t = E n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n ≤ 2*N + 1
    · exact ⟨n, hn, rfl, rfl⟩
    obtain ⟨t, ht, same, eq⟩ := ih (n-4) (by omega)
    exact ⟨t, ht, by omega, eq.trans
      (permanent lift4 lift6 unused big del (by omega : 2*N + 1 < n)).symm⟩

#print axioms descend
#print axioms stride
#print axioms compare
#print axioms permanent
#print axioms cutoff

end Paper7.Transfer
