import Transfer
import Mathlib.Tactic.Ring

/-! A sufficient test on a measured window of four excess values. -/
namespace Paper7.Transfer

def lastAt (T n : ℕ) : ℕ := n % 4 + 4 * ((T - n%4)/4)
def predValue (E : ℕ → ℤ) (T n : ℕ) : ℤ :=
  max (E (lastAt T n)) (E (lastAt T (n+2)) - 10)

def compat (E : ℕ → ℤ) : Prop :=
  (∀ n m : ℕ, n%4 = m%4 → ∃ z : ℤ, E n = E m + 4*z) ∧
  (∀ n m : ℕ, n%4 = (m+2)%4 → ∃ z : ℤ, E n = E m - 10 + 4*z)

theorem actualCompat (F : ℕ → ℕ) :
    compat (fun n => 4*(F n : ℤ) - (n:ℤ)*((n:ℤ)-3)) := by
  constructor
  · intro n m h
    have claim : ∃ z : ℤ, (n:ℤ) = (m:ℤ)+4*z :=
      ⟨(n:ℤ)/4-(m:ℤ)/4, by omega⟩
    obtain ⟨z, hz⟩ := claim
    refine ⟨(F n:ℤ) - F m - z*((n:ℤ)+m-3), ?_⟩
    simp only [hz]
    ring
  · intro n m h
    have claim : ∃ z : ℤ, (n:ℤ) = (m:ℤ)+2+4*z :=
      ⟨(n:ℤ)/4-((m:ℤ)+2)/4, by omega⟩
    obtain ⟨z, hz⟩ := claim
    refine ⟨(F n:ℤ) - F m - z*((n:ℤ)+m-3) - m + 3 - 2*z, ?_⟩
    simp only [hz]
    ring

theorem compatPrediction {E : ℕ → ℤ} (hc : compat E) (T n : ℕ) :
    ∃ z : ℤ, E n = predValue E T n + 4*z := by
  unfold predValue
  rcases le_total (E (lastAt T (n+2)) - 10) (E (lastAt T n)) with h | h
  · rw [max_eq_left h]
    exact hc.1 n _ (by unfold lastAt; omega)
  · rw [max_eq_right h]
    exact hc.2 n _ (by unfold lastAt; omega)

theorem predTop {E : ℕ → ℤ} {T : ℕ} {M : ℤ}
    (top : ∀ n, T-3 ≤ n → n ≤ T → E n ≤ M) (ht : 3 ≤ T) (n : ℕ) :
    predValue E T n ≤ M := by
  have h : ∀ j, E (lastAt T j) ≤ M := fun j => top _ (by unfold lastAt; omega)
    (by unfold lastAt; omega)
  unfold predValue
  exact max_le (h n) (by have := h (n+2); omega)

theorem upperFromFour {E : ℕ → ℤ} {T N : ℕ} {M : ℤ}
    (lift4 : ∀ n, E n ≤ E (n+4)) (del : Deletes E N) (hc : compat E)
    (ht : 8 ≤ T) (ready : N ≤ T+1)
    (top : ∀ n, T-3 ≤ n → n ≤ T → E n ≤ M)
    (crit : ∀ n, T < n → n ≤ T+4 →
      M - 4 - 2*((n:ℤ)-N) < predValue E T n + 4) (n : ℕ) :
    E n ≤ predValue E T n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h : n ≤ T
    · apply le_trans _ (le_max_left _ _)
      exact stride E lift4 (by unfold lastAt; omega) (by unfold lastAt; omega)
    rcases del n (by omega) with h4 | h6 | ⟨t, ht', htE⟩
    · have e : predValue E T (n-4) = predValue E T n := by
        have a : lastAt T (n-4) = lastAt T n := by unfold lastAt; omega
        have b : lastAt T (n-4+2) = lastAt T (n+2) := by unfold lastAt; omega
        unfold predValue
        rw [a,b]
      exact h4.trans ((ih (n-4) (by omega)).trans e.le)
    · have e : predValue E T (n-6) - 10 ≤ predValue E T n := by
        have a : lastAt T (n-6) = lastAt T (n+2) := by unfold lastAt; omega
        have b : lastAt T (n-6+2) = lastAt T n := by unfold lastAt; omega
        unfold predValue
        rw [a,b]
        omega
      have i := ih (n-6) (by omega)
      omega
    · let j := lastAt (T+4) n
      have j1 : T < j := by unfold j lastAt; omega
      have j2 : j ≤ T+4 := by unfold j lastAt; omega
      have j3 : j ≤ n := by unfold j lastAt; omega
      have same : predValue E T j = predValue E T n := by
        have a : lastAt T j = lastAt T n := by unfold j lastAt; omega
        have b : lastAt T (j+2) = lastAt T (n+2) := by unfold j lastAt; omega
        unfold predValue
        rw [a,b]
      have c := crit j j1 j2
      rw [same] at c
      have u := (ih t ht').trans (predTop top (by omega) t)
      obtain ⟨z, hz⟩ := compatPrediction hc T n
      omega

theorem eventualFour {E : ℕ → ℤ} {T N : ℕ} {M : ℤ}
    (lift4 : ∀ n, E n ≤ E (n+4))
    (lift6 : ∀ n, E n - 10 ≤ E (n+6)) (del : Deletes E N) (hc : compat E)
    (ht : 8 ≤ T) (ready : N ≤ T+1)
    (top : ∀ n, T-3 ≤ n → n ≤ T → E n ≤ M)
    (crit : ∀ n, T < n → n ≤ T+4 →
      M - 4 - 2*((n:ℤ)-N) < predValue E T n + 4) {n : ℕ} (large : T+6 ≤ n) :
    E n = predValue E T n := by
  apply le_antisymm (upperFromFour lift4 del hc ht ready top crit n)
  apply max_le
  · exact stride E lift4 (by unfold lastAt; omega) (by unfold lastAt; omega)
  · exact (lift6 (lastAt T (n+2))).trans
      (stride E lift4 (by unfold lastAt; omega) (by unfold lastAt; omega))

#print axioms actualCompat
#print axioms compatPrediction
#print axioms predTop
#print axioms upperFromFour
#print axioms eventualFour

end Paper7.Transfer
