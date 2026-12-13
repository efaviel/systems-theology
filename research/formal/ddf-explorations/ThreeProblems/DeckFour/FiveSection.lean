import DeckFour.Cover

namespace FiveCover

open DeckFour

def Section (p : ℕ → Bool) (a b : ℕ) : Prop :=
  ∀ i : ℕ, a ≤ i → i < b → p i = true

theorem test_section {p : ℕ → Bool} {a b : ℕ}
    (h : upto (b-a) (fun i => p (a+i)) = true) : Section p a b := by
  intro i hi hj
  have hm := upto_sound h ⟨i-a, by omega⟩
  exact (show a + (i-a) = i by omega) ▸ hm

theorem combine_sections {p : ℕ → Bool} {a b c : ℕ}
    (h₁ : Section p a b) (h₂ : Section p b c) : Section p a c := by
  intro i hi hj
  by_cases h : i<b
  · exact h₁ i hi h
  · exact h₂ i (by omega) hj

end FiveCover
