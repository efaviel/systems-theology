import Mathlib

namespace DeckLocal.EightAtSeventeen.Separate

open Finset

theorem sizes_of_eight {J : Type*} [Fintype J] (w : J → ℕ) (total : ∑ q, w q = 8)
    (lower : ∀ q, 2 ≤ w q) (many : 3 ≤ Fintype.card J) :
    (∃ q, w q ≤ 4 ∧ ∀ u, w u=w q → u=q) ∨ (Fintype.card J=4 ∧ ∀ q, w q=2) := by
  classical
  have base := sum_le_sum (s:= (univ : Finset J)) (f:=fun _ => 2) (g:=w) (fun j _ => lower j)
  simp only [sum_const,card_univ,nsmul_eq_mul,total] at base
  change Fintype.card J * 2 ≤ 8 at base
  by_cases four : Fintype.card J=4
  · right
    refine ⟨four,fun q => ?_⟩
    by_contra no
    have more := sum_lt_sum (s:= (univ : Finset J)) (f:=fun _ => 2) (g:=w)
      (fun j _ => lower j) ⟨q,mem_univ _,lt_of_le_of_ne (lower q) (Ne.symm no)⟩
    simp only [sum_const,card_univ,nsmul_eq_mul,total,four] at more
    omega
  · left
    have three : Fintype.card J=3 := by omega
    let e : Fin 3 ≃ J := Fintype.equivOfCardEq (by simpa only [Fintype.card_fin] using three.symm)
    have sum : w (e 0) + w (e 1) + w (e 2) = 8 := by
      have z := (Fintype.sum_equiv e (fun i => w (e i)) w (fun _ => rfl)).trans total
      simpa only [Fin.sum_univ_three] using z
    have l₀ := lower (e 0)
    have l₁ := lower (e 1)
    have l₂ := lower (e 2)
    have special : (w (e 0)≠w (e 1) ∧ w (e 0)≠w (e 2)) ∨
        (w (e 1)≠w (e 0) ∧ w (e 1)≠w (e 2)) ∨ (w (e 2)≠w (e 0) ∧ w (e 2)≠w (e 1)) := by omega
    rcases special with h|h|h
    · refine ⟨e 0,by omega,?_⟩
      intro u same
      obtain ⟨j,rfl⟩ := e.surjective u
      fin_cases j
      · rfl
      · exact False.elim (h.1 same.symm)
      · exact False.elim (h.2 same.symm)
    · refine ⟨e 1,by omega,?_⟩
      intro u same
      obtain ⟨j,rfl⟩ := e.surjective u
      fin_cases j
      · exact False.elim (h.1 same.symm)
      · rfl
      · exact False.elim (h.2 same.symm)
    · refine ⟨e 2,by omega,?_⟩
      intro u same
      obtain ⟨j,rfl⟩ := e.surjective u
      fin_cases j
      · exact False.elim (h.1 same.symm)
      · exact False.elim (h.2 same.symm)
      · rfl

#print axioms sizes_of_eight

end DeckLocal.EightAtSeventeen.Separate
