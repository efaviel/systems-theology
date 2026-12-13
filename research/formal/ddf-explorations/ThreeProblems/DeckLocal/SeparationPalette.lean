import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-! Interpolation of a prescribed finite tuple of integer colors from
signed product moments. Only the number of source colors and labels
enter the required degree. -/

namespace DeckLocal.Separation

open Finset

theorem transfer_colored_tuple {I A B : Type} [Fintype I]
    (X : Finset A) (Y : Finset B) (u : A → I → ℤ) (v : B → I → ℤ)
    (D : Finset ℤ) (contained : ∀ a ∈ X, ∀ i, u a i ∈ D)
    (a₀ : A) (start : a₀ ∈ X) (m : ℕ) (squares : 2*D.card ≤ m)
    (interpolation : Fintype.card I*(D.card-1) ≤ m)
    (same : ∀ (J : Type) [Fintype J] (pick : J → I) (cut : J → ℤ), Fintype.card J ≤ m →
      (∑ a ∈ X, ∏ j, (u a (pick j)-cut j)) = ∑ b ∈ Y, ∏ j, (v b (pick j)-cut j)) :
    ∃ b ∈ Y, v b = u a₀ := by
  classical
  let vanish (z : ℤ) := ∏ d : ↥D, (z-d.1)
  have doubled (z : ℤ) : (∏ p : Bool × ↥D, (z-p.2.1)) = (vanish z)^2 := by
    rw [Fintype.prod_prod_type]
    simp [vanish,sq]
  have roots (z : ℤ) : vanish z = 0 ↔ z ∈ D := by
    constructor
    · intro zero
      obtain ⟨d,_,he⟩ := prod_eq_zero_iff.mp zero
      exact (sub_eq_zero.mp he).symm ▸ d.2
    · intro hz
      exact prod_eq_zero (mem_univ (⟨z,hz⟩ : ↥D)) (sub_self z)
  have inY (b : B) (hb : b ∈ Y) (i : I) : v b i ∈ D := by
    have e := same (Bool × ↥D) (fun _ => i) (fun j => j.2.1) (by simpa using squares)
    simp only [doubled] at e
    have left : (∑ a ∈ X, (vanish (u a i))^2) = 0 := sum_eq_zero fun a ha => by
      rw [(roots _).2 (contained a ha i)]
      decide
    have each := (sum_eq_zero_iff_of_nonneg (fun z _ => sq_nonneg (vanish (v z i)))).mp
      (e.symm.trans left) b hb
    exact (roots _).1 (by nlinarith only [each])
  let J := Σ i : I, ↥(D.erase (u a₀ i))
  let pick (j : J) := j.1
  let cut (j : J) := j.2.1
  let value (w : I → ℤ) := ∏ j : J, (w (pick j)-cut j)
  have cardJ : Fintype.card J = Fintype.card I*(D.card-1) := by
    simp [J,Fintype.card_sigma,card_erase_of_mem (contained a₀ start _)]
  have test (w : I → ℤ) (support : ∀ i, w i ∈ D) : value w ≠ 0 ↔ w = u a₀ := by
    constructor
    · intro nz
      funext i
      by_contra mismatch
      let j : J := ⟨i,⟨w i,mem_erase.mpr ⟨mismatch,support i⟩⟩⟩
      exact nz (prod_eq_zero (mem_univ j) (sub_self (w i)))
    · rintro rfl
      exact prod_ne_zero_iff.mpr fun j _ =>
        sub_ne_zero.mpr (Ne.symm (mem_erase.mp j.2.2).1)
  have main := same J pick cut (cardJ ▸ interpolation)
  change (∑ a ∈ X, value (u a)) = ∑ b ∈ Y, value (v b) at main
  let hits := X.filter fun a => u a = u a₀
  have count : (∑ a ∈ X, value (u a)) = (hits.card : ℤ)*value (u a₀) := by
    calc
      _ = ∑ a ∈ X, if u a=u a₀ then value (u a₀) else 0 := by
        apply sum_congr rfl
        intro a ha
        by_cases eq : u a=u a₀
        · simp [eq]
        · have zero : value (u a) = 0 := by
            by_contra nz
            exact eq ((test (u a) (contained a ha)).mp nz)
          simp [eq,zero]
      _ = _ := by rw [← sum_filter]; simp [hits]
  have positive : 0 < hits.card := card_pos.mpr ⟨a₀,mem_filter.mpr ⟨start,rfl⟩⟩
  have nz : (∑ a ∈ X, value (u a)) ≠ 0 := by
    rw [count]
    exact mul_ne_zero (by exact_mod_cast positive.ne') ((test _ (contained _ start)).2 rfl)
  by_contra! missing
  apply nz
  rw [main]
  apply sum_eq_zero
  intro b hb
  by_contra nonzero
  exact missing b hb ((test _ (inY b hb)).mp nonzero)

#print axioms transfer_colored_tuple

end DeckLocal.Separation

