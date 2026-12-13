import Mathlib

/-! Rectangular moments recover the role-respecting complement counts of a
directed bipartite relation from its raw complement and the two role sizes. -/

namespace DeckLocal.RigidCore

open Finset

def rectangleMoment {X Y : Type*} [Fintype X] [Fintype Y] (F : X → Y → ℤ) (p q : ℕ) : ℤ :=
  ∑ y : Fin q → Y, (∑ x : X, ∏ j, F x (y j)) ^ p

theorem rectangleMoment_flip {X Y : Type*} [Fintype X] [Fintype Y] (F : X → Y → ℤ) (p q : ℕ) :
    rectangleMoment F p q = rectangleMoment (fun y x => F x y) q p := by
  unfold rectangleMoment
  simp_rw [Fintype.sum_pow]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  exact prod_comm

private theorem shifted_powers {X Y : Type*} [Fintype X] [Fintype Y] (a : X → ℤ) (b : Y → ℤ)
    (p : ℕ) (s : ℤ) (mom : ∀ i ≤ p, (∑ x, a x ^ i) = ∑ y, b y ^ i) :
    (∑ x, (a x - s)^p) = ∑ y, (b y-s)^p := by
  have shift (u : X → ℤ) : (∑ x, (u x-s)^p) =
      ∑ i ∈ range (p+1), (∑ x, u x^i) * (-s)^(p-i) * p.choose i := by
    simp_rw [sub_eq_add_neg,add_pow,sum_comm (s := (univ : Finset X)) (t := range (p+1)),sum_mul]
  have shift' (u : Y → ℤ) : (∑ x, (u x-s)^p) =
      ∑ i ∈ range (p+1), (∑ x, u x^i) * (-s)^(p-i) * p.choose i := by
    simp_rw [sub_eq_add_neg,add_pow,sum_comm (s := (univ : Finset Y)) (t := range (p+1)),sum_mul]
  rw [shift,shift']
  apply sum_congr rfl
  intro i hi
  rw [mom i (by have lt := mem_range.mp hi; omega)]

private theorem restrict_rectangle {X X' L L' Y Y' : Type*}
    [Fintype X] [Fintype X'] [Fintype L] [Fintype L'] [Fintype Y] [Fintype Y']
    (F : X → Y → ℤ) (G : X' → Y' → ℤ) (f : L → Y → ℤ) (g : L' → Y' → ℤ)
    (p q : ℕ) (c : ℤ)
    (hr : ∀ y : Fin q → Y, (∑ x, ∏ j, f x (y j)) = (∑ x, ∏ j, F x (y j)) - c)
    (hs : ∀ y : Fin q → Y', (∑ x, ∏ j, g x (y j)) = (∑ x, ∏ j, G x (y j)) - c)
    (mom : ∀ i ≤ p, rectangleMoment F i q = rectangleMoment G i q) :
    rectangleMoment f p q = rectangleMoment g p q := by
  simp only [rectangleMoment,hr,hs]
  exact shifted_powers _ _ p c mom

theorem bipartite_complement_rectangles {L U L' U' : Type*}
    [Fintype L] [Fintype U] [Fintype L'] [Fintype U']
    (F : L ⊕ U → L ⊕ U → ℤ) (G : L' ⊕ U' → L' ⊕ U' → ℤ)
    (upF : ∀ u z, F (.inr u) z = 1) (upG : ∀ u z, G (.inr u) z = 1)
    (loF : ∀ z l, F z (.inl l) = 1) (loG : ∀ z l, G z (.inl l) = 1)
    (lo : Fintype.card L = Fintype.card L') (up : Fintype.card U = Fintype.card U')
    {k : ℕ} (raw : ∀ p q, p+q ≤ k → rectangleMoment F p q = rectangleMoment G p q)
    (p q : ℕ) (budget : p+q ≤ k) :
    rectangleMoment (fun (x : L) (y : U) => F (.inl x) (.inr y)) p q =
      rectangleMoment (fun (x : L') (y : U') => G (.inl x) (.inr y)) p q := by
  have left (a b : ℕ) (bound : a+b ≤ k) :
      rectangleMoment (fun (x : L) => F (.inl x)) a b =
        rectangleMoment (fun (x : L') => G (.inl x)) a b := by
    apply restrict_rectangle F G _ _ a b (Fintype.card U)
    · intro y
      simp [Fintype.sum_sum_type,upF]
    · intro y
      simp [Fintype.sum_sum_type,upG,up]
    · exact fun i hi => raw i b (by omega)
  rw [rectangleMoment_flip (fun (x : L) (y : U) => _),rectangleMoment_flip (fun (x : L') (y : U') => _)]
  apply restrict_rectangle (fun y (x : L) => F (.inl x) y) (fun y (x : L') => G (.inl x) y) _ _ q p (Fintype.card L)
  · intro x
    simp [Fintype.sum_sum_type,loF]
  · intro x
    simp [Fintype.sum_sum_type,loG,lo]
  · intro j hj
    rw [← rectangleMoment_flip (fun (x : L) => F (.inl x)),← rectangleMoment_flip (fun (x : L') => G (.inl x))]
    exact left p j (by omega)

#print axioms bipartite_complement_rectangles

end DeckLocal.RigidCore

