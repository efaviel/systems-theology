import DeckLocal.RigidCoreComplementRect

namespace DeckLocal.RigidCore

open Finset

set_option maxHeartbeats 1000000 in
theorem diagonal_rectangle {X Y : Type} {J : Type*} [Fintype X] [Fintype Y] [Fintype J] [DecidableEq J]
    (a : X → J) (b : Y → J) (p q : ℕ) :
    rectangleMoment (fun x y => if a x = b y then 1 else 0) (p+1) (q+1) =
      ∑ j, (Fintype.card {x // a x = j} : ℤ)^(p+1) * (Fintype.card {y // b y = j} : ℤ)^(q+1) := by
  classical
  let flag := fun (i j : J) => if i = j then (1 : ℤ) else 0
  have all (f : Fin (q+1) → J) (j : J) :
      (∏ i, flag (f i) j) = if ∀ i, f i = j then 1 else 0 := by
    by_cases h : ∀ i, f i = j
    · simp [flag,h]
    · rw [ite_eq_right h]
      push Not at h
      obtain ⟨i,hi⟩ := h
      exact prod_eq_zero (mem_univ i) (ite_eq_right hi)
  have total {A : Type} [Fintype A] (f : A → J) (j : J) :
      (∑ x, flag (f x) j) = (Fintype.card {x // f x = j} : ℤ) := by simp [flag,Finset.sum_boole,Fintype.card_subtype]
  have localRow (y : Fin (q+1) → Y) :
      (∑ x, ∏ j, flag (a x) (b (y j))) ^ (p+1) =
        ∑ j, (Fintype.card {x // a x = j} : ℤ)^(p+1) * ∏ h, flag (b (y h)) j := by
    let j₀ := b (y 0)
    have flip (i j : J) : flag i j = flag j i := by simp only [flag,eq_comm]
    have col (x : X) : (∏ j, flag (a x) (b (y j))) = if ∀ j, b (y j) = a x then 1 else 0 :=
      (prod_congr rfl fun j _ => flip _ _).trans (all _ _)
    simp_rw [col,all]
    rw [sum_eq_single j₀]
    · by_cases h : ∀ j, b (y j) = j₀
      · have h' (x : X) : (∀ j, b (y j) = a x) ↔ a x = j₀ := ⟨fun g => (g 0).symm,fun z i => (h i).trans z.symm⟩
        simp only [ite_eq_left h,mul_one,h']
        exact congrArg (· ^ (p+1)) (total a j₀)
      · have no (x : X) : ¬ ∀ j, b (y j) = a x := fun z => h (fun i => (z i).trans (z 0).symm)
        simp [h,no]
    · intro j _ ne
      have no : ¬ ∀ i, b (y i) = j := fun z => ne (z 0).symm
      simp [no]
    · simp
  change (∑ y : Fin (q+1) → Y, (∑ x : X, ∏ j : Fin (q+1), flag (a x) (b (y j))) ^ (p+1)) = _
  rw [sum_congr rfl (fun y _ => localRow y)]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [← mul_sum,← Fintype.sum_pow (fun y => flag (b y) j),total]

#print axioms diagonal_rectangle

end DeckLocal.RigidCore

