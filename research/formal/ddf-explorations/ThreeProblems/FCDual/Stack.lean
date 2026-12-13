import FCBulk.Lanes

/-! A natural number represented by a fixed-length stack of equal-width words. -/

namespace ThreeProblems.FCDual.Residual

set_option linter.unusedSimpArgs false

def stackRows (width : Nat) : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | m+1, f => f 0 + ((stackRows width m (fun i => f (i+1))) <<< width)

theorem stack_congr (width m : Nat) (f g : Nat → Nat) (h : ∀ i < m, f i = g i) :
    stackRows width m f = stackRows width m g := by
  induction m generalizing f g with
  | zero => rfl
  | succ m ih =>
    simp only [stackRows]
    rw [h 0 (by omega), ih (fun i => f (i+1)) (fun i => g (i+1)) (fun i hi => h _ (by omega))]

theorem stack_add (width m : Nat) (f g : Nat → Nat) :
    stackRows width m (fun i => f i + g i) = stackRows width m f + stackRows width m g := by
  induction m generalizing f g with
  | zero => rfl
  | succ m ih =>
    simp only [stackRows, Nat.shiftLeft_eq]
    rw [ih (fun i => f (i+1)) (fun i => g (i+1)), Nat.add_mul]
    omega

theorem stack_mul (width m : Nat) (f : Nat → Nat) (c : Nat) :
    stackRows width m (fun i => f i*c) = stackRows width m f * c := by
  induction m generalizing f with
  | zero => simp [stackRows]
  | succ m ih =>
    simp only [stackRows,Nat.shiftLeft_eq]
    rw [ih (fun i => f (i+1))]
    ring

theorem stack_sub (width m : Nat) (f g : Nat → Nat) (h : ∀ i < m, g i ≤ f i) :
    stackRows width m f - stackRows width m g = stackRows width m (fun i => f i - g i) := by
  have sum := stack_add width m (fun i => f i-g i) g
  rw [stack_congr width m _ f (fun i hi => Nat.sub_add_cancel (h i hi))] at sum
  omega

private theorem and_chunk {width a b : Nat} (x y : Nat) (ha : a < 2^width) (hb : b < 2^width) :
    (a + (x <<< width)) &&& (b + (y <<< width)) = (a &&& b) + ((x &&& y) <<< width) := by
  have hab : a &&& b < 2^width := (show a &&& b ≤ a from Nat.and_le_left).trans_lt ha
  simp only [Nat.shiftLeft_eq]
  rw [Nat.add_comm a _, Nat.add_comm b _, Nat.add_comm (a &&& b) _,
    Nat.mul_comm x _, Nat.mul_comm y _, Nat.mul_comm (x &&& y) _]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.testBit_two_pow_mul_add _ ha, Nat.testBit_two_pow_mul_add _ hb,
    Nat.testBit_two_pow_mul_add _ hab]
  by_cases hi : i < width <;> simp [hi]

theorem stack_and (width m : Nat) (f g : Nat → Nat)
    (hf : ∀ i < m, f i < 2^width) (hg : ∀ i < m, g i < 2^width) :
    stackRows width m f &&& stackRows width m g = stackRows width m (fun i => f i &&& g i) := by
  induction m generalizing f g with
  | zero => simp [stackRows]
  | succ m ih =>
    simp only [stackRows]
    rw [and_chunk _ _ (hf 0 (by omega)) (hg 0 (by omega))]
    rw [ih (fun i => f (i+1)) (fun i => g (i+1))
      (fun i hi => hf _ (by omega)) (fun i hi => hg _ (by omega))]

end ThreeProblems.FCDual.Residual

