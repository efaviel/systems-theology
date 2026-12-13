import DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCDual.FactoredTables

/-! Integer identities encode an entire signed price row. The digit width
is selected separately for each certificate, using its exact coefficient
bound. -/

namespace DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCBulk.ConeRadix
open DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCBulk DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCDual.Residual

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1400000

def unitAt (width i : Nat) : Int := ((1 : Nat) <<< (width*i) : Nat)

theorem unit_pow (width i : Nat) : unitAt width i = ((2 : Int)^width)^i := by
  simp [unitAt,Nat.shiftLeft_eq,pow_mul]

theorem zero_digits (width N : Nat) (f : Nat → Int)
    (small : ∀ i < N, |f i| < (2 : Int)^width)
    (eq : dot N f (unitAt width) = 0) : ∀ i < N, f i=0 := by
  induction N generalizing f with
  | zero => simp
  | succ N ih =>
    let tail := dot N (fun i => f (i+1)) (unitAt width)
    have split : dot (N+1) f (unitAt width) = f 0 + (2:Int)^width*tail := by
      simp only [tail,dot,Finset.sum_range_succ',unit_pow,pow_zero,mul_one,Finset.mul_sum,pow_succ]
      rw [add_comm]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [split] at eq
    have h0 := Int.eq_zero_of_abs_lt_dvd (m := (2:Int)^width) (x := f 0)
      ⟨-tail,by rw [mul_neg]; omega⟩ (small 0 (by omega))
    have nz : (2:Int)^width ≠ 0 := by positivity
    have ht : tail=0 := (mul_eq_zero.mp (by simpa [h0] using eq :
      (2:Int)^width * tail = 0)).resolve_left nz
    rintro (_ | i) hi
    · exact h0
    · exact ih _ (fun i hi => small (i+1) (by omega)) ht i (by omega)

def priceValue (width n : Nat) (w : List Nat) : Int :=
  ∑ j : Fin n, (pointWeight w j.val : Int) *
    (2*(column width n (some j.val) : Int) - (column width n none : Int))

private theorem digit_column (width n : Nat) (q : Option Nat) :
    (column width n q : Int) =
      ∑ s ∈ Finset.range (2^n), (if flag s q then unitAt width s else 0) := by
  rw [← column_sum,Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro s _
  cases hs : flag s q <;> simp [hs,unitAt,Nat.shiftLeft_eq]

private theorem bit_price (width n j : Nat) :
    ∑ i ∈ Finset.range (2^n), (if i.testBit j then (1 : Int) else -1)*unitAt width i =
      2*(column width n (some j) : Int) - (column width n none : Int) := by
  rw [digit_column,digit_column,Finset.mul_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  cases hb : i.testBit j <;> simp [flag,hb]
  ring

theorem price_value (width n : Nat) (w : List Nat) :
    dot (2^n) (maskScore n w) (unitAt width) = priceValue width n w := by
  unfold dot maskScore priceValue
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [← bit_price,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

end DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCBulk.ConeRadix
