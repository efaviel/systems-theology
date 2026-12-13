import DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCDual.Certificate

/-! A permutation of n points induces all its subset-mask images at once.
Check a packed table by comparing its n binary columns. -/

namespace DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCDual.Residual

open DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets

def column (width : Nat) : Nat → Option Nat → Nat
  | 0, none => 1
  | 0, some _ => 0
  | k+1, q =>
    let lo := column width k q
    let hi := if q = some k then column width k none else lo
    2^(width*2^k) * hi + lo

private theorem twice_width (w k : Nat) : w * 2^(k+1) = w * 2^k + w * 2^k := by
  rw [pow_succ]
  ring

private theorem concat_lt {h lo hi : Nat} (hl : lo < 2^h) (hu : hi < 2^h) :
    2^h * hi + lo < 2^(h+h) := by
  rw [pow_add]
  calc
    _ < 2^h * (hi+1) := by rw [Nat.mul_succ]; omega
    _ ≤ _ := Nat.mul_le_mul_left _ hu

theorem column_lt {w : Nat} (hw : 0 < w) (k) (q : Option Nat) :
    column w k q < 2^(w*2^k) := by
  induction k generalizing q with
  | zero =>
    cases q <;> simp [column]
    exact hw.ne'
  | succ k ih =>
    rw [column, twice_width]
    apply concat_lt (ih q)
    split <;> apply ih

def flag (a : Nat) : Option Nat → Bool
  | none => true
  | some j => a.testBit j

private theorem flag_high {a k : Nat} (ha : a < 2^k) (q : Option Nat) :
    flag (2^k+a) q = if q = some k then true else flag a q := by
  cases q with
  | none => simp [flag]
  | some j =>
    change (2^k+a).testBit j = _
    rw [show 2^k+a = 2^k*1+a by simp, Nat.testBit_two_pow_mul_add 1 ha]
    rcases lt_trichotomy j k with h | rfl | h
    · simp [h, h.ne, flag]
    · simp
    · have hz : a.testBit j = false := Nat.testBit_lt_two_pow
        (ha.trans_le (Nat.pow_le_pow_right (by decide) h.le))
      simp [flag, h.ne', Nat.not_lt_of_ge h.le, hz]
      cases he : (1 : Nat).testBit (j-k) with
      | false => rfl
      | true => exact ((Nat.sub_ne_zero_of_lt h) (Nat.testBit_one_eq_true_iff_self_eq_zero.mp he)).elim

theorem column_at {w : Nat} (hw : 0 < w) {k a : Nat} (ha : a < 2^k) (q : Option Nat) :
    (column w k q).testBit (w*a) = flag a q := by
  induction k generalizing a q with
  | zero =>
    have hz : a = 0 := by simpa using ha
    subst a
    cases q <;> simp [column, flag]
  | succ k ih =>
    rw [column, Nat.testBit_two_pow_mul_add _ (column_lt hw k q)]
    by_cases small : a < 2^k
    · rw [ite_eq_left (Nat.mul_lt_mul_of_pos_left small hw), ih small q]
    · let b := a - 2^k
      have eq : a = 2^k+b := by dsimp [b]; omega
      have bh : b < 2^k := by rw [pow_succ] at ha; dsimp [b]; omega
      have le : w * 2^k ≤ w*a := Nat.mul_le_mul_left _ (by omega)
      rw [ite_eq_right (Nat.not_lt_of_ge le)]
      have wsplit : w*a - w*2^k = w*b := by rw [eq, Nat.mul_add, Nat.add_sub_cancel_left]
      rw [wsplit, eq, flag_high bh]
      by_cases hq : q = some k
      · simp [hq, ih bh none, flag]
      · simp [hq, ih bh q]

theorem column_sum (w k : Nat) (q : Option Nat) :
    ∑ a ∈ Finset.range (2^k), (if flag a q then 2^(w*a) else 0) = column w k q := by
  induction k generalizing q with
  | zero => cases q <;> simp [column, flag]
  | succ k ih =>
    let next : Option Nat := if q = some k then none else q
    have hh (a) (ha : a < 2^k) : flag (2^k+a) q = flag a next := by
      rw [flag_high ha]
      by_cases h : q = some k <;> simp [next,h,flag]
    have shift : ∑ a ∈ Finset.range (2^k),
        (if flag (2^k+a) q then 2^(w*(2^k+a)) else 0) =
        2^(w*2^k) * column w k next := by
      rw [← ih next, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a ha
      rw [hh _ (Finset.mem_range.mp ha), Nat.mul_add, pow_add]
      split <;> simp
    rw [show 2^(k+1) = 2^k+2^k by rw [pow_succ]; omega, Finset.sum_range_add, ih, shift]
    rw [column]
    by_cases h : q = some k <;> simp [next,h,Nat.add_comm]

def tableColumns (n code table : Nat) : Bool :=
  (List.range n).all fun i =>
    ((table >>> i) &&& column n n none) == column n n (some (FCExact.Catalogue.point code i))

def readImage (n table a : Nat) : Nat := (table >>> (n*a)) % 2^n

theorem tableColumns_sound {n code table : Nat} (hn : 0 < n)
    (h : tableColumns n code table = true) {a : Nat} (ha : a < 2^n) :
    readImage n table a = action n code a := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [readImage, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, action,
    FCExact.Catalogue.pull_testBit]
  by_cases hi : i < n
  · have same := (List.all_eq_true.mp h i (List.mem_range.mpr hi))
    have eq : (table >>> i) &&& column n n none = column n n (some (FCExact.Catalogue.point code i)) :=
      eq_of_beq same
    have atBit := congrArg (fun z : Nat => z.testBit (n*a)) eq
    simpa [Nat.testBit_and, column_at hn ha, flag, hi, Nat.add_comm] using atBit
  · simp [hi]

end DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCDual.Residual
