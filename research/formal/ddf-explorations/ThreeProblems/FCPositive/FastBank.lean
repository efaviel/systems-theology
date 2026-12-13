import FCDual.Tree

/-! A kernel-executable sparse bank. A page stores sixteen-bit counters in a
natural number. Sixty-four independent pages bound the width of each update. -/

namespace FCPositive.Fast

open ThreeProblems.FCDual.Residual

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 900000

def digit (word i : Nat) := (word >>> (16*i)) % 65536

def putDigit (word i v : Nat) := word ^^^ ((digit word i ^^^ v) <<< (16*i))

private theorem digit_bit (w i k : Nat) :
    (digit w i).testBit k = (decide (k < 16) && w.testBit (16*i+k)) := by
  unfold digit
  change ((_ % 2^16).testBit k) = _
  rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]

private theorem low_digit (w i : Nat) : digit w i < 2^16 := Nat.mod_lt _ (by decide)

private theorem digit_put (w i j v : Nat) (hv : v < 2^16) :
    digit (putDigit w i v) j = if j=i then v else digit w j := by
  apply Nat.eq_of_testBit_eq
  intro k
  have aux {a t : Nat} (ha : a < 2^16) (ht : 16 ≤ t) : a.testBit t = false :=
    Nat.testBit_lt_two_pow (ha.trans_le (Nat.pow_le_pow_right (by decide) ht))
  by_cases hji : j=i
  · subst j
    by_cases hk : k < 16
    · have ge : 16*i+k ≥ 16*i := by omega
      simp [digit_bit, putDigit, Nat.testBit_xor, Nat.testBit_shiftLeft, ge, hk]
    · simp [digit_bit, hk, aux hv (by omega : 16 ≤ k)]
  · rw [ite_eq_right hji, digit_bit, digit_bit]
    by_cases hk : k < 16
    · rcases lt_or_gt_of_ne hji with hj | hj
      · have small : ¬16*j+k ≥ 16*i := by omega
        simp [putDigit, Nat.testBit_xor, Nat.testBit_shiftLeft, small]
      · have large : 16 ≤ 16*j+k-16*i := by omega
        have hb := aux (Nat.xor_lt_two_pow (low_digit w i) hv) large
        simp [putDigit, Nat.testBit_xor, Nat.testBit_shiftLeft, hb]
    · simp [hk]

structure Octet (α : Type) where
  f0 : α
  f1 : α
  f2 : α
  f3 : α
  f4 : α
  f5 : α
  f6 : α
  f7 : α
  deriving Inhabited

def Octet.get {α} (p : Octet α) : Fin 8 → α
  | 0 => p.f0
  | 1 => p.f1
  | 2 => p.f2
  | 3 => p.f3
  | 4 => p.f4
  | 5 => p.f5
  | 6 => p.f6
  | 7 => p.f7

def Octet.put {α} (p : Octet α) (v : α) : Fin 8 → Octet α
  | 0 => {p with f0 := v}
  | 1 => {p with f1 := v}
  | 2 => {p with f2 := v}
  | 3 => {p with f3 := v}
  | 4 => {p with f4 := v}
  | 5 => {p with f5 := v}
  | 6 => {p with f6 := v}
  | 7 => {p with f7 := v}

private theorem octet_put {α} (p : Octet α) (v : α) (i j : Fin 8) :
    (p.put v i).get j = if j = i then v else p.get j := by
  fin_cases i <;> fin_cases j <;> rfl

def slot (x : Nat) : Fin 8 := ⟨x%8, Nat.mod_lt _ (by decide)⟩

abbrev Bank := Octet (Octet Nat)

def get (b : Bank) (x : Nat) : Nat :=
  digit ((b.get (slot (x/8))).get (slot x)) (x/64)

def put (b : Bank) (x v : Nat) : Bank :=
  let row := b.get (slot (x/8))
  let page := row.get (slot x)
  b.put (row.put (putDigit page (x/64) v) (slot x)) (slot (x/8))

theorem get_put (b : Bank) (x y v : Nat) (hv : v < 65536) :
    get (put b x v) y = if y=x then v else get b y := by
  unfold get put
  rw [octet_put]
  by_cases hhi : slot (y/8) = slot (x/8)
  · rw [ite_eq_left hhi, octet_put]
    by_cases hlo : slot y = slot x
    · rw [ite_eq_left hlo, digit_put _ _ _ _ hv]
      by_cases he : y/64 = x/64
      · have htop : y/8%8=x/8%8 := congrArg Fin.val hhi
        have hbot : y%8=x%8 := congrArg Fin.val hlo
        have : y = x := by omega
        simp [this]
      · have hne : y ≠ x := by rintro rfl; exact he rfl
        simp [he, hne, hhi, hlo]
    · have hne : y ≠ x := by rintro rfl; exact hlo rfl
      simp [hlo, hne,hhi]
  · have hne : y ≠ x := by rintro rfl; exact hhi rfl
    simp [hhi,hne]

theorem get_zero (i : Nat) : get default i = 0 := by
  unfold get
  generalize slot (i/8) = a
  generalize slot i = b
  fin_cases a <;> fin_cases b <;> change (0 >>> (16*(i/64))) % 65536 = 0 <;> simp

end FCPositive.Fast

