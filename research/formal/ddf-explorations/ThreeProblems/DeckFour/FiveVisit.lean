import DeckFour.FiveOp

namespace FiveCover

open DeckFour

set_option maxHeartbeats 6000000
set_option maxRecDepth 32768

def fullMask := 2^256-1
def pat : ℕ → ℕ
  | 0 => 0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
  | 1 => 0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc
  | 2 => 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0
  | 3 => 0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00
  | 4 => 0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000
  | 5 => 0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000
  | 6 => 0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000
  | 7 => 0xffffffffffffffffffffffffffffffff00000000000000000000000000000000
  | _ => 0

def sizeMask : ℕ → ℕ
  | 0 => 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
  | 1 => 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe
  | 2 => 0xfffffffffffffffffffffffffffffffefffffffffffffffefffffffefffefee8
  | 3 => 0xfffffffffffffffefffffffefffefee8fffffffefffefee8fffefee8fee8e880
  | 4 => 0xfffffffefffefee8fffefee8fee8e880fffefee8fee8e880fee8e880e8808000
  | 5 => 0xfffefee8fee8e880fee8e880e8808000fee8e880e8808000e880800080000000
  | 6 => 0xfee8e880e8808000e880800080000000e8808000800000008000000000000000
  | 7 => 0xe880800080000000800000000000000080000000000000000000000000000000
  | 8 => 0x8000000000000000000000000000000000000000000000000000000000000000
  | _ => 0

def nibble (x : ℕ) := (0x4332322132212110 >>> (4*(x%16)))%16
def pop (x : ℕ) := nibble x + nibble (x>>>4)
def cap (n : ℕ) := 2^(2^n)-1

def andRange : ℕ → (ℕ → ℕ) → ℕ
  | 0, _ => fullMask
  | n+1, f => f n &&& andRange n f

def maxRange : ℕ → (ℕ → ℕ) → ℕ
  | 0, _ => 0
  | n+1, f => max (f n) (maxRange n f)

def need (n a : ℕ) := cap n &&& sizeMask (maxRange n fun j => pop (row a j)) &&&
  andRange n fun j => (fullMask ^^^ pat j) ||| andRange n fun i =>
    if (row a j).testBit i then pat i else fullMask

private theorem patt : ∀ i : Fin 8, ∀ x : Fin 256,
    (pat i.val).testBit x.val = x.val.testBit i.val := by decide +kernel
private theorem sizes : ∀ d : Fin 9, ∀ x : Fin 256,
    (sizeMask d.val).testBit x.val = decide (d.val ≤ pop x.val) := by decide +kernel
private theorem popBound : ∀ x : Fin 256, pop x.val ≤ 8 := by decide +kernel

theorem pop_card {n x : ℕ} (hn : n=7 ∨ n=8) (hx : x<2^n) :
    pop x = (Finset.univ.filter fun i : Fin n => x.testBit i.val = true).card := by
  rcases hn with rfl | rfl
  · exact (by decide +kernel : ∀ i : Fin 128, pop i.val =
      (Finset.univ.filter fun j : Fin 7 => i.val.testBit j.val = true).card) ⟨x,hx⟩
  · exact (by decide +kernel : ∀ i : Fin 256, pop i.val =
      (Finset.univ.filter fun j : Fin 8 => i.val.testBit j.val = true).card) ⟨x,hx⟩

private theorem full_bit {x : ℕ} (hx : x<256) : fullMask.testBit x = true := by
  exact (Nat.testBit_two_pow_sub_one 256 x).trans (decide_eq_true hx)

private theorem all_bit {x n : ℕ} (f : ℕ → ℕ) (hx : x<256)
    (h : ∀ i : Fin n, (f i.val).testBit x = true) :
    (andRange n f).testBit x = true := by
  induction n with
  | zero => exact full_bit hx
  | succ n ih =>
    rw [andRange,Nat.testBit_and,Bool.and_eq_true]
    exact ⟨h (Fin.last n), ih (fun i => h i.castSucc)⟩

private theorem maxRange_le {n d : ℕ} (f : ℕ → ℕ) (h : ∀ i : Fin n, f i.val ≤ d) :
    maxRange n f ≤ d := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih => exact max_le (h (Fin.last n)) (ih (fun i => h i.castSucc))

theorem need_mem {n a x : ℕ} (hn : n=7 ∨ n=8) (hx : x<2^n)
    (hdeg : ∀ j : Fin n, pop (row a j.val) ≤ pop x)
    (hid : ∀ i j : Fin n, triRel n a i j → x.testBit j.val = true → x.testBit i.val = true) :
    (need n a).testBit x = true := by
  have hn' : n≤8 := by omega
  have hx' : x<256 := by rcases hn with rfl | rfl <;> omega
  have H := maxRange_le (fun j => pop (row a j)) hdeg
  have hp : pop x ≤ 8 := popBound ⟨x,hx'⟩
  unfold need
  simp only [Nat.testBit_and, Bool.and_eq_true]
  refine ⟨⟨by simp [cap,Nat.testBit_two_pow_sub_one,hx],?_⟩, ?_⟩
  · exact (sizes ⟨_, by omega⟩ ⟨x,hx'⟩).trans (decide_eq_true H)
  · apply all_bit _ hx'
    intro j
    rw [Nat.testBit_or, Bool.or_eq_true]
    by_cases hj : x.testBit j.val = true
    · right
      apply all_bit _ hx'
      intro i
      split
      · next hr => exact (patt ⟨i.val,by omega⟩ ⟨x,hx'⟩).trans (hid i j hr hj)
      · exact full_bit hx'
    · left
      rw [Nat.testBit_xor,full_bit hx',patt ⟨j.val,by omega⟩ ⟨x,hx'⟩]
      simp [Bool.eq_false_of_not_eq_true hj]

def append (n a x : ℕ) := (a % 2^(offset n)) ||| (x <<< offset n)
def Co (n a b : ℕ) := Nonempty (triRel n a ≃r triRel n b)

def visits (n a count : ℕ) (get perm : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | depth+1, w =>
    if w == 0 then 0 else
    let recd := (w % 2^40) - 1
    let x := recd % 256
    let i := (recd >>> 8) % 2^18
    let p := recd >>> 26
    let b := get i
    let ext := append n a x
    let tail := visits n a count get perm depth (w >>> 40)
    if i<count && (ext == b || transport (n+1) ext b (perm p)) then (2^x) ||| tail else tail

def checked (n a count : ℕ) (get perm : ℕ → ℕ) (w : ℕ) : Bool :=
  let mask := need n a
  (mask &&& visits n a count get perm 256 w) == mask

theorem visits_sound {n a count x d w : ℕ} {get perm : ℕ → ℕ} (hn : n+1≤9)
    (h : (visits n a count get perm d w).testBit x = true) :
    ∃ i : Fin count, Co (n+1) (append n a x) (get i.val) := by
  induction d generalizing w with
  | zero => simp [visits] at h
  | succ d ih =>
    simp only [visits] at h
    split at h
    · simp at h
    · split at h
      · next hc =>
        rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow, decide_eq_true_eq] at h
        rcases h with he | ht
        · subst x
          obtain ⟨hi, hEq | hIso⟩ := (by simpa only [Bool.and_eq_true, Bool.or_eq_true,
            decide_eq_true_eq, beq_iff_eq] using hc)
          refine ⟨⟨_,hi⟩, ?_⟩
          · exact hEq ▸ ⟨RelIso.refl _⟩
          · exact ⟨⟨_,hi⟩,transport_sound hn hIso⟩
        · exact ih ht
      · exact ih h

theorem checked_sound {n a count x w : ℕ} {get perm : ℕ → ℕ} (hn : n=7 ∨ n=8)
    (hx : x<2^n) (hdeg : ∀ j : Fin n, pop (row a j.val) ≤ pop x)
    (hid : ∀ i j : Fin n, triRel n a i j → x.testBit j.val = true → x.testBit i.val = true)
    (hc : checked n a count get perm w = true) :
    ∃ i : Fin count, Co (n+1) (append n a x) (get i.val) := by
  have H := congrArg (fun u : ℕ => u.testBit x) (eq_of_beq hc)
  have hm := need_mem hn hx hdeg hid
  simp only [Nat.testBit_and, hm, Bool.true_and] at H
  exact visits_sound (by omega) H

end FiveCover
