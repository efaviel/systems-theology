import DeckFour.Cover
import DeckFour.FiveRows

/-! Kernel computation of directed relabelings of triangular relations. -/

namespace FiveCover

open DeckFour

set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

def offset (j : ℕ) := j*(j-1)/2
def row (a j : ℕ) := (a >>> offset j) % (2^j)

def triRel (n a : ℕ) (i j : Fin n) : Prop := (row a j.val).testBit i.val = true
instance (n a : ℕ) : DecidableRel (triRel n a) :=
  fun i j => inferInstanceAs (Decidable ((row a j.val).testBit i.val = true))

def swapPos (p i : ℕ) := (p >>> (4*i)) % 16
def scatter3 (x : ℕ) := (0xfffffffffff803fe00ffffc0000007fffe00ff8000000ff8000000 >>> (27*(x%8))) % 2^27
def rowMask (x : ℕ) :=
  scatter3 x ||| ((scatter3 (x >>> 3)) <<< 27) ||| ((scatter3 (x >>> 6)) <<< 54)
def colMask (x : ℕ) := 0x1008040201008040201 * x

private theorem rowMask_bits : ∀ x : Fin 512, ∀ i j : Fin 9,
    (rowMask x.val).testBit (9*i.val+j.val) = x.val.testBit i.val := by decide +kernel

private theorem colMask_bits : ∀ x : Fin 512, ∀ i j : Fin 9,
    (colMask x.val).testBit (9*i.val+j.val) = x.val.testBit j.val := by decide +kernel

def validPerm (n p : ℕ) : Bool :=
  upto n fun i =>
    let f := swapPos p i
    decide (f<n) && (swapPos (p >>> 36) f == i) && (p >>> 72).testBit (9*i+f)

def transport (n a b p : ℕ) : Bool :=
  validPerm n p && upto n fun j =>
    (((p >>> 72) &&& (rowMask (row a j) ^^^ colMask (row b (swapPos p j)))) == 0)

private theorem row_lt {a j : ℕ} (hj : j<9) : row a j < 512 := by
  have h := Nat.mod_lt (a >>> offset j) (Nat.two_pow_pos j)
  have he : 2^j ≤ 2^9 := Nat.pow_le_pow_right (by decide) (by omega)
  exact h.trans_le he

theorem transport_sound {n a b p : ℕ} (hn : n≤9) (hp : transport n a b p = true) :
    Nonempty (triRel n a ≃r triRel n b) := by
  obtain ⟨hperm,hr⟩ := Bool.and_eq_true_iff.mp hp
  have H₀ (i : Fin n) := Bool.and_eq_true_iff.mp (upto_sound hperm i)
  have H₁ (i : Fin n) := Bool.and_eq_true_iff.mp (H₀ i).1
  let f : Fin n → Fin n := fun i => ⟨swapPos p i, of_decide_eq_true (H₁ i).1⟩
  have hleft (i : Fin n) : swapPos (p >>> 36) (f i).val = i.val := eq_of_beq (H₁ i).2
  have inj : Function.Injective f := by
    intro i j h
    exact Fin.ext ((hleft i).symm.trans (h ▸ hleft j))
  let e := Equiv.ofBijective f ⟨inj, Finite.injective_iff_surjective.mp inj⟩
  refine ⟨⟨e,@fun i j => ?_⟩⟩
  have he := eq_of_beq (upto_sound hr j)
  have hb := congrArg (fun z : ℕ => z.testBit (9*i.val+(f i).val)) he
  have hi : i.val < 9 := by omega
  have hfi : (f i).val < 9 := (f i).isLt.trans_le hn
  have hj : j.val <9 := by omega
  have hfj : (f j).val <9 := (f j).isLt.trans_le hn
  have hh := (H₀ i).2
  change (p >>> 72).testBit (9*i.val+(f i).val) = true at hh
  simp only [Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit, hh, Bool.true_and] at hb
  rw [rowMask_bits ⟨_,row_lt hj⟩ ⟨_,hi⟩ ⟨_,hfi⟩,
      colMask_bits ⟨row b (f j).val,row_lt hfj⟩ ⟨_,hi⟩ ⟨_,hfi⟩] at hb
  change ((row b (f j).val).testBit (f i).val = true ↔ (row a j.val).testBit i.val = true)
  cases hs : (row a j.val).testBit i.val <;> cases ht : (row b (f j).val).testBit (f i).val <;>
    simp_all only [Bool.false_eq_true, Bool.xor_false, Bool.xor_true, Bool.not_false,
      Bool.not_true, Bool.true_eq_false, iff_self]

end FiveCover
