import DeckGraphs.FivePairDef
import DeckGraphs.FivePairMoment
import Mathlib.Data.Nat.Bits

/-! Certified equality of the population-count evaluation and the pair moment. -/

namespace DeckGraphs

open DeckParity.FiveDegrees (past past_lt past_rel pop11 pop11_eq relBound)
open PairEval

private theorem total_fin (n : ℕ) (f : ℕ → ℕ) : total n f = ∑ i : Fin n, f i.val := by
  induction n with
  | zero => simp [total]
  | succ n ih => rw [total, ih, Fin.sum_univ_castSucc]; rfl

private theorem total_add (n : ℕ) (f g : ℕ → ℕ) :
    total n (fun i => f i + g i) = total n f + total n g := by
  simp only [total_fin, Finset.sum_add_distrib]

private theorem symmetric_total (n : ℕ) (f : ℕ → ℕ → ℕ) (hs : ∀ i j, f i j = f j i) :
    total n (fun i => total n (f i)) =
      total n (fun i => f i i + 2*total i (f i)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change total n (fun i => total n (f i) + f i n) + (total n (f n) + f n n) =
      total n (fun i => f i i + 2*total i (f i)) + (f n n + 2*total n (f n))
    rw [total_add, ih, show (fun i => f i n) = f n from funext (fun i => hs i n)]
    omega

private theorem cube_symm (i j : Entry) : cube i j = cube j i := by
  unfold cube
  rw [Nat.and_comm j.future i.future, Nat.and_comm j.past i.past,
      Nat.and_comm j.future i.past, Nat.and_comm j.past i.future]
  congr 1
  omega

private theorem bits_lt (n : ℕ) (f : ℕ → Bool) : bits n f < 2^n := by
  induction n generalizing f with
  | zero => simp [bits]
  | succ n ih => exact Nat.bit_lt_two_pow_succ_iff.mpr (ih (fun j => f (j+1)))

private theorem bit_at {n : ℕ} (f : ℕ → Bool) (i : ℕ) (hi : i < n) :
    (bits n f).testBit i = f i := by
  induction n generalizing f i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero => exact Nat.testBit_bit_zero _ _
    | succ i => exact (Nat.testBit_bit_succ _ _ _).trans (ih (fun j => f (j+1)) i (by omega))

private theorem cube_eq (m a : ℕ) (hm : m ≤ 9) (i j : Fin (m+2)) :
    cube (entry m a i.val) (entry m a j.val) =
      (∑ z, pairEntry (decide (relBound m a i z)) (decide (relBound m a z i))
        (decide (relBound m a j z)) (decide (relBound m a z j)))^3 := by
  let f := fun i : Fin (m+2) => bits (m+2) (fun z => (past m a z).testBit i.val)
  let p := fun i : Fin (m+2) => past m a i.val
  have hn : m+2 ≤ 11 := by omega
  have fb (i) : f i < 2^(m+2) := bits_lt _ _
  have pb (i : Fin (m+2)) : p i < 2^(m+2) :=
    (past_lt m a i.val).trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_of_lt i.isLt))
  have hp (i z : Fin (m+2)) : (p i).testBit z.val = decide (relBound m a z i) := by
    rw [Bool.eq_iff_iff, decide_eq_true_iff]
    exact past_rel m a z i
  have hf (i z : Fin (m+2)) : (f i).testBit z.val = decide (relBound m a i z) := by
    change (bits (m+2) _).testBit z.val = _
    rw [bit_at _ _ z.isLt]
    exact hp z i
  have joint (u v : ℕ) (hv : v < 2^(m+2)) :
      pop11 (u &&& v) = ∑ z : Fin (m+2), ((u.testBit z.val) && (v.testBit z.val)).toNat := by
    rw [pop11_eq hn (Nat.and_lt_two_pow u hv)]
    simp only [Nat.testBit_and]
  change (pop11 (f i) + 2*pop11 (p i) + (pop11 (f j) + 2*pop11 (p j)) +
    3*pop11 (f i &&& f j) + 5*pop11 (p i &&& p j) +
    7*(pop11 (f i &&& p j) + pop11 (p i &&& f j)))^3 = _
  rw [joint _ _ (fb j), joint _ _ (pb j), joint _ _ (pb j), joint _ _ (fb j),
    pop11_eq hn (fb i), pop11_eq hn (pb i), pop11_eq hn (fb j), pop11_eq hn (pb j)]
  simp only [hf, hp, pairEntry, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

/-- The triangular loop doubles the off-diagonal terms of the symmetric cubic. -/
theorem fastP_eq (m a : ℕ) (hm : m ≤ 9) : fastP m a = pairMoment (relBound m a) := by
  let v := Array.ofFn (fun i : Fin (m+2) => entry m a i.val)
  let f := fun i j : ℕ => cube v[i]! v[j]!
  have hrow (i : Fin (m+2)) : v[i.val]! = entry m a i.val := by
    simp [v, getElem!_pos, i.isLt]
  change total (m+2) (fun i => f i i + 2*total i (f i)) = _
  rw [← symmetric_total _ _ (fun i j => cube_symm v[i]! v[j]!), total_fin]
  simp only [total_fin, pairMoment, pairCubic, one_mul]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  simpa only [f, hrow] using cube_eq m a hm i j

example : fastP 9 2996996160 = 6002866 := by decide +kernel

end DeckGraphs
