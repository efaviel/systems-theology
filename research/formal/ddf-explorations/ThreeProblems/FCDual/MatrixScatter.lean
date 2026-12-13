import FCDual.Scatter
import FCDual.Stack

/-! Simultaneously adjoin a different generator in each row of a packed matrix.
Every row has one forty-bit lane per mask of the ground set. -/

namespace ThreeProblems.FCDual.Residual

open ThreeProblems.FCBulk

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1800000

def movingColumn (n j : Nat) : Nat :=
  (2^40-1)*column 40 n none - (2^40-1)*column 40 n (some j)

def matrixMask (n m : Nat) (gs : Nat → Nat) (j : Nat) : Nat :=
  stackRows (40*2^n) m (fun q => if (gs q).testBit j then movingColumn n j else 0)

def matrixPrefix (n : Nat) (masks : Nat → Nat) (R : Nat) : Nat → Nat
  | 0 => R
  | j+1 =>
    let old := matrixPrefix n masks R j
    let move := old &&& masks j
    (old - move) + (move <<< (40*2^j))

def matrixScatter (n : Nat) (masks : Nat → Nat) (R : Nat) : Nat := matrixPrefix n masks R n

private theorem moving_eq (n j : Nat) : movingColumn n j =
    lanes (2^n) (fun a => if a.testBit j then 0 else 2^40-1) := by
  have ones : (2^40-1)*column 40 n none = lanes (2^n) (fun _ => 2^40-1) := by
    simp [← column_sum, Finset.mul_sum, lanes, flag]
  have full := split_lanes (2^n) j (fun _ => 2^40-1)
  rw [movingColumn, ones, full_column]
  omega

private theorem moving_small (n j : Nat) : movingColumn n j < 2^(40*2^n) := by
  rw [moving_eq]
  apply lanes_lt
  intro i _
  split <;> decide

private theorem moving_step (n j : Nat) (f : Nat → Nat) (hf : ∀ a<2^n, f a < 2^40) :
    let R := lanes (2^n) f
    R - (R &&& movingColumn n j) + ((R &&& movingColumn n j) <<< (40*2^j)) =
      scatterOne n j R := by
  let N := 2^n
  let hi := lanes N (fun a => if a.testBit j then f a else 0)
  let lo := lanes N (fun a => if a.testBit j then 0 else f a)
  have neg (v : Nat → Nat) : (fun a => if !(a.testBit j) then v a else 0) =
      (fun a => if a.testBit j then 0 else v a) := by
    funext a
    cases a.testBit j <;> rfl
  have low := lanes_select N f (fun a => !(a.testBit j)) hf
  rw [neg (fun _ => 2^40-1), neg f] at low
  have part : hi+lo = lanes N f := split_lanes _ _ _
  have sublow : lanes N f - lo = hi := by omega
  have subhigh : lanes N f - hi = lo := by omega
  dsimp only
  rw [moving_eq,low,scatterOne,full_column,lanes_select N f (fun a => a.testBit j) hf]
  change lanes N f - lo + (lo <<< (40*2^j)) = hi + ((lanes N f - hi) <<< (40*2^j))
  rw [sublow, subhigh]

theorem matrix_scatter {n m w : Nat} {gs masks : Nat → Nat} {f : Nat → Nat → Nat}
    (hm : ∀ j < n, masks j = matrixMask n m gs j) (room : w+n ≤ 40)
    (hf : ∀ q < m, ∀ a < 2^n, f q a < 2^w) :
    matrixScatter n masks (stackRows (40*2^n) m (fun q => lanes (2^n) (f q))) =
      stackRows (40*2^n) m (fun q => scatter n (gs q) (lanes (2^n) (f q))) := by
  let N := 2^n
  let W := 40*N
  have step (k : Nat) (hk : k ≤ n) :
      matrixPrefix n masks (stackRows W m (fun q => lanes N (f q))) k =
        stackRows W m (fun q => scatterPrefix n (gs q) (lanes N (f q)) k) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      have hj : k < n := by omega
      let prev := fun q => scatterPrefix n (gs q) (lanes N (f q)) k
      let selected := fun q => if (gs q).testBit k then movingColumn n k else 0
      have narrow (q) (hq : q < m) : ∃ h : Nat → Nat, (∀ a<N, h a < 2^40) ∧
          lanes N h = prev q := by
        obtain ⟨h,lim,rep,_⟩ := scatterPrefix_spec (g := gs q) room (hf q hq) (show k≤n by omega)
        exact ⟨h, fun a ha => (lim a ha).trans_le (Nat.pow_le_pow_right (by decide) (by omega)), rep⟩
      have pbound (q) (hq : q < m) : prev q < 2^W := by
        obtain ⟨h,lim,rep⟩ := narrow q hq
        rw [← rep]
        exact lanes_lt _ _ lim
      have sbound (q) (_ : q < m) : selected q < 2^W := by
        dsimp [selected]
        split
        · exact moving_small n k
        · positivity
      rw [matrixPrefix,ih (by omega),hm k hj]
      change stackRows W m prev - (stackRows W m prev &&& stackRows W m selected) +
        ((stackRows W m prev &&& stackRows W m selected) <<< (40*2^k)) = _
      rw [stack_and W m prev selected pbound sbound,
        stack_sub W m prev (fun i => prev i &&& selected i) (fun i _ => Nat.and_le_left),
        Nat.shiftLeft_eq, ← stack_mul, ← stack_add]
      apply stack_congr
      intro q hq
      by_cases b : (gs q).testBit k = true
      · simp only [selected,b,ite_true,scatterPrefix]
        change prev q - (prev q &&& movingColumn n k) +
          (prev q &&& movingColumn n k)*2^(40*2^k) = scatterOne n k (prev q)
        obtain ⟨h,lim,rep⟩ := narrow q hq
        rw [← rep]
        simpa only [Nat.shiftLeft_eq] using moving_step n k h lim
      · simp [selected,b,prev,scatterPrefix]
  exact step n (Nat.le_refl n)

#print axioms matrix_scatter

end ThreeProblems.FCDual.Residual

