import FCBulk.MatrixPackets

/-! One scatter equation can certify target distributions for rows occurring
in distinct nodes. The generator needed by each row is checked independently
against the branch decisions where the rule is used. -/

namespace ThreeProblems.FCBulk
open ThreeProblems.FCDual.Residual
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000

def block (w i value : Nat) : Nat := (value >>> (w*i)) % 2^w

theorem block_stack (w m : Nat) (f : Nat → Nat) (h : ∀ j < m, f j < 2^w)
    (i : Nat) (hi : i < m) : block w i (stackRows w m f) = f i := by
  induction m generalizing i f with
  | zero => omega
  | succ m ih =>
    have h0 := h 0 (by omega)
    cases i with
    | zero =>
      simp [block,stackRows,Nat.shiftLeft_eq,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt h0]
    | succ i =>
      have et : stackRows w (m+1) f >>> w = stackRows w m (fun j => f (j+1)) := by
        simp [stackRows,Nat.shiftLeft_eq,Nat.shiftRight_eq_div_pow,
          Nat.add_mul_div_right _ _ (by positivity : 0 < 2^w),Nat.div_eq_of_lt h0]
      change (stackRows w (m+1) f >>> (w*(i+1))) % 2^w = _
      rw [show w*(i+1)=w+w*i by ring,Nat.shiftRight_add,et]
      exact ih _ (fun j hj => h (j+1) (by omega)) i (by omega)

theorem stack_injective (w m : Nat) (f g : Nat → Nat)
    (hf : ∀ i < m,f i < 2^w) (hg : ∀ i < m,g i < 2^w)
    (h : stackRows w m f = stackRows w m g) :
    ∀ i < m,f i=g i := by
  intro i hi
  rw [← block_stack w m f hf i hi, h, block_stack w m g hg i hi]

theorem pool_sound {n m : Nat} (hn : n≤10) (G masks F H : Nat → Nat)
    (maskOK : ∀ j < n, masks j = matrixMask n m G j)
    (sourceOK : ∀ i < m, F i &&& lowMask n = F i)
    (genOK : ∀ i < m, G i < 2^n) (targetOK : ∀ i < m, H i < 2^(40*2^n))
    (checked : matrixScatter n masks (stackRows (40*2^n) m F) =
      stackRows (40*2^n) m H) :
    ∀ i < m, H i = scatter n (G i) (F i) := by
  choose f small rep using fun q : Fin m => packetData n (F q) (sourceOK q q.isLt)
  let cells := fun q a => if h : q < m then f ⟨q,h⟩ a else 0
  have hsmall (q) (hq : q < m) (a) (ha : a < 2^n) : cells q a < 2^16 := by
    simpa [cells,hq] using small ⟨q,hq⟩ a ha
  have hrep (q) (hq : q < m) : lanes (2^n) (cells q) = F q := by
    simpa [cells,hq] using rep ⟨q,hq⟩
  have hm := matrix_scatter maskOK (by omega : 16+n≤40) hsmall
  rw [stack_congr _ _ _ F hrep, checked,
      stack_congr _ _ _ (fun q => scatter n (G q) (F q))
      (fun q hq => congrArg _ (hrep q hq))] at hm
  apply stack_injective _ m H _ targetOK _ hm
  intro q hq
  rw [←hrep q hq]
  obtain ⟨d,hd,ds,_⟩ := scatter_distribution (genOK q hq) (by omega : 16+n≤40) (hsmall q hq)
  rw [←ds]
  exact lanes_lt _ d (fun i hi => (hd i hi).trans_le (Nat.pow_le_pow_right (by decide) (by omega)))

end ThreeProblems.FCBulk
