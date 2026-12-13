import FCDual.Stack

namespace ThreeProblems.FCBulk
open ThreeProblems.FCDual.Residual
set_option linter.unusedSimpArgs false

def gather (w : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | k+1, R => R % 2^w + gather w k (R >>> w)

theorem gather_stack (w m : Nat) (f : Nat → Nat) (h : ∀ i < m, f i < 2^w) :
    gather w m (stackRows w m f) = ∑ i ∈ Finset.range m, f i := by
  induction m generalizing f with
  | zero => simp [gather]
  | succ m ih =>
    have low := h 0 (by omega)
    have htail := ih (fun i => f (i+1)) (fun i hi => h _ (by omega))
    simp only [gather, stackRows, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow,
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt low,
      Nat.add_mul_div_right _ _ (by positivity : 0<2^w), Nat.div_eq_of_lt low, zero_add, htail]
    simp [Finset.sum_range_succ',Nat.add_comm]

end ThreeProblems.FCBulk
