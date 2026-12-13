import FCDual.Columns
import Init.Data.BitVec.Bitblast

namespace ThreeProblems.FCDual.Residual

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000

theorem single_join_add {n a j : Nat} (ha : a < 2^n) (hj : j < n)
    (hb : a.testBit j = false) : a + 2^j = a ||| 2^j := by
  have hp : 2^j < 2^n := Nat.pow_lt_pow_right (by decide) hj
  have hsum : a+2^j < 2^(n+1) := by rw [pow_succ]; omega
  have ha' : a < 2^(n+1) := by omega
  have hp' : 2^j < 2^(n+1) := by omega
  let x := BitVec.ofNat (n+1) a
  let y := BitVec.ofNat (n+1) (2^j)
  have hand : x &&& y = 0 := by
    change BitVec.ofNat (n+1) a &&& BitVec.ofNat (n+1) (2^j) = 0
    rw [← BitVec.ofNat_and, Nat.and_two_pow, hb]
    simp
  have h := congrArg BitVec.toNat (BitVec.add_eq_or_of_and_eq_zero x y hand)
  simpa only [x,y,BitVec.toNat_add,BitVec.toNat_or,BitVec.toNat_ofNat,Nat.mod_eq_of_lt ha',Nat.mod_eq_of_lt hp',
    Nat.mod_eq_of_lt hsum] using h

theorem single_join_of_present {a j : Nat} (h : a.testBit j = true) : a ||| 2^j = a := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : j=i
  · subst i; simp [h]
  · simp [hi]

def weighted (N : Nat) (f x : Nat → Nat) : Nat := ∑ i ∈ Finset.range N, f i * x i

def mergeAmounts (j : Nat) (f : Nat → Nat) (s : Nat) : Nat :=
  (if s.testBit j then f s else 0) +
  (if 2^j ≤ s ∧ (s-2^j).testBit j = false then f (s-2^j) else 0)

theorem merge_bound {N w j : Nat} {f : Nat → Nat} (h : ∀ s < N, f s < 2^w) :
    ∀ s < N, mergeAmounts j f s < 2^(w+1) := by
  intro s hs
  have h1 := h s hs
  have h2 := h (s-2^j) ((Nat.sub_le _ _).trans_lt hs)
  rw [mergeAmounts,pow_succ]
  split <;> split <;> omega

private theorem shift_weighted {n j : Nat} (hj : j < n) (f x : Nat → Nat) :
    (∑ s ∈ Finset.range (2^n), if 2^j ≤ s ∧ (s-2^j).testBit j = false then
      f (s-2^j) * x s else 0) =
    ∑ a ∈ Finset.range (2^n), if a.testBit j = false then f a * x (a+2^j) else 0 := by
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  apply Finset.sum_bij (fun s _ => s-2^j)
  · intro s hs
    obtain ⟨hN,hle,hbit⟩ := Finset.mem_filter.mp hs
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ((Nat.sub_le _ _).trans_lt
      (Finset.mem_range.mp hN)),hbit⟩
  · intro s hs t ht e
    have h1 := (Finset.mem_filter.mp hs).2.1
    have h2 := (Finset.mem_filter.mp ht).2.1
    omega
  · intro a ha
    obtain ⟨hN,bit⟩ := Finset.mem_filter.mp ha
    have hlt := Finset.mem_range.mp hN
    have hp : 2^j < 2^n := Nat.pow_lt_pow_right (by decide) hj
    have added : a+2^j < 2^n := (single_join_add hlt hj bit) ▸ Nat.or_lt_two_pow hlt hp
    refine ⟨a+2^j,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr added,by omega,?_⟩,by omega⟩
    simpa using bit
  · intro s hs
    have hle := (Finset.mem_filter.mp hs).2.1
    rw [Nat.sub_add_cancel hle]

theorem merge_weighted {n j : Nat} (hj : j < n) (f x : Nat → Nat) :
    weighted (2^n) (mergeAmounts j f) x = weighted (2^n) f (fun a => x (a ||| 2^j)) := by
  simp only [weighted, mergeAmounts, Nat.add_mul, ite_mul, zero_mul, Finset.sum_add_distrib]
  rw [shift_weighted hj, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a ha
  have hN := Finset.mem_range.mp ha
  cases h : a.testBit j with
  | false => simp [h,single_join_add hN hj h]
  | true => simp [h,single_join_of_present h]

theorem prefix_join (g k : Nat) : g % 2^(k+1) =
    if g.testBit k then (g % 2^k) ||| 2^k else g % 2^k := by
  apply Nat.eq_of_testBit_eq
  intro i
  rcases lt_trichotomy i k with h | rfl | h
  · cases b : g.testBit k <;> simp [b,h,Nat.lt_succ_of_lt h,Ne.symm h.ne]
  · cases b : g.testBit i <;> simp [b]
  · have h1 : ¬i < k := by omega
    have h2 : ¬i < k+1 := by omega
    cases b : g.testBit k <;> simp [b,h1,h2,h.ne]

end ThreeProblems.FCDual.Residual
