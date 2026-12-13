import FCDual.BitJoin
import FCBulk.Lanes

/-! Scatter a packed vector of amounts by adjoining one generator to all source
masks. Each selected point requires one word mask, subtraction, shift and addition. -/

namespace ThreeProblems.FCDual.Residual

open ThreeProblems.FCBulk

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1600000

def scatterOne (n j R : Nat) : Nat :=
  let high := R &&& ((2^40-1)*column 40 n (some j))
  high + ((R-high) <<< (40*2^j))

def scatterPrefix (n g R : Nat) : Nat → Nat
  | 0 => R
  | k+1 =>
    let low := scatterPrefix n g R k
    if g.testBit k then scatterOne n k low else low

def scatter (n g R : Nat) : Nat := scatterPrefix n g R n

theorem full_column (n j : Nat) :
    (2^40-1)*column 40 n (some j) =
      lanes (2^n) (fun a => if a.testBit j then 2^40-1 else 0) := by
  rw [← column_sum, Finset.mul_sum]
  unfold lanes
  apply Finset.sum_congr rfl
  intro a _
  cases h : a.testBit j <;> simp [flag,h]

theorem split_lanes (N j : Nat) (f : Nat → Nat) :
    lanes N (fun a => if a.testBit j then f a else 0) +
      lanes N (fun a => if a.testBit j then 0 else f a) = lanes N f := by
  unfold lanes
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  cases h : a.testBit j <;> simp [h]

theorem scatterOne_sound {n j : Nat} {f : Nat → Nat} (hj : j < n)
    (hf : ∀ a < 2^n, f a < 2^40) :
    scatterOne n j (lanes (2^n) f) = lanes (2^n) (mergeAmounts j f) := by
  let N := 2^n
  let lo := lanes N (fun a => if a.testBit j then 0 else f a)
  let hi := lanes N (fun a => if a.testBit j then f a else 0)
  have part : hi+lo = lanes N f := split_lanes _ _ _
  have eqlo : lanes N f - hi = lo := by omega
  change (lanes N f &&& ((2^40-1)*column 40 n (some j))) +
    ((lanes N f - (lanes N f &&& ((2^40-1)*column 40 n (some j)))) <<< (40*2^j)) = _
  rw [full_column, lanes_select N f (fun a => a.testBit j) hf]
  change hi + ((lanes N f - hi) <<< (40*2^j)) = _
  rw [eqlo, Nat.shiftLeft_eq]
  change hi + lo * 2^(40*2^j) = weighted (2^n) (mergeAmounts j f) (fun a => 2^(40*a))
  rw [merge_weighted hj]
  unfold hi lo lanes weighted
  rw [Finset.sum_mul, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a ha
  have hN : a < 2^n := Finset.mem_range.mp ha
  cases hb : a.testBit j with
  | false =>
    simp [hb, ← single_join_add hN hj hb, Nat.mul_add, pow_add, Nat.mul_assoc]
  | true => simp [hb, single_join_of_present hb]

theorem scatterPrefix_spec {n g w : Nat} {f : Nat → Nat}
    (room : w+n ≤ 40) (hf : ∀ a < 2^n, f a < 2^w) {k : Nat} (hk : k ≤ n) :
    ∃ h : Nat → Nat,
      (∀ a < 2^n, h a < 2^(w+k)) ∧
      lanes (2^n) h = scatterPrefix n g (lanes (2^n) f) k ∧
      ∀ x, weighted (2^n) h x = weighted (2^n) f (fun a => x (a ||| (g%2^k))) := by
  induction k with
  | zero =>
    refine ⟨f,by simpa using hf,rfl,?_⟩
    intro x
    simp only [pow_zero, Nat.mod_one, Nat.or_zero]
  | succ k ih =>
    obtain ⟨h,hh,eq,reindex⟩ := ih (by omega)
    have hk' : k < n := by omega
    by_cases bit : g.testBit k = true
    · refine ⟨mergeAmounts k h, ?_, ?_, ?_⟩
      · simpa [Nat.add_assoc] using merge_bound (j := k) hh
      · have lim (a) (ha : a < 2^n) : h a < 2^40 :=
          (hh a ha).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
        rw [scatterPrefix, ite_eq_left bit, ← eq, scatterOne_sound hk' lim]
      · intro x
        rw [merge_weighted hk', reindex, prefix_join, ite_eq_left bit]
        simp [Nat.or_assoc]
    · refine ⟨h,?_,?_,?_⟩
      · intro a ha
        exact (hh a ha).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
      · simp [scatterPrefix,bit,eq]
      · intro x
        rw [prefix_join, ite_eq_right bit]
        exact reindex x

theorem scatter_distribution {n g w : Nat} {f : Nat → Nat} (hg : g < 2^n) (room : w+n ≤ 40)
    (hf : ∀ a < 2^n, f a < 2^w) :
    ∃ h : Nat → Nat, (∀ a < 2^n, h a < 2^(w+n)) ∧
      lanes (2^n) h = scatter n g (lanes (2^n) f) ∧
      ∀ x, weighted (2^n) h x = weighted (2^n) f (fun a => x (a ||| g)) := by
  simpa [scatter,Nat.mod_eq_of_lt hg] using scatterPrefix_spec (g := g) room hf (Nat.le_refl n)

theorem scatter_sound {n g w : Nat} {f : Nat → Nat} (hg : g < 2^n) (room : w+n ≤ 40)
    (hf : ∀ a < 2^n, f a < 2^w) :
    scatter n g (lanes (2^n) f) =
      ∑ a ∈ Finset.range (2^n), f a * 2^(40*(a ||| g)) := by
  obtain ⟨h,_,eq,reindex⟩ := scatterPrefix_spec (g := g) room hf (Nat.le_refl n)
  unfold scatter
  rw [← eq]
  simpa [weighted,lanes,Nat.mod_eq_of_lt hg] using reindex (fun a => 2^(40*a))

#print axioms scatter_sound

end ThreeProblems.FCDual.Residual
