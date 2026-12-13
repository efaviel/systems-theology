import Core.OrdinalBlockMoments

/-! Interpolation at the distinct positions occupied by equally sized
blocks. The number of roots is the number of other blocks of that size. -/

namespace ThreeProblems.Core.OrdinalBlocks

open Finset
open scoped Classical
noncomputable section

variable {n : ℕ} {J : Type} [Fintype J] [LinearOrder J] (c : Fin n → J)

abbrev blockSize (i : J) := Fintype.card (Cell c i)
def peers (i : J) : Finset J := univ.filter fun j => blockSize c j=blockSize c i
def others (i : J) : Finset J := (peers c i).erase i

omit [Fintype J] in
private theorem three_counts (i : J) : lowerCount c i + blockSize c i + upperCount c i = n := by
  classical
  have eq (x : Fin n) :
      (if c x < i then 1 else 0 : ℕ) + (if c x = i then 1 else 0) + (if i < c x then 1 else 0) = 1 := by
    rcases lt_trichotomy (c x) i with h|h|h
    · simp [h,h.ne,not_lt_of_gt h]
    · simp [h]
    · simp [h,h.ne',not_lt_of_gt h]
  have sums := sum_congr (s₁:=@univ (Fin n) _) rfl (fun x _ => eq x)
  simpa [sum_add_distrib,sum_boole,blockSize,Fintype.card_subtype,lowerCount,upperCount] using sums

omit [Fintype J] in
private theorem lower_lt {i j : J} (u : Cell c i) (lt : i < j) : lowerCount c i < lowerCount c j := by
  apply card_lt_card
  apply ssubset_iff.mpr
  refine ⟨u.1,?_,?_⟩
  · simp [u.2]
  · intro x hx
    rcases mem_insert.mp hx with eq|hx
    · simpa [eq,u.2] using lt
    · exact mem_filter.mpr ⟨mem_univ _,lt_trans (mem_filter.mp hx).2 lt⟩

omit [Fintype J] in
theorem separate_positions {i j : J} (ne : i≠j) (u : Cell c i) (v : Cell c j)
    (same : blockSize c i=blockSize c j) (a b : ℕ) : shifted c i a b ≠ shifted c j a b := by
  have sumI := three_counts c i
  have sumJ := three_counts c j
  have pos : 0 < n := u.1.isLt.bot_lt
  have different : lowerCount c i ≠ lowerCount c j := by
    rcases lt_or_gt_of_ne ne with lt|lt
    · exact (lower_lt c u lt).ne
    · exact (lower_lt c v lt).ne'
  have balance : (upperCount c i : ℤ) - upperCount c j = (lowerCount c j : ℤ) - lowerCount c i := by omega
  intro eq
  unfold shifted at eq
  push_cast at eq
  have zero : (n:ℤ)*((lowerCount c i : ℤ)-lowerCount c j)=0 := by
    linear_combination -eq + ((n : ℤ) + 1) * balance
  have lower := (mul_eq_zero.mp zero).resolve_left (by exact_mod_cast pos.ne')
  exact different (by exact_mod_cast sub_eq_zero.mp lower)

theorem marker_bound (i : J) : ((others c i).card+1)*blockSize c i ≤ n := by
  have mem : i ∈ peers c i := mem_filter.mpr ⟨mem_univ _,rfl⟩
  have h := card_erase_add_one mem
  have mass : (∑ j,blockSize c j)=n := by
    simpa only [Fintype.card_sigma,Fintype.card_fin,blockSize] using Fintype.card_congr (Equiv.sigmaFiberEquiv c)
  calc
    _ = (peers c i).card*blockSize c i := by rw [others,h]
    _ = ∑ j ∈ peers c i,blockSize c j := by
      rw [←Nat.nsmul_eq_mul,←sum_const]
      apply sum_congr rfl
      intro j hj
      exact (mem_filter.mp hj).2.symm
    _ ≤ ∑ j, blockSize c j := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)
    _ = n := mass

/-- At every cutoff strictly larger than half the host, each nontrivial
block of card size or less can be separated from all blocks of its size. -/
theorem half_budget {k : ℕ} (half : n < 2*k) (i : J) (two : 2 ≤ blockSize c i)
    (cap : blockSize c i ≤ k) : blockSize c i + (others c i).card ≤ k := by
  have mass := marker_bound c i
  obtain ⟨a,ea⟩ := Nat.exists_eq_add_of_le two
  obtain ⟨b,eb⟩ := Nat.exists_eq_add_of_le cap
  by_contra! large
  have lb : b+2 ≤ (others c i).card+1 := by omega
  have h := (Nat.mul_le_mul_right (blockSize c i) lb).trans mass
  rw [eb,ea] at half
  rw [ea] at h
  nlinarith [Nat.zero_le (a*b)]

/-- On at most fifteen vertices, all nontrivial sizes up to nine
allow one marker for each other equally sized block. -/
theorem nine_budget (hn : n ≤ 15) (i : J) (two : 2 ≤ blockSize c i) (cap : blockSize c i ≤ 9) :
    blockSize c i + (others c i).card ≤ 9 := by
  exact half_budget c (by omega) i two cap

#print axioms separate_positions
#print axioms half_budget
#print axioms nine_budget

end
end ThreeProblems.Core.OrdinalBlocks
