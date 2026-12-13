import DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KSearch.AllOrders
import DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.Core.Preserve

/-!
# A single-bit ascent that preserves the initial zero and one

The small enumeration must deliver an index at least two. Both larger
coverage conditions are the same as for the unrestricted theorem.
-/

namespace DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KSearch

open DDF.UnifiedReality.CombinatoricsAndGraphs.ThresholdKemenyFourRunElimination
open DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyTheorem38AndAllRunsElimination
open DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyConjecture313CompleteProof
open DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KLocal

set_option maxHeartbeats 2500000

def HasPreservingAscent (c : List Bool) : Prop :=
  ∃ i : ℕ, 2 ≤ i ∧ i + 1 < c.length ∧
    graphK (thresholdGraph c) < graphK (thresholdGraph (flipBitAt c i))

/-- Finite enumeration in KSearch/BoundedSearch.py, restricted here to R ≤ 9.
The two half-volume bounds are precisely the complement of first_gap_improves. -/
def PreservingSmallCoverage : Prop :=
  ∀ (a : ℕ) (tail : List Bool), 1 ≤ a → tail.getLast? = some true → 2 ≤ tail.count true →
    let R := a + tail.count true
    let S : ℚ := (onePositionsFrom 1 (gapCode a tail).tail).sum
    R ≤ 9 → S < (R : ℚ) * (R + (2 : ℚ)) →
      (8 ≤ R → S < (R : ℚ) * (R + (1 : ℚ))) → HasPreservingAscent (gapCode a tail)

theorem preserving_of_pair (a h : ℕ) (tail : List Bool) (ha : 1 ≤ a) (hp : PairAt a tail h) :
    HasPreservingAscent (gapCode a tail) := by
  obtain ⟨xs, ys, rfl, _, hy, htest⟩ := hp
  have hne : ys ≠ [] := by rintro rfl; simp at hy
  have hlen := List.length_pos_iff.mpr hne
  have pair := pair_ascent a xs ys hy htest
  rcases pair with hi | hd
  · refine ⟨a + 1, by omega, ?_, hi⟩
    simp only [gapCode, List.length_cons, List.length_append, List.length_replicate]
    omega
  · refine ⟨a + 1 + 1 + xs.length, by omega, ?_, hd⟩
    simp only [gapCode, List.length_cons, List.length_append, List.length_replicate]
    omega

/-- The three coverage inputs suffice for every positive leading one-run
followed by a gap and at least two later ones. -/
theorem preserving_after_gap (small : PreservingSmallCoverage) (med : FiniteMedianCoverage)
    (long : LongHeadCoverage) (a : ℕ) (tail : List Bool)
    (ha : 1 ≤ a) (hl : tail.getLast? = some true) (hq : 2 ≤ tail.count true) :
    HasPreservingAscent (gapCode a tail) := by
  let R := a + tail.count true
  let S : ℚ := (onePositionsFrom 1 (gapCode a tail).tail).sum
  let D := S - tri R
  have hr : (R : ℚ) = (a : ℚ) + tail.count true := by dsimp only [R]; push_cast; rfl
  have ht : 2 ≤ tail.length := hq.trans List.count_le_length
  by_cases high : (8 ≤ R ∧ (R : ℚ) * (R + (1 : ℚ)) ≤ S) ∨ (R : ℚ) * (R + (2 : ℚ)) ≤ S
  · refine ⟨a + 1, by omega, ?_, first_gap_improves a tail ha hl ?_⟩
    · simp only [gapCode, List.length_cons, List.length_append, List.length_replicate]
      omega
    · dsimp only
      rw [← hr]
      rcases high with ⟨h8, hs⟩ | hs
      · exact Or.inl ⟨by exact_mod_cast h8, hs⟩
      · exact Or.inr hs
  have hs₂ : S < (R : ℚ) * (R + (2 : ℚ)) := lt_of_not_ge (fun h => high (Or.inr h))
  have hs₁ : 8 ≤ R → S < (R : ℚ) * (R + (1 : ℚ)) :=
    fun h8 => lt_of_not_ge (fun h => high (Or.inl ⟨h8, h⟩))
  by_cases h9 : R ≤ 9
  · exact small a tail ha hl hq h9 hs₂ hs₁
  have h10 : 10 ≤ R := by omega
  have hd : 0 ≤ D := nonnegative_excess a tail
  have hdmax : D < tri R := by
    have hs := hs₁ (by omega)
    dsimp only [D, tri]
    linarith only [hs]
  by_cases he : 4 * D ^ 2 ≤ (R : ℚ) ^ 3
  · by_cases h1 : a = 1
    · subst a
      apply DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.Head.preserve_short tail hl hq
      dsimp only [D, S, R, tri] at he
      rw [Nat.cast_add, Nat.cast_one] at he
      exact he
    refine ⟨a, by omega, ?_, ?_⟩
    · simp only [gapCode, List.length_cons, List.length_append, List.length_replicate]
      omega
    · cases a with
      | zero => omega
      | succ u =>
        apply DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.Head.delete_initial_end u tail hl (by dsimp only [R] at h10; omega)
        dsimp only [D, S, tri, R] at he
        rw [Nat.cast_add, Nat.cast_add, Nat.cast_one] at he
        exact he
  have he' : (R : ℚ) ^ 3 < 4 * D ^ 2 := lt_of_not_ge he
  rcases le_total R (3 * tail.count true) with hm | hlong
  · by_cases hb : R ≤ 65
    · exact preserving_of_pair _ _ _ ha (med a tail ha hl hq h10 hb hm hd he' hdmax)
    have h66 : 66 ≤ (R : ℚ) := by exact_mod_cast (show 66 ≤ R by omega)
    have hm' : (R : ℚ) ≤ 3 * (tail.count true : ℚ) := by exact_mod_cast hm
    dsimp only [D] at hd he'
    rw [hr] at h66 hm' hd he'
    exact universalAt_ascent_ge_two a tail ha hl hq
      (DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KContinuum.large_median _ _ _ h66 hm' hd he')
  · obtain ⟨h, _, hp⟩ := long a tail ha hl hq h10 hlong hd he'
    exact preserving_of_pair a h tail ha hp

private theorem preserving_of_nonpineapple (a : ℕ) (tail : List Bool) (ha : 1 ≤ a)
    (hv : ValidThresholdCode (gapCode a tail))
    (hnp : ∀ r : ℕ, 2 ≤ r → r + 1 < (gapCode a tail).length →
      gapCode a tail ≠ pineappleCode (gapCode a tail).length r)
    (gap : tail.getLast? = some true → 2 ≤ tail.count true → HasPreservingAscent (gapCode a tail)) :
    HasPreservingAscent (gapCode a tail) := by
  have hl := hv.2
  simp only [gapCode, List.getLast?_cons_of_ne_nil (show List.replicate a true ++ false :: tail ≠ []
    by simp), List.getLast?_append_of_ne_nil _ (show false :: tail ≠ [] by simp)] at hl
  have he : tail ≠ [] := by rintro rfl; simp at hl
  rw [List.getLast?_cons_of_ne_nil he] at hl
  have hq : 1 ≤ tail.count true := List.count_pos_iff.mpr (List.mem_of_getLast? hl)
  by_cases h2 : 2 ≤ tail.count true
  · exact gap hl h2
  obtain ⟨b, rfl⟩ := sole_hub tail hl (by omega)
  have hlen : (gapCode a (List.replicate b false ++ [true])).length = a + b + 3 := by
    simp only [gapCode, List.length_cons, List.length_append, List.length_nil, List.length_replicate]
    omega
  exfalso
  apply hnp (a + 1) (by omega) (by rw [hlen]; omega)
  unfold pineappleCode
  rw [hlen, show a + b + 3 - 1 - (a + 1) = b + 1 by omega, Nat.add_sub_cancel]
  simp [gapCode, List.replicate_succ]

private theorem complete_floor (R : ℚ) (hR : 2 ≤ R) :
    gapFloor R 1 (R * (R + 1) / 2 + 1) < 0 := by
  have hr : 0 < R := by linarith
  have he : gapFloor R 1 (R * (R + 1) / 2 + 1) = -(R ^ 2 + 2 * R - 1) / 2 := by
    dsimp only [gapFloor]
    field_simp
    ring
  rw [he]
  nlinarith

/-- The penultimate one of a complete code of order at least four can be removed. -/
theorem preserving_complete (a : ℕ) (ha : 1 ≤ a) :
    HasPreservingAscent (false :: (List.replicate a true ++ [true, true])) := by
  let c := false :: (List.replicate a true ++ [true, true])
  let d := gapCode a [true]
  have hi : flipBitAt d (a + 1) = c := by
    simpa [d, gapCode, c] using flip_split (false :: List.replicate a true) [true] false
  have hd : flipBitAt c (a + 1) = d := by
    simpa [d, gapCode, c] using flip_split (false :: List.replicate a true) [true] true
  refine ⟨a + 1, by omega, ?_, ?_⟩
  · simp
  change graphK (thresholdGraph c) < graphK (thresholdGraph (flipBitAt c (a + 1)))
  rw [hd]
  let S : ℚ := (onePositionsFrom 1 d.tail).sum
  have hs : S = ((a : ℚ) + 1) * ((a : ℚ) + 1 + 1) / 2 + 1 := by
    dsimp only [S, d, gapCode, List.tail_cons]
    rw [prefix_positions, List.sum_append, Nat.cast_add, consecutive_sum]
    simp [onePositionsFrom]
    ring
  have hs0 : 0 < S := by rw [hs]; positivity
  have hf : gapFloor ((a : ℚ) + 1) 1 S < 0 := by
    rw [hs]
    apply complete_floor
    have hx : (1 : ℚ) ≤ a := by exact_mod_cast ha
    linarith
  have he := first_gap_gain a [true] (by rfl)
  dsimp only at he
  have hc : (([true].count true : ℕ) : ℚ) = 1 := by simp
  have hv : wholeCodeTeleConst (onePositionsFrom (a + 2) [true]) = 0 := by
    simp [onePositionsFrom, wholeCodeTeleConst]
  rw [hi, hc, hv, sub_zero] at he
  have hn : S * (S + a + 1) * (graphK (thresholdGraph c) - graphK (thresholdGraph d)) < 0 :=
    he.trans_lt (mul_neg_of_pos_of_neg (by positivity) hf)
  exact sub_neg.mp (neg_of_mul_neg_right hn (by positivity))

private theorem prefix_kept (xs : List Bool) (i : ℕ) (hi : 2 ≤ i) :
    ∃ tail, flipBitAt (false :: true :: xs) i = false :: true :: tail := by
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le hi
  rw [hj, Nat.add_comm 2 j]
  unfold flipBitAt
  simp only [List.take_succ_cons, List.cons_append]
  exact ⟨_, rfl⟩

/-- Reduce a code of fixed order to its first gap, retaining any order bound. -/
theorem preserving_assembly (c : List Bool) (hn : 4 ≤ c.length)
    (hv : ValidThresholdCode c) (h01 : ∃ tail, c = false :: true :: tail)
    (hnp : ∀ r : ℕ, 2 ≤ r → r + 1 < c.length → c ≠ pineappleCode c.length r)
    (gap : ∀ (a : ℕ) (tail : List Bool), c = gapCode a tail → 1 ≤ a →
      tail.getLast? = some true → 2 ≤ tail.count true → HasPreservingAscent (gapCode a tail)) :
    ∃ i : ℕ, 2 ≤ i ∧ i + 1 < c.length ∧ (flipBitAt c i).length = c.length ∧
      ValidThresholdCode (flipBitAt c i) ∧ (∃ tail, flipBitAt c i = false :: true :: tail) ∧
      graphK (thresholdGraph c) < graphK (thresholdGraph (flipBitAt c i)) := by
  have has : HasPreservingAscent c := by
    obtain ⟨xs, rfl⟩ := h01
    rcases initial_run xs with ⟨n, rfl⟩ | ⟨n, ys, rfl⟩
    · have hn' : 2 ≤ n := by simp at hn; omega
      obtain ⟨k, h⟩ := Nat.exists_eq_add_of_le hn'
      rw [h, Nat.add_comm 2 k, List.replicate_add]
      simpa only [List.replicate_succ, List.replicate_zero, List.cons_append] using
        preserving_complete (k + 1) (by omega)
    · have he : false :: true :: (List.replicate n true ++ false :: ys) =
          gapCode (n + 1) ys := by rw [gapCode, List.replicate_succ, List.cons_append]
      rw [he] at hv hnp ⊢
      exact preserving_of_nonpineapple _ _ (by omega) hv hnp (gap _ _ he (by omega))
  obtain ⟨i, hi, hj, himp⟩ := has
  obtain ⟨hlen, hval⟩ := legal c hv i hj
  refine ⟨i, hi, hj, hlen, hval, ?_, himp⟩
  obtain ⟨xs, rfl⟩ := h01
  exact prefix_kept xs i hi

/-- Conditional ascent through codes of the same order beginning with 01. -/
theorem all_orders_preserving_ascent (small : PreservingSmallCoverage) (med : FiniteMedianCoverage)
    (long : LongHeadCoverage) (c : List Bool) (hn : 4 ≤ c.length)
    (hv : ValidThresholdCode c) (h01 : ∃ tail, c = false :: true :: tail)
    (hnp : ∀ r : ℕ, 2 ≤ r → r + 1 < c.length → c ≠ pineappleCode c.length r) :
    ∃ i : ℕ, 2 ≤ i ∧ i + 1 < c.length ∧ (flipBitAt c i).length = c.length ∧
      ValidThresholdCode (flipBitAt c i) ∧ (∃ tail, flipBitAt c i = false :: true :: tail) ∧
      graphK (thresholdGraph c) < graphK (thresholdGraph (flipBitAt c i)) := by
  apply preserving_assembly c hn hv h01 hnp
  intro a tail _ ha hl hq
  exact preserving_after_gap small med long a tail ha hl hq

end DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KSearch
