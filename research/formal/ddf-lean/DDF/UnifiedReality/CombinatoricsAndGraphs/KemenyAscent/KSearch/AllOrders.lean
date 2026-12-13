import DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.Core.Head
import DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KSearch.FirstGap
import DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KContinuum.MedianAscent
import DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KDelta.Terminal11

/-!
# Single-bit ascent for 01-prefixed codes, conditional on three external checks

The theorem below makes the boundary between kernel proofs and external
computations explicit. Its three arguments are propositions, with no new
axioms. The small check concerns actual codes. Both later checks concern
paired comparisons on actual discrete segments, so there is no requirement
to cover arbitrary rational prefix data.
-/

namespace DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KSearch

open DDF.UnifiedReality.CombinatoricsAndGraphs.ThresholdKemenyFourRunElimination
open DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyTheorem38AndAllRunsElimination
open DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyConjecture313CompleteProof
open DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KLocal

set_option maxHeartbeats 2500000

/-- Zero-based index 1 is legal. The initial zero and terminal one are fixed. -/
def HasAscent (c : List Bool) : Prop :=
  ∃ i : ℕ, 1 ≤ i ∧ i + 1 < c.length ∧
    graphK (thresholdGraph c) < graphK (thresholdGraph (flipBitAt c i))

/-- The target is the (h+1)st later one. The final hub belongs to ys. -/
def PairAt (a : ℕ) (tail : List Bool) (h : ℕ) : Prop :=
  ∃ xs ys : List Bool, tail = xs ++ true :: ys ∧ xs.count true = h ∧
    ys.getLast? = some true ∧
    let x := a + 1
    let j := x + 1 + xs.length
    let A := prefixSumFrom 1 (List.replicate a true)
    let P := A + prefixSumFrom (x + 1) xs
    let S : ℚ := (P : ℚ) + j + prefixSumFrom (j + 1) ys
    let r := ys.count true
    let q := xs.count true + r + 1
    0 < pairTest ((a : ℚ) + q) q ((r : ℚ) + 1) j P S (before x A r xs)

/-- Finite enumeration in KSearch/BoundedSearch.py, restricted here to R ≤ 9.
The two half-volume bounds are precisely the complement of first_gap_improves. -/
def SmallCoverage : Prop :=
  ∀ (a : ℕ) (tail : List Bool), 1 ≤ a → tail.getLast? = some true → 2 ≤ tail.count true →
    let R := a + tail.count true
    let S : ℚ := (onePositionsFrom 1 (gapCode a tail).tail).sum
    R ≤ 9 → S < (R : ℚ) * (R + (2 : ℚ)) →
      (8 ≤ R → S < (R : ℚ) * (R + (1 : ℚ))) → HasAscent (gapCode a tail)

/-- The finite median comparison in Core/FiniteMedian.py. -/
def FiniteMedianCoverage : Prop :=
  ∀ (a : ℕ) (tail : List Bool), 1 ≤ a → tail.getLast? = some true → 2 ≤ tail.count true →
    let q := tail.count true
    let R := a + q
    let D := ((onePositionsFrom 1 (gapCode a tail).tail).sum : ℚ) - tri R
    10 ≤ R → R ≤ 65 → R ≤ 3 * q → 0 ≤ D → (R : ℚ) ^ 3 < 4 * D ^ 2 →
      D < tri R → PairAt a tail ((q - 1) / 2)

/-- The adaptive-rank comparison in KProof/LargeHead.py and its accompanying
mathematical estimates. The separate small check covers R = 9. -/
def LongHeadCoverage : Prop :=
  ∀ (a : ℕ) (tail : List Bool), 1 ≤ a → tail.getLast? = some true → 2 ≤ tail.count true →
    let q := tail.count true
    let R := a + q
    let D := ((onePositionsFrom 1 (gapCode a tail).tail).sum : ℚ) - tri R
    10 ≤ R → 3 * q ≤ R → 0 ≤ D → (R : ℚ) ^ 3 < 4 * D ^ 2 →
      ∃ h : ℕ, 2 * h ≤ q - 2 ∧ PairAt a tail h

theorem ascent_of_pair (a h : ℕ) (tail : List Bool) (hp : PairAt a tail h) :
    HasAscent (gapCode a tail) := by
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

theorem nonnegative_excess (a : ℕ) (tail : List Bool) :
    0 ≤ ((onePositionsFrom 1 (gapCode a tail).tail).sum : ℚ) - tri (a + tail.count true : ℕ) := by
  have h := (mass_bounds 1 (gapCode a tail).tail).1
  have hc : (gapCode a tail).tail.count true = a + tail.count true := by simp [gapCode]
  rw [hc, ← prefix_eq_positions, Nat.cast_one] at h
  unfold tri
  linarith only [h]

/-- The three coverage inputs suffice for every positive leading one-run
followed by a gap and at least two later ones. -/
theorem ascent_after_gap (small : SmallCoverage) (med : FiniteMedianCoverage)
    (long : LongHeadCoverage) (a : ℕ) (tail : List Bool)
    (ha : 1 ≤ a) (hl : tail.getLast? = some true) (hq : 2 ≤ tail.count true) :
    HasAscent (gapCode a tail) := by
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
  · refine ⟨a, ha, ?_, ?_⟩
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
    · exact ascent_of_pair _ _ _ (med a tail ha hl hq h10 hb hm hd he' hdmax)
    have h66 : 66 ≤ (R : ℚ) := by exact_mod_cast (show 66 ≤ R by omega)
    have hm' : (R : ℚ) ≤ 3 * (tail.count true : ℚ) := by exact_mod_cast hm
    dsimp only [D] at hd he'
    rw [hr] at h66 hm' hd he'
    exact DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KContinuum.large_median_single_bit_ascent a tail ha hl hq h66 hm' hd he'
  · obtain ⟨h, _, hp⟩ := long a tail ha hl hq h10 hlong hd he'
    exact ascent_of_pair a h tail hp

theorem initial_run (xs : List Bool) :
    (∃ n, xs = List.replicate n true) ∨
      (∃ n ys, xs = List.replicate n true ++ false :: ys) := by
  induction xs with
  | nil => exact Or.inl ⟨0, rfl⟩
  | cons b xs ih =>
    cases b with
    | false => exact Or.inr ⟨0, xs, rfl⟩
    | true =>
      rcases ih with ⟨n, rfl⟩ | ⟨n, ys, rfl⟩
      · exact Or.inl ⟨n + 1, by rw [List.replicate_succ]⟩
      · exact Or.inr ⟨n + 1, ys, by rw [List.replicate_succ, List.cons_append]⟩

theorem sole_hub (xs : List Bool) (hl : xs.getLast? = some true)
    (hc : xs.count true = 1) : ∃ b, xs = List.replicate b false ++ [true] := by
  induction xs with
  | nil => simp at hl
  | cons x xs ih =>
    by_cases he : xs = []
    · subst xs
      cases x with
      | false => simp at hl
      | true => exact ⟨0, rfl⟩
    rw [List.getLast?_cons_of_ne_nil he] at hl
    cases x with
    | false =>
      have hh : xs.count true = 1 := by simpa using hc
      obtain ⟨b, hb⟩ := ih hl hh
      exact ⟨b + 1, by rw [List.replicate_succ, List.cons_append, ← hb]⟩
    | true =>
      have hh : 0 < xs.count true := List.count_pos_iff.mpr (List.mem_of_getLast? hl)
      simp at hc
      omega

private theorem gap_of_nonpineapple (small : SmallCoverage) (med : FiniteMedianCoverage)
    (long : LongHeadCoverage) (a : ℕ) (tail : List Bool) (ha : 1 ≤ a)
    (hv : ValidThresholdCode (gapCode a tail))
    (hnp : ∀ r : ℕ, 2 ≤ r → r + 1 < (gapCode a tail).length →
      gapCode a tail ≠ pineappleCode (gapCode a tail).length r) :
    HasAscent (gapCode a tail) := by
  have hl := hv.2
  simp only [gapCode, List.getLast?_cons_of_ne_nil (show List.replicate a true ++ false :: tail ≠ []
    by simp), List.getLast?_append_of_ne_nil _ (show false :: tail ≠ [] by simp)] at hl
  have he : tail ≠ [] := by rintro rfl; simp at hl
  rw [List.getLast?_cons_of_ne_nil he] at hl
  have hq : 1 ≤ tail.count true := List.count_pos_iff.mpr (List.mem_of_getLast? hl)
  by_cases h2 : 2 ≤ tail.count true
  · exact ascent_after_gap small med long a tail ha hl h2
  obtain ⟨b, rfl⟩ := sole_hub tail hl (by omega)
  have hlen : (gapCode a (List.replicate b false ++ [true])).length = a + b + 3 := by
    simp only [gapCode, List.length_cons, List.length_append, List.length_nil, List.length_replicate]
    omega
  exfalso
  apply hnp (a + 1) (by omega) (by rw [hlen]; omega)
  unfold pineappleCode
  rw [hlen, show a + b + 3 - 1 - (a + 1) = b + 1 by omega, Nat.add_sub_cancel]
  simp [gapCode, List.replicate_succ]

theorem legal (c : List Bool) (hv : ValidThresholdCode c) (i : ℕ)
    (hi : i + 1 < c.length) :
    (flipBitAt c i).length = c.length ∧ ValidThresholdCode (flipBitAt c i) := by
  have hd : c.drop (i + 1) ≠ [] := by
    have hp : 0 < (c.drop (i + 1)).length := by rw [List.length_drop]; omega
    exact List.length_pos_iff.mp hp
  have hlast : (c.drop (i + 1)).getLast? = some true := by
    rw [← List.getLast?_append_of_ne_nil (c.take (i + 1)) hd, List.take_append_drop]
    exact hv.2
  have hlen : (flipBitAt c i).length = c.length := by
    unfold flipBitAt
    rw [List.getElem?_eq_getElem (show i < c.length by omega)]
    simp only [List.length_append, List.length_cons, List.length_nil, List.length_take,
      List.length_drop, Nat.min_eq_left (show i ≤ c.length by omega)]
    omega
  refine ⟨hlen, by rw [hlen]; exact hv.1, ?_⟩
  unfold flipBitAt
  rw [List.getLast?_append_of_ne_nil _ hd, hlast]

/-- Conditional all-orders statement for connected codes beginning with 01.
The improving neighbor has the same order and is again a valid threshold code.
Under these hypotheses any local maximum is a proper pineapple. -/
theorem all_orders_single_bit_ascent (small : SmallCoverage) (med : FiniteMedianCoverage)
    (long : LongHeadCoverage) (c : List Bool) (hn : 4 ≤ c.length)
    (hv : ValidThresholdCode c) (h01 : ∃ tail, c = false :: true :: tail)
    (hnp : ∀ r : ℕ, 2 ≤ r → r + 1 < c.length → c ≠ pineappleCode c.length r) :
    ∃ i : ℕ, 1 ≤ i ∧ i + 1 < c.length ∧ (flipBitAt c i).length = c.length ∧
      ValidThresholdCode (flipBitAt c i) ∧
      graphK (thresholdGraph c) < graphK (thresholdGraph (flipBitAt c i)) := by
  have has : HasAscent c := by
    obtain ⟨xs, rfl⟩ := h01
    rcases initial_run xs with ⟨n, rfl⟩ | ⟨n, ys, rfl⟩
    · have hn' : 2 ≤ n := by simp at hn; omega
      obtain ⟨k, h⟩ := Nat.exists_eq_add_of_le hn'
      rw [h, Nat.add_comm 2 k, List.replicate_add]
      have ht := (DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KDelta.terminal11_single_bit_ascent false
        (true :: List.replicate k true)).2
      obtain ⟨i, hi, hj, _, _, _, himp⟩ := ht
      exact ⟨i, hi, hj, himp⟩
    · have he : false :: true :: (List.replicate n true ++ false :: ys) =
          gapCode (n + 1) ys := by rw [gapCode, List.replicate_succ, List.cons_append]
      rw [he] at hv hnp ⊢
      exact gap_of_nonpineapple small med long _ _ (by omega) hv hnp
  obtain ⟨i, hi, hj, himp⟩ := has
  obtain ⟨hlen, hval⟩ := legal c hv i hj
  exact ⟨i, hi, hj, hlen, hval, himp⟩

end DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KSearch

