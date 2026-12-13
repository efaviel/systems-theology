import DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KSearch.Finite
import DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KLocal.RefinedRank
import DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KSearch.FixedVolume

/-!
# Unconditional ascent at sufficiently large graph orders

The final one bounds the order by R + D + 1. At orders at least 330
the scalar median budget suffices for 21 ≤ R ≤ 65, and the high-volume
test handles R ≤ 20. At orders at least 2325 the fixed-volume comparison
also covers the long-run range below R = 225.
-/

namespace DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KSearch

open DDF.UnifiedReality.CombinatoricsAndGraphs.ThresholdKemenyFourRunElimination
open DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyTheorem38AndAllRunsElimination
open DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyConjecture313CompleteProof
open DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KLocal
open DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KProof.LongHead

set_option maxHeartbeats 2500000

theorem ranks_from_225 : RanksFrom 225 := by
  intro R q S hR
  exact refined_rank R q S (by exact_mod_cast hR)

theorem refined_preserving_ascent (small : PreservingSmallCoverage) (med : FiniteMedianCoverage)
    (long : LongHeadBelow 225) (c : List Bool) (hn : 4 ≤ c.length)
    (hv : ValidThresholdCode c) (h01 : ∃ tail, c = false :: true :: tail)
    (hnp : ∀ r : ℕ, 2 ≤ r → r + 1 < c.length → c ≠ pineappleCode c.length r) :
    ∃ i : ℕ, 2 ≤ i ∧ i + 1 < c.length ∧ (flipBitAt c i).length = c.length ∧
      ValidThresholdCode (flipBitAt c i) ∧ (∃ tail, flipBitAt c i = false :: true :: tail) ∧
      graphK (thresholdGraph c) < graphK (thresholdGraph (flipBitAt c i)) :=
  all_orders_preserving_ascent small med (long_head_coverage 225 long ranks_from_225)
    c hn hv h01 hnp

theorem length_from_last (xs : List Bool) (hl : xs.getLast? = some true) :
    (xs.length : ℚ) ≤ ((onePositionsFrom 1 xs).sum : ℚ) - tri (xs.count true) + xs.count true := by
  obtain ⟨ys, rfl⟩ := List.getLast?_eq_some_iff.mp hl
  have hh := (mass_bounds 1 ys).1
  rw [prefix_eq_positions, prefix_append]
  simp [prefixSumFrom, tri]
  push_cast at hh
  linarith only [hh]

theorem gap_length_le (a : ℕ) (tail : List Bool) (hl : tail.getLast? = some true) :
    let R := a + tail.count true
    let S : ℚ := (onePositionsFrom 1 (gapCode a tail).tail).sum
    ((gapCode a tail).length : ℚ) ≤ S - tri R + R + 1 := by
  have hne : tail ≠ [] := by rintro rfl; simp at hl
  have ht : (gapCode a tail).tail.getLast? = some true := by
    dsimp only [gapCode, List.tail_cons]
    rwa [List.getLast?_append_of_ne_nil _ (by simp), List.getLast?_cons_of_ne_nil hne]
  have hh := length_from_last _ ht
  rw [show (gapCode a tail).tail.count true = a + tail.count true by simp [gapCode]] at hh
  dsimp only
  rw [show (gapCode a tail).length = (gapCode a tail).tail.length + 1 by rfl,
    Nat.cast_add, Nat.cast_one]
  exact add_le_add_left hh 1

private theorem short_budget (R q K D : ℚ) (hR : 21 ≤ R) (hu : R ≤ 65)
    (hm : R ≤ 3 * q) (hq : q ≤ R) (hk : 2 * K ≤ q + 2) (hd : 264 ≤ D) :
    5 * q * (K + R + q + 2) < D * (5 * q - R - 2) := by
  have h₁ := mul_nonneg (sub_nonneg.mpr hu) (show 0 ≤ 5 * R - 17 by linarith)
  have h₂ := mul_nonneg (show 0 ≤ q - R/3 by linarith)
    (show 0 ≤ 1305 - 15/2 * (R + q) by linarith)
  have h₃ := mul_le_mul_of_nonneg_right hd (show 0 ≤ 5 * q - R - 2 by linarith)
  have h₄ := mul_le_mul_of_nonneg_left hk (show 0 ≤ q by linarith)
  linarith only [h₁, h₂, h₃, h₄]

theorem gap_above_330 (a : ℕ) (tail : List Bool)
    (ha : 1 ≤ a) (hl : tail.getLast? = some true) (hq : 2 ≤ tail.count true)
    (hn : 330 ≤ (gapCode a tail).length)
    (long : let q := tail.count true
            let R := a + q
            let D := ((onePositionsFrom 1 (gapCode a tail).tail).sum : ℚ) - tri R
            21 ≤ R → 3 * q ≤ R → 0 ≤ D → (R : ℚ) ^ 3 < 4 * D ^ 2 →
              ∃ h : ℕ, 2 * h ≤ q - 2 ∧ PairAt a tail h) :
    HasPreservingAscent (gapCode a tail) := by
  let R := a + tail.count true
  let S : ℚ := (onePositionsFrom 1 (gapCode a tail).tail).sum
  let D := S - tri R
  have hr : (R : ℚ) = (a : ℚ) + tail.count true := by dsimp only [R]; push_cast; rfl
  have ht : 2 ≤ tail.length := hq.trans List.count_le_length
  have hlen : 330 ≤ D + R + 1 :=
    le_trans (by exact_mod_cast hn) (gap_length_le a tail hl)
  by_cases h20 : R ≤ 20
  · refine ⟨a + 1, by omega, ?_, first_gap_improves a tail ha hl ?_⟩
    · simp only [gapCode, List.length_cons, List.length_append, List.length_replicate]
      omega
    · dsimp only
      rw [← hr]
      right
      have hr20 : (R : ℚ) ≤ 20 := by exact_mod_cast h20
      have hs := mul_le_mul hr20 hr20 (by positivity) (by norm_num)
      dsimp only [D, tri] at hlen
      change (R : ℚ) * (R + 2) ≤ S
      linarith only [hlen, hr20, hs]
  have h10 : 10 ≤ R := by omega
  have hd : 0 ≤ D := nonnegative_excess a tail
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
  · have hm' : (R : ℚ) ≤ 3 * (tail.count true : ℚ) := by exact_mod_cast hm
    have hr21 : 21 ≤ (R : ℚ) := by exact_mod_cast (show 21 ≤ R by omega)
    apply universalAt_ascent_ge_two a tail ha hl hq
    rw [← hr]
    by_cases h65 : R ≤ 65
    · have hr65 : (R : ℚ) ≤ 65 := by exact_mod_cast h65
      have hqR : (tail.count true : ℚ) ≤ R := by
        exact_mod_cast (show tail.count true ≤ R by omega)
      apply DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KContinuum.median_of_budget _ _ _ hr21 hm'
      intro K hk
      exact short_budget R (tail.count true) K D hr21 hr65 hm' hqR
        (by rcases hk with h | h <;> linarith) (by linarith only [hlen, hr65])
    exact DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KContinuum.large_median _ _ _
      (by exact_mod_cast (show 66 ≤ R by omega)) hm' hd he'
  · obtain ⟨h, _, hp⟩ := long (by omega) hlong hd he'
    exact preserving_of_pair a h tail ha hp

theorem large_gap_ascent (a : ℕ) (tail : List Bool)
    (ha : 1 ≤ a) (hl : tail.getLast? = some true) (hq : 2 ≤ tail.count true)
    (hn : 2325 ≤ (gapCode a tail).length) : HasPreservingAscent (gapCode a tail) := by
  apply gap_above_330 a tail ha hl hq (by omega)
  intro q R D hR hlong hd he
  let S : ℚ := (onePositionsFrom 1 (gapCode a tail).tail).sum
  have hq' : 2 ≤ (q : ℚ) := by exact_mod_cast hq
  have hlong' : 3 * (q : ℚ) ≤ R := by exact_mod_cast hlong
  have hu : ∃ h : ℕ, 2 * (h : ℚ) ≤ (q : ℚ) - 2 ∧ UniversalRank R q ((q : ℚ) - h) S := by
    by_cases h225 : 225 ≤ R
    · exact refined_rank R q S (by exact_mod_cast h225) hq' hlong' hd he
    have hr224 : (R : ℚ) ≤ 224 := by exact_mod_cast (show R ≤ 224 by omega)
    have hlen : 2325 ≤ D + R + 1 :=
      le_trans (by exact_mod_cast hn) (gap_length_le a tail hl)
    have hvol : 2100 ≤ D := by linarith only [hlen, hr224]
    by_cases h66 : 66 ≤ R
    · exact fixed_volume_rank R q S (by exact_mod_cast h66) hr224 hq' hlong' hvol
    have hq21 : (q : ℚ) ≤ 21 := by exact_mod_cast (show q ≤ 21 by omega)
    have hr65 : (R : ℚ) ≤ 65 := by exact_mod_cast (show R ≤ 65 by omega)
    have hm := mul_le_mul hq21 hr65 (by positivity) (by norm_num)
    refine ⟨0, by simp; linarith, ?_⟩
    rw [Nat.cast_zero, sub_zero]
    exact first_rank R q S (by exact_mod_cast (show 9 ≤ R by omega)) hq' hlong'
      (by change (q : ℚ) * R ≤ D; linarith only [hm, hvol])
  obtain ⟨h, hk, hp⟩ := hu
  have hh : 2 * h + 2 ≤ q := by exact_mod_cast (show 2 * (h : ℚ) + 2 ≤ q by linarith)
  exact ⟨h, by omega, pair_of_rank a tail h ha hl (by omega) hp⟩

/-- This bound uses only inequalities and polynomial identities. -/
theorem fixed_volume_preserving_ascent (c : List Bool) (hn : 2325 ≤ c.length)
    (hv : ValidThresholdCode c) (h01 : ∃ tail, c = false :: true :: tail)
    (hnp : ∀ r : ℕ, 2 ≤ r → r + 1 < c.length → c ≠ pineappleCode c.length r) :
    ∃ i : ℕ, 2 ≤ i ∧ i + 1 < c.length ∧ (flipBitAt c i).length = c.length ∧
      ValidThresholdCode (flipBitAt c i) ∧ (∃ tail, flipBitAt c i = false :: true :: tail) ∧
      graphK (thresholdGraph c) < graphK (thresholdGraph (flipBitAt c i)) := by
  apply preserving_assembly c (by omega) hv h01 hnp
  intro a tail hc ha hl hq
  exact large_gap_ascent a tail ha hl hq (by rw [← hc]; exact hn)

theorem large_order_preserving_ascent (c : List Bool) (hn : 16801 ≤ c.length)
    (hv : ValidThresholdCode c) (h01 : ∃ tail, c = false :: true :: tail)
    (hnp : ∀ r : ℕ, 2 ≤ r → r + 1 < c.length → c ≠ pineappleCode c.length r) :
    ∃ i : ℕ, 2 ≤ i ∧ i + 1 < c.length ∧ (flipBitAt c i).length = c.length ∧
      ValidThresholdCode (flipBitAt c i) ∧ (∃ tail, flipBitAt c i = false :: true :: tail) ∧
      graphK (thresholdGraph c) < graphK (thresholdGraph (flipBitAt c i)) := by
  exact fixed_volume_preserving_ascent c (by omega) hv h01 hnp

end DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KSearch
