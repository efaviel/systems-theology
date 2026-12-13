import KSearch.FirstGap

/-!
# Sparse tails admit a two-position test

Let q count the ones after the first gap, R count all the ones in the
creation tail and D denote the excess of the sum of their positions over
R(R+1)/2. When R ≥ 32, q² ≤ 2R and D ≥ 4R, it suffices to test insertion
at the left boundary of the first gap and deletion immediately after it.
-/

namespace ThreeProblems.KDelta

open DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyTheorem38AndAllRunsElimination
open DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyConjecture313CompleteProof
open ThreeProblems.KSearch

set_option maxHeartbeats 12000000
set_option maxRecDepth 8192

private theorem sparse_numerator (x y w t : ℚ)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hw : 0 ≤ w) (ht : 0 ≤ t) :
    let q := y + 2
    let a := 3 * q + x
    let b := w + 1
    let E := q * (q - 1) + t
    0 < q * (q - 1) * pairBase a q b + 2 * E * pairSlope a q b := by
  dsimp only [pairBase, pairSlope]
  ring_nf
  positivity

theorem sparse_pair_positive (a q b E : ℚ) (hq : 2 ≤ q) (ha : 3 * q ≤ a)
    (hb : 1 ≤ b) (he : q * (q - 1) ≤ E) :
    0 < pairChange a q (a + b + 1) E ((a + q) * (a + q + 1) / 2 + b * q + E) := by
  have hn := sparse_numerator (a - 3 * q) (q - 2) (b - 1) (E - q * (q - 1))
    (sub_nonneg.mpr ha) (sub_nonneg.mpr hq) (sub_nonneg.mpr hb) (sub_nonneg.mpr he)
  dsimp only at hn
  rw [sub_add_cancel, add_sub_cancel, sub_add_cancel, add_sub_cancel] at hn
  have ha' : 0 < a := by linarith
  have hq' : 0 < q := by linarith
  have hq1 : 0 < q - 1 := by linarith
  have hb' : 0 < b := by linarith
  rw [pair_identity a q b E (by linarith) hq hb]
  positivity

theorem sparse_tail_ascent (a z : ℕ) (tail : List Bool) (hl : tail.getLast? = some true)
    (hsparse : let q := (tail.count true : ℚ) + 1
               let R := (a : ℚ) + q
               let S : ℚ := (onePositionsFrom 1
                 (gapCode a (List.replicate z false ++ true :: tail)).tail).sum
               32 ≤ R ∧ q ^ 2 ≤ 2 * R ∧ 4 * R ≤ S - R * (R + 1) / 2) :
    let c := gapCode a (List.replicate z false ++ true :: tail)
    graphK (thresholdGraph c) < graphK (thresholdGraph (flipBitAt c (a + 1))) ∨
    graphK (thresholdGraph c) < graphK (thresholdGraph (flipBitAt c (a + z + 2))) := by
  let q := (tail.count true : ℚ) + 1
  let R := (a : ℚ) + q
  let b := (z : ℚ) + 1
  obtain ⟨hR, hq2, hD⟩ := hsparse
  have hq : 2 ≤ q := by
    have hh : 1 ≤ tail.count true := List.count_pos_iff.mpr (List.mem_of_getLast? hl)
    dsimp only [q]
    exact_mod_cast (by omega : 2 ≤ tail.count true + 1)
  have hs : 4 * q ≤ R := by
    have hsq : (4 * q) ^ 2 ≤ R ^ 2 := by
      change q ^ 2 ≤ 2 * R at hq2
      change 32 ≤ R at hR
      nlinarith
    nlinarith [show 0 < R by dsimp only [R]; positivity]
  have ha : 3 * q ≤ a := by dsimp only [R] at hs; linarith
  have ha' : 1 ≤ a := by exact_mod_cast (by linarith : (1 : ℚ) ≤ a)
  by_cases hw : 2 * R ≤ b ^ 2
  · apply wide_gap_improves a z tail ha' hl
    dsimp only [R, q, b] at hw
    exact_mod_cast hw
  apply gap_pair_improves a z tail hl
  intro m B S E _ hE
  rw [hE]
  apply sparse_pair_positive a m B E hq ha (by dsimp [B]; simp)
  have hqb : b * q ≤ 2 * R := by
    change q ^ 2 ≤ 2 * R at hq2
    nlinarith [sq_nonneg (b - q)]
  change S = R * (R + 1) / 2 + b * q + E at hE
  change 4 * R ≤ S - R * (R + 1) / 2 at hD
  change q ^ 2 ≤ 2 * R at hq2
  change q * (q - 1) ≤ E
  linarith

end ThreeProblems.KDelta
