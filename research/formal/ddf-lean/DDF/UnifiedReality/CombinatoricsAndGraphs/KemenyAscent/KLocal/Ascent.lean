import DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KLocal.Ranks

/-!
# Realizing the median comparison as an improving single-bit flip

The middle block may have arbitrarily many runs. Deleting the upper median
of the nonterminal ones to the right of the first gap and inserting at the
first gap are both legal. A positive paired test selects at least one.
-/

namespace DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KLocal

open DDF.UnifiedReality.CombinatoricsAndGraphs.ThresholdKemenyFourRunElimination
open DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyTheorem38AndAllRunsElimination
open DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyConjecture313CompleteProof
open DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KContinuum

set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

theorem GeneralShape.median {R q K j P S : ℚ} {gs : List Gap}
    (h : GeneralShape R q K j P S gs) (hm : 2*K-q = 1 ∨ 2*K-q = 2) :
    Admissible R q K j P S gs :=
  ⟨h.hK,hm,h.hR,h.hpos,h.hj,h.hP,h.hpref,h.hvol,h.earlier⟩

theorem trace_shape (x q A : ℕ) (bs : List Bool) (R K j P S : ℚ)
    (hA : (A : ℚ) = tri ((x : ℚ)-1)) (hx : 2 ≤ (x : ℚ))
    (hR : R+1 = (x : ℚ)+q) (hk : K + bs.count true = (q : ℚ))
    (hj : j = (x : ℚ) + bs.length) (hp : P = (A : ℚ) + prefixSumFrom x bs)
    (hs : P + K*j + K*(K-1)/2 ≤ S) (hpos : 1 ≤ (traceGaps x q A bs).length)
    (hK : 2 ≤ K) (hq : 2*K-q = 1 ∨ 2*K-q = 2) :
    Admissible R q K j P S (traceGaps x q A bs) := by
  exact (trace_rank_shape x q A bs R K j P S hA hx hR hk hj hp hs hpos hK
    (by linarith [Nat.cast_nonneg (α := ℚ) (bs.count true)])).median hq

theorem segment_shape (a : ℕ) (xs ys : List Bool) (ha : 1 ≤ a) (hy : 1 ≤ ys.count true)
    (hm : xs.count true = (xs.count true + ys.count true) / 2) :
    let x := a+1
    let j := x+1+xs.length
    let A := prefixSumFrom 1 (List.replicate a true)
    let P := A + prefixSumFrom (x+1) xs
    let S : ℚ := (P : ℚ) + j + prefixSumFrom (j+1) ys
    let r := ys.count true
    let q := xs.count true+r+1
    Admissible ((a : ℚ)+q) q ((r : ℚ)+1) j P S (before x A r xs) := by
  apply (segment_rank_shape a xs ys ha hy).median
  have h : 2*(ys.count true+1) = xs.count true+ys.count true+1+1 ∨
      2*(ys.count true+1) = xs.count true+ys.count true+1+2 := by omega
  rcases h with h|h
  · left
    rw [sub_eq_iff_eq_add']
    exact_mod_cast h
  · right
    rw [sub_eq_iff_eq_add']
    exact_mod_cast h

theorem universalAt_ascent_ge_two (a : ℕ) (tail : List Bool)
    (ha : 1 ≤ a) (hl : tail.getLast? = some true) (hq : 2 ≤ tail.count true)
    (hu : UniversalAt ((a : ℚ)+tail.count true) (tail.count true)
      (onePositionsFrom 1 (code a (false :: tail)).tail).sum) :
    let c := code a (false :: tail)
    ∃ i : ℕ, 2 ≤ i ∧ i+1 < c.length ∧
      graphK (thresholdGraph c) < graphK (thresholdGraph (flipBitAt c i)) := by
  obtain ⟨xs,ys,he,hm⟩ := split_ones tail ((tail.count true-1)/2) (by omega)
  subst tail
  have hcount : (xs ++ true :: ys).count true = xs.count true + ys.count true + 1 := by
    simp [add_assoc]
  rw [hcount] at hm hq
  have hy : 1 ≤ ys.count true := by omega
  have hne : ys ≠ [] := by rintro rfl; simp at hy
  have hlast : ys.getLast? = some true := by
    rwa [List.getLast?_append_of_ne_nil _ (by simp), List.getLast?_cons_of_ne_nil hne] at hl
  have hshape := segment_shape a xs ys ha hy (by omega)
  change UniversalAt _ _ (onePositionsFrom 1 (code a (segment false true xs ys)).tail).sum at hu
  rw [hcount, segment_sum] at hu
  have hpair := pair_ascent a xs ys hlast (hu _ _ _ _ hshape)
  dsimp only at hpair ⊢
  have hlen := List.length_pos_iff.mpr hne
  rcases hpair with h|h
  · refine ⟨a+1, by omega, ?_, h⟩
    simp only [code, List.length_cons, List.length_append, List.length_replicate]
    omega
  · refine ⟨a+1+1+xs.length, by omega, ?_, h⟩
    simp only [code, List.length_cons, List.length_append, List.length_replicate]
    omega

theorem universalAt_ascent (a : ℕ) (tail : List Bool)
    (ha : 1 ≤ a) (hl : tail.getLast? = some true) (hq : 2 ≤ tail.count true)
    (hu : UniversalAt ((a : ℚ)+tail.count true) (tail.count true)
      (onePositionsFrom 1 (code a (false :: tail)).tail).sum) :
    let c := code a (false :: tail)
    ∃ i : ℕ, 1 ≤ i ∧ i+1 < c.length ∧
      graphK (thresholdGraph c) < graphK (thresholdGraph (flipBitAt c i)) := by
  obtain ⟨i,hi,hi',hg⟩ := universalAt_ascent_ge_two a tail ha hl hq hu
  exact ⟨i,by omega,hi',hg⟩

end DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KLocal
