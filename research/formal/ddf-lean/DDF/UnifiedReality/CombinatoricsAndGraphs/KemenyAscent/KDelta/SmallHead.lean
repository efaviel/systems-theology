import DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KDelta.SmallCut
import DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KSearch.Finite

/-!
# Prefix-preserving deletion at low excess with five through nine ones

A run of at least two leading ones permits the deletion at its right
endpoint. For a singleton leading run, the small-volume bound gives
the first deletion after the gap except at R = 6, q = 5, D = 8.
There the gap length is one and the remaining excess is three.
-/

namespace DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KDelta

open DDF.UnifiedReality.CombinatoricsAndGraphs.ThresholdKemenyFourRunElimination
open DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyTheorem38AndAllRunsElimination
open DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyConjecture313CompleteProof
open DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.Head
open DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KSearch
open DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KLocal

private theorem singleton_six (b : ℕ) (E : ℚ) (hb : 1 ≤ b) (he : 0 ≤ E)
    (h : 8 = (b : ℚ)*5 + E) : 0 < shortBound 5 b E := by
  have h1 : (b : ℚ) < 2 := by linarith
  have h2 : b < 2 := by exact_mod_cast h1
  have hb1 : b = 1 := by omega
  subst b
  have h3 : E = 3 := by norm_num at h; linarith only [h]
  subst E
  decide +kernel

/-- Some nonterminal bit at index at least two strictly increases graph K. -/
theorem small_head_ascent
    (a : ℕ) (xs : List Bool) (ha : 1 ≤ a) (hl : xs.getLast? = some true)
    (hq : 2 ≤ xs.count true) :
    let R := a + xs.count true
    let D := ((onePositionsFrom 1 (gapCode a xs).tail).sum : ℚ) - KLocal.tri R
    5 ≤ R → R ≤ 9 → D < smallCut R (xs.count true) → HasPreservingAscent (gapCode a xs) := by
  intro R D hR h9 hcut
  obtain ⟨d, hd⟩ := natural_excess R _ (nonnegative_excess a xs)
  change (d : ℚ) = D at hd
  rw [← hd] at hcut
  have qR : xs.count true < R := by dsimp only [R]; omega
  obtain ⟨hbig, hsmall⟩ := small_low_bounds R (xs.count true) d hR h9 hq qR
    (by exact_mod_cast hcut)
  by_cases ha1 : a = 1
  · subst a
    have hr : (R : ℚ) = 1 + (xs.count true : ℚ) := by dsimp only [R]; push_cast; rfl
    rcases hsmall (by dsimp only [R]; omega) with hv | ⟨hr6, hq5, hd8⟩
    · apply preserve_short xs hl hq
      have hf : 4*(d : ℚ)^2 ≤ (R : ℚ)^3 := by exact_mod_cast hv
      rw [hd] at hf
      simpa only [D, KLocal.tri, hr] using hf
    · apply preserve_short_of_bound xs hl hq
      dsimp only
      intro b E hb he hm
      have hr' : (R : ℚ) = 6 := by exact_mod_cast hr6
      have hq' : (xs.count true : ℚ) = 5 := by exact_mod_cast hq5
      have hd' : (d : ℚ) = 8 := by exact_mod_cast hd8
      dsimp only [D, KLocal.tri] at hd
      rw [hd', hr'] at hd
      rw [hq'] at hm ⊢
      apply singleton_six b E hb he
      linarith only [hd, hm]
  · have hp := hbig (by dsimp only [R]; omega)
    refine ⟨a, by omega, ?_, ?_⟩
    · simp only [gapCode, List.length_cons, List.length_append, List.length_replicate]
      omega
    · cases a with
      | zero => omega
      | succ v =>
        have hr : (R : ℚ) = (v : ℚ)+1+xs.count true := by
          dsimp only [R]
          push_cast
          rfl
        apply delete_initial_end_of_bound v xs hl
        rw [hd] at hp
        simpa only [smallHeadBound, D, KLocal.tri, hr] using hp

end DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KDelta

