import DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KLocal.MedianShape
import DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KSearch.Finite

/-! # Finite median coverage from the first two zero positions -/

namespace DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KLocal

open DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KSearch
open DDF.UnifiedReality.CombinatoricsAndGraphs.ThresholdKemenyFourRunElimination
open DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyConjecture313CompleteProof

set_option maxHeartbeats 5000000

theorem median_coverage (single : SingleChecks) (several : SeveralChecks) : FiniteMedianCoverage := by
  intro a tail ha hl hq q R D h10 h65 hu hd he hD
  obtain ⟨xs,ys,hxs,hm⟩ := split_ones tail ((q-1)/2) (by dsimp only [q]; omega)
  let k := ys.count true + 1
  let x := a+1
  let j := x+1+xs.length
  let A := prefixSumFrom 1 (List.replicate a true)
  let P := A+prefixSumFrom (x+1) xs
  let S : ℚ := (P : ℚ)+j+prefixSumFrom (j+1) ys
  let gs := before x A (ys.count true) xs
  have hcount : q = xs.count true+ys.count true+1 := by
    dsimp only [q]
    rw [hxs]
    simp [add_assoc]
  have hmed : xs.count true = (xs.count true+ys.count true)/2 := by omega
  have hy : 1 ≤ ys.count true := by omega
  have hqk : medRank q = k := by unfold medRank k; omega
  have hkcast : (k : ℚ) = (ys.count true : ℚ)+1 := by dsimp only [k]; push_cast; rfl
  have hne : ys ≠ [] := by rintro rfl; simp at hy
  have hlast : ys.getLast? = some true := by
    rw [hxs,List.getLast?_append_of_ne_nil _ (by simp),List.getLast?_cons_of_ne_nil hne] at hl
    exact hl
  have hR : (R : ℚ) = (a : ℚ) + (q : ℚ) := by dsimp only [R]; push_cast; rfl
  have hs : ((onePositionsFrom 1 (gapCode a tail).tail).sum : ℚ) = S := by
    rw [hxs]
    exact segment_sum a xs ys
  change 0 ≤ ((onePositionsFrom 1 (gapCode a tail).tail).sum : ℚ)-tri R at hd
  obtain ⟨d,hd'⟩ := natural_excess R (onePositionsFrom 1 (gapCode a tail).tail).sum hd
  change (R : ℚ)^3 < 4*((((onePositionsFrom 1 (gapCode a tail).tail).sum : ℚ)-tri R)^2) at he
  rw [← hd'] at he
  have hcut := med_cut_le R d (by exact_mod_cast he)
  have hle : (medCut R : ℚ) ≤ S-tri R := by
    rw [← hs,← hd']
    exact_mod_cast hcut
  change ((onePositionsFrom 1 (gapCode a tail).tail).sum : ℚ)-tri R < tri R at hD
  rw [hs] at hD
  have hshape := segment_shape a xs ys ha hy hmed
  have hs' : Admissible R q (medRank q) j P S gs := by
    rw [hR,hqk,hcount,hkcast]
    exact hshape
  have hfirst : ∃ rest, gs = medFirst R q :: rest := by
    have hh := actual_first a (ys.count true) xs
    dsimp only at hh
    rw [← hcount] at hh
    exact hh
  have hm' := med_shape_positive single several R q j P S gs h10 h65 hu
    (by dsimp only [R]; omega) hs' hle hD hfirst
    (fun n g hg => actual_ranks _ _ _ _ n g hg)
  refine ⟨xs,ys,hxs,hm,hlast,?_⟩
  rw [hR,hqk,hcount,hkcast] at hm'
  exact hm'

end DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KLocal
