import FCNineCover.LeafIndex
import FCNineCover.CutPart0
import FCNineCover.CutPart1
import FCNineCover.CutPart8
import FCNineCover.CutBatch0
import FCNineCover.CutBatch1
import FCNineCover.CutBatch2
import FCNineCover.CutBatch3

namespace ThreeProblems.FCNineCover.Double

open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open ThreeProblems.FCExact.Catalogue ThreeProblems.FCDeficit ThreeProblems.FCDeletePair

set_option maxRecDepth 131072

private theorem allActive : AllOn ValidWords activeIndices :=
  (((cutPart0.join (cutPart1.join cutPart2)).join ((cutPart3.join cutPart4).join (cutPart5.join cutPart6))).join ((cutPart7.join (cutPart8.join cutPart9)).join ((cutPart10.join cutPart11).join (cutPart12.join cutPart13))))

private theorem allChecked (i : Nat) (bound : i<7955) : ValidWords i := by
  by_cases h : (cutWords i).isEmpty
  · simp [ValidWords,Array.empty_of_isEmpty h]
  · obtain ⟨w,hw⟩ := Array.isEmpty_eq_false_iff_exists_mem.mp (Bool.eq_false_iff.mpr h)
    exact allActive i (active_of_word bound hw)

theorem cut_mem_sound (cov : ∀ k, 9≤k → k≤11 → Covers 8 k (baseRows k).toList)
    {i j : Nat} {X : List Nat} {m : Mark} (range : i<7955)
    (hi : pairAt i=some (j,X)) (hm : marks[j]?=some m) (u : Nat) (h : cut i u) :
    ¬HasDeficientExtension (pairFamily (unpack 7 (m.blocks cores)) (unpack 7 m.marked)
      (unpack 7 X) (chosen u)) :=
  cut_mem_sound_of_checks allChecked cov range hi hm u h

#print axioms cut_mem_sound

end ThreeProblems.FCNineCover.Double
