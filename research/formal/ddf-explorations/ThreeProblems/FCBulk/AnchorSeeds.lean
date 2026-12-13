import FCBulk.ConeSeeds
import FCPositive.ConeFallback1279
import FCExact.WeakPositive

namespace ThreeProblems.FCBulk.AnchorSeeds
open ThreeProblems.FCDual
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny

set_option maxRecDepth 200000
set_option maxHeartbeats 0

private theorem eightRow (i : Nat) (hi : i ∈ [600,934]) :
    ¬HasDeficientExtension (maskFamily 8 (FCExact.Eight.positive[i]?.getD [])) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl | rfl
  · exact _root_.FCBulk.Cone0945.positive
  · exact _root_.FCPositive.ConeFallback1279.positive

private theorem nineRow (i : Nat) (hi : i ∈ [1,9,293,306,934]) :
    ¬HasDeficientExtension (maskFamily 8 (FCExact.Eight.positive[i]?.getD [])) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl
  · exact _root_.FCBulk.Cone0346.positive
  · exact _root_.FCBulk.Cone0354.positive
  · exact _root_.FCBulk.Cone0638.positive
  · exact _root_.FCBulk.Cone0651.positive
  · exact _root_.FCPositive.ConeFallback1279.positive

theorem eight : FCExact.Weak.Selected [600,934] := by
  intro i hi r hr
  simpa [hr] using eightRow i hi

theorem nine : FCExact.Weak.Selected [1,9,293,306,934] := by
  intro i hi r hr
  simpa [hr] using nineRow i hi

#print axioms eight
#print axioms nine
end ThreeProblems.FCBulk.AnchorSeeds
