import FCExact.TwelveData
import FCExact.Lower
import FCBulk.ConeFive00
import FCBulk.ConeOtherPack00Data
import FCBulk.ConeFivePack00Data
import FCBulk.ConeSeeds
import FCBulk.Seed0751
import FCPositive.ConeFallback1281
import FCBulk.EightLargest

/-! Eleven positive eight-point sources exclude the one hundred twelve-block
families surviving the constraints from deleting any one point. -/

namespace ThreeProblems.FCExact.Twelve

open ThreeProblems.FCExact.Weak ThreeProblems.FCExact.Catalogue
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem selectedRow (j : Nat) (hj : j∈indices) :
    ¬HasDeficientExtension (unpack 8 ((Eight.positive[j]?).getD [])) := by
  simp only [indices,List.mem_cons,List.mem_singleton] at hj
  rcases hj with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact _root_.FCBulk.Cone0387.positive
  · exact _root_.FCBulk.Cone0474.positive
  · exact _root_.FCBulk.Cone0623.positive
  · exact _root_.FCBulk.Cone0638.positive
  · exact _root_.FCBulk.Cone0651.positive
  · exact _root_.FCBulk.Cone0751.positive
  · exact _root_.FCBulk.Cone0825.positive
  · exact _root_.FCBulk.Cone0935.positive
  · exact _root_.FCBulk.Cone0952.positive
  · exact _root_.FCPositive.ConeFallback1281.positive
  · exact _root_.FCBulk.Checked1283.positive

theorem selected : Selected indices := by
  intro j hj r hr
  simpa [hr] using selectedRow j hj

theorem all_hundred : ∀ r∈residual, ¬HasDeficientExtension (unpack 8 r) :=
  positive selected

theorem exact_of_residual (cover : Covers 8 12 residual) : fcFour 8=12 :=
  Nat.le_antisymm (limit cover all_hundred) eight_lower

#print axioms all_hundred
#print axioms exact_of_residual

end ThreeProblems.FCExact.Twelve

