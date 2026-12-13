import FCBulk.ConeOrder
import FCBulk.ConeSeeds
import FCBulk.ConePriorProofs
import FCBulk.ConeFive00
import FCBulk.ConeFivePack00
import FCBulk.ConeFivePack01
import FCBulk.ConeOtherPack00
import FCBulk.ConeOtherPack01

namespace ThreeProblems.FCBulk.ConePriority
set_option maxRecDepth 200000
set_option maxHeartbeats 0

private def available : List Nat := (ConeSeeds.ids ++ (ConePriorProofs.ids ++ (ConeFive00.ids ++ (ConeFive01.ids ++ (ConeFive02.ids ++ (ConeFive03.ids ++ (ConeFive04.ids ++ (ConeFive05.ids ++ (ConeOther00.ids ++ (ConeOther01.ids ++ (ConeOther02.ids ++ (ConeOther03.ids ++ ConeOther04.ids))))))))))))

private theorem available_checked : goodSources available :=
  joinSources ConeSeeds.checked (joinSources ConePriorProofs.checked (joinSources ConeFive00.checked (joinSources ConeFive01.checked (joinSources ConeFive02.checked (joinSources ConeFive03.checked (joinSources ConeFive04.checked (joinSources ConeFive05.checked (joinSources ConeOther00.checked (joinSources ConeOther01.checked (joinSources ConeOther02.checked (joinSources ConeOther03.checked (ConeOther04.checked))))))))))))

private theorem contained : smallEightIDs.all (fun i => available.contains i) = true := by decide +kernel
theorem checked (i : Nat) (hi : i ∈ smallEightIDs) :
    ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension
      (ThreeProblems.FCDual.maskFamily 8 (smallEightRow i)) :=
  selectedEight available_checked contained (by decide +kernel) i hi

#print axioms checked
end ThreeProblems.FCBulk.ConePriority
