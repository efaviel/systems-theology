import FCBulk.ConeBits
import FCBulk.ConeSeeds
import FCBulk.ConePriorProofs
import FCBulk.ConeFive00
import FCBulk.ConeFivePack00
import FCBulk.ConeFivePack01
import FCBulk.ConeOtherPack00
import FCBulk.ConeOtherPack01
import FCBulk.ConeEightPack00
import FCBulk.ConeEightVolume00
import FCBulk.ConeEightVolume01

namespace ThreeProblems.FCBulk.ConeEightFoundation
set_option maxRecDepth 200000
set_option maxHeartbeats 0

private def available : List Nat := (ConeSeeds.ids ++ (ConePriorProofs.ids ++ (ConeFive00.ids ++ (ConeFive01.ids ++ (ConeFive02.ids ++ (ConeFive03.ids ++ (ConeFive04.ids ++ (ConeFive05.ids ++ (ConeOther00.ids ++ (ConeOther01.ids ++ (ConeOther02.ids ++ (ConeOther03.ids ++ (ConeOther04.ids ++ (ConeEight00.ids ++ (ConeEight01.ids ++ (ConeEight02.ids ++ (ConeEight03.ids ++ (ConeEight04.ids ++ (ConeEight05.ids ++ (ConeEight06.ids ++ (ConeEight07.ids ++ (ConeEight08.ids ++ (ConeEight09.ids ++ (ConeEight10.ids ++ (ConeEight11.ids ++ (ConeEight12.ids ++ (ConeEight13.ids ++ (ConeEight14.ids ++ (ConeEight15.ids ++ (ConeEight16.ids ++ (ConeEight17.ids ++ (ConeEight18.ids ++ (ConeEight19.ids ++ (ConeEight20.ids ++ (ConeEight21.ids ++ (ConeEight22.ids ++ (ConeEight23.ids ++ ConeEight24.ids)))))))))))))))))))))))))))))))))))))

private theorem available_checked : goodSources available :=
  joinSources ConeSeeds.checked (joinSources ConePriorProofs.checked (joinSources ConeFive00.checked (joinSources ConeFive01.checked (joinSources ConeFive02.checked (joinSources ConeFive03.checked (joinSources ConeFive04.checked (joinSources ConeFive05.checked (joinSources ConeOther00.checked (joinSources ConeOther01.checked (joinSources ConeOther02.checked (joinSources ConeOther03.checked (joinSources ConeOther04.checked (joinSources ConeEight00.checked (joinSources ConeEight01.checked (joinSources ConeEight02.checked (joinSources ConeEight03.checked (joinSources ConeEight04.checked (joinSources ConeEight05.checked (joinSources ConeEight06.checked (joinSources ConeEight07.checked (joinSources ConeEight08.checked (joinSources ConeEight09.checked (joinSources ConeEight10.checked (joinSources ConeEight11.checked (joinSources ConeEight12.checked (joinSources ConeEight13.checked (joinSources ConeEight14.checked (joinSources ConeEight15.checked (joinSources ConeEight16.checked (joinSources ConeEight17.checked (joinSources ConeEight18.checked (joinSources ConeEight19.checked (joinSources ConeEight20.checked (joinSources ConeEight21.checked (joinSources ConeEight22.checked (joinSources ConeEight23.checked (ConeEight24.checked)))))))))))))))))))))))))))))))))))))

private theorem included : rowsIncluded (List.range' 345 939) available = true := by decide +kernel
theorem indexed : goodSources (List.range' 345 939) := maskedSources available_checked included
theorem checked (A : List Nat) (hm : A ∈ FCExact.Eight.positive) :
    ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension
      (ThreeProblems.FCDual.maskFamily 8 A) := foundation_eight_of_eight indexed A hm

#print axioms checked
end ThreeProblems.FCBulk.ConeEightFoundation
