import FCBulk.ConeOrder
import FCBulk.ConePriorProofs
import FCBulk.ConeSeven00
import FCBulk.ConeSevenPack00
import FCBulk.ConeSevenPack01
import FCBulk.ConeSevenPack02

namespace ThreeProblems.FCBulk.ConeSevenFoundation
set_option maxRecDepth 200000
set_option maxHeartbeats 0

private def available : List Nat := (ConePriorProofs.ids ++ (ConeSeven00.ids ++ (ConeSeven01.ids ++ (ConeSeven02.ids ++ (ConeSeven03.ids ++ (ConeSeven04.ids ++ (ConeSeven05.ids ++ (ConeSeven06.ids ++ (ConeSeven07.ids ++ (ConeSeven08.ids ++ (ConeSeven09.ids ++ (ConeSeven10.ids ++ (ConeSeven11.ids ++ ConeSeven12.ids)))))))))))))

private theorem available_checked : goodSources available :=
  joinSources ConePriorProofs.checked (joinSources ConeSeven00.checked (joinSources ConeSeven01.checked (joinSources ConeSeven02.checked (joinSources ConeSeven03.checked (joinSources ConeSeven04.checked (joinSources ConeSeven05.checked (joinSources ConeSeven06.checked (joinSources ConeSeven07.checked (joinSources ConeSeven08.checked (joinSources ConeSeven09.checked (joinSources ConeSeven10.checked (joinSources ConeSeven11.checked (ConeSeven12.checked)))))))))))))

private theorem included : (List.range' 1 344).all (fun i => available.contains i) = true := by decide +kernel
theorem indexed : goodSources (List.range' 1 344) := fun i hi =>
  available_checked i (List.contains_iff_mem.mp (List.all_eq_true.mp included i hi))
theorem checked (A : List Nat) (hm : A ∈ FCExact.Seven.positive) :
    ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension
      (ThreeProblems.FCDual.maskFamily 7 A) := foundation_seven_of_seven indexed A hm

#print axioms checked
end ThreeProblems.FCBulk.ConeSevenFoundation
