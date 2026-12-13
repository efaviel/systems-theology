import FCBulk.SevenFive
import FCBulk.SevenCard6
import FCBulk.SevenCard7
import FCBulk.SevenCard10

namespace ThreeProblems.FCBulk
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open ThreeProblems.FCExact.Catalogue
set_option maxRecDepth 200000
set_option maxHeartbeats 0

private theorem sizes : FCExact.Seven.positive.all (fun A => [5,6,7,10].contains A.length) = true := by decide +kernel

theorem seven_checked (A : List Nat) (hm : A ∈ FCExact.Seven.positive) :
    ¬HasDeficientExtension (unpack 7 A) := by
  have hit := Array.all_eq_true_iff_forall_mem.mp sizes A hm
  simp only [List.contains_iff_mem, List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with h | h | h | h
  · exact seven_five_checked A hm h
  · exact seven_6_checked A hm h
  · exact seven_7_checked A hm h
  · exact seven_10_checked A hm h

#print axioms seven_checked
end ThreeProblems.FCBulk
