import FCSearch.PairChecks0
import FCSearch.PairChecks1
import FCSearch.PairChecks2
import FCSearch.PairChecks3
import FCSearch.PairChecks4
import FCSearch.PairChecks5
import FCSearch.PairCheck6_56
import FCSearch.PairCheck7_593
import FCSearch.PairCrosslink
import FCSearch.Compact

namespace ThreeProblems.FCSearch.PairedRows
open ThreeProblems.FCSearch.PairSubject
set_option maxRecDepth 131072
set_option maxHeartbeats 0

theorem all_done (p7 : Priority.SevenPositive) (p8 : Priority.EightPositive FCBulk.smallEightIDs) :
    ∀ q ∈ batches, Done q := by
  have p6 := Priority.six p7 p8 FCPositive.ninePatterns_positive
  have p7' := Priority.seven p7 p8 FCPositive.ninePatterns_positive
  intro q hq
  simp only [batches,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact done6_22 p6
  · exact done6_56 p6
  · exact done6_187 p6
  · exact done6_215 p6
  · exact done7_593 p7'
  · exact done7_918 p7'
  · exact done7_1204 p7'
  · exact done7_1226 p7'
  · exact done7_1283 p7'
  · exact done7_1284 p7'
  · exact done7_1844 p7'
  · exact done7_2297 p7'
  · exact done7_2299 p7'
  · exact done7_2563 p7'
  · exact done7_2978 p7'
  · exact done7_3118 p7'
  · exact done7_3265 p7'
  · exact done7_3311 p7'
  · exact done7_3389 p7'
  · exact done7_3799 p7'
  · exact done7_3802 p7'
  · exact done7_3803 p7'

#print axioms all_done
end ThreeProblems.FCSearch.PairedRows
