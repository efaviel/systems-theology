import FCSearch.PairRows0
import FCSearch.PairRows1
import FCSearch.PairRows2
import FCSearch.PairRows3
import FCSearch.PairRows4
import FCSearch.PairRows5
import FCPositive.PairData

namespace ThreeProblems.FCSearch.PairedRows
open ThreeProblems.FCSearch.PairSubject ThreeProblems.FCSearch.PairAssembly
set_option maxRecDepth 131072
set_option maxHeartbeats 0

def batches : List Batch := [batch6_22,batch6_56,batch6_187,batch6_215,batch7_593,batch7_918,batch7_1204,batch7_1226,batch7_1283,batch7_1284,batch7_1844,batch7_2297,batch7_2299,batch7_2563,batch7_2978,batch7_3118,batch7_3265,batch7_3311,batch7_3389,batch7_3799,batch7_3802,batch7_3803]

theorem side_order : subjects batches = FCPositive.pairSides := by decide +kernel

theorem anchor_sizes : ∀ q ∈ batches, q.degree + q.anchor.anchor.base.length = 20 := by
  have tested : batches.all (fun q => decide (q.degree + q.anchor.anchor.base.length = 20)) := by decide +kernel
  exact fun q hq => of_decide_eq_true (List.all_eq_true.mp tested q hq)

#print axioms side_order
end ThreeProblems.FCSearch.PairedRows
