import FCSeedEight.Batch7_00
import FCSeedEight.Batch7_01
import FCSeedEight.Batch7_02
import FCSeedEight.Batch7_03
import FCSeedEight.Reduction

namespace ThreeProblems.FCSeedEight
open ThreeProblems.FCExact
set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem layer7 (b7 : Bad7) (b8 : Bad8) : GoodLayer 7 Seven.keep7 := by
  have checked : Seven.keep7.toList.all (fun r => r.all (fun a => decide (a<128))) := by decide +kernel
  intro row hm
  constructor
  · intro a ha
    exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp checked row (by simpa using hm)) a ha)
  · obtain ⟨i,hi,rfl⟩ := Array.mem_iff_getElem.mp hm
    have hc : ∀ j : Nat, j < 16 → RowCovered ((Seven.keep7[j]?).getD []) 2 := by
      intro j hj
      interval_cases j
      · exact row7_0 b7 b8
      · exact row7_1 b7 b8
      · exact row7_2 b7 b8
      · exact row7_3 b7 b8
      · exact row7_4 b7 b8
      · exact row7_5 b7 b8
      · exact row7_6 b7 b8
      · exact row7_7 b7 b8
      · exact row7_8 b7 b8
      · exact row7_9 b7 b8
      · exact row7_10 b7 b8
      · exact row7_11 b7 b8
      · exact row7_12 b7 b8
      · exact row7_13 b7 b8
      · exact row7_14 b7 b8
      · exact row7_15 b7 b8
    simpa only [Array.getElem?_eq_getElem hi,Option.getD_some] using hc i hi

end ThreeProblems.FCSeedEight
