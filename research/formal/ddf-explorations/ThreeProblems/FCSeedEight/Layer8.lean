import FCSeedEight.Batch8_00
import FCSeedEight.Reduction

namespace ThreeProblems.FCSeedEight
open ThreeProblems.FCExact
set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem layer8 (b7 : Bad7) (b8 : Bad8) : GoodLayer 8 Seven.keep8 := by
  have checked : Seven.keep8.toList.all (fun r => r.all (fun a => decide (a<128))) := by decide +kernel
  intro row hm
  constructor
  · intro a ha
    exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp checked row (by simpa using hm)) a ha)
  · obtain ⟨i,hi,rfl⟩ := Array.mem_iff_getElem.mp hm
    have hc : ∀ j : Nat, j < 3 → RowCovered ((Seven.keep8[j]?).getD []) 1 := by
      intro j hj
      interval_cases j
      · exact row8_0 b7 b8
      · exact row8_1 b7 b8
      · exact row8_2 b7 b8
    simpa only [Array.getElem?_eq_getElem hi,Option.getD_some] using hc i hi

end ThreeProblems.FCSeedEight
