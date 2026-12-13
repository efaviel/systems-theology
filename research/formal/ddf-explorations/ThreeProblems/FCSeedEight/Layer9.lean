import FCSeedEight.Batch9_00
import FCSeedEight.Reduction

namespace ThreeProblems.FCSeedEight
open ThreeProblems.FCExact
set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem layer9 (b7 : Bad7) (b8 : Bad8) : GoodLayer 9 Seven.keep9 := by
  have checked : Seven.keep9.toList.all (fun r => r.all (fun a => decide (a<128))) := by decide +kernel
  intro row hm
  constructor
  · intro a ha
    exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp checked row (by simpa using hm)) a ha)
  · obtain ⟨i,hi,rfl⟩ := Array.mem_iff_getElem.mp hm
    have hc : ∀ j : Nat, j < 1 → RowCovered ((Seven.keep9[j]?).getD []) 0 := by
      intro j hj
      interval_cases j
      · exact row9_0 b7 b8
    simpa only [Array.getElem?_eq_getElem hi,Option.getD_some] using hc i hi

end ThreeProblems.FCSeedEight
