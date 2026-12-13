import FCSeedEight.Fast

namespace ThreeProblems.FCSeedEight
open ThreeProblems.FCExact ThreeProblems.FCSeedEight.Fast
set_option maxRecDepth 131072
set_option maxHeartbeats 0

private theorem empty0 : acceptsFast ((Seven.keep9[0]?).getD []) 0 117593822359738 := by decide +kernel
theorem row9_0 (b7 : Bad7) (b8 : Bad8) : RowCovered ((Seven.keep9[0]?).getD []) 0 :=
  empty_fast b7 b8 empty0

theorem evidence9_0 : ∃ w : Nat, acceptsFast ((Seven.keep9[0]?).getD []) 0 w :=
  ⟨117593822359738,empty0⟩

end ThreeProblems.FCSeedEight
