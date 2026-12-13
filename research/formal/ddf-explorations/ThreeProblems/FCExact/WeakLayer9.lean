import FCExact.WeakReduction
import FCSeedEight.Layer9

namespace ThreeProblems.FCExact.Weak
open ThreeProblems.FCExact ThreeProblems.FCSeedEight
set_option maxRecDepth 131072
set_option maxHeartbeats 0

private def entries : List (Entry 0) := [
  ⟨((Seven.keep9[0]?).getD []),empty_row evidence9_0⟩]

theorem stage9 (b7 : Bad7) (b8 : LowPositive) : SmallCoverage.Good 9 9 codes Seven.keep9 :=
  group Seven.keep9 entries (by decide +kernel) (by decide +kernel) b7 b8

end ThreeProblems.FCExact.Weak
