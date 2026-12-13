import FCExact.WeakReduction
import FCSeedEight.Layer8

namespace ThreeProblems.FCExact.Weak
open ThreeProblems.FCExact ThreeProblems.FCSeedEight
set_option maxRecDepth 131072
set_option maxHeartbeats 0

private def entries : List (Entry 1) := [
  ⟨((Seven.keep8[0]?).getD []),fast_row evidence8_0⟩,
  ⟨((Seven.keep8[1]?).getD []),fast_row evidence8_1⟩,
  ⟨((Seven.keep8[2]?).getD []),fast_row evidence8_2⟩]

theorem stage8 (b7 : Bad7) (b8 : LowPositive) : SmallCoverage.Good 9 8 codes Seven.keep8 :=
  group Seven.keep8 entries (by decide +kernel) (by decide +kernel) b7 b8

end ThreeProblems.FCExact.Weak
