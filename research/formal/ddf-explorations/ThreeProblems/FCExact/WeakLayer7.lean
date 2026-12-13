import FCExact.WeakReduction
import FCSeedEight.Layer7

namespace ThreeProblems.FCExact.Weak
open ThreeProblems.FCExact ThreeProblems.FCSeedEight
set_option maxRecDepth 131072
set_option maxHeartbeats 0

private def entries : List (Entry 2) := [
  ⟨((Seven.keep7[0]?).getD []),fast_row evidence7_0⟩,
  ⟨((Seven.keep7[1]?).getD []),fast_row evidence7_1⟩,
  ⟨((Seven.keep7[2]?).getD []),fast_row evidence7_2⟩,
  ⟨((Seven.keep7[3]?).getD []),fast_row evidence7_3⟩,
  ⟨((Seven.keep7[4]?).getD []),fast_row evidence7_4⟩,
  ⟨((Seven.keep7[5]?).getD []),fast_row evidence7_5⟩,
  ⟨((Seven.keep7[6]?).getD []),fast_row evidence7_6⟩,
  ⟨((Seven.keep7[7]?).getD []),fast_row evidence7_7⟩,
  ⟨((Seven.keep7[8]?).getD []),fast_row evidence7_8⟩,
  ⟨((Seven.keep7[9]?).getD []),fast_row evidence7_9⟩,
  ⟨((Seven.keep7[10]?).getD []),fast_row evidence7_10⟩,
  ⟨((Seven.keep7[11]?).getD []),fast_row evidence7_11⟩,
  ⟨((Seven.keep7[12]?).getD []),fast_row evidence7_12⟩,
  ⟨((Seven.keep7[13]?).getD []),fast_row evidence7_13⟩,
  ⟨((Seven.keep7[14]?).getD []),fast_row evidence7_14⟩,
  ⟨((Seven.keep7[15]?).getD []),fast_row evidence7_15⟩]

theorem stage7 (b7 : Bad7) (b8 : LowPositive) : SmallCoverage.Good 9 7 codes Seven.keep7 :=
  group Seven.keep7 entries (by decide +kernel) (by decide +kernel) b7 b8

end ThreeProblems.FCExact.Weak
