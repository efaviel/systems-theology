import FCExact.EightBatch8_7_000

import FCExact.EightBatch8_7_001

namespace ThreeProblems.FCExact.Eight.S8
open ThreeProblems.FCExact ThreeProblems.FCExact.SmallCoverage ThreeProblems.FCSeedEight
set_option maxRecDepth 131072
set_option maxHeartbeats 0

private def subjects : List (BaseResult 8 1 Eight.codes8) := [⟨((Seven.keep7[0]?).getD []),row7_0⟩,
  ⟨((Seven.keep7[1]?).getD []),row7_1⟩,
  ⟨((Seven.keep7[2]?).getD []),row7_2⟩,
  ⟨((Seven.keep7[3]?).getD []),row7_3⟩,
  ⟨((Seven.keep7[4]?).getD []),row7_4⟩,
  ⟨((Seven.keep7[5]?).getD []),row7_5⟩,
  ⟨((Seven.keep7[6]?).getD []),row7_6⟩,
  ⟨((Seven.keep7[7]?).getD []),row7_7⟩,
  ⟨((Seven.keep7[8]?).getD []),row7_8⟩,
  ⟨((Seven.keep7[9]?).getD []),row7_9⟩,
  ⟨((Seven.keep7[10]?).getD []),row7_10⟩,
  ⟨((Seven.keep7[11]?).getD []),row7_11⟩,
  ⟨((Seven.keep7[12]?).getD []),row7_12⟩,
  ⟨((Seven.keep7[13]?).getD []),row7_13⟩,
  ⟨((Seven.keep7[14]?).getD []),row7_14⟩,
  ⟨((Seven.keep7[15]?).getD []),row7_15⟩]

theorem complete7 (b7 : Bad7) (b8 : Bad8) : Good 8 7 Eight.codes8 Seven.keep7 :=
  complete_layer Seven.keep7 subjects (by decide +kernel) (by decide +kernel) b7 b8

end ThreeProblems.FCExact.Eight.S8
