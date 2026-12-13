import FCExact.EightBatch8_8_000

namespace ThreeProblems.FCExact.Eight.S8
open ThreeProblems.FCExact ThreeProblems.FCExact.SmallCoverage ThreeProblems.FCSeedEight
set_option maxRecDepth 131072
set_option maxHeartbeats 0

private def subjects : List (BaseResult 8 0 Eight.codes8) := [⟨((Seven.keep8[0]?).getD []),row8_0⟩,
  ⟨((Seven.keep8[1]?).getD []),row8_1⟩,
  ⟨((Seven.keep8[2]?).getD []),row8_2⟩]

theorem complete8 (b7 : Bad7) (b8 : Bad8) : Good 8 8 Eight.codes8 Seven.keep8 :=
  complete_layer Seven.keep8 subjects (by decide +kernel) (by decide +kernel) b7 b8

end ThreeProblems.FCExact.Eight.S8
