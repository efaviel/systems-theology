import FCExact.SmallCoverage
import FCExact.EightData8

namespace ThreeProblems.FCExact.Eight.S8
open ThreeProblems.FCExact ThreeProblems.FCExact.SmallCoverage ThreeProblems.FCSeedEight
set_option maxRecDepth 131072
set_option maxHeartbeats 0


private theorem empty8_0 : SmallCoverage.accepts Eight.codes8 8 0 ((Seven.keep8[0]?).getD []) 0 1881501157758762 := by decide +kernel
theorem row8_0 (b7 : Bad7) (b8 : Bad8) : Row 8 0 Eight.codes8 ((Seven.keep8[0]?).getD []) :=
  SmallCoverage.checked_empty b7 b8 empty8_0


private theorem empty8_1 : SmallCoverage.accepts Eight.codes8 8 0 ((Seven.keep8[1]?).getD []) 0 1836772199526 := by decide +kernel
theorem row8_1 (b7 : Bad7) (b8 : Bad8) : Row 8 0 Eight.codes8 ((Seven.keep8[1]?).getD []) :=
  SmallCoverage.checked_empty b7 b8 empty8_1


private theorem empty8_2 : SmallCoverage.accepts Eight.codes8 8 0 ((Seven.keep8[2]?).getD []) 0 1881501157788826 := by decide +kernel
theorem row8_2 (b7 : Bad7) (b8 : Bad8) : Row 8 0 Eight.codes8 ((Seven.keep8[2]?).getD []) :=
  SmallCoverage.checked_empty b7 b8 empty8_2


end ThreeProblems.FCExact.Eight.S8
