import FCExact.SmallCoverage
import FCExact.EightData7

namespace ThreeProblems.FCExact.Eight.S7
open ThreeProblems.FCExact ThreeProblems.FCExact.SmallCoverage ThreeProblems.FCSeedEight
set_option maxRecDepth 131072
set_option maxHeartbeats 0


private theorem empty7_12 : SmallCoverage.accepts Eight.codes7 7 0 ((Seven.keep7[12]?).getD []) 0 1881501157796494 := by decide +kernel
theorem row7_12 (b7 : Bad7) (b8 : Bad8) : Row 7 0 Eight.codes7 ((Seven.keep7[12]?).getD []) :=
  SmallCoverage.checked_empty b7 b8 empty7_12


private theorem empty7_13 : SmallCoverage.accepts Eight.codes7 7 0 ((Seven.keep7[13]?).getD []) 0 58787904334462 := by decide +kernel
theorem row7_13 (b7 : Bad7) (b8 : Bad8) : Row 7 0 Eight.codes7 ((Seven.keep7[13]?).getD []) :=
  SmallCoverage.checked_empty b7 b8 empty7_13


private theorem empty7_14 : SmallCoverage.accepts Eight.codes7 7 0 ((Seven.keep7[14]?).getD []) 0 1881501157796510 := by decide +kernel
theorem row7_14 (b7 : Bad7) (b8 : Bad8) : Row 7 0 Eight.codes7 ((Seven.keep7[14]?).getD []) :=
  SmallCoverage.checked_empty b7 b8 empty7_14


private theorem empty7_15 : SmallCoverage.accepts Eight.codes7 7 0 ((Seven.keep7[15]?).getD []) 0 1881501157796522 := by decide +kernel
theorem row7_15 (b7 : Bad7) (b8 : Bad8) : Row 7 0 Eight.codes7 ((Seven.keep7[15]?).getD []) :=
  SmallCoverage.checked_empty b7 b8 empty7_15


end ThreeProblems.FCExact.Eight.S7
