import FCExact.SevenStep5
import FCBulk.SevenFive

/-! Five-block seven-point coverage with all eleven positive cases discharged. -/

namespace ThreeProblems.FCExact.Seven

open ThreeProblems.FCExact.Catalogue

theorem covers_five : Covers 7 5 keep5.toList :=
  covers5_small ThreeProblems.FCBulk.seven_five_checked

#print axioms covers_five

end ThreeProblems.FCExact.Seven
