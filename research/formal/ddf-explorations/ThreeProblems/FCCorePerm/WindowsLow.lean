import FCCorePerm.Window

/-! Lexicographic two-point prefixes of the empty core table. -/

namespace ThreeProblems.FCCorePerm

set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

theorem windows0 (y : Fin 7) : windowOK 0 y.val := by
  fin_cases y <;> decide +kernel

theorem windows1 (y : Fin 7) : windowOK 1 y.val := by
  fin_cases y <;> decide +kernel

theorem windows2 (y : Fin 7) : windowOK 2 y.val := by
  fin_cases y <;> decide +kernel

end ThreeProblems.FCCorePerm
