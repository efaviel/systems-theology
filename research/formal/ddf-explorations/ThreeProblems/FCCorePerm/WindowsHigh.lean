import FCCorePerm.Window

/-! Lexicographic two-point prefixes of the empty core table. -/

namespace ThreeProblems.FCCorePerm

set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

theorem windows3 (y : Fin 7) : windowOK 3 y.val := by
  fin_cases y <;> decide +kernel

theorem windows4 (y : Fin 7) : windowOK 4 y.val := by
  fin_cases y <;> decide +kernel

theorem windows5 (y : Fin 7) : windowOK 5 y.val := by
  fin_cases y <;> decide +kernel

theorem windows6 (y : Fin 7) : windowOK 6 y.val := by
  fin_cases y <;> decide +kernel

end ThreeProblems.FCCorePerm
