import FCSearch.FiveData

namespace ThreeProblems.FCSearch.Five
open ThreeProblems.FCSearch.Screen
set_option maxRecDepth 131072
set_option maxHeartbeats 0

theorem checked14 : check db 10 5 pool A14 = true := by decide +kernel

theorem checked13 : check db 10 5 pool A13 = true := by decide +kernel

theorem checked12 : check db 10 5 pool A12 = true := by decide +kernel

end ThreeProblems.FCSearch.Five
