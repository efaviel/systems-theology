import FCSearch.FiveData

namespace ThreeProblems.FCSearch.Five
open ThreeProblems.FCSearch.Screen
set_option maxRecDepth 131072
set_option maxHeartbeats 0

theorem checked11 : check db 10 5 pool A11 = true := by decide +kernel

theorem checked10 : check db 10 5 pool A10 = true := by decide +kernel

theorem checked09 : check db 10 5 pool A09 = true := by decide +kernel

end ThreeProblems.FCSearch.Five
