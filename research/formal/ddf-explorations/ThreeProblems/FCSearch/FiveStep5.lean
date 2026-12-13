import FCSearch.FiveData

namespace ThreeProblems.FCSearch.Five
open ThreeProblems.FCSearch.Screen
set_option maxRecDepth 131072
set_option maxHeartbeats 0

theorem checked08 : check db 10 5 pool A08 = true := by decide +kernel

theorem checked07 : check db 10 5 pool A07 = true := by decide +kernel

theorem checked06 : check db 10 5 pool A06 = true := by decide +kernel

theorem checked05 : check db 10 5 pool A05 = true := by decide +kernel

end ThreeProblems.FCSearch.Five
