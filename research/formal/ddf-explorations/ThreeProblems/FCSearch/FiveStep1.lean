import FCSearch.FiveData

namespace ThreeProblems.FCSearch.Five
open ThreeProblems.FCSearch.Screen
set_option maxRecDepth 131072
set_option maxHeartbeats 0

theorem checked04 : check db 10 5 pool A04 = true := by decide +kernel

theorem checked03 : check db 10 5 pool A03 = true := by decide +kernel

theorem checked02 : check db 10 5 pool A02 = true := by decide +kernel

theorem checked01 : check db 10 5 pool A01 = true := by decide +kernel

end ThreeProblems.FCSearch.Five
