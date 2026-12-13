import FCSearch.SixData

namespace ThreeProblems.FCSearch.Six
open ThreeProblems.FCSearch.Hyper
set_option maxRecDepth 131072
set_option maxHeartbeats 0

theorem checked56 : check db 10 6 Five.pool R56 = true := by decide +kernel

end ThreeProblems.FCSearch.Six
