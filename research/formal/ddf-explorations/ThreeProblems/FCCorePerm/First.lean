import FCCorePerm.Check

namespace ThreeProblems.FCCorePerm

set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

theorem first_page : pageOK 0 9 := by decide +kernel

end ThreeProblems.FCCorePerm
