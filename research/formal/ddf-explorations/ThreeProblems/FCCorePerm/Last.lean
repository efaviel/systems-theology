import FCCorePerm.Check

namespace ThreeProblems.FCCorePerm

set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

theorem last_page : pageOK 10 51 := by decide +kernel

end ThreeProblems.FCCorePerm
