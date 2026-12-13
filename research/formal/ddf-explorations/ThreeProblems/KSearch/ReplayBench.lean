import KSearch.Replay

namespace ThreeProblems.KSearch.Replay
set_option maxHeartbeats 1000000000
set_option maxRecDepth 16384
theorem row_small_benchmark : row 9 6 = true := by decide +kernel
end ThreeProblems.KSearch.Replay
