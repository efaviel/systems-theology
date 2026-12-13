import Core.FiveTests

namespace ThreeProblems.FiveOrder

set_option maxHeartbeats 1000000000
set_option maxRecDepth 16384

set_option profiler.threshold 1
set_option profiler true in
theorem first_eight : Span (fun i => test8 i = true) 0 64 :=
  checked (p := test8) (lo := 0) (len := 64) (by decide +kernel)

set_option profiler true in
theorem first_nine : Span (fun i => test9 i = true) 0 64 :=
  checked (p := test9) (lo := 0) (len := 64) (by decide +kernel)

end ThreeProblems.FiveOrder
