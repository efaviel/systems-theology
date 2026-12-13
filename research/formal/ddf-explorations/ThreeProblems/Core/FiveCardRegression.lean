import Core.FiveLookup

namespace ThreeProblems.FiveLookup

set_option maxHeartbeats 200000000
set_option maxRecDepth 16384
set_option profiler.threshold 1
set_option profiler true in
example :
    [0, 5121411136, 6195184704, 7268894784, 4787018011, 68719476735].map (fastW 9) =
    [3435447022018662, 4747635040659168, 5186396579306418, 5186282702543586, 6249005611867146, 36540365493843750] := by decide +kernel

end ThreeProblems.FiveLookup
