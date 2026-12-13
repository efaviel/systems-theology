import Core.FivePart8_000
import Core.FivePart8_001
import Core.FivePart8_002
import Core.FivePart8_003
import Core.FivePart8_004
import Core.FivePart8_005
import Core.FivePart8_006
import Core.FivePart8_007
import Core.FivePart8_008

namespace ThreeProblems.FiveOrder

set_option maxHeartbeats 1000000000
set_option maxRecDepth 16384

theorem checked8 : Span (fun i => test8 i = true) 0 16999 :=
  (join (mid := 8192) (join (mid := 4096) (join (mid := 2048) rows8_000 rows8_001) (join (mid := 6144) rows8_002 rows8_003)) (join (mid := 12288) (join (mid := 10240) rows8_004 rows8_005) (join (mid := 14336) rows8_006 (join (mid := 16384) rows8_007 rows8_008))))

#print axioms checked8

end ThreeProblems.FiveOrder
