import FCNineCover.OrbitPart0
import FCNineCover.OrbitPart3
import FCNineCover.OrbitPart12

namespace ThreeProblems.FCNineCover.Double

theorem markComplete : NumRange (fun i => markOK i=true) 0 350 :=
  (((markPart0.join (markPart1.join markPart2)).join (markPart3.join (markPart4.join markPart5))).join ((markPart6.join (markPart7.join markPart8)).join ((markPart9.join markPart10).join (markPart11.join markPart12))))

theorem moveComplete : NumRange (fun i => transportsOK i=true) 0 350 :=
  (((movePart0.join (movePart1.join movePart2)).join (movePart3.join (movePart4.join movePart5))).join ((movePart6.join (movePart7.join movePart8)).join ((movePart9.join movePart10).join (movePart11.join movePart12))))

end ThreeProblems.FCNineCover.Double
