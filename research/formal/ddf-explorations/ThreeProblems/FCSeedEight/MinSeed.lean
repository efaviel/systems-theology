import FCSeedEight.Marked5
import FCSeedEight.Marked6
import FCSeedEight.Layer7
import FCSeedEight.Layer8
import FCSeedEight.Layer9

namespace ThreeProblems.FCSeedEight.Bounded
open ThreeProblems.FCExact ThreeProblems.FCExact.Catalogue

theorem covers_bounded (b7 : Bad7) (b8 : Bad8)
    (c5 : Covers 7 5 Seven.keep5.toList) (c6 : Covers 7 6 Seven.keep6.toList)
    (c7 : Covers 7 7 Seven.keep7.toList) (c8 : Covers 7 8 Seven.keep8.toList)
    (c9 : Covers 7 9 Seven.keep9.toList) : Covers 8 9 Eight.keep9.toList :=
  reduce_min c5 c6 c7 c8 c9 (marked5 b7 b8) (marked6 b7 b8)
    (fromAll (layer7 b7 b8)) (fromAll (layer8 b7 b8)) (fromAll (layer9 b7 b8))

#print axioms covers_bounded

end ThreeProblems.FCSeedEight.Bounded
