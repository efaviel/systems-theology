import FCSeedEight.Layer5
import FCSeedEight.Layer6
import FCSeedEight.Layer7
import FCSeedEight.Layer8
import FCSeedEight.Layer9

/-! # The unrestricted marked-augmentation replay -/

namespace ThreeProblems.FCSeedEight
open ThreeProblems.FCExact ThreeProblems.FCExact.Catalogue

theorem covers_all_choices (b7 : Bad7) (b8 : Bad8)
    (c5 : Covers 7 5 Seven.keep5.toList) (c6 : Covers 7 6 Seven.keep6.toList)
    (c7 : Covers 7 7 Seven.keep7.toList) (c8 : Covers 7 8 Seven.keep8.toList)
    (c9 : Covers 7 9 Seven.keep9.toList) : Covers 8 9 Eight.keep9.toList :=
  reduce_seed c5 c6 c7 c8 c9 (layer5 b7 b8) (layer6 b7 b8) (layer7 b7 b8)
    (layer8 b7 b8) (layer9 b7 b8)

#print axioms covers_all_choices

end ThreeProblems.FCSeedEight
