import FCSeedEight.MinSeed

/-! # The eight-point nine-block seed -/

namespace ThreeProblems.FCSeedEight
open ThreeProblems.FCExact ThreeProblems.FCExact.Catalogue

theorem covers9 (b7 : Bad7) (b8 : Bad8)
    (c5 : Covers 7 5 Seven.keep5.toList) (c6 : Covers 7 6 Seven.keep6.toList)
    (c7 : Covers 7 7 Seven.keep7.toList) (c8 : Covers 7 8 Seven.keep8.toList)
    (c9 : Covers 7 9 Seven.keep9.toList) : Covers 8 9 Eight.keep9.toList :=
  Bounded.covers_bounded b7 b8 c5 c6 c7 c8 c9

#print axioms covers9

end ThreeProblems.FCSeedEight
