import FCExact.SmallReduction

import FCExact.Seven

import FCExact.EightGroup7_4

import FCExact.EightGroup7_5

import FCExact.EightGroup7_6

import FCExact.EightGroup7_7

namespace ThreeProblems.FCExact.Eight

open ThreeProblems.FCExact.Catalogue ThreeProblems.FCSeedEight

theorem coversSmall7 (b7 : Bad7) (b8 : Bad8) : Covers 8 7 keep7.toList :=
  reduce_small7 (Seven.covers4 b7) (Seven.covers5 b7) (Seven.covers6 b7) (Seven.covers7 b7)
    (S7.complete4 b7 b8) (S7.complete5 b7 b8) (S7.complete6 b7 b8) (S7.complete7 b7 b8)

#print axioms coversSmall7

end ThreeProblems.FCExact.Eight
