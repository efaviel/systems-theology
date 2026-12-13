import FCExact.SmallReduction

import FCExact.Seven

import FCExact.EightGroup8_4

import FCExact.EightGroup8_5

import FCExact.EightGroup8_6

import FCExact.EightGroup8_7

import FCExact.EightGroup8_8

namespace ThreeProblems.FCExact.Eight

open ThreeProblems.FCExact.Catalogue ThreeProblems.FCSeedEight

theorem coversSmall8 (b7 : Bad7) (b8 : Bad8) : Covers 8 8 keep8.toList :=
  reduce_small8 (Seven.covers4 b7) (Seven.covers5 b7) (Seven.covers6 b7) (Seven.covers7 b7) (Seven.covers8 b7)
    (S8.complete4 b7 b8) (S8.complete5 b7 b8) (S8.complete6 b7 b8) (S8.complete7 b7 b8) (S8.complete8 b7 b8)

#print axioms coversSmall8

end ThreeProblems.FCExact.Eight
