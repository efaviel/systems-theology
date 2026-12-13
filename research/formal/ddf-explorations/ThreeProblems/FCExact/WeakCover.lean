import FCExact.WeakLayer5
import FCExact.WeakLayer6
import FCExact.WeakLayer7
import FCExact.WeakLayer8
import FCExact.WeakLayer9
import FCExact.SevenStep9

namespace ThreeProblems.FCExact.Weak

open ThreeProblems.FCExact.Catalogue ThreeProblems.FCSeedEight

theorem covers (b7 : Bad7) (b8 : LowPositive) : Covers 8 9 rows :=
  reduce (Seven.covers5 b7) (Seven.covers6 b7) (Seven.covers7 b7) (Seven.covers8 b7)
    (Seven.covers9 b7) (stage5 b7 b8) (stage6 b7 b8) (stage7 b7 b8) (stage8 b7 b8)
    (stage9 b7 b8)

#print axioms covers

end ThreeProblems.FCExact.Weak
