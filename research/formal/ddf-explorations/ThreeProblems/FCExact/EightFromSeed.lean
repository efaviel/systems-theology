import FCExact.EightHer10
import FCExact.EightHer11
import FCExact.EightHer12
import FCExact.Lower

/-! The nine-block catalogue alone determines the sharp eight-point threshold. -/

namespace ThreeProblems.FCExact.Eight

open ThreeProblems.FCExact.Catalogue
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny

theorem ten_from_seed (seed : Covers 8 9 keep9.toList) : Covers 8 10 keep10.toList :=
  Hereditary.L10.next seed

theorem eleven_from_seed (seed : Covers 8 9 keep9.toList) : Covers 8 11 keep11.toList :=
  Hereditary.L11.next (ten_from_seed seed)

theorem twelve_from_seed (seed : Covers 8 9 keep9.toList) : Covers 8 12 keep12.toList :=
  Hereditary.L12.next (eleven_from_seed seed)

theorem exact_from_seed (seed : Covers 8 9 keep9.toList) : fcFour 8=12 :=
  Nat.le_antisymm (empty_covers_upper (twelve_from_seed seed)) eight_lower

#print axioms exact_from_seed

end ThreeProblems.FCExact.Eight
