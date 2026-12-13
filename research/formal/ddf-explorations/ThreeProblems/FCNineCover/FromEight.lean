import FCNineCover.Sharp
import FCExact.EightHer10
import FCExact.EightHer11
import FCExact.EightHer12

/-! The sharp nine-point value follows from the eight-point nine-block seed. -/

namespace ThreeProblems.FCNineCover.Double

open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open ThreeProblems.FCExact.Catalogue ThreeProblems.FCExact

theorem sharp_of_eight_seed (seed : Covers 8 9 Eight.keep9.toList) : fcFour 9=16 := by
  have ten := Hereditary.L10.next seed
  have eleven := Hereditary.L11.next ten
  apply value_from_covers (no16 (Hereditary.L12.next eleven) ?_)
  intro k low high
  interval_cases k
  · exact seed
  · exact ten
  · exact eleven

#print axioms sharp_of_eight_seed

end ThreeProblems.FCNineCover.Double
