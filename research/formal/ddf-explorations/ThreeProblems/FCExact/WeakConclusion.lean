import FCExact.WeakHits
import FCExact.Lower
import FCExact.NineLower

namespace ThreeProblems.FCExact.Weak

open ThreeProblems.FCExact.Catalogue
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny

theorem eight_exact (covered : Covers 8 12 residual8) (onlyTwo : Selected indices8) :
    fcFour 8=12 := Nat.le_antisymm (limit covered (positive8 onlyTwo)) eight_lower

theorem nine_exact (covered : Covers 9 16 residual9) (onlyFive : Selected indices9) :
    fcFour 9=16 := Nat.le_antisymm (limit covered (positive9 onlyFive)) nine_lower

#print axioms eight_exact
#print axioms nine_exact

end ThreeProblems.FCExact.Weak
