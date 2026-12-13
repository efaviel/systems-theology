import FCExact.CapGroup4
import FCExact.CapGroup5

/-! Every deficient capped seven-block seed used in the regular case occurs
among the 1,844 listed representatives. -/

namespace ThreeProblems.FCExact.CapThree

open ThreeProblems.FCExact.Catalogue ThreeProblems.FCRegular
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyCaptureAndSingleBitConvexity

theorem covers (good : EightPositive) (H : Family (Fin 8)) (uniform : FourUniform H)
    (size : H.card=7) (bad : HasDeficientExtension H)
    (low : ∀ v, 2≤vertexDegree H v) (cap : Capped 3 H) : Covered H keep.toList :=
  reduce (stage4 good) (stage5 good) H uniform size bad low cap

#print axioms covers

end ThreeProblems.FCExact.CapThree
