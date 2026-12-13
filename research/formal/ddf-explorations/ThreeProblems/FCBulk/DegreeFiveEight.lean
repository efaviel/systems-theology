import FCBulk.ConeDegreeFive

namespace ThreeProblems.FCBulk
open ThreeProblems.FCDual
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny

theorem degreeFiveEight_checked (i : Nat) (hi : i ∈ degreeFiveEightIDs) :
    ¬HasDeficientExtension (maskFamily 8 (smallEightRow i)) := ConeDegreeFive.checked i hi

#print axioms degreeFiveEight_checked
end ThreeProblems.FCBulk
