import FCBulk.ConePriority

namespace ThreeProblems.FCBulk
open ThreeProblems.FCDual
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny

theorem smallEight_checked (i : Nat) (hi : i ∈ smallEightIDs) :
    ¬HasDeficientExtension (maskFamily 8 (smallEightRow i)) := ConePriority.checked i hi

#print axioms smallEight_checked
end ThreeProblems.FCBulk
