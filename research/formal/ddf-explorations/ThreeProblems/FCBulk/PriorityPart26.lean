import FCBulk.ConePriority

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace FCBulk.Priority1112
open ThreeProblems.FCBulk
def generators : List Nat := smallEightRow 1112
theorem positive : ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension (ThreeProblems.FCDual.maskFamily 8 generators) :=
  ConePriority.checked 1112 (by decide +kernel)
end FCBulk.Priority1112

namespace FCBulk.Priority1131
open ThreeProblems.FCBulk
def generators : List Nat := smallEightRow 1131
theorem positive : ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension (ThreeProblems.FCDual.maskFamily 8 generators) :=
  ConePriority.checked 1131 (by decide +kernel)
end FCBulk.Priority1131

namespace FCBulk.Priority1138
open ThreeProblems.FCBulk
def generators : List Nat := smallEightRow 1138
theorem positive : ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension (ThreeProblems.FCDual.maskFamily 8 generators) :=
  ConePriority.checked 1138 (by decide +kernel)
end FCBulk.Priority1138

namespace FCBulk.Priority1158
open ThreeProblems.FCBulk
def generators : List Nat := smallEightRow 1158
theorem positive : ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension (ThreeProblems.FCDual.maskFamily 8 generators) :=
  ConePriority.checked 1158 (by decide +kernel)
end FCBulk.Priority1158

namespace FCBulk.Priority1165
open ThreeProblems.FCBulk
def generators : List Nat := smallEightRow 1165
theorem positive : ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension (ThreeProblems.FCDual.maskFamily 8 generators) :=
  ConePriority.checked 1165 (by decide +kernel)
end FCBulk.Priority1165

namespace FCBulk.Priority1169
open ThreeProblems.FCBulk
def generators : List Nat := smallEightRow 1169
theorem positive : ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension (ThreeProblems.FCDual.maskFamily 8 generators) :=
  ConePriority.checked 1169 (by decide +kernel)
end FCBulk.Priority1169

namespace FCBulk.Priority1176
open ThreeProblems.FCBulk
def generators : List Nat := smallEightRow 1176
theorem positive : ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension (ThreeProblems.FCDual.maskFamily 8 generators) :=
  ConePriority.checked 1176 (by decide +kernel)
end FCBulk.Priority1176

namespace FCBulk.Priority1177
open ThreeProblems.FCBulk
def generators : List Nat := smallEightRow 1177
theorem positive : ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension (ThreeProblems.FCDual.maskFamily 8 generators) :=
  ConePriority.checked 1177 (by decide +kernel)
end FCBulk.Priority1177

namespace FCBulk.Priority1179
open ThreeProblems.FCBulk
def generators : List Nat := smallEightRow 1179
theorem positive : ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension (ThreeProblems.FCDual.maskFamily 8 generators) :=
  ConePriority.checked 1179 (by decide +kernel)
end FCBulk.Priority1179

namespace ThreeProblems.FCBulk.PriorityPart26
def ids : List Nat := [1112,1131,1138,1158,1165,1169,1176,1177,1179]
private theorem subset : ids.all (fun i => smallEightIDs.contains i) = true := by decide +kernel
theorem checked (i : Nat) (h : i ∈ ids) :
    ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension (ThreeProblems.FCDual.maskFamily 8 (smallEightRow i)) :=
  ConePriority.checked i (List.contains_iff_mem.mp (List.all_eq_true.mp subset i h))
#print axioms checked
end ThreeProblems.FCBulk.PriorityPart26
