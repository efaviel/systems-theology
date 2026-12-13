import FCBulk.ConePriority

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace FCBulk.Priority1180
open ThreeProblems.FCBulk
def generators : List Nat := smallEightRow 1180
theorem positive : ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension (ThreeProblems.FCDual.maskFamily 8 generators) :=
  ConePriority.checked 1180 (by decide +kernel)
end FCBulk.Priority1180

namespace FCBulk.Priority1184
open ThreeProblems.FCBulk
def generators : List Nat := smallEightRow 1184
theorem positive : ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension (ThreeProblems.FCDual.maskFamily 8 generators) :=
  ConePriority.checked 1184 (by decide +kernel)
end FCBulk.Priority1184

namespace FCBulk.Priority1185
open ThreeProblems.FCBulk
def generators : List Nat := smallEightRow 1185
theorem positive : ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension (ThreeProblems.FCDual.maskFamily 8 generators) :=
  ConePriority.checked 1185 (by decide +kernel)
end FCBulk.Priority1185

namespace FCBulk.Priority1186
open ThreeProblems.FCBulk
def generators : List Nat := smallEightRow 1186
theorem positive : ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension (ThreeProblems.FCDual.maskFamily 8 generators) :=
  ConePriority.checked 1186 (by decide +kernel)
end FCBulk.Priority1186

namespace FCBulk.Priority1189
open ThreeProblems.FCBulk
def generators : List Nat := smallEightRow 1189
theorem positive : ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension (ThreeProblems.FCDual.maskFamily 8 generators) :=
  ConePriority.checked 1189 (by decide +kernel)
end FCBulk.Priority1189

namespace FCBulk.Priority1197
open ThreeProblems.FCBulk
def generators : List Nat := smallEightRow 1197
theorem positive : ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension (ThreeProblems.FCDual.maskFamily 8 generators) :=
  ConePriority.checked 1197 (by decide +kernel)
end FCBulk.Priority1197

namespace FCBulk.Priority1210
open ThreeProblems.FCBulk
def generators : List Nat := smallEightRow 1210
theorem positive : ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension (ThreeProblems.FCDual.maskFamily 8 generators) :=
  ConePriority.checked 1210 (by decide +kernel)
end FCBulk.Priority1210

namespace FCBulk.Priority1217
open ThreeProblems.FCBulk
def generators : List Nat := smallEightRow 1217
theorem positive : ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension (ThreeProblems.FCDual.maskFamily 8 generators) :=
  ConePriority.checked 1217 (by decide +kernel)
end FCBulk.Priority1217

namespace FCBulk.Priority1231
open ThreeProblems.FCBulk
def generators : List Nat := smallEightRow 1231
theorem positive : ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension (ThreeProblems.FCDual.maskFamily 8 generators) :=
  ConePriority.checked 1231 (by decide +kernel)
end FCBulk.Priority1231

namespace ThreeProblems.FCBulk.PriorityPart27
def ids : List Nat := [1180,1184,1185,1186,1189,1197,1210,1217,1231]
private theorem subset : ids.all (fun i => smallEightIDs.contains i) = true := by decide +kernel
theorem checked (i : Nat) (h : i ∈ ids) :
    ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension (ThreeProblems.FCDual.maskFamily 8 (smallEightRow i)) :=
  ConePriority.checked i (List.contains_iff_mem.mp (List.all_eq_true.mp subset i h))
#print axioms checked
end ThreeProblems.FCBulk.PriorityPart27
