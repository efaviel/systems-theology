import FCBulk.ConeDegreeFive

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace FCBulk.Priority1146
open ThreeProblems.FCBulk
def generators : List Nat := smallEightRow 1146
theorem positive : ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension (ThreeProblems.FCDual.maskFamily 8 generators) :=
  ConeDegreeFive.checked 1146 (by decide +kernel)
end FCBulk.Priority1146

namespace FCBulk.Priority1147
open ThreeProblems.FCBulk
def generators : List Nat := smallEightRow 1147
theorem positive : ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension (ThreeProblems.FCDual.maskFamily 8 generators) :=
  ConeDegreeFive.checked 1147 (by decide +kernel)
end FCBulk.Priority1147

namespace FCBulk.Priority1156
open ThreeProblems.FCBulk
def generators : List Nat := smallEightRow 1156
theorem positive : ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension (ThreeProblems.FCDual.maskFamily 8 generators) :=
  ConeDegreeFive.checked 1156 (by decide +kernel)
end FCBulk.Priority1156

namespace FCBulk.Priority1159
open ThreeProblems.FCBulk
def generators : List Nat := smallEightRow 1159
theorem positive : ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension (ThreeProblems.FCDual.maskFamily 8 generators) :=
  ConeDegreeFive.checked 1159 (by decide +kernel)
end FCBulk.Priority1159

namespace FCBulk.Priority1171
open ThreeProblems.FCBulk
def generators : List Nat := smallEightRow 1171
theorem positive : ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension (ThreeProblems.FCDual.maskFamily 8 generators) :=
  ConeDegreeFive.checked 1171 (by decide +kernel)
end FCBulk.Priority1171

namespace FCBulk.Priority1173
open ThreeProblems.FCBulk
def generators : List Nat := smallEightRow 1173
theorem positive : ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension (ThreeProblems.FCDual.maskFamily 8 generators) :=
  ConeDegreeFive.checked 1173 (by decide +kernel)
end FCBulk.Priority1173

namespace FCBulk.Priority1178
open ThreeProblems.FCBulk
def generators : List Nat := smallEightRow 1178
theorem positive : ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension (ThreeProblems.FCDual.maskFamily 8 generators) :=
  ConeDegreeFive.checked 1178 (by decide +kernel)
end FCBulk.Priority1178

namespace FCBulk.Priority1220
open ThreeProblems.FCBulk
def generators : List Nat := smallEightRow 1220
theorem positive : ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension (ThreeProblems.FCDual.maskFamily 8 generators) :=
  ConeDegreeFive.checked 1220 (by decide +kernel)
end FCBulk.Priority1220

namespace FCBulk.Priority1230
open ThreeProblems.FCBulk
def generators : List Nat := smallEightRow 1230
theorem positive : ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension (ThreeProblems.FCDual.maskFamily 8 generators) :=
  ConeDegreeFive.checked 1230 (by decide +kernel)
end FCBulk.Priority1230

namespace ThreeProblems.FCBulk.PriorityPart13
def ids : List Nat := [1146,1147,1156,1159,1171,1173,1178,1220,1230]
private theorem subset : ids.all (fun i => degreeFiveEightIDs.contains i) = true := by decide +kernel
theorem checked (i : Nat) (h : i ∈ ids) :
    ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension (ThreeProblems.FCDual.maskFamily 8 (smallEightRow i)) :=
  ConeDegreeFive.checked i (List.contains_iff_mem.mp (List.all_eq_true.mp subset i h))
#print axioms checked
end ThreeProblems.FCBulk.PriorityPart13
