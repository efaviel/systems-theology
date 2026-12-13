import FCBulk.ConePriority

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace FCBulk.Priority1263
open ThreeProblems.FCBulk
def generators : List Nat := smallEightRow 1263
theorem positive : ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension (ThreeProblems.FCDual.maskFamily 8 generators) :=
  ConePriority.checked 1263 (by decide +kernel)
end FCBulk.Priority1263

namespace FCBulk.Priority1268
open ThreeProblems.FCBulk
def generators : List Nat := smallEightRow 1268
theorem positive : ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension (ThreeProblems.FCDual.maskFamily 8 generators) :=
  ConePriority.checked 1268 (by decide +kernel)
end FCBulk.Priority1268

namespace FCBulk.Priority1270
open ThreeProblems.FCBulk
def generators : List Nat := smallEightRow 1270
theorem positive : ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension (ThreeProblems.FCDual.maskFamily 8 generators) :=
  ConePriority.checked 1270 (by decide +kernel)
end FCBulk.Priority1270

namespace FCBulk.Priority1271
open ThreeProblems.FCBulk
def generators : List Nat := smallEightRow 1271
theorem positive : ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension (ThreeProblems.FCDual.maskFamily 8 generators) :=
  ConePriority.checked 1271 (by decide +kernel)
end FCBulk.Priority1271

namespace FCBulk.Priority1275
open ThreeProblems.FCBulk
def generators : List Nat := smallEightRow 1275
theorem positive : ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension (ThreeProblems.FCDual.maskFamily 8 generators) :=
  ConePriority.checked 1275 (by decide +kernel)
end FCBulk.Priority1275

namespace FCBulk.Priority1280
open ThreeProblems.FCBulk
def generators : List Nat := smallEightRow 1280
theorem positive : ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension (ThreeProblems.FCDual.maskFamily 8 generators) :=
  ConePriority.checked 1280 (by decide +kernel)
end FCBulk.Priority1280

namespace FCBulk.Priority1282
open ThreeProblems.FCBulk
def generators : List Nat := smallEightRow 1282
theorem positive : ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension (ThreeProblems.FCDual.maskFamily 8 generators) :=
  ConePriority.checked 1282 (by decide +kernel)
end FCBulk.Priority1282

namespace FCBulk.Priority1466
open ThreeProblems.FCBulk
def generators : List Nat := smallEightRow 1466
theorem positive : ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension (ThreeProblems.FCDual.maskFamily 8 generators) :=
  ConePriority.checked 1466 (by decide +kernel)
end FCBulk.Priority1466

namespace FCBulk.Priority1521
open ThreeProblems.FCBulk
def generators : List Nat := smallEightRow 1521
theorem positive : ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension (ThreeProblems.FCDual.maskFamily 8 generators) :=
  ConePriority.checked 1521 (by decide +kernel)
end FCBulk.Priority1521

namespace ThreeProblems.FCBulk.PriorityPart29
def ids : List Nat := [1263,1268,1270,1271,1275,1280,1282,1466,1521]
private theorem subset : ids.all (fun i => smallEightIDs.contains i) = true := by decide +kernel
theorem checked (i : Nat) (h : i ∈ ids) :
    ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension (ThreeProblems.FCDual.maskFamily 8 (smallEightRow i)) :=
  ConePriority.checked i (List.contains_iff_mem.mp (List.all_eq_true.mp subset i h))
#print axioms checked
end ThreeProblems.FCBulk.PriorityPart29
