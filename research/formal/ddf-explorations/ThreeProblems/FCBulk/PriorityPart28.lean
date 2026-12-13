import FCBulk.ConePriority

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace FCBulk.Priority1239
open ThreeProblems.FCBulk
def generators : List Nat := smallEightRow 1239
theorem positive : ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension (ThreeProblems.FCDual.maskFamily 8 generators) :=
  ConePriority.checked 1239 (by decide +kernel)
end FCBulk.Priority1239

namespace FCBulk.Priority1242
open ThreeProblems.FCBulk
def generators : List Nat := smallEightRow 1242
theorem positive : ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension (ThreeProblems.FCDual.maskFamily 8 generators) :=
  ConePriority.checked 1242 (by decide +kernel)
end FCBulk.Priority1242

namespace FCBulk.Priority1246
open ThreeProblems.FCBulk
def generators : List Nat := smallEightRow 1246
theorem positive : ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension (ThreeProblems.FCDual.maskFamily 8 generators) :=
  ConePriority.checked 1246 (by decide +kernel)
end FCBulk.Priority1246

namespace FCBulk.Priority1248
open ThreeProblems.FCBulk
def generators : List Nat := smallEightRow 1248
theorem positive : ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension (ThreeProblems.FCDual.maskFamily 8 generators) :=
  ConePriority.checked 1248 (by decide +kernel)
end FCBulk.Priority1248

namespace FCBulk.Priority1249
open ThreeProblems.FCBulk
def generators : List Nat := smallEightRow 1249
theorem positive : ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension (ThreeProblems.FCDual.maskFamily 8 generators) :=
  ConePriority.checked 1249 (by decide +kernel)
end FCBulk.Priority1249

namespace FCBulk.Priority1250
open ThreeProblems.FCBulk
def generators : List Nat := smallEightRow 1250
theorem positive : ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension (ThreeProblems.FCDual.maskFamily 8 generators) :=
  ConePriority.checked 1250 (by decide +kernel)
end FCBulk.Priority1250

namespace FCBulk.Priority1253
open ThreeProblems.FCBulk
def generators : List Nat := smallEightRow 1253
theorem positive : ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension (ThreeProblems.FCDual.maskFamily 8 generators) :=
  ConePriority.checked 1253 (by decide +kernel)
end FCBulk.Priority1253

namespace FCBulk.Priority1254
open ThreeProblems.FCBulk
def generators : List Nat := smallEightRow 1254
theorem positive : ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension (ThreeProblems.FCDual.maskFamily 8 generators) :=
  ConePriority.checked 1254 (by decide +kernel)
end FCBulk.Priority1254

namespace FCBulk.Priority1258
open ThreeProblems.FCBulk
def generators : List Nat := smallEightRow 1258
theorem positive : ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension (ThreeProblems.FCDual.maskFamily 8 generators) :=
  ConePriority.checked 1258 (by decide +kernel)
end FCBulk.Priority1258

namespace ThreeProblems.FCBulk.PriorityPart28
def ids : List Nat := [1239,1242,1246,1248,1249,1250,1253,1254,1258]
private theorem subset : ids.all (fun i => smallEightIDs.contains i) = true := by decide +kernel
theorem checked (i : Nat) (h : i ∈ ids) :
    ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension (ThreeProblems.FCDual.maskFamily 8 (smallEightRow i)) :=
  ConePriority.checked i (List.contains_iff_mem.mp (List.all_eq_true.mp subset i h))
#print axioms checked
end ThreeProblems.FCBulk.PriorityPart28
