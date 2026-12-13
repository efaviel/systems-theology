import FCBulk.ConeDegreeFive

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace FCBulk.Priority1272
open ThreeProblems.FCBulk
def generators : List Nat := smallEightRow 1272
theorem positive : ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension (ThreeProblems.FCDual.maskFamily 8 generators) :=
  ConeDegreeFive.checked 1272 (by decide +kernel)
end FCBulk.Priority1272

namespace FCBulk.Priority1276
open ThreeProblems.FCBulk
def generators : List Nat := smallEightRow 1276
theorem positive : ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension (ThreeProblems.FCDual.maskFamily 8 generators) :=
  ConeDegreeFive.checked 1276 (by decide +kernel)
end FCBulk.Priority1276

namespace FCBulk.Priority1279
open ThreeProblems.FCBulk
def generators : List Nat := smallEightRow 1279
theorem positive : ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension (ThreeProblems.FCDual.maskFamily 8 generators) :=
  ConeDegreeFive.checked 1279 (by decide +kernel)
end FCBulk.Priority1279

namespace FCBulk.Priority1281
open ThreeProblems.FCBulk
def generators : List Nat := smallEightRow 1281
theorem positive : ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension (ThreeProblems.FCDual.maskFamily 8 generators) :=
  ConeDegreeFive.checked 1281 (by decide +kernel)
end FCBulk.Priority1281

namespace FCBulk.Priority1283
open ThreeProblems.FCBulk
def generators : List Nat := smallEightRow 1283
theorem positive : ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension (ThreeProblems.FCDual.maskFamily 8 generators) :=
  ConeDegreeFive.checked 1283 (by decide +kernel)
end FCBulk.Priority1283

namespace FCBulk.Priority1311
open ThreeProblems.FCBulk
def generators : List Nat := smallEightRow 1311
theorem positive : ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension (ThreeProblems.FCDual.maskFamily 8 generators) :=
  ConeDegreeFive.checked 1311 (by decide +kernel)
end FCBulk.Priority1311

namespace FCBulk.Priority1338
open ThreeProblems.FCBulk
def generators : List Nat := smallEightRow 1338
theorem positive : ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension (ThreeProblems.FCDual.maskFamily 8 generators) :=
  ConeDegreeFive.checked 1338 (by decide +kernel)
end FCBulk.Priority1338

namespace FCBulk.Priority1340
open ThreeProblems.FCBulk
def generators : List Nat := smallEightRow 1340
theorem positive : ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension (ThreeProblems.FCDual.maskFamily 8 generators) :=
  ConeDegreeFive.checked 1340 (by decide +kernel)
end FCBulk.Priority1340

namespace FCBulk.Priority1344
open ThreeProblems.FCBulk
def generators : List Nat := smallEightRow 1344
theorem positive : ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension (ThreeProblems.FCDual.maskFamily 8 generators) :=
  ConeDegreeFive.checked 1344 (by decide +kernel)
end FCBulk.Priority1344

namespace ThreeProblems.FCBulk.PriorityPart15
def ids : List Nat := [1272,1276,1279,1281,1283,1311,1338,1340,1344]
private theorem subset : ids.all (fun i => degreeFiveEightIDs.contains i) = true := by decide +kernel
theorem checked (i : Nat) (h : i ∈ ids) :
    ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension (ThreeProblems.FCDual.maskFamily 8 (smallEightRow i)) :=
  ConeDegreeFive.checked i (List.contains_iff_mem.mp (List.all_eq_true.mp subset i h))
#print axioms checked
end ThreeProblems.FCBulk.PriorityPart15
