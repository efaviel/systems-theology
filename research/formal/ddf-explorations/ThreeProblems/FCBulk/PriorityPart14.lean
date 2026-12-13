import FCBulk.ConeDegreeFive

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace FCBulk.Priority1232
open ThreeProblems.FCBulk
def generators : List Nat := smallEightRow 1232
theorem positive : ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension (ThreeProblems.FCDual.maskFamily 8 generators) :=
  ConeDegreeFive.checked 1232 (by decide +kernel)
end FCBulk.Priority1232

namespace FCBulk.Priority1233
open ThreeProblems.FCBulk
def generators : List Nat := smallEightRow 1233
theorem positive : ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension (ThreeProblems.FCDual.maskFamily 8 generators) :=
  ConeDegreeFive.checked 1233 (by decide +kernel)
end FCBulk.Priority1233

namespace FCBulk.Priority1237
open ThreeProblems.FCBulk
def generators : List Nat := smallEightRow 1237
theorem positive : ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension (ThreeProblems.FCDual.maskFamily 8 generators) :=
  ConeDegreeFive.checked 1237 (by decide +kernel)
end FCBulk.Priority1237

namespace FCBulk.Priority1240
open ThreeProblems.FCBulk
def generators : List Nat := smallEightRow 1240
theorem positive : ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension (ThreeProblems.FCDual.maskFamily 8 generators) :=
  ConeDegreeFive.checked 1240 (by decide +kernel)
end FCBulk.Priority1240

namespace FCBulk.Priority1255
open ThreeProblems.FCBulk
def generators : List Nat := smallEightRow 1255
theorem positive : ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension (ThreeProblems.FCDual.maskFamily 8 generators) :=
  ConeDegreeFive.checked 1255 (by decide +kernel)
end FCBulk.Priority1255

namespace FCBulk.Priority1256
open ThreeProblems.FCBulk
def generators : List Nat := smallEightRow 1256
theorem positive : ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension (ThreeProblems.FCDual.maskFamily 8 generators) :=
  ConeDegreeFive.checked 1256 (by decide +kernel)
end FCBulk.Priority1256

namespace FCBulk.Priority1257
open ThreeProblems.FCBulk
def generators : List Nat := smallEightRow 1257
theorem positive : ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension (ThreeProblems.FCDual.maskFamily 8 generators) :=
  ConeDegreeFive.checked 1257 (by decide +kernel)
end FCBulk.Priority1257

namespace FCBulk.Priority1266
open ThreeProblems.FCBulk
def generators : List Nat := smallEightRow 1266
theorem positive : ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension (ThreeProblems.FCDual.maskFamily 8 generators) :=
  ConeDegreeFive.checked 1266 (by decide +kernel)
end FCBulk.Priority1266

namespace FCBulk.Priority1269
open ThreeProblems.FCBulk
def generators : List Nat := smallEightRow 1269
theorem positive : ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension (ThreeProblems.FCDual.maskFamily 8 generators) :=
  ConeDegreeFive.checked 1269 (by decide +kernel)
end FCBulk.Priority1269

namespace ThreeProblems.FCBulk.PriorityPart14
def ids : List Nat := [1232,1233,1237,1240,1255,1256,1257,1266,1269]
private theorem subset : ids.all (fun i => degreeFiveEightIDs.contains i) = true := by decide +kernel
theorem checked (i : Nat) (h : i ∈ ids) :
    ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension (ThreeProblems.FCDual.maskFamily 8 (smallEightRow i)) :=
  ConeDegreeFive.checked i (List.contains_iff_mem.mp (List.all_eq_true.mp subset i h))
#print axioms checked
end ThreeProblems.FCBulk.PriorityPart14
