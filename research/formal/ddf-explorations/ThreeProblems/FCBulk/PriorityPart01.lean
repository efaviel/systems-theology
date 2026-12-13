import FCBulk.ConeDegreeFive

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace FCBulk.Priority0411
open ThreeProblems.FCBulk
def generators : List Nat := smallEightRow 411
theorem positive : ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension (ThreeProblems.FCDual.maskFamily 8 generators) :=
  ConeDegreeFive.checked 411 (by decide +kernel)
end FCBulk.Priority0411

namespace FCBulk.Priority0414
open ThreeProblems.FCBulk
def generators : List Nat := smallEightRow 414
theorem positive : ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension (ThreeProblems.FCDual.maskFamily 8 generators) :=
  ConeDegreeFive.checked 414 (by decide +kernel)
end FCBulk.Priority0414

namespace FCBulk.Priority0422
open ThreeProblems.FCBulk
def generators : List Nat := smallEightRow 422
theorem positive : ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension (ThreeProblems.FCDual.maskFamily 8 generators) :=
  ConeDegreeFive.checked 422 (by decide +kernel)
end FCBulk.Priority0422

namespace FCBulk.Priority0433
open ThreeProblems.FCBulk
def generators : List Nat := smallEightRow 433
theorem positive : ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension (ThreeProblems.FCDual.maskFamily 8 generators) :=
  ConeDegreeFive.checked 433 (by decide +kernel)
end FCBulk.Priority0433

namespace FCBulk.Priority0439
open ThreeProblems.FCBulk
def generators : List Nat := smallEightRow 439
theorem positive : ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension (ThreeProblems.FCDual.maskFamily 8 generators) :=
  ConeDegreeFive.checked 439 (by decide +kernel)
end FCBulk.Priority0439

namespace FCBulk.Priority0440
open ThreeProblems.FCBulk
def generators : List Nat := smallEightRow 440
theorem positive : ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension (ThreeProblems.FCDual.maskFamily 8 generators) :=
  ConeDegreeFive.checked 440 (by decide +kernel)
end FCBulk.Priority0440

namespace FCBulk.Priority0442
open ThreeProblems.FCBulk
def generators : List Nat := smallEightRow 442
theorem positive : ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension (ThreeProblems.FCDual.maskFamily 8 generators) :=
  ConeDegreeFive.checked 442 (by decide +kernel)
end FCBulk.Priority0442

namespace FCBulk.Priority0443
open ThreeProblems.FCBulk
def generators : List Nat := smallEightRow 443
theorem positive : ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension (ThreeProblems.FCDual.maskFamily 8 generators) :=
  ConeDegreeFive.checked 443 (by decide +kernel)
end FCBulk.Priority0443

namespace FCBulk.Priority0460
open ThreeProblems.FCBulk
def generators : List Nat := smallEightRow 460
theorem positive : ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension (ThreeProblems.FCDual.maskFamily 8 generators) :=
  ConeDegreeFive.checked 460 (by decide +kernel)
end FCBulk.Priority0460

namespace ThreeProblems.FCBulk.PriorityPart01
def ids : List Nat := [411,414,422,433,439,440,442,443,460]
private theorem subset : ids.all (fun i => degreeFiveEightIDs.contains i) = true := by decide +kernel
theorem checked (i : Nat) (h : i ∈ ids) :
    ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension (ThreeProblems.FCDual.maskFamily 8 (smallEightRow i)) :=
  ConeDegreeFive.checked i (List.contains_iff_mem.mp (List.all_eq_true.mp subset i h))
#print axioms checked
end ThreeProblems.FCBulk.PriorityPart01
