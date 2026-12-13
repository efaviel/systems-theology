import FCBulk.ConeDegreeFive

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace FCBulk.Priority0488
open ThreeProblems.FCBulk
def generators : List Nat := smallEightRow 488
theorem positive : ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension (ThreeProblems.FCDual.maskFamily 8 generators) :=
  ConeDegreeFive.checked 488 (by decide +kernel)
end FCBulk.Priority0488

namespace FCBulk.Priority0494
open ThreeProblems.FCBulk
def generators : List Nat := smallEightRow 494
theorem positive : ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension (ThreeProblems.FCDual.maskFamily 8 generators) :=
  ConeDegreeFive.checked 494 (by decide +kernel)
end FCBulk.Priority0494

namespace FCBulk.Priority0495
open ThreeProblems.FCBulk
def generators : List Nat := smallEightRow 495
theorem positive : ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension (ThreeProblems.FCDual.maskFamily 8 generators) :=
  ConeDegreeFive.checked 495 (by decide +kernel)
end FCBulk.Priority0495

namespace FCBulk.Priority0506
open ThreeProblems.FCBulk
def generators : List Nat := smallEightRow 506
theorem positive : ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension (ThreeProblems.FCDual.maskFamily 8 generators) :=
  ConeDegreeFive.checked 506 (by decide +kernel)
end FCBulk.Priority0506

namespace FCBulk.Priority0507
open ThreeProblems.FCBulk
def generators : List Nat := smallEightRow 507
theorem positive : ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension (ThreeProblems.FCDual.maskFamily 8 generators) :=
  ConeDegreeFive.checked 507 (by decide +kernel)
end FCBulk.Priority0507

namespace FCBulk.Priority0513
open ThreeProblems.FCBulk
def generators : List Nat := smallEightRow 513
theorem positive : ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension (ThreeProblems.FCDual.maskFamily 8 generators) :=
  ConeDegreeFive.checked 513 (by decide +kernel)
end FCBulk.Priority0513

namespace FCBulk.Priority0528
open ThreeProblems.FCBulk
def generators : List Nat := smallEightRow 528
theorem positive : ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension (ThreeProblems.FCDual.maskFamily 8 generators) :=
  ConeDegreeFive.checked 528 (by decide +kernel)
end FCBulk.Priority0528

namespace FCBulk.Priority0529
open ThreeProblems.FCBulk
def generators : List Nat := smallEightRow 529
theorem positive : ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension (ThreeProblems.FCDual.maskFamily 8 generators) :=
  ConeDegreeFive.checked 529 (by decide +kernel)
end FCBulk.Priority0529

namespace FCBulk.Priority0542
open ThreeProblems.FCBulk
def generators : List Nat := smallEightRow 542
theorem positive : ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension (ThreeProblems.FCDual.maskFamily 8 generators) :=
  ConeDegreeFive.checked 542 (by decide +kernel)
end FCBulk.Priority0542

namespace ThreeProblems.FCBulk.PriorityPart03
def ids : List Nat := [488,494,495,506,507,513,528,529,542]
private theorem subset : ids.all (fun i => degreeFiveEightIDs.contains i) = true := by decide +kernel
theorem checked (i : Nat) (h : i ∈ ids) :
    ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension (ThreeProblems.FCDual.maskFamily 8 (smallEightRow i)) :=
  ConeDegreeFive.checked i (List.contains_iff_mem.mp (List.all_eq_true.mp subset i h))
#print axioms checked
end ThreeProblems.FCBulk.PriorityPart03
