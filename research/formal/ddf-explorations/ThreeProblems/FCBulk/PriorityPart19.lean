import FCBulk.ConePriority

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace FCBulk.Priority0552
open ThreeProblems.FCBulk
def generators : List Nat := smallEightRow 552
theorem positive : ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension (ThreeProblems.FCDual.maskFamily 8 generators) :=
  ConePriority.checked 552 (by decide +kernel)
end FCBulk.Priority0552

namespace FCBulk.Priority0557
open ThreeProblems.FCBulk
def generators : List Nat := smallEightRow 557
theorem positive : ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension (ThreeProblems.FCDual.maskFamily 8 generators) :=
  ConePriority.checked 557 (by decide +kernel)
end FCBulk.Priority0557

namespace FCBulk.Priority0559
open ThreeProblems.FCBulk
def generators : List Nat := smallEightRow 559
theorem positive : ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension (ThreeProblems.FCDual.maskFamily 8 generators) :=
  ConePriority.checked 559 (by decide +kernel)
end FCBulk.Priority0559

namespace FCBulk.Priority0573
open ThreeProblems.FCBulk
def generators : List Nat := smallEightRow 573
theorem positive : ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension (ThreeProblems.FCDual.maskFamily 8 generators) :=
  ConePriority.checked 573 (by decide +kernel)
end FCBulk.Priority0573

namespace FCBulk.Priority0583
open ThreeProblems.FCBulk
def generators : List Nat := smallEightRow 583
theorem positive : ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension (ThreeProblems.FCDual.maskFamily 8 generators) :=
  ConePriority.checked 583 (by decide +kernel)
end FCBulk.Priority0583

namespace FCBulk.Priority0598
open ThreeProblems.FCBulk
def generators : List Nat := smallEightRow 598
theorem positive : ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension (ThreeProblems.FCDual.maskFamily 8 generators) :=
  ConePriority.checked 598 (by decide +kernel)
end FCBulk.Priority0598

namespace FCBulk.Priority0603
open ThreeProblems.FCBulk
def generators : List Nat := smallEightRow 603
theorem positive : ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension (ThreeProblems.FCDual.maskFamily 8 generators) :=
  ConePriority.checked 603 (by decide +kernel)
end FCBulk.Priority0603

namespace FCBulk.Priority0607
open ThreeProblems.FCBulk
def generators : List Nat := smallEightRow 607
theorem positive : ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension (ThreeProblems.FCDual.maskFamily 8 generators) :=
  ConePriority.checked 607 (by decide +kernel)
end FCBulk.Priority0607

namespace FCBulk.Priority0627
open ThreeProblems.FCBulk
def generators : List Nat := smallEightRow 627
theorem positive : ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension (ThreeProblems.FCDual.maskFamily 8 generators) :=
  ConePriority.checked 627 (by decide +kernel)
end FCBulk.Priority0627

namespace ThreeProblems.FCBulk.PriorityPart19
def ids : List Nat := [552,557,559,573,583,598,603,607,627]
private theorem subset : ids.all (fun i => smallEightIDs.contains i) = true := by decide +kernel
theorem checked (i : Nat) (h : i ∈ ids) :
    ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension (ThreeProblems.FCDual.maskFamily 8 (smallEightRow i)) :=
  ConePriority.checked i (List.contains_iff_mem.mp (List.all_eq_true.mp subset i h))
#print axioms checked
end ThreeProblems.FCBulk.PriorityPart19
