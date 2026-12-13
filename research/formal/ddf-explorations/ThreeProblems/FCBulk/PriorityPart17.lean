import FCBulk.ConePriority

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace FCBulk.Priority0354
open ThreeProblems.FCBulk
def generators : List Nat := smallEightRow 354
theorem positive : ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension (ThreeProblems.FCDual.maskFamily 8 generators) :=
  ConePriority.checked 354 (by decide +kernel)
end FCBulk.Priority0354

namespace FCBulk.Priority0372
open ThreeProblems.FCBulk
def generators : List Nat := smallEightRow 372
theorem positive : ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension (ThreeProblems.FCDual.maskFamily 8 generators) :=
  ConePriority.checked 372 (by decide +kernel)
end FCBulk.Priority0372

namespace FCBulk.Priority0389
open ThreeProblems.FCBulk
def generators : List Nat := smallEightRow 389
theorem positive : ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension (ThreeProblems.FCDual.maskFamily 8 generators) :=
  ConePriority.checked 389 (by decide +kernel)
end FCBulk.Priority0389

namespace FCBulk.Priority0390
open ThreeProblems.FCBulk
def generators : List Nat := smallEightRow 390
theorem positive : ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension (ThreeProblems.FCDual.maskFamily 8 generators) :=
  ConePriority.checked 390 (by decide +kernel)
end FCBulk.Priority0390

namespace FCBulk.Priority0413
open ThreeProblems.FCBulk
def generators : List Nat := smallEightRow 413
theorem positive : ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension (ThreeProblems.FCDual.maskFamily 8 generators) :=
  ConePriority.checked 413 (by decide +kernel)
end FCBulk.Priority0413

namespace FCBulk.Priority0437
open ThreeProblems.FCBulk
def generators : List Nat := smallEightRow 437
theorem positive : ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension (ThreeProblems.FCDual.maskFamily 8 generators) :=
  ConePriority.checked 437 (by decide +kernel)
end FCBulk.Priority0437

namespace FCBulk.Priority0447
open ThreeProblems.FCBulk
def generators : List Nat := smallEightRow 447
theorem positive : ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension (ThreeProblems.FCDual.maskFamily 8 generators) :=
  ConePriority.checked 447 (by decide +kernel)
end FCBulk.Priority0447

namespace FCBulk.Priority0449
open ThreeProblems.FCBulk
def generators : List Nat := smallEightRow 449
theorem positive : ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension (ThreeProblems.FCDual.maskFamily 8 generators) :=
  ConePriority.checked 449 (by decide +kernel)
end FCBulk.Priority0449

namespace FCBulk.Priority0465
open ThreeProblems.FCBulk
def generators : List Nat := smallEightRow 465
theorem positive : ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension (ThreeProblems.FCDual.maskFamily 8 generators) :=
  ConePriority.checked 465 (by decide +kernel)
end FCBulk.Priority0465

namespace ThreeProblems.FCBulk.PriorityPart17
def ids : List Nat := [354,372,389,390,413,437,447,449,465]
private theorem subset : ids.all (fun i => smallEightIDs.contains i) = true := by decide +kernel
theorem checked (i : Nat) (h : i ∈ ids) :
    ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension (ThreeProblems.FCDual.maskFamily 8 (smallEightRow i)) :=
  ConePriority.checked i (List.contains_iff_mem.mp (List.all_eq_true.mp subset i h))
#print axioms checked
end ThreeProblems.FCBulk.PriorityPart17
