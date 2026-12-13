import FCBulk.ConePriority

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace FCBulk.Priority0474
open ThreeProblems.FCBulk
def generators : List Nat := smallEightRow 474
theorem positive : ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension (ThreeProblems.FCDual.maskFamily 8 generators) :=
  ConePriority.checked 474 (by decide +kernel)
end FCBulk.Priority0474

namespace FCBulk.Priority0481
open ThreeProblems.FCBulk
def generators : List Nat := smallEightRow 481
theorem positive : ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension (ThreeProblems.FCDual.maskFamily 8 generators) :=
  ConePriority.checked 481 (by decide +kernel)
end FCBulk.Priority0481

namespace FCBulk.Priority0487
open ThreeProblems.FCBulk
def generators : List Nat := smallEightRow 487
theorem positive : ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension (ThreeProblems.FCDual.maskFamily 8 generators) :=
  ConePriority.checked 487 (by decide +kernel)
end FCBulk.Priority0487

namespace FCBulk.Priority0497
open ThreeProblems.FCBulk
def generators : List Nat := smallEightRow 497
theorem positive : ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension (ThreeProblems.FCDual.maskFamily 8 generators) :=
  ConePriority.checked 497 (by decide +kernel)
end FCBulk.Priority0497

namespace FCBulk.Priority0502
open ThreeProblems.FCBulk
def generators : List Nat := smallEightRow 502
theorem positive : ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension (ThreeProblems.FCDual.maskFamily 8 generators) :=
  ConePriority.checked 502 (by decide +kernel)
end FCBulk.Priority0502

namespace FCBulk.Priority0511
open ThreeProblems.FCBulk
def generators : List Nat := smallEightRow 511
theorem positive : ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension (ThreeProblems.FCDual.maskFamily 8 generators) :=
  ConePriority.checked 511 (by decide +kernel)
end FCBulk.Priority0511

namespace FCBulk.Priority0521
open ThreeProblems.FCBulk
def generators : List Nat := smallEightRow 521
theorem positive : ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension (ThreeProblems.FCDual.maskFamily 8 generators) :=
  ConePriority.checked 521 (by decide +kernel)
end FCBulk.Priority0521

namespace FCBulk.Priority0524
open ThreeProblems.FCBulk
def generators : List Nat := smallEightRow 524
theorem positive : ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension (ThreeProblems.FCDual.maskFamily 8 generators) :=
  ConePriority.checked 524 (by decide +kernel)
end FCBulk.Priority0524

namespace FCBulk.Priority0527
open ThreeProblems.FCBulk
def generators : List Nat := smallEightRow 527
theorem positive : ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension (ThreeProblems.FCDual.maskFamily 8 generators) :=
  ConePriority.checked 527 (by decide +kernel)
end FCBulk.Priority0527

namespace ThreeProblems.FCBulk.PriorityPart18
def ids : List Nat := [474,481,487,497,502,511,521,524,527]
private theorem subset : ids.all (fun i => smallEightIDs.contains i) = true := by decide +kernel
theorem checked (i : Nat) (h : i ∈ ids) :
    ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension (ThreeProblems.FCDual.maskFamily 8 (smallEightRow i)) :=
  ConePriority.checked i (List.contains_iff_mem.mp (List.all_eq_true.mp subset i h))
#print axioms checked
end ThreeProblems.FCBulk.PriorityPart18
