import FCBulk.ConePriority

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace FCBulk.Priority0638
open ThreeProblems.FCBulk
def generators : List Nat := smallEightRow 638
theorem positive : ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension (ThreeProblems.FCDual.maskFamily 8 generators) :=
  ConePriority.checked 638 (by decide +kernel)
end FCBulk.Priority0638

namespace FCBulk.Priority0643
open ThreeProblems.FCBulk
def generators : List Nat := smallEightRow 643
theorem positive : ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension (ThreeProblems.FCDual.maskFamily 8 generators) :=
  ConePriority.checked 643 (by decide +kernel)
end FCBulk.Priority0643

namespace FCBulk.Priority0646
open ThreeProblems.FCBulk
def generators : List Nat := smallEightRow 646
theorem positive : ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension (ThreeProblems.FCDual.maskFamily 8 generators) :=
  ConePriority.checked 646 (by decide +kernel)
end FCBulk.Priority0646

namespace FCBulk.Priority0650
open ThreeProblems.FCBulk
def generators : List Nat := smallEightRow 650
theorem positive : ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension (ThreeProblems.FCDual.maskFamily 8 generators) :=
  ConePriority.checked 650 (by decide +kernel)
end FCBulk.Priority0650

namespace FCBulk.Priority0653
open ThreeProblems.FCBulk
def generators : List Nat := smallEightRow 653
theorem positive : ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension (ThreeProblems.FCDual.maskFamily 8 generators) :=
  ConePriority.checked 653 (by decide +kernel)
end FCBulk.Priority0653

namespace FCBulk.Priority0677
open ThreeProblems.FCBulk
def generators : List Nat := smallEightRow 677
theorem positive : ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension (ThreeProblems.FCDual.maskFamily 8 generators) :=
  ConePriority.checked 677 (by decide +kernel)
end FCBulk.Priority0677

namespace FCBulk.Priority0684
open ThreeProblems.FCBulk
def generators : List Nat := smallEightRow 684
theorem positive : ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension (ThreeProblems.FCDual.maskFamily 8 generators) :=
  ConePriority.checked 684 (by decide +kernel)
end FCBulk.Priority0684

namespace FCBulk.Priority0707
open ThreeProblems.FCBulk
def generators : List Nat := smallEightRow 707
theorem positive : ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension (ThreeProblems.FCDual.maskFamily 8 generators) :=
  ConePriority.checked 707 (by decide +kernel)
end FCBulk.Priority0707

namespace FCBulk.Priority0710
open ThreeProblems.FCBulk
def generators : List Nat := smallEightRow 710
theorem positive : ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension (ThreeProblems.FCDual.maskFamily 8 generators) :=
  ConePriority.checked 710 (by decide +kernel)
end FCBulk.Priority0710

namespace ThreeProblems.FCBulk.PriorityPart20
def ids : List Nat := [638,643,646,650,653,677,684,707,710]
private theorem subset : ids.all (fun i => smallEightIDs.contains i) = true := by decide +kernel
theorem checked (i : Nat) (h : i ∈ ids) :
    ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension (ThreeProblems.FCDual.maskFamily 8 (smallEightRow i)) :=
  ConePriority.checked i (List.contains_iff_mem.mp (List.all_eq_true.mp subset i h))
#print axioms checked
end ThreeProblems.FCBulk.PriorityPart20
