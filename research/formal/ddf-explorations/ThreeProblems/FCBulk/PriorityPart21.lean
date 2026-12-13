import FCBulk.ConePriority

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace FCBulk.Priority0759
open ThreeProblems.FCBulk
def generators : List Nat := smallEightRow 759
theorem positive : ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension (ThreeProblems.FCDual.maskFamily 8 generators) :=
  ConePriority.checked 759 (by decide +kernel)
end FCBulk.Priority0759

namespace FCBulk.Priority0771
open ThreeProblems.FCBulk
def generators : List Nat := smallEightRow 771
theorem positive : ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension (ThreeProblems.FCDual.maskFamily 8 generators) :=
  ConePriority.checked 771 (by decide +kernel)
end FCBulk.Priority0771

namespace FCBulk.Priority0780
open ThreeProblems.FCBulk
def generators : List Nat := smallEightRow 780
theorem positive : ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension (ThreeProblems.FCDual.maskFamily 8 generators) :=
  ConePriority.checked 780 (by decide +kernel)
end FCBulk.Priority0780

namespace FCBulk.Priority0781
open ThreeProblems.FCBulk
def generators : List Nat := smallEightRow 781
theorem positive : ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension (ThreeProblems.FCDual.maskFamily 8 generators) :=
  ConePriority.checked 781 (by decide +kernel)
end FCBulk.Priority0781

namespace FCBulk.Priority0799
open ThreeProblems.FCBulk
def generators : List Nat := smallEightRow 799
theorem positive : ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension (ThreeProblems.FCDual.maskFamily 8 generators) :=
  ConePriority.checked 799 (by decide +kernel)
end FCBulk.Priority0799

namespace FCBulk.Priority0833
open ThreeProblems.FCBulk
def generators : List Nat := smallEightRow 833
theorem positive : ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension (ThreeProblems.FCDual.maskFamily 8 generators) :=
  ConePriority.checked 833 (by decide +kernel)
end FCBulk.Priority0833

namespace FCBulk.Priority0838
open ThreeProblems.FCBulk
def generators : List Nat := smallEightRow 838
theorem positive : ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension (ThreeProblems.FCDual.maskFamily 8 generators) :=
  ConePriority.checked 838 (by decide +kernel)
end FCBulk.Priority0838

namespace FCBulk.Priority0847
open ThreeProblems.FCBulk
def generators : List Nat := smallEightRow 847
theorem positive : ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension (ThreeProblems.FCDual.maskFamily 8 generators) :=
  ConePriority.checked 847 (by decide +kernel)
end FCBulk.Priority0847

namespace FCBulk.Priority0850
open ThreeProblems.FCBulk
def generators : List Nat := smallEightRow 850
theorem positive : ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension (ThreeProblems.FCDual.maskFamily 8 generators) :=
  ConePriority.checked 850 (by decide +kernel)
end FCBulk.Priority0850

namespace ThreeProblems.FCBulk.PriorityPart21
def ids : List Nat := [759,771,780,781,799,833,838,847,850]
private theorem subset : ids.all (fun i => smallEightIDs.contains i) = true := by decide +kernel
theorem checked (i : Nat) (h : i ∈ ids) :
    ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension (ThreeProblems.FCDual.maskFamily 8 (smallEightRow i)) :=
  ConePriority.checked i (List.contains_iff_mem.mp (List.all_eq_true.mp subset i h))
#print axioms checked
end ThreeProblems.FCBulk.PriorityPart21
