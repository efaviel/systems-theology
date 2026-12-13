import FCBulk.ConeDegreeFive

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace FCBulk.Priority0543
open ThreeProblems.FCBulk
def generators : List Nat := smallEightRow 543
theorem positive : ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension (ThreeProblems.FCDual.maskFamily 8 generators) :=
  ConeDegreeFive.checked 543 (by decide +kernel)
end FCBulk.Priority0543

namespace FCBulk.Priority0545
open ThreeProblems.FCBulk
def generators : List Nat := smallEightRow 545
theorem positive : ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension (ThreeProblems.FCDual.maskFamily 8 generators) :=
  ConeDegreeFive.checked 545 (by decide +kernel)
end FCBulk.Priority0545

namespace FCBulk.Priority0555
open ThreeProblems.FCBulk
def generators : List Nat := smallEightRow 555
theorem positive : ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension (ThreeProblems.FCDual.maskFamily 8 generators) :=
  ConeDegreeFive.checked 555 (by decide +kernel)
end FCBulk.Priority0555

namespace FCBulk.Priority0556
open ThreeProblems.FCBulk
def generators : List Nat := smallEightRow 556
theorem positive : ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension (ThreeProblems.FCDual.maskFamily 8 generators) :=
  ConeDegreeFive.checked 556 (by decide +kernel)
end FCBulk.Priority0556

namespace FCBulk.Priority0560
open ThreeProblems.FCBulk
def generators : List Nat := smallEightRow 560
theorem positive : ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension (ThreeProblems.FCDual.maskFamily 8 generators) :=
  ConeDegreeFive.checked 560 (by decide +kernel)
end FCBulk.Priority0560

namespace FCBulk.Priority0565
open ThreeProblems.FCBulk
def generators : List Nat := smallEightRow 565
theorem positive : ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension (ThreeProblems.FCDual.maskFamily 8 generators) :=
  ConeDegreeFive.checked 565 (by decide +kernel)
end FCBulk.Priority0565

namespace FCBulk.Priority0577
open ThreeProblems.FCBulk
def generators : List Nat := smallEightRow 577
theorem positive : ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension (ThreeProblems.FCDual.maskFamily 8 generators) :=
  ConeDegreeFive.checked 577 (by decide +kernel)
end FCBulk.Priority0577

namespace FCBulk.Priority0578
open ThreeProblems.FCBulk
def generators : List Nat := smallEightRow 578
theorem positive : ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension (ThreeProblems.FCDual.maskFamily 8 generators) :=
  ConeDegreeFive.checked 578 (by decide +kernel)
end FCBulk.Priority0578

namespace FCBulk.Priority0581
open ThreeProblems.FCBulk
def generators : List Nat := smallEightRow 581
theorem positive : ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension (ThreeProblems.FCDual.maskFamily 8 generators) :=
  ConeDegreeFive.checked 581 (by decide +kernel)
end FCBulk.Priority0581

namespace ThreeProblems.FCBulk.PriorityPart04
def ids : List Nat := [543,545,555,556,560,565,577,578,581]
private theorem subset : ids.all (fun i => degreeFiveEightIDs.contains i) = true := by decide +kernel
theorem checked (i : Nat) (h : i ∈ ids) :
    ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension (ThreeProblems.FCDual.maskFamily 8 (smallEightRow i)) :=
  ConeDegreeFive.checked i (List.contains_iff_mem.mp (List.all_eq_true.mp subset i h))
#print axioms checked
end ThreeProblems.FCBulk.PriorityPart04
