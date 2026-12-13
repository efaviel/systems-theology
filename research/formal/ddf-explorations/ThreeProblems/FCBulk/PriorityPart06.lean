import FCBulk.ConeDegreeFive

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace FCBulk.Priority0623
open ThreeProblems.FCBulk
def generators : List Nat := smallEightRow 623
theorem positive : ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension (ThreeProblems.FCDual.maskFamily 8 generators) :=
  ConeDegreeFive.checked 623 (by decide +kernel)
end FCBulk.Priority0623

namespace FCBulk.Priority0624
open ThreeProblems.FCBulk
def generators : List Nat := smallEightRow 624
theorem positive : ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension (ThreeProblems.FCDual.maskFamily 8 generators) :=
  ConeDegreeFive.checked 624 (by decide +kernel)
end FCBulk.Priority0624

namespace FCBulk.Priority0648
open ThreeProblems.FCBulk
def generators : List Nat := smallEightRow 648
theorem positive : ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension (ThreeProblems.FCDual.maskFamily 8 generators) :=
  ConeDegreeFive.checked 648 (by decide +kernel)
end FCBulk.Priority0648

namespace FCBulk.Priority0652
open ThreeProblems.FCBulk
def generators : List Nat := smallEightRow 652
theorem positive : ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension (ThreeProblems.FCDual.maskFamily 8 generators) :=
  ConeDegreeFive.checked 652 (by decide +kernel)
end FCBulk.Priority0652

namespace FCBulk.Priority0658
open ThreeProblems.FCBulk
def generators : List Nat := smallEightRow 658
theorem positive : ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension (ThreeProblems.FCDual.maskFamily 8 generators) :=
  ConeDegreeFive.checked 658 (by decide +kernel)
end FCBulk.Priority0658

namespace FCBulk.Priority0659
open ThreeProblems.FCBulk
def generators : List Nat := smallEightRow 659
theorem positive : ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension (ThreeProblems.FCDual.maskFamily 8 generators) :=
  ConeDegreeFive.checked 659 (by decide +kernel)
end FCBulk.Priority0659

namespace FCBulk.Priority0666
open ThreeProblems.FCBulk
def generators : List Nat := smallEightRow 666
theorem positive : ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension (ThreeProblems.FCDual.maskFamily 8 generators) :=
  ConeDegreeFive.checked 666 (by decide +kernel)
end FCBulk.Priority0666

namespace FCBulk.Priority0709
open ThreeProblems.FCBulk
def generators : List Nat := smallEightRow 709
theorem positive : ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension (ThreeProblems.FCDual.maskFamily 8 generators) :=
  ConeDegreeFive.checked 709 (by decide +kernel)
end FCBulk.Priority0709

namespace FCBulk.Priority0711
open ThreeProblems.FCBulk
def generators : List Nat := smallEightRow 711
theorem positive : ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension (ThreeProblems.FCDual.maskFamily 8 generators) :=
  ConeDegreeFive.checked 711 (by decide +kernel)
end FCBulk.Priority0711

namespace ThreeProblems.FCBulk.PriorityPart06
def ids : List Nat := [623,624,648,652,658,659,666,709,711]
private theorem subset : ids.all (fun i => degreeFiveEightIDs.contains i) = true := by decide +kernel
theorem checked (i : Nat) (h : i ∈ ids) :
    ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension (ThreeProblems.FCDual.maskFamily 8 (smallEightRow i)) :=
  ConeDegreeFive.checked i (List.contains_iff_mem.mp (List.all_eq_true.mp subset i h))
#print axioms checked
end ThreeProblems.FCBulk.PriorityPart06
