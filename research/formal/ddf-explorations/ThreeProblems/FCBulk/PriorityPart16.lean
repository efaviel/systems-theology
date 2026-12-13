import FCBulk.ConeDegreeFive

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace FCBulk.Priority1402
open ThreeProblems.FCBulk
def generators : List Nat := smallEightRow 1402
theorem positive : ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension (ThreeProblems.FCDual.maskFamily 8 generators) :=
  ConeDegreeFive.checked 1402 (by decide +kernel)
end FCBulk.Priority1402

namespace FCBulk.Priority1467
open ThreeProblems.FCBulk
def generators : List Nat := smallEightRow 1467
theorem positive : ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension (ThreeProblems.FCDual.maskFamily 8 generators) :=
  ConeDegreeFive.checked 1467 (by decide +kernel)
end FCBulk.Priority1467

namespace FCBulk.Priority1471
open ThreeProblems.FCBulk
def generators : List Nat := smallEightRow 1471
theorem positive : ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension (ThreeProblems.FCDual.maskFamily 8 generators) :=
  ConeDegreeFive.checked 1471 (by decide +kernel)
end FCBulk.Priority1471

namespace FCBulk.Priority1477
open ThreeProblems.FCBulk
def generators : List Nat := smallEightRow 1477
theorem positive : ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension (ThreeProblems.FCDual.maskFamily 8 generators) :=
  ConeDegreeFive.checked 1477 (by decide +kernel)
end FCBulk.Priority1477

namespace FCBulk.Priority1612
open ThreeProblems.FCBulk
def generators : List Nat := smallEightRow 1612
theorem positive : ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension (ThreeProblems.FCDual.maskFamily 8 generators) :=
  ConeDegreeFive.checked 1612 (by decide +kernel)
end FCBulk.Priority1612

namespace FCBulk.Priority1964
open ThreeProblems.FCBulk
def generators : List Nat := smallEightRow 1964
theorem positive : ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension (ThreeProblems.FCDual.maskFamily 8 generators) :=
  ConeDegreeFive.checked 1964 (by decide +kernel)
end FCBulk.Priority1964

namespace FCBulk.Priority1965
open ThreeProblems.FCBulk
def generators : List Nat := smallEightRow 1965
theorem positive : ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension (ThreeProblems.FCDual.maskFamily 8 generators) :=
  ConeDegreeFive.checked 1965 (by decide +kernel)
end FCBulk.Priority1965

namespace FCBulk.Priority2029
open ThreeProblems.FCBulk
def generators : List Nat := smallEightRow 2029
theorem positive : ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension (ThreeProblems.FCDual.maskFamily 8 generators) :=
  ConeDegreeFive.checked 2029 (by decide +kernel)
end FCBulk.Priority2029

namespace FCBulk.Priority2689
open ThreeProblems.FCBulk
def generators : List Nat := smallEightRow 2689
theorem positive : ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension (ThreeProblems.FCDual.maskFamily 8 generators) :=
  ConeDegreeFive.checked 2689 (by decide +kernel)
end FCBulk.Priority2689

namespace ThreeProblems.FCBulk.PriorityPart16
def ids : List Nat := [1402,1467,1471,1477,1612,1964,1965,2029,2689]
private theorem subset : ids.all (fun i => degreeFiveEightIDs.contains i) = true := by decide +kernel
theorem checked (i : Nat) (h : i ∈ ids) :
    ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension (ThreeProblems.FCDual.maskFamily 8 (smallEightRow i)) :=
  ConeDegreeFive.checked i (List.contains_iff_mem.mp (List.all_eq_true.mp subset i h))
#print axioms checked
end ThreeProblems.FCBulk.PriorityPart16
