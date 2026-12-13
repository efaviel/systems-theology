import FCSearch.Compact
import FCBulk.SevenAll
import FCBulk.ConeDegreeFive

namespace ThreeProblems.FCSearch

/-- Every degree-five augmentation of any of the fourteen fifteen-block
deletion representatives is Frankl-complete. -/
theorem certified_five : ExcludesRoots 5 Five.bases :=
  five_from_priority FCBulk.seven_checked FCBulk.ConeDegreeFive.checked

#print axioms certified_five
end ThreeProblems.FCSearch
