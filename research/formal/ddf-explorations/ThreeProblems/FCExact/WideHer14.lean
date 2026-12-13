import FCExact.WideHer14_00

namespace ThreeProblems.FCExact.Weak.L14

open ThreeProblems.FCExact ThreeProblems.FCNineCover ThreeProblems.FCExact.Catalogue

set_option maxRecDepth 131072

set_option maxHeartbeats 0

open ThreeProblems.FCExact.Hereditary

private theorem checked : Checked 8 inv.value (tableAllows codes) target Eight.blocks Weak.layer13.toList := part0

theorem next (base : Covers 8 13 Weak.layer13.toList) : Covers 8 14 Weak.layer14.toList := by
  exact advance inv _ base facts complete_blocks checked

#print axioms next

end ThreeProblems.FCExact.Weak.L14
