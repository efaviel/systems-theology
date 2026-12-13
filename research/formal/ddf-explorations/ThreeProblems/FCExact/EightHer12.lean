import FCExact.EightHer12_00

namespace ThreeProblems.FCExact.Hereditary.L12

open ThreeProblems.FCExact ThreeProblems.FCNineCover ThreeProblems.FCExact.Catalogue

set_option maxRecDepth 131072

set_option maxHeartbeats 0

private theorem checked : Checked 8 inv.value (tableAllows codes) target Eight.blocks Eight.keep11.toList := (part0.join (part1.join part2))

theorem next (base : Covers 8 11 Eight.keep11.toList) : Covers 8 12 Eight.keep12.toList := by
  have wide := advance inv _ base facts complete_blocks checked
  apply drop_positive (r:=_root_.FCBulk.Checked1283.generators) _ (by simpa [target] using wide)
  exact _root_.FCBulk.Checked1283.positive

#print axioms next

end ThreeProblems.FCExact.Hereditary.L12
