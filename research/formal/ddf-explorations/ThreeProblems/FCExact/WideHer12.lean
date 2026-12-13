import FCExact.WideHer12_00

import FCExact.WideHer12_01

namespace ThreeProblems.FCExact.Weak.L12

open ThreeProblems.FCExact ThreeProblems.FCNineCover ThreeProblems.FCExact.Catalogue

set_option maxRecDepth 131072

set_option maxHeartbeats 0

open ThreeProblems.FCExact.Hereditary

private theorem checked : Checked 8 inv.value (tableAllows codes) target Eight.blocks Weak.layer11.toList := (((part0.join part1).join (part2.join (part3.join part4))).join ((part5.join (part6.join part7)).join (part8.join (part9.join part10))))

theorem next (base : Covers 8 11 Weak.layer11.toList) : Covers 8 12 Weak.layer12.toList := by
  have wide := advance inv _ base facts complete_blocks checked
  apply drop_positive (r:=_root_.FCBulk.Checked1283.generators) _ (by simpa [target] using wide)
  exact _root_.FCBulk.Checked1283.positive

#print axioms next

end ThreeProblems.FCExact.Weak.L12
