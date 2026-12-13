import FCExact.EightHer11_00

import FCExact.EightHer11_01

import FCExact.EightHer11_02

import FCExact.EightHer11_03

namespace ThreeProblems.FCExact.Hereditary.L11

open ThreeProblems.FCExact ThreeProblems.FCNineCover ThreeProblems.FCExact.Catalogue

set_option maxRecDepth 131072

set_option maxHeartbeats 0

private theorem checked : Checked 8 inv.value (tableAllows codes) target Eight.blocks Eight.keep10.toList := (((part0.join (part1.join part2)).join (part3.join (part4.join part5))).join ((part6.join (part7.join part8)).join ((part9.join part10).join (part11.join part12))))

theorem next (base : Covers 8 10 Eight.keep10.toList) : Covers 8 11 Eight.keep11.toList := by
  exact advance inv _ base facts complete_blocks checked

#print axioms next

end ThreeProblems.FCExact.Hereditary.L11
