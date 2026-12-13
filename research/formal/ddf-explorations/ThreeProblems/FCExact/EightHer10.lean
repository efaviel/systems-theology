import FCExact.EightHer10_00

import FCExact.EightHer10_01

import FCExact.EightHer10_02

import FCExact.EightHer10_03

import FCExact.EightHer10_04

import FCExact.EightHer10_05

import FCExact.EightHer10Pack00




import FCExact.EightHer10Pack01



namespace ThreeProblems.FCExact.Hereditary.L10

open ThreeProblems.FCExact ThreeProblems.FCNineCover ThreeProblems.FCExact.Catalogue

set_option maxRecDepth 131072

set_option maxHeartbeats 0

private theorem checked : Checked 8 inv.value (tableAllows codes) target Eight.blocks Eight.keep9.toList := (((((part0.join (part1.join part2)).join (part3.join (part4.join part5))).join ((part6.join (part7.join part8)).join ((part9.join part10).join (part11.join part12)))).join (((part13.join (part14.join part15)).join (part16.join (part17.join part18))).join ((part19.join (part20.join part21)).join ((part22.join part23).join (part24.join part25))))).join ((((part26.join (part27.join part28)).join (part29.join (part30.join part31))).join ((part32.join (part33.join part34)).join ((part35.join part36).join (part37.join part38)))).join (((part39.join (part40.join part41)).join (part42.join (part43.join part44))).join ((part45.join (part46.join part47)).join ((part48.join part49).join (part50.join part51))))))

theorem next (base : Covers 8 9 Eight.keep9.toList) : Covers 8 10 Eight.keep10.toList := by
  have wide := advance inv _ base facts complete_blocks checked
  apply drop_positive (r:=_root_.FCBulk.Checked0344.generators) _ (by simpa [target] using wide)
  apply lift_positive _ _root_.FCBulk.Checked0344.positive
  decide +kernel

#print axioms next

end ThreeProblems.FCExact.Hereditary.L10
