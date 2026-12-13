import FCExact.WideHer13Data

namespace ThreeProblems.FCExact.Weak.L13

open ThreeProblems.FCExact ThreeProblems.FCNineCover ThreeProblems.FCExact.Catalogue

set_option maxRecDepth 131072

set_option maxHeartbeats 0

theorem part0 : Checked 8 inv.value (tableAllows codes) target Eight.blocks (Weak.layer12.toList.drop 0 |>.take 1) :=
  checked_of_layer (ws:=[(0,[])]) (by decide +kernel)

theorem part1 : Checked 8 inv.value (tableAllows codes) target Eight.blocks (Weak.layer12.toList.drop 1 |>.take 1) :=
  checked_of_layer (ws:=[(27796912612390607573247580013950461835663311270176190880553378953805134162821120,[129958530777344,129970563186944,130099408273664])]) (by decide +kernel)

theorem part2 : Checked 8 inv.value (tableAllows codes) target Eight.blocks (Weak.layer12.toList.drop 2 |>.take 1) :=
  checked_of_layer (ws:=[(25274950000453724807500326644080903756534822896131786701034634608640,[130103989240064])]) (by decide +kernel)

theorem part3 : Checked 8 inv.value (tableAllows codes) target Eight.blocks (Weak.layer12.toList.drop 3 |>.take 1) :=
  checked_of_layer (ws:=[(429674150007713321727505552949375363861091989234240373917588788346880,[130094882357504,130094898086144])]) (by decide +kernel)

end ThreeProblems.FCExact.Weak.L13
