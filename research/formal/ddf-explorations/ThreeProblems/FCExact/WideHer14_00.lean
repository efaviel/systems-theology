import FCExact.WideHer14Data

namespace ThreeProblems.FCExact.Weak.L14

open ThreeProblems.FCExact ThreeProblems.FCNineCover ThreeProblems.FCExact.Catalogue

set_option maxRecDepth 131072

set_option maxHeartbeats 0

theorem part0 : Checked 8 inv.value (tableAllows codes) target Eight.blocks (Weak.layer13.toList.drop 0 |>.take 1) :=
  checked_of_layer (ws:=[(0,[])]) (by decide +kernel)

end ThreeProblems.FCExact.Weak.L14
