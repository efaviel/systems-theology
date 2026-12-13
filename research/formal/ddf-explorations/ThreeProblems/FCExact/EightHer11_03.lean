import FCExact.EightHer11Data

namespace ThreeProblems.FCExact.Hereditary.L11

open ThreeProblems.FCExact ThreeProblems.FCNineCover ThreeProblems.FCExact.Catalogue

set_option maxRecDepth 131072

set_option maxHeartbeats 0

theorem part12 : Checked 8 inv.value (tableAllows codes) target Eight.blocks (Eight.keep10.toList.drop 12 |>.take 1) :=
  checked_of_layer (ws:=[(1766821789828383875858490000416274434923727362052722826334905171239309585,[130103736598786,130103737581826,130103988257026,130103989240066])]) (by decide +kernel)

end ThreeProblems.FCExact.Hereditary.L11
