import FCExact.EightHer12Data

namespace ThreeProblems.FCExact.Hereditary.L12

open ThreeProblems.FCExact ThreeProblems.FCNineCover ThreeProblems.FCExact.Catalogue

set_option maxRecDepth 131072

set_option maxHeartbeats 0

theorem part0 : Checked 8 inv.value (tableAllows codes) target Eight.blocks (Eight.keep11.toList.drop 0 |>.take 1) :=
  checked_of_layer (ws:=[(0,[])]) (by decide +kernel)

theorem part1 : Checked 8 inv.value (tableAllows codes) target Eight.blocks (Eight.keep11.toList.drop 1 |>.take 1) :=
  checked_of_layer (ws:=[(1736881338590072871354109244899319009771946854492450248067221904159938506129408,[130103989240064])]) (by decide +kernel)

theorem part2 : Checked 8 inv.value (tableAllows codes) target Eight.blocks (Eight.keep11.toList.drop 2 |>.take 1) :=
  checked_of_layer (ws:=[(104415873441874427924745349432027029598996660348499637219314282495213568,[130103989240064])]) (by decide +kernel)

end ThreeProblems.FCExact.Hereditary.L12
