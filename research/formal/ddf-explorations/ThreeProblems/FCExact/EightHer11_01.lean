import FCExact.EightHer11Data

namespace ThreeProblems.FCExact.Hereditary.L11

open ThreeProblems.FCExact ThreeProblems.FCNineCover ThreeProblems.FCExact.Catalogue

set_option maxRecDepth 131072

set_option maxHeartbeats 0

theorem part4 : Checked 8 inv.value (tableAllows codes) target Eight.blocks (Eight.keep10.toList.drop 4 |>.take 1) :=
  checked_of_layer (ws:=[(6470387200116153550720083620884711361672914661409737395464866459811840,[130099459391744])]) (by decide +kernel)

theorem part5 : Checked 8 inv.value (tableAllows codes) target Eight.blocks (Eight.keep10.toList.drop 5 |>.take 1) :=
  checked_of_layer (ws:=[(25274950000453724807500326644080903756534822896131786701034634608640,[130099412205824])]) (by decide +kernel)

theorem part6 : Checked 8 inv.value (tableAllows codes) target Eight.blocks (Eight.keep10.toList.drop 6 |>.take 1) :=
  checked_of_layer (ws:=[(1884636756763832171761184856346550220967521683179225128077327943733416223,[130103989240064])]) (by decide +kernel)

theorem part7 : Checked 8 inv.value (tableAllows codes) target Eight.blocks (Eight.keep10.toList.drop 7 |>.take 1) :=
  checked_of_layer (ws:=[(113829992285190303851265249077952405926937717089572062876119735896058739315951271936,[130039564730625,130103989240065])]) (by decide +kernel)

end ThreeProblems.FCExact.Hereditary.L11
