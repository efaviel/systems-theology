import FCExact.EightHer10Data

namespace ThreeProblems.FCExact.Hereditary.L10

open ThreeProblems.FCExact ThreeProblems.FCNineCover ThreeProblems.FCExact.Catalogue

set_option maxRecDepth 131072

set_option maxHeartbeats 0

theorem part20 : Checked 8 inv.value (tableAllows codes) target Eight.blocks (Eight.keep9.toList.drop 20 |>.take 1) :=
  checked_of_layer (ws:=[(16125669515552531345761647370677142222155155189558892256507613906405657714045747202,[])]) (by decide +kernel)

theorem part21 : Checked 8 inv.value (tableAllows codes) target Eight.blocks (Eight.keep9.toList.drop 21 |>.take 1) :=
  checked_of_layer (ws:=[(952274141998116332712096801310405447981724761129445742215225355763677965741719554,[])]) (by decide +kernel)

theorem part22 : Checked 8 inv.value (tableAllows codes) target Eight.blocks (Eight.keep9.toList.drop 22 |>.take 1) :=
  checked_of_layer (ws:=[(15177115194524663031082724093431867544132285088842923214850289383283190717306896386,[])]) (by decide +kernel)

theorem part23 : Checked 8 inv.value (tableAllows codes) target Eight.blocks (Eight.keep9.toList.drop 23 |>.take 1) :=
  checked_of_layer (ws:=[(1821252086463505640743759369818810159833602961832348322856753359258300095323616383263,[130103989240064,130103989240070])]) (by decide +kernel)

end ThreeProblems.FCExact.Hereditary.L10
