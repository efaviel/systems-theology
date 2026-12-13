import FCExact.EightHer10Data

namespace ThreeProblems.FCExact.Hereditary.L10

open ThreeProblems.FCExact ThreeProblems.FCNineCover ThreeProblems.FCExact.Catalogue

set_option maxRecDepth 131072

set_option maxHeartbeats 0

theorem part12 : Checked 8 inv.value (tableAllows codes) target Eight.blocks (Eight.keep9.toList.drop 12 |>.take 1) :=
  checked_of_layer (ws:=[(27790101416981161851657490126892598211428877223510270192365951948600185748193280,[130099412205826,130103989240069])]) (by decide +kernel)

theorem part13 : Checked 8 inv.value (tableAllows codes) target Eight.blocks (Eight.keep9.toList.drop 13 |>.take 1) :=
  checked_of_layer (ws:=[(6495662150116607275527583947528792265429449484305869182165901094420480,[130103973511428,130103989240069])]) (by decide +kernel)

theorem part14 : Checked 8 inv.value (tableAllows codes) target Eight.blocks (Eight.keep9.toList.drop 14 |>.take 1) :=
  checked_of_layer (ws:=[(231642491796260500995627457714828892988615084788330058490153397262099391971330,[])]) (by decide +kernel)

theorem part15 : Checked 8 inv.value (tableAllows codes) target Eight.blocks (Eight.keep9.toList.drop 15 |>.take 1) :=
  checked_of_layer (ws:=[(452416779177668254089732601533347600728082748791907347186045841957011324928,[130103468228868,130103971545348])]) (by decide +kernel)

end ThreeProblems.FCExact.Hereditary.L10
