import FCExact.EightHer11Data

namespace ThreeProblems.FCExact.Hereditary.L11

open ThreeProblems.FCExact ThreeProblems.FCNineCover ThreeProblems.FCExact.Catalogue

set_option maxRecDepth 131072

set_option maxHeartbeats 0

theorem part8 : Checked 8 inv.value (tableAllows codes) target Eight.blocks (Eight.keep10.toList.drop 8 |>.take 1) :=
  checked_of_layer (ws:=[(1821252086461725419860437412074973720326688438640979797833922633767442081662378180608,[130031511666945,130103989240066])]) (by decide +kernel)

theorem part9 : Checked 8 inv.value (tableAllows codes) target Eight.blocks (Eight.keep10.toList.drop 9 |>.take 1) :=
  checked_of_layer (ws:=[(1736881443406975519902402936590340291218393459759463119852150139130637203800064,[130103989240065,130103989240066])]) (by decide +kernel)

theorem part10 : Checked 8 inv.value (tableAllows codes) target Eight.blocks (Eight.keep10.toList.drop 10 |>.take 1) :=
  checked_of_layer (ws:=[(6784797575981584374438023862874480520121227938857036059473346824903919140864,[130099961725186,130103989240066])]) (by decide +kernel)

theorem part11 : Checked 8 inv.value (tableAllows codes) target Eight.blocks (Eight.keep10.toList.drop 11 |>.take 1) :=
  checked_of_layer (ws:=[(424149005497694136758626289544456647770467466493429331533883895566015922176,[130099962708226,130103989240066])]) (by decide +kernel)

end ThreeProblems.FCExact.Hereditary.L11
