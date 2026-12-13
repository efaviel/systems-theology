import FCExact.EightHer10Data

namespace ThreeProblems.FCExact.Hereditary.L10

open ThreeProblems.FCExact ThreeProblems.FCNineCover ThreeProblems.FCExact.Catalogue

set_option maxRecDepth 131072

set_option maxHeartbeats 0

theorem part8 : Checked 8 inv.value (tableAllows codes) target Eight.blocks (Eight.keep9.toList.drop 8 |>.take 1) :=
  checked_of_layer (ws:=[(7114265962747177434024317472484505142125792569218629169245683698841647551537479680,[130099459391744,130103989240068])]) (by decide +kernel)

theorem part9 : Checked 8 inv.value (tableAllows codes) target Eight.blocks (Eight.keep9.toList.drop 9 |>.take 1) :=
  checked_of_layer (ws:=[(27790101423426274101773189952805181505669507681426650030879557557364017573396480,[130099459391746,130103989240068])]) (by decide +kernel)

theorem part10 : Checked 8 inv.value (tableAllows codes) target Eight.blocks (Eight.keep9.toList.drop 10 |>.take 1) :=
  checked_of_layer (ws:=[(444641622671698589626519842030281571382862035576164323077855231177602971971092480,[130099459391745,130103973511429])]) (by decide +kernel)

theorem part11 : Checked 8 inv.value (tableAllows codes) target Eight.blocks (Eight.keep9.toList.drop 11 |>.take 1) :=
  checked_of_layer (ws:=[(444641622671319465376513036158169066483200822019816300734413254377087452451962880,[130099412205824,130103989240069])]) (by decide +kernel)

end ThreeProblems.FCExact.Hereditary.L10
