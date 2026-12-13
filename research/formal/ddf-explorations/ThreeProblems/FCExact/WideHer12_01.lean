import FCExact.WideHer12Data

namespace ThreeProblems.FCExact.Weak.L12

open ThreeProblems.FCExact ThreeProblems.FCNineCover ThreeProblems.FCExact.Catalogue

set_option maxRecDepth 131072

set_option maxHeartbeats 0

theorem part8 : Checked 8 inv.value (tableAllows codes) target Eight.blocks (Weak.layer11.toList.drop 8 |>.take 1) :=
  checked_of_layer (ws:=[(1357042501619151031290105729414048524912658260527047149876094918044877324288,[130103706124547,130095432859906,130095684518146])]) (by decide +kernel)

theorem part9 : Checked 8 inv.value (tableAllows codes) target Eight.blocks (Weak.layer11.toList.drop 9 |>.take 1) :=
  checked_of_layer (ws:=[(1736881345459804281477431647577907791633136495518615111235841529501152192757760,[130103956799747,130103988257027,130103989240067,130103989240068])]) (by decide +kernel)

theorem part10 : Checked 8 inv.value (tableAllows codes) target Eight.blocks (Weak.layer11.toList.drop 10 |>.take 1) :=
  checked_of_layer (ws:=[(104818587645214990606678187969889385332184115193311337020750767673311234,[130103973511426,130103989240066,130103989240068])]) (by decide +kernel)

end ThreeProblems.FCExact.Weak.L12
