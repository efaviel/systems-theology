import FCExact.WideHer11Data

namespace ThreeProblems.FCExact.Weak.L11

open ThreeProblems.FCExact ThreeProblems.FCNineCover ThreeProblems.FCExact.Catalogue

set_option maxRecDepth 131072

set_option maxHeartbeats 0

theorem part32 : Checked 8 inv.value (tableAllows codes) target Eight.blocks (Weak.layer10.toList.drop 32 |>.take 1) :=
  checked_of_layer (ws:=[(425706614731392098275848189174420763993909935410120086700193876579188736002,[130103956799750,130103988257032,130099962708232,130099962708234,130103988257034])]) (by decide +kernel)

theorem part33 : Checked 8 inv.value (tableAllows codes) target Eight.blocks (Weak.layer10.toList.drop 33 |>.take 1) :=
  checked_of_layer (ws:=[(1821252086461731430243547519970732943904364401079893101814807333906319587698488115202,[130103973511429,130103989240069,130103989240071,130031511666953,130103989240074])]) (by decide +kernel)

theorem part34 : Checked 8 inv.value (tableAllows codes) target Eight.blocks (Weak.layer10.toList.drop 34 |>.take 1) :=
  checked_of_layer (ws:=[(1736881448985999483335888459099245725788518282285249693791639856939015549747202,[130099412205830,130099459391750,130103470194952,130103989240073,130103989240074])]) (by decide +kernel)

theorem part35 : Checked 8 inv.value (tableAllows codes) target Eight.blocks (Weak.layer10.toList.drop 35 |>.take 1) :=
  checked_of_layer (ws:=[(424149408211897477321308222382994510126200653948274143233685332051194019842,[130099412205832,130099459391752,130099962708234,130103989240074])]) (by decide +kernel)

theorem part36 : Checked 8 inv.value (tableAllows codes) target Eight.blocks (Weak.layer10.toList.drop 36 |>.take 1) :=
  checked_of_layer (ws:=[(1766845379781717632668310334054475577100566794554092549335826136898277663,[130103989240065,130103989240068,130103736598794,130103737581834,130103988257034,130103989240074])]) (by decide +kernel)

end ThreeProblems.FCExact.Weak.L11
