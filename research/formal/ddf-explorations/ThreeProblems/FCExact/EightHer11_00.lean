import FCExact.EightHer11Data

namespace ThreeProblems.FCExact.Hereditary.L11

open ThreeProblems.FCExact ThreeProblems.FCNineCover ThreeProblems.FCExact.Catalogue

set_option maxRecDepth 131072

set_option maxHeartbeats 0

theorem part0 : Checked 8 inv.value (tableAllows codes) target Eight.blocks (Eight.keep10.toList.drop 0 |>.take 1) :=
  checked_of_layer (ws:=[(1821252086461621003986995537647048974977256411611380801173574134130222767379882967040,[130103989240064])]) (by decide +kernel)

theorem part1 : Checked 8 inv.value (tableAllows codes) target Eight.blocks (Eight.keep10.toList.drop 1 |>.take 1) :=
  checked_of_layer (ws:=[(444641622671294190426512582433361566156556741116059765911517122590386417817354240,[130103989240064])]) (by decide +kernel)

theorem part2 : Checked 8 inv.value (tableAllows codes) target Eight.blocks (Eight.keep10.toList.drop 2 |>.take 1) :=
  checked_of_layer (ws:=[(27790101416955886901657036402085097884784796319753735369469820161899151113584640,[130103989240064])]) (by decide +kernel)

theorem part3 : Checked 8 inv.value (tableAllows codes) target Eight.blocks (Eight.keep10.toList.drop 3 |>.take 1) :=
  checked_of_layer (ws:=[(1884636756763832171761184856346550220967521683179225128077328012166561776,[130038777315584,130039532290304,130039563747584,130039564730624,130103201825024,130103956799744,130103988257024,130103989240064])]) (by decide +kernel)

end ThreeProblems.FCExact.Hereditary.L11
