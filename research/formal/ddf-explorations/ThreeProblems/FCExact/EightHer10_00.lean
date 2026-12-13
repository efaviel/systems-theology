import FCExact.EightHer10Data

namespace ThreeProblems.FCExact.Hereditary.L10

open ThreeProblems.FCExact ThreeProblems.FCNineCover ThreeProblems.FCExact.Catalogue

set_option maxRecDepth 131072

set_option maxHeartbeats 0

theorem part0 : Checked 8 inv.value (tableAllows codes) target Eight.blocks (Eight.keep9.toList.drop 0 |>.take 1) :=
  checked_of_layer (ws:=[(60708460778334228138308458664253270554359517888197934227365317055472646215585234944,[])]) (by decide +kernel)

theorem part1 : Checked 8 inv.value (tableAllows codes) target Eight.blocks (Eight.keep9.toList.drop 1 |>.take 1) :=
  checked_of_layer (ws:=[(1821252086463505640743759369818810159833602961832348322856753359258300095392049528816,[130038777315584,130039532290304,130039563747584,130039564730624,130103201825024,130103956799744,130103988257024,130103989240064,130103989240067])]) (by decide +kernel)

theorem part2 : Checked 8 inv.value (tableAllows codes) target Eight.blocks (Eight.keep9.toList.drop 2 |>.take 1) :=
  checked_of_layer (ws:=[(426087735702448939992220486599886859941654724004570857911858777903171895280,[130038777315585,130039532290305,130039563747585,130039564730626,130094629716228,130095636349188,130095683535108,130091390599429,130103989240067])]) (by decide +kernel)

theorem part3 : Checked 8 inv.value (tableAllows codes) target Eight.blocks (Eight.keep9.toList.drop 3 |>.take 1) :=
  checked_of_layer (ws:=[(28159182384792167947843367585497323762715706085387075043779621178272924676,[130031495938305,130031511666945])]) (by decide +kernel)

end ThreeProblems.FCExact.Hereditary.L10
