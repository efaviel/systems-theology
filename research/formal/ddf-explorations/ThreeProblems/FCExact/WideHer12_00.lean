import FCExact.WideHer12Data

namespace ThreeProblems.FCExact.Weak.L12

open ThreeProblems.FCExact ThreeProblems.FCNineCover ThreeProblems.FCExact.Catalogue

set_option maxRecDepth 131072

set_option maxHeartbeats 0

theorem part0 : Checked 8 inv.value (tableAllows codes) target Eight.blocks (Weak.layer11.toList.drop 0 |>.take 1) :=
  checked_of_layer (ws:=[(0,[])]) (by decide +kernel)

theorem part1 : Checked 8 inv.value (tableAllows codes) target Eight.blocks (Weak.layer11.toList.drop 1 |>.take 1) :=
  checked_of_layer (ws:=[(235579383970895684355774711207263410280075572607212339911443484308930560,[])]) (by decide +kernel)

theorem part2 : Checked 8 inv.value (tableAllows codes) target Eight.blocks (Weak.layer11.toList.drop 2 |>.take 1) :=
  checked_of_layer (ws:=[(15,[129958530777344])]) (by decide +kernel)

theorem part3 : Checked 8 inv.value (tableAllows codes) target Eight.blocks (Weak.layer11.toList.drop 3 |>.take 1) :=
  checked_of_layer (ws:=[(27790527123140944143747598928546766752599414865828053500322279981858141513973760,[129885266772227,129885518430467,130039278665987,130103703175427])]) (by decide +kernel)

theorem part4 : Checked 8 inv.value (tableAllows codes) target Eight.blocks (Weak.layer11.toList.drop 4 |>.take 1) :=
  checked_of_layer (ws:=[(1766820104831717178943502833727831496196810259731196417549125097682370562,[130103468228866,130103470194946,130103971545346,130103973511426])]) (by decide +kernel)

theorem part5 : Checked 8 inv.value (tableAllows codes) target Eight.blocks (Weak.layer11.toList.drop 5 |>.take 1) :=
  checked_of_layer (ws:=[(1821252086461731025844347512711136023899138095785432997257640995797732371144334376960,[129958530777345,130030756692227,130031510683907,130103989240066])]) (by decide +kernel)

theorem part6 : Checked 8 inv.value (tableAllows codes) target Eight.blocks (Weak.layer11.toList.drop 6 |>.take 1) :=
  checked_of_layer (ws:=[(6811195864394821598256933592869503827890314283547500317799165823571837583360,[130103689412867,130095683535107,130095684518146,130103706124546])]) (by decide +kernel)

theorem part7 : Checked 8 inv.value (tableAllows codes) target Eight.blocks (Weak.layer11.toList.drop 7 |>.take 1) :=
  checked_of_layer (ws:=[(364250417292428156666750973699543043838938387079426787961286616864745908928121929728,[130030693777667,130030756692227,130031511666947])]) (by decide +kernel)

end ThreeProblems.FCExact.Weak.L12
