import FCExact.EightHer10Data

namespace ThreeProblems.FCExact.Hereditary.L10

open ThreeProblems.FCExact ThreeProblems.FCNineCover ThreeProblems.FCExact.Catalogue

set_option maxRecDepth 131072

set_option maxHeartbeats 0

theorem part16 : Checked 8 inv.value (tableAllows codes) target Eight.blocks (Eight.keep9.toList.drop 16 |>.take 1) :=
  checked_of_layer (ws:=[(131174480753739680030354590089678163436711968270284675937031485841832182546432,[])]) (by decide +kernel)

theorem part17 : Checked 8 inv.value (tableAllows codes) target Eight.blocks (Eight.keep9.toList.drop 17 |>.take 1) :=
  checked_of_layer (ws:=[(476137975604483137991794563092920675708146660696820041140295134424204198759366656,[])]) (by decide +kernel)

theorem part18 : Checked 8 inv.value (tableAllows codes) target Eight.blocks (Eight.keep9.toList.drop 18 |>.take 1) :=
  checked_of_layer (ws:=[(503927313743102641431413959913565447425827325083425769076036937465007837307469824,[])]) (by decide +kernel)

theorem part19 : Checked 8 inv.value (tableAllows codes) target Eight.blocks (Eight.keep9.toList.drop 19 |>.take 1) :=
  checked_of_layer (ws:=[(94486344819024972745658606396617350577706308651518194621746957746993397912043523,[])]) (by decide +kernel)

end ThreeProblems.FCExact.Hereditary.L10
