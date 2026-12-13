import FCExact.EightHer10Data

namespace ThreeProblems.FCExact.Hereditary.L10

open ThreeProblems.FCExact ThreeProblems.FCNineCover ThreeProblems.FCExact.Catalogue

set_option maxRecDepth 131072

set_option maxHeartbeats 0

theorem part4 : Checked 8 inv.value (tableAllows codes) target Eight.blocks (Eight.keep9.toList.drop 4 |>.take 1) :=
  checked_of_layer (ws:=[(7114265964397126170053936627918126465451393966445222407905166734685188498791596032,[130099946979585,130103737581828])]) (by decide +kernel)

theorem part5 : Checked 8 inv.value (tableAllows codes) target Eight.blocks (Eight.keep9.toList.drop 5 |>.take 1) :=
  checked_of_layer (ws:=[(30764782918267195878176991034645697047050536846330359999350370623147762253892,[])]) (by decide +kernel)

theorem part6 : Checked 8 inv.value (tableAllows codes) target Eight.blocks (Eight.keep9.toList.drop 6 |>.take 1) :=
  checked_of_layer (ws:=[(115792096112102595546984132648776755043275806443112391787303566689333743190084,[130030756692225,130030756692226])]) (by decide +kernel)

theorem part7 : Checked 8 inv.value (tableAllows codes) target Eight.blocks (Eight.keep9.toList.drop 7 |>.take 1) :=
  checked_of_layer (ws:=[(27790101417360286101664295999005103111090090779858292535807928749115842739830784,[130099458408705,130103988257028])]) (by decide +kernel)

end ThreeProblems.FCExact.Hereditary.L10
