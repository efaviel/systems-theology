import FCExact.BulkSmall
import FCExact.EightData8

namespace ThreeProblems.FCExact.Eight.S8
open ThreeProblems.FCExact ThreeProblems.FCExact.SmallCoverage ThreeProblems.FCSeedEight
set_option maxRecDepth 131072
set_option maxHeartbeats 0


private def p4_33v0 : BulkBits.Packet := ⟨#[0x3a133a,0xc20661,0x21105d9,0x1810661,0x1140661,0x212078d,0x122074d,0x98074d,0x540205],[0x1c1,0xc1,0xff,0x142,0x13f,0xff,0x1ff,0x137,0x1ff,0x1ff,0xff,0xff,0xff,0xff,0x59,0xd,0xff,0xc1,0xd,0x1,0x3f,0x1,0x1,0x1,0x3f,0x0,0x0,0x0]⟩

private theorem p4_33v0_ok : p4_33v0.check ((Seven.keep4[33]?).getD []) (SmallPackets.proposed 8 Eight.codes8) := by decide +kernel

private theorem p4_33v0_refs : p4_33v0.items.toList.all (fun e => SmallPackets.permitted 8 Eight.codes8 (BulkBits.ref e)) := by decide +kernel

private def p4_33 : Array (SmallPackets.Checked 8 Eight.codes8 ((Seven.keep4[33]?).getD [])) := #[⟨p4_33v0,p4_33v0_ok,p4_33v0_refs⟩]

private def t4_33c0 : Array Cell := #[⟨0,34359737344,words58 25 0xde200000000000378400000000000de000000000000377c00000000000dde000000000003b7400000000000edc000000000003b6c00000000000eda000000000003b6400000000000ed8000000000003b5c00000000000ed6000000000003b5400000000000ed400000000000374c00000000000dd200000000000374400000000000dd000000000000373c00000000000dce00000000000373400000000000dcc00000000000372c00000000000dca⟩,⟨3,12,[1218,1219]⟩,⟨4,160,[453,455]⟩,⟨5,8,[2755]⟩,⟨6,8,[3011]⟩,⟨8,832,[198,200,201]⟩,⟨17,608,[965,966,521]⟩,⟨18,896,[711,712,1289]⟩,⟨20,320,[2054,1032]⟩,⟨24,128,[1799]⟩,⟨26,32,[5]⟩,⟨32,640,[455,457]⟩,⟨33,64,[2758]⟩,⟨34,256,[1544]⟩,⟨48,64,[966]⟩,⟨64,768,[200,201]⟩,⟨66,128,[263]⟩,⟨128,512,[457]⟩,⟨129,256,[776]⟩,⟨256,512,[201]⟩]

private theorem t4_33c0_ok : t4_33c0.toList.all (genericCheckCell (SmallPackets.accepts 8 4 Eight.codes8 ((Seven.keep4[33]?).getD []) p4_33)) := by decide +kernel

private def t4_33 : Table := ⟨t4_33c0,#[1,0,0,2,3,4,5,16,6,17,18,19,20,0,0,0,0,7,8,0,9,0,0,0,10,0,11,0,0,0,0,0,12,13,14,0,0,0,0,0,0,0,0,0,0,0,0,0,15,0,0,0,0,0,0,0,0,0,0,0,0],5⟩

private theorem checks4_33 : t4_33.cells.toList.all (genericCheckCell (SmallPackets.accepts 8 4 Eight.codes8 ((Seven.keep4[33]?).getD []) p4_33)) := t4_33c0_ok

private theorem exhaust4_33 : scan t4_33 4 0 [0] :=
  (scanStrict_eq 35 t4_33 4 0 [0]).symm.trans (by decide +kernel)

theorem row4_33 (b7 : Bad7) (b8 : Bad8) : Row 8 4 Eight.codes8 ((Seven.keep4[33]?).getD []) :=
  SmallPackets.row_checked t4_33 p4_33 b7 b8 checks4_33 exhaust4_33


private def p4_34v0 : BulkBits.Packet := ⟨#[0x9517d2,0x3617ca,0xa317d2],[0x0,0x0,0x0,0x2,0x7,0x7,0x7,0x0,0x7,0x7,0x1,0x7,0x7,0x7,0x0,0x7,0x7,0x7,0x0,0x7,0x7,0x0,0x0,0x7,0x7,0x0,0x0,0x0]⟩

private theorem p4_34v0_ok : p4_34v0.check ((Seven.keep4[34]?).getD []) (SmallPackets.proposed 8 Eight.codes8) := by decide +kernel

private theorem p4_34v0_refs : p4_34v0.items.toList.all (fun e => SmallPackets.permitted 8 Eight.codes8 (BulkBits.ref e)) := by decide +kernel

private def p4_34 : Array (SmallPackets.Checked 8 Eight.codes8 ((Seven.keep4[34]?).getD [])) := #[⟨p4_34v0,p4_34v0_ok,p4_34v0_refs⟩]

private def t4_34c0 : Array Cell := #[⟨0,34359738184,words58 29 0xe2000000000000384000000000000e000000000000037c00000000000dde000000000000374000000000000dc00000000000036c00000000000eda000000000000364000000000000d8000000000003b5c000000000000d6000000000003b5400000000000ed400000000000034c000000000000d200000000000034400000000000dd000000000000033c000000000000ce000000000003734000000000000cc00000000000372c00000000000dca000000000000324000000000000c8000000000000318000000000000c3⟩,⟨3,16,[2500]⟩,⟨5,32,[2757]⟩,⟨6,128,[3015]⟩,⟨21,128,[7]⟩,⟨22,32,[261]⟩,⟨35,128,[519]⟩,⟨48,128,[3271]⟩]

private theorem t4_34c0_ok : t4_34c0.toList.all (genericCheckCell (SmallPackets.accepts 8 4 Eight.codes8 ((Seven.keep4[34]?).getD []) p4_34)) := by decide +kernel

private def t4_34 : Table := ⟨t4_34c0,#[1,0,0,2,0,3,4,7,0,0,0,0,0,0,0,0,0,0,0,8,0,5,6,0,0,0,0,0,0],2⟩

private theorem checks4_34 : t4_34.cells.toList.all (genericCheckCell (SmallPackets.accepts 8 4 Eight.codes8 ((Seven.keep4[34]?).getD []) p4_34)) := t4_34c0_ok

private theorem exhaust4_34 : scan t4_34 4 0 [0] :=
  (scanStrict_eq 35 t4_34 4 0 [0]).symm.trans (by decide +kernel)

theorem row4_34 (b7 : Bad7) (b8 : Bad8) : Row 8 4 Eight.codes8 ((Seven.keep4[34]?).getD []) :=
  SmallPackets.row_checked t4_34 p4_34 b7 b8 checks4_34 exhaust4_34


private def p4_35v0 : BulkBits.Packet := ⟨#[0x4705e6,0x2b05e6,0x1c0531],[0x3,0x3,0x1,0x4,0x7,0x3,0x4,0x7,0x7,0x7,0x4,0x7,0x7,0x7,0x3,0x3,0x7,0x3,0x3,0x3,0x7,0x0,0x3,0x3,0x7,0x0,0x3,0x0]⟩

private theorem p4_35v0_ok : p4_35v0.check ((Seven.keep4[35]?).getD []) (SmallPackets.proposed 8 Eight.codes8) := by decide +kernel

private theorem p4_35v0_refs : p4_35v0.items.toList.all (fun e => SmallPackets.permitted 8 Eight.codes8 (BulkBits.ref e)) := by decide +kernel

private def p4_35 : Array (SmallPackets.Checked 8 Eight.codes8 ((Seven.keep4[35]?).getD [])) := #[⟨p4_35v0,p4_35v0_ok,p4_35v0_refs⟩]

private def t4_35c0 : Array Cell := #[⟨0,34359737344,words58 25 0xde200000000000378400000000000de000000000000377c00000000000dde000000000003b7400000000000edc000000000003b6c00000000000eda000000000003b6400000000000ed8000000000003b5c00000000000ed6000000000003b5400000000000ed400000000000374c00000000000dd200000000000374400000000000dd000000000000373c00000000000dce00000000000373400000000000dcc00000000000372c00000000000dca⟩,⟨2,400,[708,711,712]⟩,⟨4,672,[453,455,457]⟩,⟨6,8,[3011]⟩,⟨7,64,[6]⟩,⟨8,832,[198,200,201]⟩,⟨11,32,[261]⟩,⟨12,16,[516]⟩,⟨16,480,words58 4 0xb20000000000002c700000000000331800000000000cc5⟩,⟨32,704,[3270,455,457]⟩,⟨64,768,[200,201]⟩,⟨256,512,[201]⟩]

private theorem t4_35c0_ok : t4_35c0.toList.all (genericCheckCell (SmallPackets.accepts 8 4 Eight.codes8 ((Seven.keep4[35]?).getD []) p4_35)) := by decide +kernel

private def t4_35 : Table := ⟨t4_35c0,#[1,0,2,0,3,0,4,5,6,0,0,7,8,0,0,0,9,0,0,0,0,0,0,0,0,0,0,11,0,0,0,0,10,0,12,0,0],1⟩

private theorem checks4_35 : t4_35.cells.toList.all (genericCheckCell (SmallPackets.accepts 8 4 Eight.codes8 ((Seven.keep4[35]?).getD []) p4_35)) := t4_35c0_ok

private theorem exhaust4_35 : scan t4_35 4 0 [0] :=
  (scanStrict_eq 35 t4_35 4 0 [0]).symm.trans (by decide +kernel)

theorem row4_35 (b7 : Bad7) (b8 : Bad8) : Row 8 4 Eight.codes8 ((Seven.keep4[35]?).getD []) :=
  SmallPackets.row_checked t4_35 p4_35 b7 b8 checks4_35 exhaust4_35


private def p4_36v0 : BulkBits.Packet := ⟨#[0x1717ce],[0x0,0x0,0x0,0x0,0x1,0x1,0x1,0x0,0x1,0x1,0x1,0x1,0x1,0x1,0x0,0x1,0x1,0x1,0x0,0x1,0x1,0x0,0x0,0x1,0x1,0x0,0x0,0x0]⟩

private theorem p4_36v0_ok : p4_36v0.check ((Seven.keep4[36]?).getD []) (SmallPackets.proposed 8 Eight.codes8) := by decide +kernel

private theorem p4_36v0_refs : p4_36v0.items.toList.all (fun e => SmallPackets.permitted 8 Eight.codes8 (BulkBits.ref e)) := by decide +kernel

private def p4_36 : Array (SmallPackets.Checked 8 Eight.codes8 ((Seven.keep4[36]?).getD [])) := #[⟨p4_36v0,p4_36v0_ok,p4_36v0_refs⟩]

private def t4_36c0 : Array Cell := #[⟨0,34359738184,words58 29 0xe2000000000000384000000000000e000000000000037c00000000000dde000000000000374000000000000dc00000000000036c00000000000eda000000000000364000000000000d8000000000003b5c000000000000d6000000000003b5400000000000ed400000000000034c000000000000d200000000000034400000000000dd000000000000033c000000000000ce000000000003734000000000000cc00000000000372c00000000000dca000000000000324000000000000c8000000000000318000000000000c3⟩,⟨4,160,[453,455]⟩,⟨7,16,[4]⟩,⟨16,160,[3269,3271]⟩,⟨32,128,[455]⟩]

private theorem t4_36c0_ok : t4_36c0.toList.all (genericCheckCell (SmallPackets.accepts 8 4 Eight.codes8 ((Seven.keep4[36]?).getD []) p4_36)) := by decide +kernel

private def t4_36 : Table := ⟨t4_36c0,#[1,0,0,0,2,0,0,3,0,0,0,0,0,0,0,5,4],1⟩

private theorem checks4_36 : t4_36.cells.toList.all (genericCheckCell (SmallPackets.accepts 8 4 Eight.codes8 ((Seven.keep4[36]?).getD []) p4_36)) := t4_36c0_ok

private theorem exhaust4_36 : scan t4_36 4 0 [0] :=
  (scanStrict_eq 35 t4_36 4 0 [0]).symm.trans (by decide +kernel)

theorem row4_36 (b7 : Bad7) (b8 : Bad8) : Row 8 4 Eight.codes8 ((Seven.keep4[36]?).getD []) :=
  SmallPackets.row_checked t4_36 p4_36 b7 b8 checks4_36 exhaust4_36


private def p4_37v0 : BulkBits.Packet := ⟨#[0xf05ce],[0x1,0x0,0x0,0x0,0x1,0x1,0x0,0x0,0x1,0x1,0x0,0x1,0x1,0x1,0x1,0x1,0x1,0x1,0x1,0x1,0x1,0x0,0x1,0x1,0x1,0x0,0x1,0x0]⟩

private theorem p4_37v0_ok : p4_37v0.check ((Seven.keep4[37]?).getD []) (SmallPackets.proposed 8 Eight.codes8) := by decide +kernel

private theorem p4_37v0_refs : p4_37v0.items.toList.all (fun e => SmallPackets.permitted 8 Eight.codes8 (BulkBits.ref e)) := by decide +kernel

private def p4_37 : Array (SmallPackets.Checked 8 Eight.codes8 ((Seven.keep4[37]?).getD [])) := #[⟨p4_37v0,p4_37v0_ok,p4_37v0_refs⟩]

private def t4_37c0 : Array Cell := #[⟨0,34359738352,words58 31 0xce200000000000378400000000000de000000000000377c00000000000dde00000000000337400000000000cdc00000000000336c00000000000cda000000000003b6400000000000ed8000000000003b5c00000000000ed6000000000003b5400000000000ed400000000000334c00000000000cd200000000000334400000000000cd000000000000373c00000000000dce00000000000373400000000000dcc00000000000372c00000000000dca00000000000332400000000000cc800000000000331c00000000000cc600000000000331400000000000cc4⟩,⟨7,8,[3]⟩]

private theorem t4_37c0_ok : t4_37c0.toList.all (genericCheckCell (SmallPackets.accepts 8 4 Eight.codes8 ((Seven.keep4[37]?).getD []) p4_37)) := by decide +kernel

private def t4_37 : Table := ⟨t4_37c0,#[1,2,0,0,0,0,0],2⟩

private theorem checks4_37 : t4_37.cells.toList.all (genericCheckCell (SmallPackets.accepts 8 4 Eight.codes8 ((Seven.keep4[37]?).getD []) p4_37)) := t4_37c0_ok

private theorem exhaust4_37 : scan t4_37 4 0 [0] :=
  (scanStrict_eq 35 t4_37 4 0 [0]).symm.trans (by decide +kernel)

theorem row4_37 (b7 : Bad7) (b8 : Bad8) : Row 8 4 Eight.codes8 ((Seven.keep4[37]?).getD []) :=
  SmallPackets.row_checked t4_37 p4_37 b7 b8 checks4_37 exhaust4_37


end ThreeProblems.FCExact.Eight.S8
