import FCExact.BulkSmall
import FCExact.EightData7

namespace ThreeProblems.FCExact.Eight.S7
open ThreeProblems.FCExact ThreeProblems.FCExact.SmallCoverage ThreeProblems.FCSeedEight
set_option maxRecDepth 131072
set_option maxHeartbeats 0


private def p6_60v0 : BulkBits.Packet := ⟨#[0x10000398,0x40000398,0x800002bc,0x2000208,0x400134,0x10000000051c,0x1000134,0x20000000051c,0x800000000548,0x4000001f8,0x8000001f8,0x8007a26,0x20007a26,0x4005e4e,0x10000578a,0x1044d6,0x20473e,0x80473e,0x40000009f9e,0x41782,0x10b8e,0x200000a276,0x20b8e,0x800000a276,0x1000009bb6,0x400000009faa,0x20000616a,0x8000000a0de,0x81ea6,0x2000000a862,0x400000a4a6,0x100000000a72a,0x1000000a4a6,0x200000000a72a,0x400000000a22e],[0x3ffffff,0x14050000f,0x3c0f018f0,0x4007fff,0x7ffffffff,0xfd39affd,0x80787ff,0x2af5953,0x7ffffffff,0x300807ff,0x7,0xd00a333,0x7ffffffff,0xf8,0x100,0x7ff,0x7ffffffff,0x0,0x7ff,0x103,0x7ffffffff,0x7ff,0x0,0x0,0x7ffffffff,0x0,0x0,0x0]⟩

private theorem p6_60v0_ok : p6_60v0.check ((Seven.keep6[60]?).getD []) (SmallPackets.proposed 7 Eight.codes7) := by decide +kernel

private theorem p6_60v0_refs : p6_60v0.items.toList.all (fun e => SmallPackets.permitted 7 Eight.codes7 (BulkBits.ref e)) := by decide +kernel

private def p6_60 : Array (SmallPackets.Checked 7 Eight.codes7 ((Seven.keep6[60]?).getD [])) := #[⟨p6_60v0,p6_60v0_ok,p6_60v0_refs⟩]

private def t6_60c0 : Array Cell := #[⟨0,34359738367,words58 35 0x222200000000000848400000000001f2000000000000207c0000000000191e000000000001c740000000000051c000000000006c6c0000000000121a00000000000746400000000002018000000000005c5c00000000001e160000000000054540000000000181400000000000284c0000000000091200000000000684400000000000e1000000000000083c0000000000010e0000000000030340000000000000c000000000002c2c00000000000d0a000000000000c240000000000060800000000000441c0000000000040600000000000401400000000000f0400000000000700c0000000000130200000000000580400000000001400⟩]

private theorem t6_60c0_ok : t6_60c0.toList.all (genericCheckCell (SmallPackets.accepts 7 1 Eight.codes7 ((Seven.keep6[60]?).getD []) p6_60)) := by decide +kernel

private def t6_60 : Table := ⟨t6_60c0,#[1,0,0,0,0],1⟩

private theorem checks6_60 : t6_60.cells.toList.all (genericCheckCell (SmallPackets.accepts 7 1 Eight.codes7 ((Seven.keep6[60]?).getD []) p6_60)) := t6_60c0_ok

private theorem exhaust6_60 : scan t6_60 1 0 [0] :=
  (scanStrict_eq 35 t6_60 1 0 [0]).symm.trans (by decide +kernel)

theorem row6_60 (b7 : Bad7) (b8 : Bad8) : Row 7 1 Eight.codes7 ((Seven.keep6[60]?).getD []) :=
  SmallPackets.row_checked t6_60 p6_60 b7 b8 checks6_60 exhaust6_60


private def p6_61v0 : BulkBits.Packet := ⟨#[0x400995e,0x80058ce,0x100058ca,0x80004332,0x200058ca,0x400058ce,0x100009006,0x200009006,0x400006f8e,0x800006f8e,0x124fe,0x424c6,0x224fe,0x824c6,0x100000a7c6,0x2000009f6e,0x4000009f6a,0x20000009b46,0x8000009f6a,0x10000009f6e,0x40000000a8f2,0x80000000a8f2,0x1000000009d8e,0x2000000009d8e,0x102652,0x4000000a76e,0x2025aa,0x4025a6,0x8000000a76e,0x10000000a33e,0x2002566,0x400000000a3be,0x8025a6,0x10025aa,0x20000000a33e],[0x7ffffffff,0x30f103c40,0xf24809,0x3ff,0x7ffffffff,0xff7ffdff,0x0,0x125401d00,0x7ffffffff,0xffc3f,0x0,0x133dd4f7,0x7ffffffff,0x0,0x314c453,0x1c407,0x7ffffffff,0x0,0x4001,0x0,0x7ffffffff,0x0,0x0,0x0,0x7ffffffff,0x0,0x0,0x0]⟩

private theorem p6_61v0_ok : p6_61v0.check ((Seven.keep6[61]?).getD []) (SmallPackets.proposed 7 Eight.codes7) := by decide +kernel

private theorem p6_61v0_refs : p6_61v0.items.toList.all (fun e => SmallPackets.permitted 7 Eight.codes7 (BulkBits.ref e)) := by decide +kernel

private def p6_61 : Array (SmallPackets.Checked 7 Eight.codes7 ((Seven.keep6[61]?).getD [])) := #[⟨p6_61v0,p6_61v0_ok,p6_61v0_refs⟩]

private def t6_61c0 : Array Cell := #[⟨0,34359738367,words58 35 0x1f22000000000005c840000000000162000000000000547c0000000000141e00000000000887400000000001d1c00000000000706c0000000000191a0000000000044640000000000131800000000000485c00000000001016000000000003c5400000000000e1400000000000244c00000000000812000000000001c4400000000000610000000000000c3c0000000000050e0000000000010340000000000020c00000000000042c0000000000000a0000000000078240000000000210800000000000801c00000000001b060000000000068140000000000180400000000000340c00000000000b0200000000000300400000000000a00⟩]

private theorem t6_61c0_ok : t6_61c0.toList.all (genericCheckCell (SmallPackets.accepts 7 1 Eight.codes7 ((Seven.keep6[61]?).getD []) p6_61)) := by decide +kernel

private def t6_61 : Table := ⟨t6_61c0,#[1,0,0,0,0],1⟩

private theorem checks6_61 : t6_61.cells.toList.all (genericCheckCell (SmallPackets.accepts 7 1 Eight.codes7 ((Seven.keep6[61]?).getD []) p6_61)) := t6_61c0_ok

private theorem exhaust6_61 : scan t6_61 1 0 [0] :=
  (scanStrict_eq 35 t6_61 1 0 [0]).symm.trans (by decide +kernel)

theorem row6_61 (b7 : Bad7) (b8 : Bad8) : Row 7 1 Eight.codes7 ((Seven.keep6[61]?).getD []) :=
  SmallPackets.row_checked t6_61 p6_61 b7 b8 checks6_61 exhaust6_61


private def p6_62v0 : BulkBits.Packet := ⟨#[0x10a91,0x20a91,0x8875e,0x4087c2,0x10087c2,0x20087c6,0x472a6,0x4000009b72,0x10000009b72,0x2000000a056,0x2072aa,0x8072aa,0x1072d6,0x10000000a17a,0x20000000a17a,0x1000000e15,0x2000009ff6,0x8000009ff6,0x4000000a2da,0x80000000e31,0x40086e6,0x10008542,0x40008542,0x80008712,0x8000841,0x20000841,0x40000000a95a,0x800000009c96,0x1000000009f82,0x2000000009f82,0x100008aae,0x200008886,0x40000894a,0x80000894a,0x400000000a502],[0x7ffffffff,0x1009c43,0x3f007fc0,0x0,0x7ffffffff,0x1dfffb3ff,0xfffc3,0x1c43,0x7ffffffff,0xf38fff,0x0,0xcf7f919f,0x7ffffffff,0x3f,0x47178003,0x31848f,0x7ffffffff,0x0,0x108003,0x7,0x7ffffffff,0x8000,0x1,0x3,0x7ffffffff,0x0,0x0,0x0]⟩

private theorem p6_62v0_ok : p6_62v0.check ((Seven.keep6[62]?).getD []) (SmallPackets.proposed 7 Eight.codes7) := by decide +kernel

private theorem p6_62v0_refs : p6_62v0.items.toList.all (fun e => SmallPackets.permitted 7 Eight.codes7 (BulkBits.ref e)) := by decide +kernel

private def p6_62 : Array (SmallPackets.Checked 7 Eight.codes7 ((Seven.keep6[62]?).getD [])) := #[⟨p6_62v0,p6_62v0_ok,p6_62v0_refs⟩]

private def t6_62c0 : Array Cell := #[⟨0,34359738367,words58 35 0x222200000000000748400000000001c20000000000006c7c00000000001a1e00000000000387400000000000d1c000000000004c6c0000000000121a0000000000024640000000000081800000000000445c0000000000071600000000000405400000000000f1400000000000844c00000000002012000000000007c4400000000001e10000000000005c3c0000000000160e0000000000064340000000000150c00000000000602c0000000000140a00000000000142400000000000408000000000002c1c0000000000030600000000000281400000000000c0400000000000080c0000000000060200000000000040400000000000000⟩]

private theorem t6_62c0_ok : t6_62c0.toList.all (genericCheckCell (SmallPackets.accepts 7 1 Eight.codes7 ((Seven.keep6[62]?).getD []) p6_62)) := by decide +kernel

private def t6_62 : Table := ⟨t6_62c0,#[1,0,0,0,0],1⟩

private theorem checks6_62 : t6_62.cells.toList.all (genericCheckCell (SmallPackets.accepts 7 1 Eight.codes7 ((Seven.keep6[62]?).getD []) p6_62)) := t6_62c0_ok

private theorem exhaust6_62 : scan t6_62 1 0 [0] :=
  (scanStrict_eq 35 t6_62 1 0 [0]).symm.trans (by decide +kernel)

theorem row6_62 (b7 : Bad7) (b8 : Bad8) : Row 7 1 Eight.codes7 ((Seven.keep6[62]?).getD []) :=
  SmallPackets.row_checked t6_62 p6_62 b7 b8 checks6_62 exhaust6_62


private def p6_63v0 : BulkBits.Packet := ⟨#[0x189b6,0x100000a03e,0x289b6,0x4000009e7a,0x489b6,0x8000009e7a,0x2000000a03e,0x889b6,0x408532,0x808532,0x200000a2e2,0x1000000a2e2,0x2089b6,0x10867a,0x10089b6,0x2008532,0x100000009e7a,0x200000009e7a,0x4008532,0x80089b6,0x8000867a,0x400089b6,0x4000000a03e,0x8000000a03e,0x10008532,0x20008532,0x400000009e7a,0x100000000a03e,0x800000009e7a,0x200000000a03e,0x1000089b6,0x2000089b6,0x400000000a2e2,0x4000089b6,0x8000089b6],[0x7ffffffff,0x62f0003ff,0xfcf492,0x0,0x7ffffffff,0x3c33fffff,0x1fffcff7f,0x2c8c053ff,0x7ffffffff,0x3fffffff,0x0,0xc36f3dff,0x7ffffffff,0x3ffff,0x420d203f,0x5dddffff,0x7ffffffff,0x0,0x14c47f2f,0xcff,0x7ffffffff,0x4443623,0x9,0x7,0x7ffffffff,0x0,0x0,0x0]⟩

private theorem p6_63v0_ok : p6_63v0.check ((Seven.keep6[63]?).getD []) (SmallPackets.proposed 7 Eight.codes7) := by decide +kernel

private theorem p6_63v0_refs : p6_63v0.items.toList.all (fun e => SmallPackets.permitted 7 Eight.codes7 (BulkBits.ref e)) := by decide +kernel

private def p6_63 : Array (SmallPackets.Checked 7 Eight.codes7 ((Seven.keep6[63]?).getD [])) := #[⟨p6_63v0,p6_63v0_ok,p6_63v0_refs⟩]

private def t6_63c0 : Array Cell := #[⟨0,34359738367,words58 35 0x202200000000000748400000000001b2000000000000707c00000000001a1e0000000000044740000000000101c000000000005c6c0000000000161a00000000000186400000000000b1800000000000145c000000000003160000000000028540000000000011400000000000884c00000000002112000000000007c4400000000001e1000000000000503c0000000000150e0000000000064340000000000180c000000000004c2c0000000000120a000000000003c2400000000000e0800000000000241c0000000000080600000000000301400000000000d04000000000001c0c0000000000040200000000000080400000000000000⟩]

private theorem t6_63c0_ok : t6_63c0.toList.all (genericCheckCell (SmallPackets.accepts 7 1 Eight.codes7 ((Seven.keep6[63]?).getD []) p6_63)) := by decide +kernel

private def t6_63 : Table := ⟨t6_63c0,#[1,0,0,0,0],1⟩

private theorem checks6_63 : t6_63.cells.toList.all (genericCheckCell (SmallPackets.accepts 7 1 Eight.codes7 ((Seven.keep6[63]?).getD []) p6_63)) := t6_63c0_ok

private theorem exhaust6_63 : scan t6_63 1 0 [0] :=
  (scanStrict_eq 35 t6_63 1 0 [0]).symm.trans (by decide +kernel)

theorem row6_63 (b7 : Bad7) (b8 : Bad8) : Row 7 1 Eight.codes7 ((Seven.keep6[63]?).getD []) :=
  SmallPackets.row_checked t6_63 p6_63 b7 b8 checks6_63 exhaust6_63


private def p6_64v0 : BulkBits.Packet := ⟨#[0x8878e,0x200878e,0x4085c2,0x10085c2,0x173c2,0x273c2,0x4000009f36,0x10000009f36,0x47276,0x2000000a092,0x2073c2,0x100000009f36,0x8073c2,0x200000009f36,0x10722e,0x80000009c8a,0x1000000e31,0x2000009ac6,0x8000009ac6,0x40000000e31,0x4008882,0x8008516,0x1000881a,0x400000009a8a,0x80000000a6a2,0x20008516,0x4000881a,0x800087e6,0x1000000000dd9,0x40000881a,0x2000000000dd9,0x80000881a,0x100008882,0x200008ab2,0x400000000a6a2],[0x7ffffffff,0x57e655f0,0xf180fff2,0x0,0x7ffffffff,0x33fffc3ff,0xffffe,0x115530,0x7ffffffff,0xff73fdf,0x0,0x307ffc0fd,0x7ffffffff,0xf,0x102bf0000,0x730c75,0x7ffffffff,0x0,0x110000,0x110031,0x7ffffffff,0x0,0x0,0x0,0x7ffffffff,0x0,0x0,0x0]⟩

private theorem p6_64v0_ok : p6_64v0.check ((Seven.keep6[64]?).getD []) (SmallPackets.proposed 7 Eight.codes7) := by decide +kernel

private theorem p6_64v0_refs : p6_64v0.items.toList.all (fun e => SmallPackets.permitted 7 Eight.codes7 (BulkBits.ref e)) := by decide +kernel

private def p6_64 : Array (SmallPackets.Checked 7 Eight.codes7 ((Seven.keep6[64]?).getD [])) := #[⟨p6_64v0,p6_64v0_ok,p6_64v0_refs⟩]

private def t6_64c0 : Array Cell := #[⟨0,34359738367,words58 35 0x222200000000000788400000000001c2000000000000607c0000000000171e00000000000347400000000000b1c000000000003c6c0000000000131a0000000000024640000000000071800000000000485c0000000000061600000000000445400000000001014000000000007c4c00000000001d1200000000000844400000000002010000000000006c3c00000000001a0e0000000000064340000000000160c00000000000542c0000000000140a0000000000004240000000000030800000000000301c0000000000020600000000000281400000000000e0400000000000000c0000000000080200000000000140400000000000400⟩]

private theorem t6_64c0_ok : t6_64c0.toList.all (genericCheckCell (SmallPackets.accepts 7 1 Eight.codes7 ((Seven.keep6[64]?).getD []) p6_64)) := by decide +kernel

private def t6_64 : Table := ⟨t6_64c0,#[1,0,0,0,0],1⟩

private theorem checks6_64 : t6_64.cells.toList.all (genericCheckCell (SmallPackets.accepts 7 1 Eight.codes7 ((Seven.keep6[64]?).getD []) p6_64)) := t6_64c0_ok

private theorem exhaust6_64 : scan t6_64 1 0 [0] :=
  (scanStrict_eq 35 t6_64 1 0 [0]).symm.trans (by decide +kernel)

theorem row6_64 (b7 : Bad7) (b8 : Bad8) : Row 7 1 Eight.codes7 ((Seven.keep6[64]?).getD []) :=
  SmallPackets.row_checked t6_64 p6_64 b7 b8 checks6_64 exhaust6_64


private def p6_65v0 : BulkBits.Packet := ⟨#[0x467d2,0x2000000a516,0x20087ee,0x867d2,0x13ea2,0x2000009ffe,0x23ea2,0x8000009ffe,0x207412,0x4072e2,0x10000000a192,0x807412,0x10072e2,0x20000000a192,0x4000009ffe,0x10000009ffe,0x105296,0x1000009e06,0x100008ac2,0x4000000a962,0x8000000a2ee,0x400008956,0x800008956,0x400000000a506,0x800087ee,0x80072e2,0x10007412,0x100000000a192,0x200072e2,0x40007412,0x200000000a192,0x4005296,0x40000000a2ee,0x200008ac2,0x80000000a962],[0x7ffffffff,0xb603dba0,0x7e003ffb,0x0,0x7ffffffff,0x78f3f070f,0xfffffb,0x92032df5,0x7ffffffff,0x100c0ff,0x0,0x7801f0050,0x7ffffffff,0x7,0x1000d0000,0x4030,0x7ffffffff,0x0,0x0,0x0,0x7ffffffff,0x0,0x0,0x0,0x7ffffffff,0x0,0x0,0x0]⟩

private theorem p6_65v0_ok : p6_65v0.check ((Seven.keep6[65]?).getD []) (SmallPackets.proposed 7 Eight.codes7) := by decide +kernel

private theorem p6_65v0_refs : p6_65v0.items.toList.all (fun e => SmallPackets.permitted 7 Eight.codes7 (BulkBits.ref e)) := by decide +kernel

private def p6_65 : Array (SmallPackets.Checked 7 Eight.codes7 ((Seven.keep6[65]?).getD [])) := #[⟨p6_65v0,p6_65v0_ok,p6_65v0_refs⟩]

private def t6_65c0 : Array Cell := #[⟨0,34359738367,words58 35 0x172200000000000788400000000001b2000000000000887c0000000000201e00000000000347400000000000a1c00000000000506c0000000000131a00000000000046400000000000f18000000000001c5c00000000000e160000000000014540000000000111400000000000584c000000000015120000000000084440000000000121000000000000603c00000000001d0e00000000000703400000000001a0c00000000000642c00000000001f0a00000000000082400000000000c08000000000002c1c0000000000090600000000000201400000000001004000000000000c0c0000000000000200000000000180400000000000400⟩]

private theorem t6_65c0_ok : t6_65c0.toList.all (genericCheckCell (SmallPackets.accepts 7 1 Eight.codes7 ((Seven.keep6[65]?).getD []) p6_65)) := by decide +kernel

private def t6_65 : Table := ⟨t6_65c0,#[1,0,0,0,0],1⟩

private theorem checks6_65 : t6_65.cells.toList.all (genericCheckCell (SmallPackets.accepts 7 1 Eight.codes7 ((Seven.keep6[65]?).getD []) p6_65)) := t6_65c0_ok

private theorem exhaust6_65 : scan t6_65 1 0 [0] :=
  (scanStrict_eq 35 t6_65 1 0 [0]).symm.trans (by decide +kernel)

theorem row6_65 (b7 : Bad7) (b8 : Bad8) : Row 7 1 Eight.codes7 ((Seven.keep6[65]?).getD []) :=
  SmallPackets.row_checked t6_65 p6_65 b7 b8 checks6_65 exhaust6_65


private def p6_66v0 : BulkBits.Packet := ⟨#[0x10a91,0x2008912,0x46796,0x86746,0x20000009f42,0x207262,0x40725a,0x100000009eaa,0x807516,0x100751a,0x20000000a88a,0x2000000e15,0x400000a2f6,0x23eae,0x8000009d5e,0x1000000a116,0x10526a,0x4000000a556,0x8000000a55e,0x80008842,0x80074ee,0x10000841,0x100000000a96e,0x2000731a,0x4000740a,0x200000000a1d2,0x40051be,0x1000009db6,0x100008892,0x40000000a30a,0x2000089ce,0x80000000a696,0x400008ad2,0x800008a06,0x400000000a6f6],[0x7ffffffff,0xdb1db61,0x3f007fd,0x0,0x7ffffffff,0x1fc7f08ff,0x7fffd,0xc916125,0x7ffffffff,0x8f81f,0x0,0xfc072801,0x7ffffffff,0x3,0x30020801,0x1801,0x7ffffffff,0x0,0x1,0x1,0x7ffffffff,0x1,0x1,0x1,0x7ffffffff,0x0,0x0,0x0]⟩

private theorem p6_66v0_ok : p6_66v0.check ((Seven.keep6[66]?).getD []) (SmallPackets.proposed 7 Eight.codes7) := by decide +kernel

private theorem p6_66v0_refs : p6_66v0.items.toList.all (fun e => SmallPackets.permitted 7 Eight.codes7 (BulkBits.ref e)) := by decide +kernel

private def p6_66 : Array (SmallPackets.Checked 7 Eight.codes7 ((Seven.keep6[66]?).getD [])) := #[⟨p6_66v0,p6_66v0_ok,p6_66v0_refs⟩]

private def t6_66c0 : Array Cell := #[⟨0,34359738367,words58 35 0x222200000000000648400000000001620000000000007c7c00000000001d1e0000000000028740000000000071c00000000000486c0000000000111a00000000000106400000000000f1800000000000385c00000000000c16000000000002c5400000000001b1400000000000844c0000000000201200000000000784400000000001c10000000000004c3c0000000000180e000000000005c340000000000150c00000000000502c00000000001a0a0000000000004240000000000090800000000000201c0000000000060600000000000141400000000001004000000000000c0c0000000000020200000000000340400000000000000⟩]

private theorem t6_66c0_ok : t6_66c0.toList.all (genericCheckCell (SmallPackets.accepts 7 1 Eight.codes7 ((Seven.keep6[66]?).getD []) p6_66)) := by decide +kernel

private def t6_66 : Table := ⟨t6_66c0,#[1,0,0,0,0],1⟩

private theorem checks6_66 : t6_66.cells.toList.all (genericCheckCell (SmallPackets.accepts 7 1 Eight.codes7 ((Seven.keep6[66]?).getD []) p6_66)) := t6_66c0_ok

private theorem exhaust6_66 : scan t6_66 1 0 [0] :=
  (scanStrict_eq 35 t6_66 1 0 [0]).symm.trans (by decide +kernel)

theorem row6_66 (b7 : Bad7) (b8 : Bad8) : Row 7 1 Eight.codes7 ((Seven.keep6[66]?).getD []) :=
  SmallPackets.row_checked t6_66 p6_66 b7 b8 checks6_66 exhaust6_66


private def p6_67v0 : BulkBits.Packet := ⟨#[0x4000c95,0x8007a8a,0x1000996a,0x2000432e,0x4000611a,0x80006122,0x100006f8a,0x2000094a2,0x4000094a6,0x8000081c6,0x12636,0x4257a,0x224d2,0x82502,0x100000a5be,0x200000a4d6,0x400000000e1d,0x400000a7d2,0x8000009b3a,0x1000000a0fe,0x2000000a10a,0x2025fa,0x80000000a9b2,0x100000000a9ba,0x200000000a222,0x1025f2,0x40265e,0x4000000a332,0x8000000a7b2,0x10000000a7b6,0x80258e,0x10025d2,0x20025d6,0x20000000a5fa,0x400000000a72e],[0x7ffffffff,0xc6203c01,0x1e00801,0x3ff,0x7ffffffff,0x3efffdff,0x0,0x42205c01,0x7ffffffff,0x1ffc3f,0x0,0x1a4fd4df,0x7ffffffff,0x0,0x805c04a,0x3c407,0x7ffffffff,0x0,0x4000,0x0,0x7ffffffff,0x0,0x0,0x0,0x7ffffffff,0x0,0x0,0x0]⟩

private theorem p6_67v0_ok : p6_67v0.check ((Seven.keep6[67]?).getD []) (SmallPackets.proposed 7 Eight.codes7) := by decide +kernel

private theorem p6_67v0_refs : p6_67v0.items.toList.all (fun e => SmallPackets.permitted 7 Eight.codes7 (BulkBits.ref e)) := by decide +kernel

private def p6_67 : Array (SmallPackets.Checked 7 Eight.codes7 ((Seven.keep6[67]?).getD [])) := #[⟨p6_67v0,p6_67v0_ok,p6_67v0_refs⟩]

private def t6_67c0 : Array Cell := #[⟨0,34359738367,words58 35 0x22220000000000060840000000000172000000000000587c0000000000101e00000000000847400000000001d1c00000000000706c00000000001b1a0000000000050640000000000131800000000000485c00000000001116000000000003c5400000000000e1400000000000244c00000000000812000000000001c440000000000061000000000000143c0000000000040e000000000000c340000000000020c00000000000042c0000000000000a00000000000802400000000001f0800000000000781c00000000001a060000000000054140000000000190400000000000340c00000000000b0200000000000300400000000000a00⟩]

private theorem t6_67c0_ok : t6_67c0.toList.all (genericCheckCell (SmallPackets.accepts 7 1 Eight.codes7 ((Seven.keep6[67]?).getD []) p6_67)) := by decide +kernel

private def t6_67 : Table := ⟨t6_67c0,#[1,0,0,0,0],1⟩

private theorem checks6_67 : t6_67.cells.toList.all (genericCheckCell (SmallPackets.accepts 7 1 Eight.codes7 ((Seven.keep6[67]?).getD []) p6_67)) := t6_67c0_ok

private theorem exhaust6_67 : scan t6_67 1 0 [0] :=
  (scanStrict_eq 35 t6_67 1 0 [0]).symm.trans (by decide +kernel)

theorem row6_67 (b7 : Bad7) (b8 : Bad8) : Row 7 1 Eight.codes7 ((Seven.keep6[67]?).getD []) :=
  SmallPackets.row_checked t6_67 p6_67 b7 b8 checks6_67 exhaust6_67


private def p6_68v0 : BulkBits.Packet := ⟨#[0x20004cee,0x40006002,0x80005ffe,0x4008d76,0x8008d7a,0x1000971a,0x100006f92,0x2000094aa,0x4000094ae,0x8000081ce,0x105172,0x205276,0x4051e2,0x4000000a6ce,0x8000000a4aa,0x10000000a56e,0x8052be,0x100529e,0x20052a6,0x20000000a8c6,0x20cbe,0x8000009cf6,0x1000000a02e,0x40cba,0x80cc2,0x2000000a02a,0x200000000a21e,0x103b6,0x1000009e3e,0x2000009e42,0x4000009e62,0x40000000a3c2,0x80000000a9ae,0x100000000a9be,0x400000000a73e],[0x7ffffffff,0x78631c3b,0x7f00007,0x3ff,0x7ffffffff,0x3f000fdf8,0xffc00,0x38b10c19,0x7ffffffff,0x0,0x0,0x1981064c8,0x7ffffffff,0x0,0x80002040,0x8000000,0x7ffffffff,0x0,0x0,0x0,0x7ffffffff,0x0,0x0,0x0,0x7ffffffff,0x0,0x0,0x0]⟩

private theorem p6_68v0_ok : p6_68v0.check ((Seven.keep6[68]?).getD []) (SmallPackets.proposed 7 Eight.codes7) := by decide +kernel

private theorem p6_68v0_refs : p6_68v0.items.toList.all (fun e => SmallPackets.permitted 7 Eight.codes7 (BulkBits.ref e)) := by decide +kernel

private def p6_68 : Array (SmallPackets.Checked 7 Eight.codes7 ((Seven.keep6[68]?).getD [])) := #[⟨p6_68v0,p6_68v0_ok,p6_68v0_refs⟩]

private def t6_68c0 : Array Cell := #[⟨0,34359738367,words58 35 0x22220000000000068840000000000212000000000000807c00000000001f1e000000000004c7400000000000f1c00000000000386c00000000000d1a0000000000064640000000000161800000000000545c00000000001e1600000000000745400000000001c1400000000000244c00000000000812000000000001c440000000000061000000000000083c0000000000010e0000000000000340000000000050c00000000000102c0000000000030a0000000000048240000000000110800000000000401c00000000000c06000000000002c1400000000000a0400000000000600c0000000000170200000000000500400000000001b00⟩]

private theorem t6_68c0_ok : t6_68c0.toList.all (genericCheckCell (SmallPackets.accepts 7 1 Eight.codes7 ((Seven.keep6[68]?).getD []) p6_68)) := by decide +kernel

private def t6_68 : Table := ⟨t6_68c0,#[1,0,0,0,0],1⟩

private theorem checks6_68 : t6_68.cells.toList.all (genericCheckCell (SmallPackets.accepts 7 1 Eight.codes7 ((Seven.keep6[68]?).getD []) p6_68)) := t6_68c0_ok

private theorem exhaust6_68 : scan t6_68 1 0 [0] :=
  (scanStrict_eq 35 t6_68 1 0 [0]).symm.trans (by decide +kernel)

theorem row6_68 (b7 : Bad7) (b8 : Bad8) : Row 7 1 Eight.codes7 ((Seven.keep6[68]?).getD []) :=
  SmallPackets.row_checked t6_68 p6_68 b7 b8 checks6_68 exhaust6_68


private def p6_69v0 : BulkBits.Packet := ⟨#[0x2878a,0x4878a,0x8878a,0x100000a08e,0x200000a08e,0x187ba,0x400000a08e,0x10878a,0x20878a,0x40878a,0x8085be,0x10085be,0x20085be,0x200000009a76,0x2000880e,0x4000880e,0x8000880e,0x4000a7d,0x8000a7d,0x10000a7d,0x10000880e,0x20000880e,0x40000880e,0x8000000e31,0x10000000e31,0x20000000e31,0x200000000a66a,0x400000009a86,0x800000009a86,0x1000000009a86,0x40000000e31,0x80000000e31,0x100000000e31,0x400000000a66a,0x800008a4a],[0x7ffffffff,0x38000387,0x7fc39f,0x0,0x7ffffffff,0xf9bec3ff,0x3ffffdf8f,0x3fff1ffff,0x7ffffffff,0x380e1fff,0x0,0x3ffffffff,0x7ffffffff,0x7f,0x409641fb,0x3ffffffff,0x7ffffffff,0x0,0x18020cf9,0x781ffff,0x7ffffffff,0x8000400,0x78,0x3fff,0x7ffffffff,0x0,0x0,0x0]⟩

private theorem p6_69v0_ok : p6_69v0.check ((Seven.keep6[69]?).getD []) (SmallPackets.proposed 7 Eight.codes7) := by decide +kernel

private theorem p6_69v0_refs : p6_69v0.items.toList.all (fun e => SmallPackets.permitted 7 Eight.codes7 (BulkBits.ref e)) := by decide +kernel

private def p6_69 : Array (SmallPackets.Checked 7 Eight.codes7 ((Seven.keep6[69]?).getD [])) := #[⟨p6_69v0,p6_69v0_ok,p6_69v0_refs⟩]

private def t6_69c0 : Array Cell := #[⟨0,34359738367,words58 35 0x212200000000000688400000000001d2000000000000707c00000000001b1e0000000000034740000000000201c000000000007c6c00000000001e1a00000000000646400000000001818000000000005c5c000000000006160000000000010540000000000031400000000000884c000000000016120000000000054440000000000141000000000000403c00000000000f0e0000000000038340000000000130c00000000000482c0000000000110a00000000000302400000000000b0800000000000281c000000000009060000000000020140000000000070400000000000080c0000000000010200000000000000400000000000500⟩]

private theorem t6_69c0_ok : t6_69c0.toList.all (genericCheckCell (SmallPackets.accepts 7 1 Eight.codes7 ((Seven.keep6[69]?).getD []) p6_69)) := by decide +kernel

private def t6_69 : Table := ⟨t6_69c0,#[1,0,0,0,0],1⟩

private theorem checks6_69 : t6_69.cells.toList.all (genericCheckCell (SmallPackets.accepts 7 1 Eight.codes7 ((Seven.keep6[69]?).getD []) p6_69)) := t6_69c0_ok

private theorem exhaust6_69 : scan t6_69 1 0 [0] :=
  (scanStrict_eq 35 t6_69 1 0 [0]).symm.trans (by decide +kernel)

theorem row6_69 (b7 : Bad7) (b8 : Bad8) : Row 7 1 Eight.codes7 ((Seven.keep6[69]?).getD []) :=
  SmallPackets.row_checked t6_69 p6_69 b7 b8 checks6_69 exhaust6_69


private def p6_70v0 : BulkBits.Packet := ⟨#[0x2008936,0x467ba,0x867ba,0x2000000a48e,0x13eb6,0x200000a2fe,0x400000a2fe,0x207512,0x407512,0x10000000a882,0x80725e,0x100725e,0x200000009eae,0x23eb6,0x800000a2fe,0x1000000a2fe,0x105272,0x1000009e0e,0x4000000a55a,0x8000000a55a,0x1000088b6,0x2000088b6,0x400008a62,0x400000000a4b6,0x80008936,0x800725e,0x1000725e,0x1000000009eae,0x20007512,0x40007512,0x200000000a882,0x4005272,0x40000000a55a,0x80000000a55a,0x800008a62],[0x7ffffffff,0xb60fcde0,0x7e001fff,0x0,0x7ffffffff,0x38f7f038f,0xfffffe,0x920364b2,0x7ffffffff,0x100e07f,0x0,0x3803f2010,0x7ffffffff,0x1,0x100140000,0x1007e,0x7ffffffff,0x0,0x0,0x0,0x7ffffffff,0x0,0x0,0x0,0x7ffffffff,0x0,0x0,0x0]⟩

private theorem p6_70v0_ok : p6_70v0.check ((Seven.keep6[70]?).getD []) (SmallPackets.proposed 7 Eight.codes7) := by decide +kernel

private theorem p6_70v0_refs : p6_70v0.items.toList.all (fun e => SmallPackets.permitted 7 Eight.codes7 (BulkBits.ref e)) := by decide +kernel

private def p6_70 : Array (SmallPackets.Checked 7 Eight.codes7 ((Seven.keep6[70]?).getD [])) := #[⟨p6_70v0,p6_70v0_ok,p6_70v0_refs⟩]

private def t6_70c0 : Array Cell := #[⟨0,34359738367,words58 35 0x172200000000000788400000000001b2000000000000847c0000000000201e0000000000030740000000000091c000000000004c6c0000000000121a000000000000c6400000000000f1800000000000385c000000000006160000000000014540000000000111400000000000884c000000000016120000000000054440000000000141000000000000603c00000000001d0e00000000000703400000000001a0c00000000000642c00000000001f0a00000000000002400000000000b0800000000000281c00000000000806000000000001c140000000000100400000000000080c0000000000010200000000000340400000000000400⟩]

private theorem t6_70c0_ok : t6_70c0.toList.all (genericCheckCell (SmallPackets.accepts 7 1 Eight.codes7 ((Seven.keep6[70]?).getD []) p6_70)) := by decide +kernel

private def t6_70 : Table := ⟨t6_70c0,#[1,0,0,0,0],1⟩

private theorem checks6_70 : t6_70.cells.toList.all (genericCheckCell (SmallPackets.accepts 7 1 Eight.codes7 ((Seven.keep6[70]?).getD []) p6_70)) := t6_70c0_ok

private theorem exhaust6_70 : scan t6_70 1 0 [0] :=
  (scanStrict_eq 35 t6_70 1 0 [0]).symm.trans (by decide +kernel)

theorem row6_70 (b7 : Bad7) (b8 : Bad8) : Row 7 1 Eight.codes7 ((Seven.keep6[70]?).getD []) :=
  SmallPackets.row_checked t6_70 p6_70 b7 b8 checks6_70 exhaust6_70


private def p6_71v0 : BulkBits.Packet := ⟨#[0x10a91,0x4000000e15,0x88906,0x10086de,0x408796,0x20084de,0x47232,0x20841,0x1000000a846,0x20000009c9e,0x1072da,0x2073b6,0x8000000a11a,0x100000009d62,0x807246,0x200000009e8e,0x1000009a9e,0x200000a046,0x800000a302,0x4000000a2fa,0x40084e2,0x100084f6,0x80087da,0x2000897e,0x40008932,0x80008982,0x40000000a1b2,0x800000009ea2,0x1000000009fa2,0x200000000a87e,0x1000089d6,0x200008922,0x400008986,0x800008a56,0x400000000a87a],[0x7ffffffff,0x62000ccc3,0x3c20ffd5,0x0,0x7ffffffff,0x1dfff3fff,0xfffca,0x844cc0,0x7ffffffff,0x3f703ff,0x0,0xcdff559f,0x7ffffffff,0x3f,0x44df0001,0x730057,0x7ffffffff,0x0,0x110003,0x7,0x7ffffffff,0x0,0x1,0x0,0x7ffffffff,0x0,0x0,0x0]⟩

private theorem p6_71v0_ok : p6_71v0.check ((Seven.keep6[71]?).getD []) (SmallPackets.proposed 7 Eight.codes7) := by decide +kernel

private theorem p6_71v0_refs : p6_71v0.items.toList.all (fun e => SmallPackets.permitted 7 Eight.codes7 (BulkBits.ref e)) := by decide +kernel

private def p6_71 : Array (SmallPackets.Checked 7 Eight.codes7 ((Seven.keep6[71]?).getD [])) := #[⟨p6_71v0,p6_71v0_ok,p6_71v0_refs⟩]

private def t6_71c0 : Array Cell := #[⟨0,34359738367,words58 35 0x222200000000000748400000000001c20000000000006c7c00000000001a1e000000000003c7400000000000d1c00000000000306c0000000000131a0000000000024640000000000081800000000000485c000000000001160000000000044540000000000101400000000000844c00000000002012000000000007c4400000000001e1000000000000643c0000000000180e000000000005c340000000000150c00000000000582c0000000000140a0000000000014240000000000030800000000000381c00000000000406000000000002c1400000000000a0400000000000080c00000000000602000000000001c0400000000000000⟩]

private theorem t6_71c0_ok : t6_71c0.toList.all (genericCheckCell (SmallPackets.accepts 7 1 Eight.codes7 ((Seven.keep6[71]?).getD []) p6_71)) := by decide +kernel

private def t6_71 : Table := ⟨t6_71c0,#[1,0,0,0,0],1⟩

private theorem checks6_71 : t6_71.cells.toList.all (genericCheckCell (SmallPackets.accepts 7 1 Eight.codes7 ((Seven.keep6[71]?).getD []) p6_71)) := t6_71c0_ok

private theorem exhaust6_71 : scan t6_71 1 0 [0] :=
  (scanStrict_eq 35 t6_71 1 0 [0]).symm.trans (by decide +kernel)

theorem row6_71 (b7 : Bad7) (b8 : Bad8) : Row 7 1 Eight.codes7 ((Seven.keep6[71]?).getD []) :=
  SmallPackets.row_checked t6_71 p6_71 b7 b8 checks6_71 exhaust6_71


end ThreeProblems.FCExact.Eight.S7
