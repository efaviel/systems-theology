import FCExact.BulkSmall
import FCExact.EightData7

namespace ThreeProblems.FCExact.Eight.S7
open ThreeProblems.FCExact ThreeProblems.FCExact.SmallCoverage ThreeProblems.FCSeedEight
set_option maxRecDepth 131072
set_option maxHeartbeats 0


private def p6_72v0 : BulkBits.Packet := ⟨#[0x10a91,0x1000000e15,0x20087de,0x4679e,0x86756,0x20000009f8a,0x400841,0x2072ee,0x10000000a18a,0x8072f2,0x1007416,0x20000000a19a,0x200000a00e,0x4000009d16,0x23ec2,0x800000a366,0x1000000a60e,0x105292,0x4000000a2e6,0x200008ace,0x8000000a96a,0x80008a02,0x8007402,0x10007312,0x100000000a1c6,0x2000756a,0x400074fe,0x200000000a8ce,0x400516a,0x1000089d2,0x40000000a6c6,0x40000898a,0x800000000e6d,0x800008a7a,0x400000000a8d6],[0x7ffffffff,0x116c3b6c3,0xfc00ff8,0x0,0x7ffffffff,0xf1fe01ff,0x1ffffb,0x1362d289,0x7ffffffff,0x21f03f,0x0,0x701e4043,0x7ffffffff,0x7,0x60040003,0x3003,0x7ffffffff,0x0,0x3,0x1,0x7ffffffff,0x1,0x1,0x0,0x7ffffffff,0x0,0x0,0x0]⟩

private theorem p6_72v0_ok : p6_72v0.check ((Seven.keep6[72]?).getD []) (SmallPackets.proposed 7 Eight.codes7) := by decide +kernel

private theorem p6_72v0_refs : p6_72v0.items.toList.all (fun e => SmallPackets.permitted 7 Eight.codes7 (BulkBits.ref e)) := by decide +kernel

private def p6_72 : Array (SmallPackets.Checked 7 Eight.codes7 ((Seven.keep6[72]?).getD [])) := #[⟨p6_72v0,p6_72v0_ok,p6_72v0_refs⟩]

private def t6_72c0 : Array Cell := #[⟨0,34359738367,words58 35 0x2222000000000006c840000000000182000000000000807c00000000001e1e000000000002c740000000000081c00000000000506c0000000000121a00000000000146400000000001018000000000003c5c00000000000d160000000000030540000000000011400000000000844c00000000001f12000000000004c4400000000001d1000000000000543c00000000001a0e0000000000064340000000000170c00000000000582c00000000001c0a00000000000082400000000000a0800000000000241c00000000000606000000000001c140000000000110400000000000100c0000000000030200000000000380400000000000000⟩]

private theorem t6_72c0_ok : t6_72c0.toList.all (genericCheckCell (SmallPackets.accepts 7 1 Eight.codes7 ((Seven.keep6[72]?).getD []) p6_72)) := by decide +kernel

private def t6_72 : Table := ⟨t6_72c0,#[1,0,0,0,0],1⟩

private theorem checks6_72 : t6_72.cells.toList.all (genericCheckCell (SmallPackets.accepts 7 1 Eight.codes7 ((Seven.keep6[72]?).getD []) p6_72)) := t6_72c0_ok

private theorem exhaust6_72 : scan t6_72 1 0 [0] :=
  (scanStrict_eq 35 t6_72 1 0 [0]).symm.trans (by decide +kernel)

theorem row6_72 (b7 : Bad7) (b8 : Bad8) : Row 7 1 Eight.codes7 ((Seven.keep6[72]?).getD []) :=
  SmallPackets.row_checked t6_72 p6_72 b7 b8 checks6_72 exhaust6_72


private def p6_73v0 : BulkBits.Packet := ⟨#[0x80000398,0x4000002bc,0x800000398,0x400208,0x80134,0x400000051c,0x8000000051c,0x1000134,0x100001f8,0x2000000000548,0x2000001f8,0x16322,0x263be,0x463ba,0x1000000a0aa,0x100000a47a,0x200000a04e,0x800000a172,0x1064be,0x206422,0x10000000a18e,0x80642e,0x100006496,0x4000000a672,0x400000000a6ae,0x400634e,0x800639e,0x200064b6,0x80000000a4a6,0x100000000a562,0x40000000a896,0x2000000a0a6,0x2008e1e,0x20000000a19e,0x40007a7a],[0x7fffffff,0x400000509,0x68e3fb808,0x7ff,0x7ffffffff,0x1b61c7bf9,0x281ffffff,0x55a,0x7ffffffff,0x18003ffff,0x7,0x12045dfb,0x7ffffffff,0x1800078f8,0xf8,0x18fff,0x7ffffffff,0x0,0x87ff,0x30,0x7ffffffff,0x7ff,0x30,0x0,0x7ffffffff,0x0,0x0,0x0]⟩

private theorem p6_73v0_ok : p6_73v0.check ((Seven.keep6[73]?).getD []) (SmallPackets.proposed 7 Eight.codes7) := by decide +kernel

private theorem p6_73v0_refs : p6_73v0.items.toList.all (fun e => SmallPackets.permitted 7 Eight.codes7 (BulkBits.ref e)) := by decide +kernel

private def p6_73 : Array (SmallPackets.Checked 7 Eight.codes7 ((Seven.keep6[73]?).getD [])) := #[⟨p6_73v0,p6_73v0_ok,p6_73v0_refs⟩]

private def t6_73c0 : Array Cell := #[⟨0,34359738367,words58 35 0x182200000000000248400000000001d2000000000000707c00000000001e1e0000000000084740000000000141c00000000000186c0000000000171a000000000007c6400000000000e1800000000000445c0000000000051600000000000405400000000000f1400000000000084c000000000001120000000000028440000000000161000000000000003c0000000000220e000000000006c340000000000080c00000000000682c0000000000190a0000000000080240000000000070800000000000541c00000000000306000000000004c140000000000120400000000000100c00000000000d0200000000000300400000000000b00⟩]

private theorem t6_73c0_ok : t6_73c0.toList.all (genericCheckCell (SmallPackets.accepts 7 1 Eight.codes7 ((Seven.keep6[73]?).getD []) p6_73)) := by decide +kernel

private def t6_73 : Table := ⟨t6_73c0,#[1,0,0,0,0],1⟩

private theorem checks6_73 : t6_73.cells.toList.all (genericCheckCell (SmallPackets.accepts 7 1 Eight.codes7 ((Seven.keep6[73]?).getD []) p6_73)) := t6_73c0_ok

private theorem exhaust6_73 : scan t6_73 1 0 [0] :=
  (scanStrict_eq 35 t6_73 1 0 [0]).symm.trans (by decide +kernel)

theorem row6_73 (b7 : Bad7) (b8 : Bad8) : Row 7 1 Eight.codes7 ((Seven.keep6[73]?).getD []) :=
  SmallPackets.row_checked t6_73 p6_73 b7 b8 checks6_73 exhaust6_73


private def p6_74v0 : BulkBits.Packet := ⟨#[0x8000039c,0x10000330,0x200000330,0x4000003a0,0x80000039c,0x80130,0x1000130,0x40013c,0x2000140,0x100000000528,0x10000000510,0x400001f4,0x46742,0x13bb6,0x200000a622,0x23ca6,0x8000009f7e,0x2067e2,0x103ca2,0x1000009a2e,0x80678e,0x200000000a6b2,0x4000000a54a,0x400000000a6fe,0x80067a6,0x200067f2,0x100000000a56a,0x4003d26,0x1000067f6,0x40000000a942,0x2000000a0d2,0x400000a59e,0x8000000a196,0x20000000a1de,0x80000000a7ae],[0x3fffffff,0x5080c8c0d,0x3431fd440,0xfff,0x7ffffffff,0xc5023fe3,0x3c0ffffff,0x33535ce0,0x7ffffffff,0xc021ffff,0x1f,0x3a3,0x7ffffffff,0xc00033e0,0x0,0x80006fff,0x7ffffffff,0x0,0xfff,0x20,0x7ffffffff,0xfff,0x0,0x0,0x7ffffffff,0x0,0x0,0x0]⟩

private theorem p6_74v0_ok : p6_74v0.check ((Seven.keep6[74]?).getD []) (SmallPackets.proposed 7 Eight.codes7) := by decide +kernel

private theorem p6_74v0_refs : p6_74v0.items.toList.all (fun e => SmallPackets.permitted 7 Eight.codes7 (BulkBits.ref e)) := by decide +kernel

private def p6_74 : Array (SmallPackets.Checked 7 Eight.codes7 ((Seven.keep6[74]?).getD [])) := #[⟨p6_74v0,p6_74v0_ok,p6_74v0_refs⟩]

private def t6_74c0 : Array Cell := #[⟨0,34359738367,words58 35 0x172200000000000548400000000001a2000000000000887c00000000001d1e0000000000084740000000000091c00000000000806c0000000000161a00000000000786400000000000a1800000000000405c00000000001f160000000000038540000000000131400000000000104c0000000000031200000000000084400000000001c1000000000000003c00000000000b0e0000000000064340000000000010c00000000000602c00000000001b0a0000000000020240000000000060800000000000501c000000000007060000000000044140000000000120400000000000140c00000000000c02000000000003c0400000000000d00⟩]

private theorem t6_74c0_ok : t6_74c0.toList.all (genericCheckCell (SmallPackets.accepts 7 1 Eight.codes7 ((Seven.keep6[74]?).getD []) p6_74)) := by decide +kernel

private def t6_74 : Table := ⟨t6_74c0,#[1,0,0,0,0],1⟩

private theorem checks6_74 : t6_74.cells.toList.all (genericCheckCell (SmallPackets.accepts 7 1 Eight.codes7 ((Seven.keep6[74]?).getD []) p6_74)) := t6_74c0_ok

private theorem exhaust6_74 : scan t6_74 1 0 [0] :=
  (scanStrict_eq 35 t6_74 1 0 [0]).symm.trans (by decide +kernel)

theorem row6_74 (b7 : Bad7) (b8 : Bad8) : Row 7 1 Eight.codes7 ((Seven.keep6[74]?).getD []) :=
  SmallPackets.row_checked t6_74 p6_74 b7 b8 checks6_74 exhaust6_74


private def p6_75v0 : BulkBits.Packet := ⟨#[0x40056fa,0x80056fa,0x20008eb6,0x100008eb6,0x82582,0x114ba,0x1000862e,0x4000009b52,0x214fa,0x4000898e,0x1000000a4ea,0x414fa,0x8000898e,0x2000000a4ea,0x1000009ec2,0x800000009fb2,0x2000009ec2,0x1000000009fb2,0x8000000de1,0x200000000a912,0x402582,0x1014fa,0x20000898e,0x8000000a4ea,0x2014fa,0x40000898e,0x10000000a4ea,0x801532,0x40000000de1,0x40000000a8de,0x400000000a912,0x800008a96,0x1002e9e,0x2002e9e,0x20000000a782],[0x7fffffff,0x100100010,0xfc007,0x8000000f,0x7ffffffff,0x7f3fff3,0x0,0x0,0x7ffffffff,0x3ff0,0x0,0xe0c7e1,0x7ffffffff,0x0,0x0,0xe0,0x7ffffffff,0x0,0x0,0x0,0x7ffffffff,0x0,0x0,0x0,0x7ffffffff,0x0,0x0,0x0]⟩

private theorem p6_75v0_ok : p6_75v0.check ((Seven.keep6[75]?).getD []) (SmallPackets.proposed 7 Eight.codes7) := by decide +kernel

private theorem p6_75v0_refs : p6_75v0.items.toList.all (fun e => SmallPackets.permitted 7 Eight.codes7 (BulkBits.ref e)) := by decide +kernel

private def p6_75 : Array (SmallPackets.Checked 7 Eight.codes7 ((Seven.keep6[75]?).getD [])) := #[⟨p6_75v0,p6_75v0_ok,p6_75v0_refs⟩]

private def t6_75c0 : Array Cell := #[⟨0,34359738367,words58 35 0x1e22000000000004c8400000000001120000000000003c7c00000000001d1e00000000000887400000000001a1c000000000005c6c00000000001c1a00000000000346400000000000a1800000000000485c0000000000071600000000000405400000000000e14000000000007c4c000000000019120000000000058440000000000031000000000000303c0000000000090e0000000000008340000000000060c00000000000042c0000000000000a00000000000842400000000002008000000000006c1c000000000014060000000000060140000000000150400000000000100c00000000000b0200000000000200400000000000500⟩]

private theorem t6_75c0_ok : t6_75c0.toList.all (genericCheckCell (SmallPackets.accepts 7 1 Eight.codes7 ((Seven.keep6[75]?).getD []) p6_75)) := by decide +kernel

private def t6_75 : Table := ⟨t6_75c0,#[1,0,0,0,0],1⟩

private theorem checks6_75 : t6_75.cells.toList.all (genericCheckCell (SmallPackets.accepts 7 1 Eight.codes7 ((Seven.keep6[75]?).getD []) p6_75)) := t6_75c0_ok

private theorem exhaust6_75 : scan t6_75 1 0 [0] :=
  (scanStrict_eq 35 t6_75 1 0 [0]).symm.trans (by decide +kernel)

theorem row6_75 (b7 : Bad7) (b8 : Bad8) : Row 7 1 Eight.codes7 ((Seven.keep6[75]?).getD []) :=
  SmallPackets.row_checked t6_75 p6_75 b7 b8 checks6_75 exhaust6_75


private def p6_76v0 : BulkBits.Packet := ⟨#[0x8005f3a,0x20009382,0x4007822,0x100009386,0x104582,0x204782,0x10000000a972,0x80475a,0x4000000a552,0x4176a,0x10b86,0x2000009fee,0x20b92,0x800000a2a6,0x200000000a916,0x1000009be2,0x400008996,0x100000000a58a,0x80000000a8ee,0x40000000a98a,0x400000000a91e,0x80007546,0x10004776,0x4000898e,0x20000754a,0x800008a9e,0x4058e6,0x8000000a682,0x100588e,0x20058a2,0x20000000a6ee,0x81e12,0x2000000a426,0x4000009c66,0x1000000a4ea],[0x1fffff,0x614c41400,0x600c07e03,0x3e0000f,0x7ffffffff,0x38d638e75,0x7c0001f0,0x82bab,0x7ffffffff,0x180200200,0x0,0x9008014,0x7ffffffff,0x0,0x0,0x0,0x7ffffffff,0x0,0x0,0x0,0x7ffffffff,0x0,0x0,0x0,0x7ffffffff,0x0,0x0,0x0]⟩

private theorem p6_76v0_ok : p6_76v0.check ((Seven.keep6[76]?).getD []) (SmallPackets.proposed 7 Eight.codes7) := by decide +kernel

private theorem p6_76v0_refs : p6_76v0.items.toList.all (fun e => SmallPackets.permitted 7 Eight.codes7 (BulkBits.ref e)) := by decide +kernel

private def p6_76 : Array (SmallPackets.Checked 7 Eight.codes7 ((Seven.keep6[76]?).getD [])) := #[⟨p6_76v0,p6_76v0_ok,p6_76v0_refs⟩]

private def t6_76c0 : Array Cell := #[⟨0,34359738367,words58 35 0x14220000000000038840000000000112000000000000487c0000000000131e0000000000078740000000000061c000000000006c6c0000000000081a0000000000080640000000000221800000000000345c00000000002116000000000002c5400000000000f1400000000000644c000000000010120000000000060440000000000031000000000000543c0000000000170e0000000000004340000000000160c00000000000002c0000000000020a00000000000742400000000001c08000000000001c1c00000000001a0600000000000141400000000000404000000000007c0c0000000000090200000000000300400000000000a00⟩]

private theorem t6_76c0_ok : t6_76c0.toList.all (genericCheckCell (SmallPackets.accepts 7 1 Eight.codes7 ((Seven.keep6[76]?).getD []) p6_76)) := by decide +kernel

private def t6_76 : Table := ⟨t6_76c0,#[1,0,0,0,0],1⟩

private theorem checks6_76 : t6_76.cells.toList.all (genericCheckCell (SmallPackets.accepts 7 1 Eight.codes7 ((Seven.keep6[76]?).getD []) p6_76)) := t6_76c0_ok

private theorem exhaust6_76 : scan t6_76 1 0 [0] :=
  (scanStrict_eq 35 t6_76 1 0 [0]).symm.trans (by decide +kernel)

theorem row6_76 (b7 : Bad7) (b8 : Bad8) : Row 7 1 Eight.codes7 ((Seven.keep6[76]?).getD []) :=
  SmallPackets.row_checked t6_76 p6_76 b7 b8 checks6_76 exhaust6_76


private def p6_77v0 : BulkBits.Packet := ⟨#[0x200098e2,0x40091b6,0x1000098e2,0x80091b6,0x80750a,0x23f02,0x800000a86a,0x43f02,0x103f02,0x4000000a86a,0x203f02,0x200000000a922,0x1000009a5a,0x40000000aa16,0x2000009a5a,0x100c6,0x400000000a922,0x40008996,0x80008996,0x200008996,0x1000862e,0x400008996,0x800008aa2,0x1007aaa,0x2007aaa,0x20000000a986,0x1000000a972,0x84392,0x2000000a972,0x8000000a972,0x404392,0x10000000a972,0x80000000a816,0x4000009b52,0x100000000a816],[0x1ffff,0x1248a2255,0x3860811,0x7e000f,0x7ffffffff,0x0,0xff8007f0,0x77ff,0x7ffffffff,0x1c0000e0,0x0,0x1122,0x7ffffffff,0x0,0x0,0x0,0x7ffffffff,0x0,0x0,0x0,0x7ffffffff,0x0,0x0,0x0,0x7ffffffff,0x0,0x0,0x0]⟩

private theorem p6_77v0_ok : p6_77v0.check ((Seven.keep6[77]?).getD []) (SmallPackets.proposed 7 Eight.codes7) := by decide +kernel

private theorem p6_77v0_refs : p6_77v0.items.toList.all (fun e => SmallPackets.permitted 7 Eight.codes7 (BulkBits.ref e)) := by decide +kernel

private def p6_77 : Array (SmallPackets.Checked 7 Eight.codes7 ((Seven.keep6[77]?).getD [])) := #[⟨p6_77v0,p6_77v0_ok,p6_77v0_refs⟩]

private def t6_77c0 : Array Cell := #[⟨0,34359738367,words58 35 0x1022000000000002c840000000000222000000000000807c00000000000d1e00000000000647400000000001f1c00000000000746c0000000000091a00000000000706400000000001a1800000000000185c0000000000211600000000000385400000000000c1400000000000584c00000000001512000000000004c440000000000021000000000000483c0000000000110e0000000000000340000000000140c000000000000c2c0000000000010a0000000000060240000000000170800000000000101c00000000001e0600000000000281400000000000804000000000006c0c0000000000070200000000000140400000000000f00⟩]

private theorem t6_77c0_ok : t6_77c0.toList.all (genericCheckCell (SmallPackets.accepts 7 1 Eight.codes7 ((Seven.keep6[77]?).getD []) p6_77)) := by decide +kernel

private def t6_77 : Table := ⟨t6_77c0,#[1,0,0,0,0],1⟩

private theorem checks6_77 : t6_77.cells.toList.all (genericCheckCell (SmallPackets.accepts 7 1 Eight.codes7 ((Seven.keep6[77]?).getD []) p6_77)) := t6_77c0_ok

private theorem exhaust6_77 : scan t6_77 1 0 [0] :=
  (scanStrict_eq 35 t6_77 1 0 [0]).symm.trans (by decide +kernel)

theorem row6_77 (b7 : Bad7) (b8 : Bad8) : Row 7 1 Eight.codes7 ((Seven.keep6[77]?).getD []) :=
  SmallPackets.row_checked t6_77 p6_77 b7 b8 checks6_77 exhaust6_77


private def p6_78v0 : BulkBits.Packet := ⟨#[0x8895a,0x40895a,0x1008552,0x2008552,0x273ea,0x4724e,0x17436,0x10000009f3e,0x20000009e8a,0x400000a61a,0x80000009e8a,0x100000009f3e,0x80739a,0x200000009c8e,0x10724e,0x2073ea,0x1000009aea,0x2000009aea,0x800000a616,0x4000000a616,0x4008526,0x8008526,0x80000000a0d6,0x40008822,0x80008812,0x200000000a69e,0x100087ea,0x100000000a0d6,0x400000009e9e,0x2000891e,0x200008812,0x400008822,0x800008ab6,0x400000000a69e,0x10000891e],[0x7ffffffff,0x2c3f3ddf0,0x1d5c0fff7,0x0,0x7ffffffff,0x6ffff43df,0xfffff,0x2037d070,0x7ffffffff,0x3ff73fcf,0x0,0x47effc273,0x7ffffffff,0xf,0x4303f0000,0xc73cfff,0x7ffffffff,0x0,0x1106c5,0x110031,0x7ffffffff,0x0,0x0,0x0,0x7ffffffff,0x0,0x0,0x0]⟩

private theorem p6_78v0_ok : p6_78v0.check ((Seven.keep6[78]?).getD []) (SmallPackets.proposed 7 Eight.codes7) := by decide +kernel

private theorem p6_78v0_refs : p6_78v0.items.toList.all (fun e => SmallPackets.permitted 7 Eight.codes7 (BulkBits.ref e)) := by decide +kernel

private def p6_78 : Array (SmallPackets.Checked 7 Eight.codes7 ((Seven.keep6[78]?).getD [])) := #[⟨p6_78v0,p6_78v0_ok,p6_78v0_refs⟩]

private def t6_78c0 : Array Cell := #[⟨0,34359738367,words58 35 0x212200000000000648400000000001b2000000000000587c00000000001c1e00000000000347400000000000b1c00000000000286c0000000000131a0000000000020640000000000071800000000000485c000000000009160000000000044540000000000101400000000000804c00000000001f120000000000078440000000000221000000000000603c0000000000170e00000000000743400000000001a0c00000000000542c0000000000140a000000000000c240000000000020800000000000301c00000000000106000000000003c1400000000000e0400000000000000c0000000000050200000000000100400000000000600⟩]

private theorem t6_78c0_ok : t6_78c0.toList.all (genericCheckCell (SmallPackets.accepts 7 1 Eight.codes7 ((Seven.keep6[78]?).getD []) p6_78)) := by decide +kernel

private def t6_78 : Table := ⟨t6_78c0,#[1,0,0,0,0],1⟩

private theorem checks6_78 : t6_78.cells.toList.all (genericCheckCell (SmallPackets.accepts 7 1 Eight.codes7 ((Seven.keep6[78]?).getD []) p6_78)) := t6_78c0_ok

private theorem exhaust6_78 : scan t6_78 1 0 [0] :=
  (scanStrict_eq 35 t6_78 1 0 [0]).symm.trans (by decide +kernel)

theorem row6_78 (b7 : Bad7) (b8 : Bad8) : Row 7 1 Eight.codes7 ((Seven.keep6[78]?).getD []) :=
  SmallPackets.row_checked t6_78 p6_78 b7 b8 checks6_78 exhaust6_78


private def p6_79v0 : BulkBits.Packet := ⟨#[0x2008546,0x866e6,0x20000009d22,0x466ea,0x2073be,0x4073ba,0x100000009d5a,0x8073a2,0x100723e,0x200000009ca6,0x13eaa,0x2000009cfe,0x400000a052,0x23eba,0x800000a482,0x1000000a2de,0x1052ae,0x8000000a4fe,0x4000000a876,0x800089e6,0x800730e,0x10007406,0x100000000a1ba,0x200074fa,0x4000754e,0x200000000a8ae,0x40051c6,0x1000009dba,0x2000089ca,0x80000000a692,0x10000893e,0x40000000a4a2,0x4000089ee,0x400000000a6d6,0x800008a6e],[0x7ffffffff,0x3db3f9b0,0x3f003ff,0x0,0x7ffffffff,0x3fc7f007f,0x7fffe,0x40e916e98,0x7ffffffff,0x8fc0f,0x0,0xfc072400,0x7ffffffff,0x1,0xc0050000,0xc011c06,0x7ffffffff,0x0,0x0,0x0,0x7ffffffff,0x0,0x0,0x0,0x7ffffffff,0x0,0x0,0x0]⟩

private theorem p6_79v0_ok : p6_79v0.check ((Seven.keep6[79]?).getD []) (SmallPackets.proposed 7 Eight.codes7) := by decide +kernel

private theorem p6_79v0_refs : p6_79v0.items.toList.all (fun e => SmallPackets.permitted 7 Eight.codes7 (BulkBits.ref e)) := by decide +kernel

private def p6_79 : Array (SmallPackets.Checked 7 Eight.codes7 ((Seven.keep6[79]?).getD [])) := #[⟨p6_79v0,p6_79v0_ok,p6_79v0_refs⟩]

private def t6_79c0 : Array Cell := #[⟨0,34359738367,words58 35 0x21220000000000064840000000000162000000000000747c00000000001f1e0000000000024740000000000061c00000000000446c0000000000121a00000000000086400000000000f1800000000000385c00000000000c16000000000002c5400000000001b1400000000000884c0000000000201200000000000704400000000001e10000000000004c3c0000000000180e000000000005c340000000000150c00000000000502c00000000001a0a00000000000002400000000000808000000000001c1c000000000005060000000000010140000000000100400000000000040c0000000000030200000000000340400000000000a00⟩]

private theorem t6_79c0_ok : t6_79c0.toList.all (genericCheckCell (SmallPackets.accepts 7 1 Eight.codes7 ((Seven.keep6[79]?).getD []) p6_79)) := by decide +kernel

private def t6_79 : Table := ⟨t6_79c0,#[1,0,0,0,0],1⟩

private theorem checks6_79 : t6_79.cells.toList.all (genericCheckCell (SmallPackets.accepts 7 1 Eight.codes7 ((Seven.keep6[79]?).getD []) p6_79)) := t6_79c0_ok

private theorem exhaust6_79 : scan t6_79 1 0 [0] :=
  (scanStrict_eq 35 t6_79 1 0 [0]).symm.trans (by decide +kernel)

theorem row6_79 (b7 : Bad7) (b8 : Bad8) : Row 7 1 Eight.codes7 ((Seven.keep6[79]?).getD []) :=
  SmallPackets.row_checked t6_79 p6_79 b7 b8 checks6_79 exhaust6_79


private def p6_80v0 : BulkBits.Packet := ⟨#[0x10a91,0x1000000e15,0x40841,0x80741a,0x100734a,0x20073fe,0x20000000a16a,0x23ed6,0x200074c6,0x800000a6da,0x1000000a35a,0x2000000a67e,0x83ec6,0x103ece,0x4000000a63a,0x8000000a3a2,0x203ede,0x10000000a63e,0x403ed2,0x40007566,0x80007522,0x200000000a8da,0x4003ef2,0x100007506,0x40000000a85a,0x20000756e,0x80000000a956,0x8003efa,0x40000751e,0x800008a76,0x2000009a46,0x100000000a8b2,0x400000000a8d2,0x10003f12,0x4000009a56],[0x7ffffffff,0x7c8e79f,0x38007c,0x0,0x7ffffffff,0x7,0x7ffff,0x1f9f36be8,0x7ffffffff,0x1f8f,0x0,0x402087,0x7ffffffff,0x3,0x7,0x3,0x7ffffffff,0x0,0x3,0x3,0x7ffffffff,0x2,0x1,0x0,0x7ffffffff,0x0,0x0,0x0]⟩

private theorem p6_80v0_ok : p6_80v0.check ((Seven.keep6[80]?).getD []) (SmallPackets.proposed 7 Eight.codes7) := by decide +kernel

private theorem p6_80v0_refs : p6_80v0.items.toList.all (fun e => SmallPackets.permitted 7 Eight.codes7 (BulkBits.ref e)) := by decide +kernel

private def p6_80 : Array (SmallPackets.Checked 7 Eight.codes7 ((Seven.keep6[80]?).getD [])) := #[⟨p6_80v0,p6_80v0_ok,p6_80v0_refs⟩]

private def t6_80c0 : Array Cell := #[⟨0,34359738367,words58 35 0x202200000000000548400000000001f2000000000000687c0000000000181e0000000000018740000000000111c000000000003c6c00000000000e1a000000000002c6400000000000a1800000000000245c000000000022160000000000078540000000000011400000000000744c00000000001c120000000000064440000000000171000000000000503c0000000000130e0000000000020340000000000210c000000000006c2c0000000000160a00000000000142400000000000408000000000000c1c0000000000120600000000000401400000000000d0400000000000300c00000000000202000000000001c0400000000000000⟩]

private theorem t6_80c0_ok : t6_80c0.toList.all (genericCheckCell (SmallPackets.accepts 7 1 Eight.codes7 ((Seven.keep6[80]?).getD []) p6_80)) := by decide +kernel

private def t6_80 : Table := ⟨t6_80c0,#[1,0,0,0,0],1⟩

private theorem checks6_80 : t6_80.cells.toList.all (genericCheckCell (SmallPackets.accepts 7 1 Eight.codes7 ((Seven.keep6[80]?).getD []) p6_80)) := t6_80c0_ok

private theorem exhaust6_80 : scan t6_80 1 0 [0] :=
  (scanStrict_eq 35 t6_80 1 0 [0]).symm.trans (by decide +kernel)

theorem row6_80 (b7 : Bad7) (b8 : Bad8) : Row 7 1 Eight.codes7 ((Seven.keep6[80]?).getD []) :=
  SmallPackets.row_checked t6_80 p6_80 b7 b8 checks6_80 exhaust6_80


private def p6_81v0 : BulkBits.Packet := ⟨#[0x100039c,0x2000330,0x20000039c,0x400000330,0x8000003a0,0x80130,0x4000000510,0x4001f4,0x10000130,0x40000140,0x2000000000528,0x8000013c,0x16482,0x26316,0x463f6,0x10638e,0x20640a,0x10000000a15a,0x806392,0x100000a05a,0x200000a09a,0x800000a50e,0x8000000a52e,0x4000000a62a,0x20000000a53a,0x1000000a59e,0x4006426,0x80000000a196,0x800644a,0x200064c2,0x1000064a2,0x400000000a6e6,0x400000000e81,0x2000000a0a2,0x100000000a1ca],[0x1ffffffff,0xc4880c5,0x63c07f160,0xfff,0x7ffffffff,0x6dec3ffe3,0x201ffffff,0x7ff,0x7ffffffff,0x202387fff,0x1f,0xe40b1e0,0x7ffffffff,0xff,0x1e0,0x200181fff,0x7ffffffff,0x0,0x80fff,0x20,0x7ffffffff,0xfff,0x0,0x20,0x7ffffffff,0x0,0x0,0x0]⟩

private theorem p6_81v0_ok : p6_81v0.check ((Seven.keep6[81]?).getD []) (SmallPackets.proposed 7 Eight.codes7) := by decide +kernel

private theorem p6_81v0_refs : p6_81v0.items.toList.all (fun e => SmallPackets.permitted 7 Eight.codes7 (BulkBits.ref e)) := by decide +kernel

private def p6_81 : Array (SmallPackets.Checked 7 Eight.codes7 ((Seven.keep6[81]?).getD [])) := #[⟨p6_81v0,p6_81v0_ok,p6_81v0_refs⟩]

private def t6_81c0 : Array Cell := #[⟨0,34359738367,words58 35 0x1f2200000000000288400000000002220000000000006c7c0000000000201e0000000000060740000000000111c00000000000586c0000000000171a0000000000084640000000000191800000000000545c000000000006160000000000050540000000000131400000000000104c0000000000031200000000000084400000000001e10000000000002c3c0000000000090e0000000000074340000000000080c00000000000702c00000000001a0a0000000000004240000000000000800000000000481c0000000000070600000000000401400000000000f0400000000000140c00000000000e0200000000000340400000000000c00⟩]

private theorem t6_81c0_ok : t6_81c0.toList.all (genericCheckCell (SmallPackets.accepts 7 1 Eight.codes7 ((Seven.keep6[81]?).getD []) p6_81)) := by decide +kernel

private def t6_81 : Table := ⟨t6_81c0,#[1,0,0,0,0],1⟩

private theorem checks6_81 : t6_81.cells.toList.all (genericCheckCell (SmallPackets.accepts 7 1 Eight.codes7 ((Seven.keep6[81]?).getD []) p6_81)) := t6_81c0_ok

private theorem exhaust6_81 : scan t6_81 1 0 [0] :=
  (scanStrict_eq 35 t6_81 1 0 [0]).symm.trans (by decide +kernel)

theorem row6_81 (b7 : Bad7) (b8 : Bad8) : Row 7 1 Eight.codes7 ((Seven.keep6[81]?).getD []) :=
  SmallPackets.row_checked t6_81 p6_81 b7 b8 checks6_81 exhaust6_81


private def p6_82v0 : BulkBits.Packet := ⟨#[0x46716,0x20000009e7e,0x20089f6,0x86716,0x13eca,0x200000a34a,0x800000a11e,0x20755a,0x407502,0x10000000a8ca,0x80740e,0x1007316,0x20000000a1ce,0x400000a11e,0x23eca,0x1000000a34a,0x1051d2,0x1000009da2,0x8000000a496,0x1000089c2,0x4000000a686,0x400008a7e,0x400000000a576,0x800089f6,0x8007316,0x1000740e,0x100000000a1ce,0x20007502,0x4000755a,0x200000000a8ca,0x40051d2,0x2000089c2,0x80000000a686,0x40000000a496,0x800008a7e],[0x7ffffffff,0x1db07ede0,0x3f001fff,0x0,0x7ffffffff,0x3c7bf038f,0x7ffffb,0x4690354f5,0x7ffffffff,0x80e07f,0x0,0x3c01f4010,0x7ffffffff,0x7,0x200190000,0x12038,0x7ffffffff,0x0,0x0,0x0,0x7ffffffff,0x0,0x0,0x0,0x7ffffffff,0x0,0x0,0x0]⟩

private theorem p6_82v0_ok : p6_82v0.check ((Seven.keep6[82]?).getD []) (SmallPackets.proposed 7 Eight.codes7) := by decide +kernel

private theorem p6_82v0_refs : p6_82v0.items.toList.all (fun e => SmallPackets.permitted 7 Eight.codes7 (BulkBits.ref e)) := by decide +kernel

private def p6_82 : Array (SmallPackets.Checked 7 Eight.codes7 ((Seven.keep6[82]?).getD [])) := #[⟨p6_82v0,p6_82v0_ok,p6_82v0_refs⟩]

private def t6_82c0 : Array Cell := #[⟨0,34359738367,words58 35 0x162200000000000748400000000001a2000000000000807c0000000000211e0000000000030740000000000091c00000000000486c0000000000141a00000000000046400000000000f1800000000000185c00000000000d160000000000014540000000000111400000000000884c00000000001512000000000007c4400000000001310000000000005c3c00000000001c0e000000000006c340000000000190c00000000000602c00000000001e0a00000000000082400000000000b0800000000000281c00000000000806000000000001c1400000000001004000000000000c0c0000000000000200000000000380400000000000400⟩]

private theorem t6_82c0_ok : t6_82c0.toList.all (genericCheckCell (SmallPackets.accepts 7 1 Eight.codes7 ((Seven.keep6[82]?).getD []) p6_82)) := by decide +kernel

private def t6_82 : Table := ⟨t6_82c0,#[1,0,0,0,0],1⟩

private theorem checks6_82 : t6_82.cells.toList.all (genericCheckCell (SmallPackets.accepts 7 1 Eight.codes7 ((Seven.keep6[82]?).getD []) p6_82)) := t6_82c0_ok

private theorem exhaust6_82 : scan t6_82 1 0 [0] :=
  (scanStrict_eq 35 t6_82 1 0 [0]).symm.trans (by decide +kernel)

theorem row6_82 (b7 : Bad7) (b8 : Bad8) : Row 7 1 Eight.codes7 ((Seven.keep6[82]?).getD []) :=
  SmallPackets.row_checked t6_82 p6_82 b7 b8 checks6_82 exhaust6_82


private def p6_83v0 : BulkBits.Packet := ⟨#[0x10003e0,0x20003e0,0x800000400,0x802ec,0x4002ec,0x4000033c,0x80000294,0x200000294,0x40000033c,0x4000000458,0x10000000544,0x100000000544,0x10000088,0x46766,0x2000000a15e,0x2067ee,0x8067aa,0x200000009fa6,0x2000009f72,0x13b9e,0x23ce2,0x800000a62e,0x103cde,0x4000000a6be,0x8000000a54e,0x800678a,0x200067e6,0x200000000a976,0x4003d2e,0x1000009a32,0x1000067ea,0x40000000a8a2,0x400000000a97a,0x100000000a1da,0x80000000a93e],[0x1ffffffff,0x430500c18,0x20e03e407,0x1fff,0x7ffffffff,0x20200ec1f,0x1ffffff,0xc6a5a6a9,0x7ffffffff,0x3c7fff,0x1ff,0x200,0x7ffffffff,0xdff,0x0,0xc1fff,0x7ffffffff,0x0,0x1fff,0x269,0x7ffffffff,0x1fff,0x0,0x200,0x7ffffffff,0x0,0x0,0x0]⟩

private theorem p6_83v0_ok : p6_83v0.check ((Seven.keep6[83]?).getD []) (SmallPackets.proposed 7 Eight.codes7) := by decide +kernel

private theorem p6_83v0_refs : p6_83v0.items.toList.all (fun e => SmallPackets.permitted 7 Eight.codes7 (BulkBits.ref e)) := by decide +kernel

private def p6_83 : Array (SmallPackets.Checked 7 Eight.codes7 ((Seven.keep6[83]?).getD [])) := #[⟨p6_83v0,p6_83v0_ok,p6_83v0_refs⟩]

private def t6_83c0 : Array Cell := #[⟨0,34359738367,words58 35 0x2022000000000006c840000000000212000000000000887c00000000001f1e00000000000447400000000000b1c00000000000606c0000000000171a00000000000386400000000000a1800000000000545c0000000000091600000000000485400000000001d1400000000000084c00000000000812000000000001c4400000000001e1000000000000183c0000000000050e00000000000683400000000000c0c00000000000642c00000000001c0a0000000000004240000000000000800000000000401c00000000000406000000000003c1400000000001604000000000000c0c00000000000d0200000000000500400000000001300⟩]

private theorem t6_83c0_ok : t6_83c0.toList.all (genericCheckCell (SmallPackets.accepts 7 1 Eight.codes7 ((Seven.keep6[83]?).getD []) p6_83)) := by decide +kernel

private def t6_83 : Table := ⟨t6_83c0,#[1,0,0,0,0],1⟩

private theorem checks6_83 : t6_83.cells.toList.all (genericCheckCell (SmallPackets.accepts 7 1 Eight.codes7 ((Seven.keep6[83]?).getD []) p6_83)) := t6_83c0_ok

private theorem exhaust6_83 : scan t6_83 1 0 [0] :=
  (scanStrict_eq 35 t6_83 1 0 [0]).symm.trans (by decide +kernel)

theorem row6_83 (b7 : Bad7) (b8 : Bad8) : Row 7 1 Eight.codes7 ((Seven.keep6[83]?).getD []) :=
  SmallPackets.row_checked t6_83 p6_83 b7 b8 checks6_83 exhaust6_83


end ThreeProblems.FCExact.Eight.S7
