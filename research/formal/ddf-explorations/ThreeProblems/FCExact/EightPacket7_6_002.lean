import FCExact.BulkSmall
import FCExact.EightData7

namespace ThreeProblems.FCExact.Eight.S7
open ThreeProblems.FCExact ThreeProblems.FCExact.SmallCoverage ThreeProblems.FCSeedEight
set_option maxRecDepth 131072
set_option maxHeartbeats 0


private def p6_24v0 : BulkBits.Packet := ⟨#[0x400424,0x1000424,0x2000424,0x200000188,0x400000188,0x800000188,0x1000038c,0x4000038c,0x8000038c,0x1000037ca,0x80000000188,0x100000000188,0x200000000188,0x400000038c,0x800000000424,0x1000000000424,0x1000000038c,0x80028,0x2000000038c,0x2000000000424,0x1031a2,0x2031a2,0x8031a2,0x4008036,0x8008036,0x20008036,0x400000037ca,0x1146a,0x2146a,0x4146a,0x1000008036,0x2000008036,0x8000008036,0x400000005ede,0x4000000005ee2],[0x3ffffffff,0x120c0,0x1c3801c3f,0x3fffdff,0x7ffffffff,0xf9b0fc7f,0x47fffff,0xfe1c0,0x7ffffffff,0x380ffdff,0x3ff,0x589feddf,0x7ffffffff,0x7,0x440b,0x80ffdff,0x7ffffffff,0x7,0xffdff,0xfe1c7,0x7ffffffff,0xffdff,0x1,0x7,0x7ffffffff,0x0,0x0,0x0]⟩

private theorem p6_24v0_ok : p6_24v0.check ((Seven.keep6[24]?).getD []) (SmallPackets.proposed 7 Eight.codes7) := by decide +kernel

private theorem p6_24v0_refs : p6_24v0.items.toList.all (fun e => SmallPackets.permitted 7 Eight.codes7 (BulkBits.ref e)) := by decide +kernel

private def p6_24 : Array (SmallPackets.Checked 7 Eight.codes7 ((Seven.keep6[24]?).getD [])) := #[⟨p6_24v0,p6_24v0_ok,p6_24v0_refs⟩]

private def t6_24c0 : Array Cell := #[⟨0,34359738367,words58 35 0x2222000000000004c8400000000000f2000000000000387c0000000000211e00000000000307400000000000b1c00000000000286c00000000001a1a0000000000048640000000000101800000000000805c00000000000d16000000000007c5400000000001e1400000000000144c00000000000412000000000000c440000000000091000000000000203c0000000000070e0000000000064340000000000060c00000000000602c0000000000170a0000000000008240000000000010800000000000581c000000000000060000000000054140000000000140400000000000440c00000000001d0200000000000700400000000001b00⟩]

private theorem t6_24c0_ok : t6_24c0.toList.all (genericCheckCell (SmallPackets.accepts 7 1 Eight.codes7 ((Seven.keep6[24]?).getD []) p6_24)) := by decide +kernel

private def t6_24 : Table := ⟨t6_24c0,#[1,0,0,0,0],1⟩

private theorem checks6_24 : t6_24.cells.toList.all (genericCheckCell (SmallPackets.accepts 7 1 Eight.codes7 ((Seven.keep6[24]?).getD []) p6_24)) := t6_24c0_ok

private theorem exhaust6_24 : scan t6_24 1 0 [0] :=
  (scanStrict_eq 35 t6_24 1 0 [0]).symm.trans (by decide +kernel)

theorem row6_24 (b7 : Bad7) (b8 : Bad8) : Row 7 1 Eight.codes7 ((Seven.keep6[24]?).getD []) :=
  SmallPackets.row_checked t6_24 p6_24 b7 b8 checks6_24 exhaust6_24


private def p6_25v0 : BulkBits.Packet := ⟨#[0x109b5,0x209b5,0x2007d0e,0x4188e,0x81842,0x80007d0e,0x2055f6,0x405dae,0x8055f6,0x1005dae,0x80055f6,0x10005dae,0x200055f6,0x40005dae,0x4000036fa,0x8000036fa,0x103636,0x100002cfa,0x4003636,0x2000036ee,0x4000000003702,0x100000007d46,0x200000007d46,0x40000005606,0x80000005dc2,0x1000000007d46,0x2000000007d46,0x400000005606,0x800000005dc2,0x2000000075e,0x2000001d26,0x4000001d1a,0x8000001d26,0x10000001d1a,0x1000006a6a],[0x7ffffffff,0x3,0x2660ffe7,0x1fe10003,0x7ffffffff,0x2220403f,0x3e1fffffc,0x148821548,0x7ffffffff,0x3e0003fff,0x1fffdc,0x3,0x7ffffffff,0x3ff,0x3,0xc0000cdb,0x7ffffffff,0x3f,0x3,0x1b,0x7ffffffff,0x0,0x1,0x0,0x7ffffffff,0x0,0x0,0x0]⟩

private theorem p6_25v0_ok : p6_25v0.check ((Seven.keep6[25]?).getD []) (SmallPackets.proposed 7 Eight.codes7) := by decide +kernel

private theorem p6_25v0_refs : p6_25v0.items.toList.all (fun e => SmallPackets.permitted 7 Eight.codes7 (BulkBits.ref e)) := by decide +kernel

private def p6_25 : Array (SmallPackets.Checked 7 Eight.codes7 ((Seven.keep6[25]?).getD [])) := #[⟨p6_25v0,p6_25v0_ok,p6_25v0_refs⟩]

private def t6_25c0 : Array Cell := #[⟨0,34359738367,words58 35 0x14220000000000068840000000000192000000000000707c00000000001b1e0000000000058740000000000151c00000000000606c0000000000171a0000000000074640000000000211800000000000805c00000000001f1600000000000785400000000002214000000000003c4c00000000000e12000000000004c440000000000111000000000000143c00000000000d0e00000000000303400000000000b0c00000000000282c0000000000120a0000000000008240000000000090800000000000201c000000000007060000000000018140000000000100400000000000100c0000000000030200000000000040400000000000000⟩]

private theorem t6_25c0_ok : t6_25c0.toList.all (genericCheckCell (SmallPackets.accepts 7 1 Eight.codes7 ((Seven.keep6[25]?).getD []) p6_25)) := by decide +kernel

private def t6_25 : Table := ⟨t6_25c0,#[1,0,0,0,0],1⟩

private theorem checks6_25 : t6_25.cells.toList.all (genericCheckCell (SmallPackets.accepts 7 1 Eight.codes7 ((Seven.keep6[25]?).getD []) p6_25)) := t6_25c0_ok

private theorem exhaust6_25 : scan t6_25 1 0 [0] :=
  (scanStrict_eq 35 t6_25 1 0 [0]).symm.trans (by decide +kernel)

theorem row6_25 (b7 : Bad7) (b8 : Bad8) : Row 7 1 Eight.codes7 ((Seven.keep6[25]?).getD []) :=
  SmallPackets.row_checked t6_25 p6_25 b7 b8 checks6_25 exhaust6_25


private def p6_26v0 : BulkBits.Packet := ⟨#[0x100000f1e,0x40000360a,0x20000343e,0x80000360a,0x405cf2,0x1005cf2,0x200910e,0x2069a2,0x1048ca,0x8069a2,0x10005cf2,0x40005cf2,0x8000910e,0x80069a2,0x40048ca,0x200069a2,0x8404a,0x1596e,0x4000005672,0x2596e,0x10000005672,0x200000007c6,0x100000005892,0x80000008e1a,0x200000005892,0x20000039a6,0x100000964e,0x80000039a6,0x40000009572,0x1000000005892,0x800000008e1a,0x2000000005892,0x400000009572,0x4000000008e22,0x40095],[0x7ffffffff,0x1bf40e38b,0xe1feefb0,0xfff0,0x7ffffffff,0x370ff5d77,0x1fff038f,0x51e0ae381,0x7ffffffff,0xe3f1c70,0xf,0x35a87efb5,0x7ffffffff,0x10070,0x110000001,0x61f2490,0x7ffffffff,0x0,0x41f0000,0x10000,0x7ffffffff,0x0,0x0,0x0,0x7ffffffff,0x0,0x0,0x0]⟩

private theorem p6_26v0_ok : p6_26v0.check ((Seven.keep6[26]?).getD []) (SmallPackets.proposed 7 Eight.codes7) := by decide +kernel

private theorem p6_26v0_refs : p6_26v0.items.toList.all (fun e => SmallPackets.permitted 7 Eight.codes7 (BulkBits.ref e)) := by decide +kernel

private def p6_26 : Array (SmallPackets.Checked 7 Eight.codes7 ((Seven.keep6[26]?).getD [])) := #[⟨p6_26v0,p6_26v0_ok,p6_26v0_refs⟩]

private def t6_26c0 : Array Cell := #[⟨0,34359738367,words58 35 0x2122000000000007c8400000000001d2000000000000787c0000000000201e0000000000060740000000000161c000000000005c6c00000000001c1a00000000000546400000000001418000000000006c5c0000000000121600000000000645400000000001a14000000000000c4c000000000001120000000000008440000000000001000000000000303c00000000000b0e000000000003c3400000000000a0c00000000000342c00000000000e0a0000000000018240000000000050800000000000241c00000000000406000000000001c140000000000080400000000000400c00000000002202000000000004c0400000000001100⟩]

private theorem t6_26c0_ok : t6_26c0.toList.all (genericCheckCell (SmallPackets.accepts 7 1 Eight.codes7 ((Seven.keep6[26]?).getD []) p6_26)) := by decide +kernel

private def t6_26 : Table := ⟨t6_26c0,#[1,0,0,0,0],1⟩

private theorem checks6_26 : t6_26.cells.toList.all (genericCheckCell (SmallPackets.accepts 7 1 Eight.codes7 ((Seven.keep6[26]?).getD []) p6_26)) := t6_26c0_ok

private theorem exhaust6_26 : scan t6_26 1 0 [0] :=
  (scanStrict_eq 35 t6_26 1 0 [0]).symm.trans (by decide +kernel)

theorem row6_26 (b7 : Bad7) (b8 : Bad8) : Row 7 1 Eight.codes7 ((Seven.keep6[26]?).getD []) :=
  SmallPackets.row_checked t6_26 p6_26 b7 b8 checks6_26 exhaust6_26


private def p6_27v0 : BulkBits.Packet := ⟨#[0x8000036fe,0x20090f6,0x806a4e,0x1007c76,0x800090f6,0x20006a4e,0x40007c76,0x4000036f6,0x100001c76,0x200003606,0x40526,0x8050a,0x207782,0x407d1a,0x2356e,0x1054ae,0x8007782,0x10007d1a,0x40054ae,0x200000007d2,0x100000004d56,0x200000004d5a,0x2000001e9a,0x118c2,0x4000001e7a,0x8000002f22,0x10000002eaa,0x400000078ee,0x800000079d2,0x1000000004d56,0x2000000004d5a,0x1000007d8a,0x4000000078ee,0x8000000079d2,0x4000000006e66],[0x7ffffffff,0x31e00036c,0x603b3c01,0x7fc00,0x7ffffffff,0x201b3c92,0x1ff8ffff,0x18a45d524,0x7ffffffff,0x7c84c7e,0x3ff,0x8004c000,0x7ffffffff,0xe,0x0,0x1c00000,0x7ffffffff,0x0,0x0,0x0,0x7ffffffff,0x0,0x0,0x0,0x7ffffffff,0x0,0x0,0x0]⟩

private theorem p6_27v0_ok : p6_27v0.check ((Seven.keep6[27]?).getD []) (SmallPackets.proposed 7 Eight.codes7) := by decide +kernel

private theorem p6_27v0_refs : p6_27v0.items.toList.all (fun e => SmallPackets.permitted 7 Eight.codes7 (BulkBits.ref e)) := by decide +kernel

private def p6_27 : Array (SmallPackets.Checked 7 Eight.codes7 ((Seven.keep6[27]?).getD [])) := #[⟨p6_27v0,p6_27v0_ok,p6_27v0_refs⟩]

private def t6_27c0 : Array Cell := #[⟨0,34359738367,words58 35 0x222200000000000788400000000001d2000000000000847c0000000000201e0000000000054740000000000141c00000000000706c00000000001b1a000000000004c6400000000001a1800000000000645c0000000000181600000000000585400000000001f1400000000000004c000000000007120000000000024440000000000081000000000000103c0000000000060e0000000000014340000000000110c00000000000402c0000000000120a0000000000004240000000000030800000000000081c00000000000d0600000000000301400000000000f04000000000002c0c00000000000a0200000000000380400000000001700⟩]

private theorem t6_27c0_ok : t6_27c0.toList.all (genericCheckCell (SmallPackets.accepts 7 1 Eight.codes7 ((Seven.keep6[27]?).getD []) p6_27)) := by decide +kernel

private def t6_27 : Table := ⟨t6_27c0,#[1,0,0,0,0],1⟩

private theorem checks6_27 : t6_27.cells.toList.all (genericCheckCell (SmallPackets.accepts 7 1 Eight.codes7 ((Seven.keep6[27]?).getD []) p6_27)) := t6_27c0_ok

private theorem exhaust6_27 : scan t6_27 1 0 [0] :=
  (scanStrict_eq 35 t6_27 1 0 [0]).symm.trans (by decide +kernel)

theorem row6_27 (b7 : Bad7) (b8 : Bad8) : Row 7 1 Eight.codes7 ((Seven.keep6[27]?).getD []) :=
  SmallPackets.row_checked t6_27 p6_27 b7 b8 checks6_27 exhaust6_27


private def p6_28v0 : BulkBits.Packet := ⟨#[0x101a62,0x201c2e,0x403582,0x801c2e,0x1003582,0x2003662,0x1000011fa,0x2000038d2,0x4000039fe,0x8000039fe,0x41722,0x8173a,0x800091fe,0x10c7a,0x8006d9a,0x10007f62,0x1000000007f06,0x20c7a,0x20006d9a,0x40007f62,0x2000000007f06,0x4004bc2,0x800000006166,0x4000000005fb2,0x40000008ce2,0x80000008e2a,0x100000006e62,0x200000006e62,0x200000042ee,0x2000005796,0x40000057ee,0x8000005796,0x100000057ee,0x1000009632,0x400000008d06],[0x7ffffffff,0x3e02cc01f,0x1e01fe000,0xfffc3f,0x7ffffffff,0x67761ddc7,0xf0003ff,0x2a026640b,0x7ffffffff,0x10001c00,0x3ff,0x6036220c1,0x7ffffffff,0x0,0x401000040,0x2000,0x7ffffffff,0x0,0x0,0x0,0x7ffffffff,0x0,0x0,0x0,0x7ffffffff,0x0,0x0,0x0]⟩

private theorem p6_28v0_ok : p6_28v0.check ((Seven.keep6[28]?).getD []) (SmallPackets.proposed 7 Eight.codes7) := by decide +kernel

private theorem p6_28v0_refs : p6_28v0.items.toList.all (fun e => SmallPackets.permitted 7 Eight.codes7 (BulkBits.ref e)) := by decide +kernel

private def p6_28 : Array (SmallPackets.Checked 7 Eight.codes7 ((Seven.keep6[28]?).getD [])) := #[⟨p6_28v0,p6_28v0_ok,p6_28v0_refs⟩]

private def t6_28c0 : Array Cell := #[⟨0,34359738367,words58 35 0x17220000000000050840000000000102000000000000587c0000000000221e000000000006c7400000000001a1c00000000000646c0000000000181a00000000000706400000000002018000000000007c5c00000000001e160000000000074540000000000211400000000000244c00000000000812000000000001c440000000000061000000000000303c0000000000130e00000000000483400000000000f0c00000000000382c0000000000150a00000000000142400000000000408000000000000c1c0000000000020600000000000041400000000000004000000000002c0c00000000000a0200000000000440400000000000d00⟩]

private theorem t6_28c0_ok : t6_28c0.toList.all (genericCheckCell (SmallPackets.accepts 7 1 Eight.codes7 ((Seven.keep6[28]?).getD []) p6_28)) := by decide +kernel

private def t6_28 : Table := ⟨t6_28c0,#[1,0,0,0,0],1⟩

private theorem checks6_28 : t6_28.cells.toList.all (genericCheckCell (SmallPackets.accepts 7 1 Eight.codes7 ((Seven.keep6[28]?).getD []) p6_28)) := t6_28c0_ok

private theorem exhaust6_28 : scan t6_28 1 0 [0] :=
  (scanStrict_eq 35 t6_28 1 0 [0]).symm.trans (by decide +kernel)

theorem row6_28 (b7 : Bad7) (b8 : Bad8) : Row 7 1 Eight.codes7 ((Seven.keep6[28]?).getD []) :=
  SmallPackets.row_checked t6_28 p6_28 b7 b8 checks6_28 exhaust6_28


private def p6_29v0 : BulkBits.Packet := ⟨#[0x8050e,0x1007d06,0x2005a72,0x4358e,0x40007d06,0x80005a72,0x202906,0x804a76,0x209a9,0x100431,0x400cf9,0x8002906,0x20004a76,0x10125,0x4000431,0x10000cf9,0x4000031d2,0x80000360e,0x100001c0a,0x4000000003612,0x80000007d12,0x200000007c92,0x40000004a72,0x800000007d12,0x2000000007c92,0x400000004a72,0x40000052ca,0x10000000516,0x1000000000c25,0x2000000c09,0x100000000c25,0x8000003622,0x200000009c5,0x1000000ac1,0x200000d51],[0x3ffffffff,0x4a2441081,0x31db3fff7,0x3f00700,0x7ffffffff,0x70c91e73f,0x4fc7fffff,0x1f24418c8,0x3ffffffff,0x5fc0019ff,0x4000fffcf,0xc90e713,0x3ffffffff,0x4000000ff,0x100,0x74000849,0x3ffffffff,0x40000003f,0x0,0x9,0x3ffffffff,0x0,0x0,0x0,0x3ffffffff,0x0,0x0,0x0]⟩

private theorem p6_29v0_ok : p6_29v0.check ((Seven.keep6[29]?).getD []) (SmallPackets.proposed 7 Eight.codes7) := by decide +kernel

private theorem p6_29v0_refs : p6_29v0.items.toList.all (fun e => SmallPackets.permitted 7 Eight.codes7 (BulkBits.ref e)) := by decide +kernel

private def p6_29 : Array (SmallPackets.Checked 7 Eight.codes7 ((Seven.keep6[29]?).getD [])) := #[⟨p6_29v0,p6_29v0_ok,p6_29v0_refs⟩]

private def t6_29c0 : Array Cell := #[⟨0,34359738367,words58 35 0x132200000000000608400000000001c20000000000005c7c0000000000191e00000000000547400000000001e1c00000000000506c0000000000161a00000000000806400000000001b18000000000007c5c00000000001a160000000000074540000000000211400000000000444c000000000010120000000000088440000000000121000000000000143c0000000000040e00000000000303400000000000f0c000000000002c2c00000000000e0a00000000000082400000000000108000000000001c1c00000000000a060000000000018140000000000090400000000000000c0000000000030200000000000200400000000000d00⟩]

private theorem t6_29c0_ok : t6_29c0.toList.all (genericCheckCell (SmallPackets.accepts 7 1 Eight.codes7 ((Seven.keep6[29]?).getD []) p6_29)) := by decide +kernel

private def t6_29 : Table := ⟨t6_29c0,#[1,0,0,0,0],1⟩

private theorem checks6_29 : t6_29.cells.toList.all (genericCheckCell (SmallPackets.accepts 7 1 Eight.codes7 ((Seven.keep6[29]?).getD []) p6_29)) := t6_29c0_ok

private theorem exhaust6_29 : scan t6_29 1 0 [0] :=
  (scanStrict_eq 35 t6_29 1 0 [0]).symm.trans (by decide +kernel)

theorem row6_29 (b7 : Bad7) (b8 : Bad8) : Row 7 1 Eight.codes7 ((Seven.keep6[29]?).getD []) :=
  SmallPackets.row_checked t6_29 p6_29 b7 b8 checks6_29 exhaust6_29


private def p6_30v0 : BulkBits.Packet := ⟨#[0x40000cd1,0x4000d31,0x20000d31,0x80060e6,0x1210e,0x100078de,0x82102,0x2244a,0x4210a,0x800078d6,0x800000006dd2,0x2000078d6,0x4000042ba,0x8000078de,0x2000000006dd2,0x1000060e6,0x80210e,0x1002102,0x100000000cd1,0x2000000d31,0x40000000d31,0x10000060e6,0x1000000006dd2,0x402102,0x40000078de,0x100000042ba,0x200000078d6,0x80000060e6,0x10210a,0x400000000d15,0x20244a,0x2002102,0x800000078d6,0x4000000006dd2,0x2000000078de],[0x7ffffffff,0x3707723fd,0xf6847da1,0x3fff8,0x7ffffffff,0x17fec9fff,0x1c0007,0x502d819f,0x7ffffffff,0xff807ff,0x7,0x13be88cfb,0x7ffffffff,0x0,0x2820800a,0x1f8047e,0x7ffffffff,0x0,0x380006,0xa,0x7ffffffff,0x180006,0x0,0x0,0x7ffffffff,0x0,0x0,0x0]⟩

private theorem p6_30v0_ok : p6_30v0.check ((Seven.keep6[30]?).getD []) (SmallPackets.proposed 7 Eight.codes7) := by decide +kernel

private theorem p6_30v0_refs : p6_30v0.items.toList.all (fun e => SmallPackets.permitted 7 Eight.codes7 (BulkBits.ref e)) := by decide +kernel

private def p6_30 : Array (SmallPackets.Checked 7 Eight.codes7 ((Seven.keep6[30]?).getD [])) := #[⟨p6_30v0,p6_30v0_ok,p6_30v0_refs⟩]

private def t6_30c0 : Array Cell := #[⟨0,34359738367,words58 35 0x21220000000000038840000000000162000000000000287c00000000001d1e0000000000088740000000000121c00000000000806c0000000000141a00000000000686400000000001918000000000006c5c00000000001816000000000004c540000000000151400000000000344c00000000000c12000000000002c4400000000000f1000000000000243c0000000000000e0000000000008340000000000050c000000000000c2c0000000000010a000000000007c240000000000110800000000000401c0000000000170600000000000781400000000001c0400000000000180c00000000000802000000000001c0400000000000400⟩]

private theorem t6_30c0_ok : t6_30c0.toList.all (genericCheckCell (SmallPackets.accepts 7 1 Eight.codes7 ((Seven.keep6[30]?).getD []) p6_30)) := by decide +kernel

private def t6_30 : Table := ⟨t6_30c0,#[1,0,0,0,0],1⟩

private theorem checks6_30 : t6_30.cells.toList.all (genericCheckCell (SmallPackets.accepts 7 1 Eight.codes7 ((Seven.keep6[30]?).getD []) p6_30)) := t6_30c0_ok

private theorem exhaust6_30 : scan t6_30 1 0 [0] :=
  (scanStrict_eq 35 t6_30 1 0 [0]).symm.trans (by decide +kernel)

theorem row6_30 (b7 : Bad7) (b8 : Bad8) : Row 7 1 Eight.codes7 ((Seven.keep6[30]?).getD []) :=
  SmallPackets.row_checked t6_30 p6_30 b7 b8 checks6_30 exhaust6_30


private def p6_31v0 : BulkBits.Packet := ⟨#[0x800002cea,0x200767e,0x805db6,0x1007d3a,0x20005dbe,0x80000c25,0x40007c36,0x100001c6e,0x200003626,0x20431,0x43206,0x82916,0x1009a9,0x2053ee,0x405ab6,0x1088d,0x4000ac1,0x8008c6a,0x4000009c5,0x10000007d1,0x200000037de,0x100000008e36,0x200000006066,0x2000000d0d,0x4000008f8a,0x80000039e6,0x10000001e82,0x40000007ee2,0x80000006e52,0x100000000943e,0x400000005f96,0x2000000006082,0x800000006e42,0x40000000079fa,0x10000c69],[0x3ffffffff,0x15e0881dc,0xe07f7e01,0x7fe14,0x7ffffffff,0x420bffe22,0x41ff8ffff,0xea5ba497,0x7ffffffff,0x4079b8e7e,0x4000001ff,0x889200,0x7ffffffff,0x8000e,0x808200,0x401888020,0x7ffffffff,0x0,0x80000,0x80000,0x7ffffffff,0x80000,0x0,0x0,0x7ffffffff,0x0,0x0,0x0]⟩

private theorem p6_31v0_ok : p6_31v0.check ((Seven.keep6[31]?).getD []) (SmallPackets.proposed 7 Eight.codes7) := by decide +kernel

private theorem p6_31v0_refs : p6_31v0.items.toList.all (fun e => SmallPackets.permitted 7 Eight.codes7 (BulkBits.ref e)) := by decide +kernel

private def p6_31 : Array (SmallPackets.Checked 7 Eight.codes7 ((Seven.keep6[31]?).getD [])) := #[⟨p6_31v0,p6_31v0_ok,p6_31v0_refs⟩]

private def t6_31c0 : Array Cell := #[⟨0,34359738367,words58 35 0x2122000000000007c8400000000001d2000000000000807c00000000001e1e0000000000058740000000000151c00000000000706c00000000001b1a00000000000506400000000001a1800000000000645c00000000001816000000000005c540000000000131400000000000004c000000000012120000000000020440000000000071000000000000143c0000000000060e0000000000010340000000000220c00000000000442c0000000000100a0000000000004240000000000030800000000000081c00000000000e0600000000000341400000000000c04000000000002c0c00000000000a0200000000000240400000000000f00⟩]

private theorem t6_31c0_ok : t6_31c0.toList.all (genericCheckCell (SmallPackets.accepts 7 1 Eight.codes7 ((Seven.keep6[31]?).getD []) p6_31)) := by decide +kernel

private def t6_31 : Table := ⟨t6_31c0,#[1,0,0,0,0],1⟩

private theorem checks6_31 : t6_31.cells.toList.all (genericCheckCell (SmallPackets.accepts 7 1 Eight.codes7 ((Seven.keep6[31]?).getD []) p6_31)) := t6_31c0_ok

private theorem exhaust6_31 : scan t6_31 1 0 [0] :=
  (scanStrict_eq 35 t6_31 1 0 [0]).symm.trans (by decide +kernel)

theorem row6_31 (b7 : Bad7) (b8 : Bad8) : Row 7 1 Eight.codes7 ((Seven.keep6[31]?).getD []) :=
  SmallPackets.row_checked t6_31 p6_31 b7 b8 checks6_31 exhaust6_31


private def p6_32v0 : BulkBits.Packet := ⟨#[0x17bf6,0x27bf6,0x47bf6,0x87bf6,0x40074e,0x80074e,0x1000074e,0x2000074e,0x100005bf2,0x200005bf2,0x400005bf2,0x800005bf2,0x100935,0x200935,0x1000935,0x2000935,0x4000935,0x8000935,0x40000935,0x80000935,0x400000074e,0x800000074e,0x40000005bf2,0x80000005bf2,0x100000005bf2,0x200000005bf2,0x400000005bf2,0x800000005bf2,0x1000000005bf2,0x2000000005bf2,0x1000000935,0x2000000935,0x4000000006b5e,0x10000000935,0x20000000935],[0x7ffffffff,0x3c0077000,0x3ff00fff,0xff007,0x7ffffffff,0x1ddf337ff,0x3f0ffff,0xddc33700,0x7ffffffff,0x3000ff,0xfff,0x4cf113ff,0x7ffffffff,0x3f,0x46001a7,0x450015f,0x7ffffffff,0x0,0x3,0xf,0x7ffffffff,0x1,0x1,0x0,0x7ffffffff,0x0,0x0,0x0]⟩

private theorem p6_32v0_ok : p6_32v0.check ((Seven.keep6[32]?).getD []) (SmallPackets.proposed 7 Eight.codes7) := by decide +kernel

private theorem p6_32v0_refs : p6_32v0.items.toList.all (fun e => SmallPackets.permitted 7 Eight.codes7 (BulkBits.ref e)) := by decide +kernel

private def p6_32 : Array (SmallPackets.Checked 7 Eight.codes7 ((Seven.keep6[32]?).getD [])) := #[⟨p6_32v0,p6_32v0_ok,p6_32v0_refs⟩]

private def t6_32c0 : Array Cell := #[⟨0,34359738367,words58 35 0x202200000000000748400000000001c20000000000006c7c00000000001a1e0000000000064740000000000181c000000000005c6c0000000000161a0000000000088640000000000211800000000000545c00000000001416000000000007c5400000000001e14000000000002c4c00000000000a1200000000000244400000000000810000000000004c3c0000000000120e000000000001c340000000000060c00000000000442c0000000000100a000000000003c2400000000000e0800000000000141c0000000000040600000000000341400000000000c04000000000000c0c0000000000020200000000000040400000000000000⟩]

private theorem t6_32c0_ok : t6_32c0.toList.all (genericCheckCell (SmallPackets.accepts 7 1 Eight.codes7 ((Seven.keep6[32]?).getD []) p6_32)) := by decide +kernel

private def t6_32 : Table := ⟨t6_32c0,#[1,0,0,0,0],1⟩

private theorem checks6_32 : t6_32.cells.toList.all (genericCheckCell (SmallPackets.accepts 7 1 Eight.codes7 ((Seven.keep6[32]?).getD []) p6_32)) := t6_32c0_ok

private theorem exhaust6_32 : scan t6_32 1 0 [0] :=
  (scanStrict_eq 35 t6_32 1 0 [0]).symm.trans (by decide +kernel)

theorem row6_32 (b7 : Bad7) (b8 : Bad8) : Row 7 1 Eight.codes7 ((Seven.keep6[32]?).getD []) :=
  SmallPackets.row_checked t6_32 p6_32 b7 b8 checks6_32 exhaust6_32


private def p6_33v0 : BulkBits.Packet := ⟨#[0x4000bc5,0x20985,0x100985,0x400003e8,0x2000003e8,0x10018aa,0x20018ae,0x10005bbe,0x80001a2a,0x400001a2a,0x80000070e,0x40b1d,0x80b31,0x200b1d,0x400b31,0x10442,0x800d2a,0x8002a2e,0x2000104e,0x10000104e,0x200000003e8,0x1000000003e8,0x800000006b42,0x400000051a,0x10000005312,0x80000005312,0x200000008c12,0x8000000985,0x100000271a,0x200000366e,0x40000000985,0x100000000557a,0x2000000008c32,0x400000000bc5,0x4000000008c32],[0x7ffffffff,0x2480d0007,0x187c007e6,0x700019,0x7ffffffff,0xcbf07bfe,0x7fbfffff,0x2780f0007,0x7ffffffff,0x39b7f9ff,0xfffe6,0x3f078bf,0x7ffffffff,0x31f87e,0x18,0x30b2f89f,0x7ffffffff,0x1e,0x1030809f,0x10980b,0x7ffffffff,0x300018,0x8000,0x1,0x7ffffffff,0x0,0x0,0x1]⟩

private theorem p6_33v0_ok : p6_33v0.check ((Seven.keep6[33]?).getD []) (SmallPackets.proposed 7 Eight.codes7) := by decide +kernel

private theorem p6_33v0_refs : p6_33v0.items.toList.all (fun e => SmallPackets.permitted 7 Eight.codes7 (BulkBits.ref e)) := by decide +kernel

private def p6_33 : Array (SmallPackets.Checked 7 Eight.codes7 ((Seven.keep6[33]?).getD [])) := #[⟨p6_33v0,p6_33v0_ok,p6_33v0_refs⟩]

private def t6_33c0 : Array Cell := #[⟨0,34359738367,words58 35 0x222200000000000808400000000001f2000000000000587c0000000000211e0000000000068740000000000151c00000000000646c00000000001e1a00000000000506400000000001818000000000006c5c0000000000171600000000000745400000000001c1400000000000284c000000000009120000000000010440000000000131000000000000203c0000000000030e0000000000048340000000000070c00000000000442c0000000000000a0000000000018240000000000050800000000000401c00000000000e060000000000034140000000000020400000000000300c00000000000b0200000000000040400000000000f00⟩]

private theorem t6_33c0_ok : t6_33c0.toList.all (genericCheckCell (SmallPackets.accepts 7 1 Eight.codes7 ((Seven.keep6[33]?).getD []) p6_33)) := by decide +kernel

private def t6_33 : Table := ⟨t6_33c0,#[1,0,0,0,0],1⟩

private theorem checks6_33 : t6_33.cells.toList.all (genericCheckCell (SmallPackets.accepts 7 1 Eight.codes7 ((Seven.keep6[33]?).getD []) p6_33)) := t6_33c0_ok

private theorem exhaust6_33 : scan t6_33 1 0 [0] :=
  (scanStrict_eq 35 t6_33 1 0 [0]).symm.trans (by decide +kernel)

theorem row6_33 (b7 : Bad7) (b8 : Bad8) : Row 7 1 Eight.codes7 ((Seven.keep6[33]?).getD []) :=
  SmallPackets.row_checked t6_33 p6_33 b7 b8 checks6_33 exhaust6_33


private def p6_34v0 : BulkBits.Packet := ⟨#[0x100000dda,0x200002786,0x400002786,0x800000dde,0x1009b5,0x2009b5,0x408b82,0x1006a4a,0x2006a4a,0x40009b5,0x80009b5,0x10008b82,0x40006a4a,0x80006a4a,0x800a41,0x8408a,0x1055a,0x40000007da,0x232c6,0x10000002d6a,0x432c6,0x20000002d6a,0x800000057b6,0x1000000057b6,0x200000008ce6,0x1000003956,0x2000003956,0x8000000ccd,0x40000008cce,0x20000a41,0x8000000057b6,0x10000000057b6,0x2000000008ce6,0x400000008cce,0x4000000006d8a],[0x7ffffffff,0x40e000636,0x1c1ff3180,0x3ff0,0x7ffffffff,0x6f0fffff7,0x1fff000f,0x23e154631,0x7ffffffff,0xe3fbff0,0xf,0x27043def3,0x7ffffffff,0x81c0,0x230004631,0x2363fce71,0x7ffffffff,0x0,0x20c0210,0x2000c630,0x7ffffffff,0x0,0x0,0x4030,0x7ffffffff,0x0,0x0,0x0]⟩

private theorem p6_34v0_ok : p6_34v0.check ((Seven.keep6[34]?).getD []) (SmallPackets.proposed 7 Eight.codes7) := by decide +kernel

private theorem p6_34v0_refs : p6_34v0.items.toList.all (fun e => SmallPackets.permitted 7 Eight.codes7 (BulkBits.ref e)) := by decide +kernel

private def p6_34 : Array (SmallPackets.Checked 7 Eight.codes7 ((Seven.keep6[34]?).getD [])) := #[⟨p6_34v0,p6_34v0_ok,p6_34v0_refs⟩]

private def t6_34c0 : Array Cell := #[⟨0,34359738367,words58 35 0x222200000000000808400000000001f2000000000000787c0000000000211e0000000000060740000000000171c00000000000586c00000000001c1a00000000000546400000000001318000000000006c5c0000000000111600000000000685400000000001914000000000000c4c000000000002120000000000004440000000000001000000000000343c00000000000c0e00000000000743400000000000b0c00000000000282c0000000000090a0000000000020240000000000070800000000000381c0000000000060600000000000141400000000000404000000000003c0c0000000000140200000000000480400000000001000⟩]

private theorem t6_34c0_ok : t6_34c0.toList.all (genericCheckCell (SmallPackets.accepts 7 1 Eight.codes7 ((Seven.keep6[34]?).getD []) p6_34)) := by decide +kernel

private def t6_34 : Table := ⟨t6_34c0,#[1,0,0,0,0],1⟩

private theorem checks6_34 : t6_34.cells.toList.all (genericCheckCell (SmallPackets.accepts 7 1 Eight.codes7 ((Seven.keep6[34]?).getD []) p6_34)) := t6_34c0_ok

private theorem exhaust6_34 : scan t6_34 1 0 [0] :=
  (scanStrict_eq 35 t6_34 1 0 [0]).symm.trans (by decide +kernel)

theorem row6_34 (b7 : Bad7) (b8 : Bad8) : Row 7 1 Eight.codes7 ((Seven.keep6[34]?).getD []) :=
  SmallPackets.row_checked t6_34 p6_34 b7 b8 checks6_34 exhaust6_34


private def p6_35v0 : BulkBits.Packet := ⟨#[0x4006882,0x8006882,0x1000910a,0x20003fba,0x40005cee,0x80005cee,0x100003fba,0x200005cee,0x400005cee,0x800005ade,0x140aa,0x234a6,0x434a6,0x84046,0x1034a6,0x2034a6,0x404046,0x8083c2,0x100761e,0x200761e,0x10000039ae,0x20000039ae,0x40000007aa,0x8000009556,0x1000000566e,0x2000000566e,0x40000009556,0x8000000566e,0x10000000566e,0x200000008dea,0x40000000955a,0x800000005886,0x1000000005886,0x2000000008e16,0x4000000008e16],[0x7ffffffff,0x0,0x3fff00000,0x3ff,0x7ffffffff,0x1dffffdff,0x3ff0dc00,0x0,0x7ffffffff,0x3fffc3f,0x0,0xcdf7fcdf,0x7ffffffff,0xffc00,0x44b2dc4b,0x71fc07,0x7ffffffff,0x0,0x104c01,0x3c00,0x7ffffffff,0x400,0x400,0x0,0x7ffffffff,0x0,0x0,0x0]⟩

private theorem p6_35v0_ok : p6_35v0.check ((Seven.keep6[35]?).getD []) (SmallPackets.proposed 7 Eight.codes7) := by decide +kernel

private theorem p6_35v0_refs : p6_35v0.items.toList.all (fun e => SmallPackets.permitted 7 Eight.codes7 (BulkBits.ref e)) := by decide +kernel

private def p6_35 : Array (SmallPackets.Checked 7 Eight.codes7 ((Seven.keep6[35]?).getD [])) := #[⟨p6_35v0,p6_35v0_ok,p6_35v0_refs⟩]

private def t6_35c0 : Array Cell := #[⟨0,34359738367,words58 35 0x222200000000000848400000000002020000000000007c7c00000000001e1e00000000000747400000000001c1c000000000006c6c00000000001a1a00000000000646400000000001818000000000005c5c000000000016160000000000054540000000000141400000000000244c00000000000812000000000001c440000000000061000000000000143c0000000000040e000000000000c340000000000020c00000000000042c0000000000000a000000000004c240000000000120800000000000441c00000000001006000000000003c1400000000000e0400000000000340c00000000000c02000000000002c0400000000000a00⟩]

private theorem t6_35c0_ok : t6_35c0.toList.all (genericCheckCell (SmallPackets.accepts 7 1 Eight.codes7 ((Seven.keep6[35]?).getD []) p6_35)) := by decide +kernel

private def t6_35 : Table := ⟨t6_35c0,#[1,0,0,0,0],1⟩

private theorem checks6_35 : t6_35.cells.toList.all (genericCheckCell (SmallPackets.accepts 7 1 Eight.codes7 ((Seven.keep6[35]?).getD []) p6_35)) := t6_35c0_ok

private theorem exhaust6_35 : scan t6_35 1 0 [0] :=
  (scanStrict_eq 35 t6_35 1 0 [0]).symm.trans (by decide +kernel)

theorem row6_35 (b7 : Bad7) (b8 : Bad8) : Row 7 1 Eight.codes7 ((Seven.keep6[35]?).getD []) :=
  SmallPackets.row_checked t6_35 p6_35 b7 b8 checks6_35 exhaust6_35


end ThreeProblems.FCExact.Eight.S7
