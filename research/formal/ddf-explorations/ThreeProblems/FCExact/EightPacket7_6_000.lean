import FCExact.BulkSmall
import FCExact.EightData7

namespace ThreeProblems.FCExact.Eight.S7
open ThreeProblems.FCExact ThreeProblems.FCExact.SmallCoverage ThreeProblems.FCSeedEight
set_option maxRecDepth 131072
set_option maxHeartbeats 0


private def p6_0v0 : BulkBits.Packet := ⟨#[0x200be1,0x400be1,0x1009b9,0x2043a,0x8000be1,0x10000be1,0x40009b9,0x2000b09,0x102d9,0x80000b09,0x10009b9,0x8009b9,0x4044a,0x8044a,0x400009b9,0x200009b9,0x100000dc6,0x200000dc6,0x4000003e2,0x8000001a1,0x40000000439,0x80000000439,0x400000000439,0x800000000439,0x100000000411,0x4000000789,0x2000000789,0x1000000592,0x800000598a,0x1000000598a,0x200000001052,0x20000000539,0x1000000000411,0x2000000001052,0x40000000006ea],[0x7ffffffff,0x6f0cc7f,0x2780ffc3b,0xf03000,0x7ffffffff,0x3ef7ffff,0xfe0ffd7f,0x747fbcd77,0x7ffffffff,0xbe0033ff,0xffd08,0x77ffbfeff,0x7ffffffff,0x60033ff,0x1a5146bb,0x10ff0ffff,0x7ffffffff,0x3ff,0x80033ff,0x107f0ffff,0x7ffffffff,0x1111,0x100,0x1300c87,0x7ffffffff,0x100,0x0,0x0]⟩

private theorem p6_0v0_ok : p6_0v0.check ((Seven.keep6[0]?).getD []) (SmallPackets.proposed 7 Eight.codes7) := by decide +kernel

private theorem p6_0v0_refs : p6_0v0.items.toList.all (fun e => SmallPackets.permitted 7 Eight.codes7 (BulkBits.ref e)) := by decide +kernel

private def p6_0 : Array (SmallPackets.Checked 7 Eight.codes7 ((Seven.keep6[0]?).getD [])) := #[⟨p6_0v0,p6_0v0_ok,p6_0v0_refs⟩]

private def t6_0c0 : Array Cell := #[⟨0,34359738367,words58 35 0x222200000000000848400000000002020000000000005c7c0000000000161e0000000000078740000000000181c00000000000546c0000000000141a000000000007c6400000000001d1800000000000705c0000000000191600000000000685400000000001b14000000000004c4c000000000012120000000000044440000000000101000000000000243c00000000000e0e000000000003c340000000000050c00000000000102c0000000000060a000000000001c2400000000000a08000000000002c1c000000000001060000000000000140000000000020400000000000340c00000000000c02000000000000c0400000000000800⟩]

private theorem t6_0c0_ok : t6_0c0.toList.all (genericCheckCell (SmallPackets.accepts 7 1 Eight.codes7 ((Seven.keep6[0]?).getD []) p6_0)) := by decide +kernel

private def t6_0 : Table := ⟨t6_0c0,#[1,0,0,0,0],1⟩

private theorem checks6_0 : t6_0.cells.toList.all (genericCheckCell (SmallPackets.accepts 7 1 Eight.codes7 ((Seven.keep6[0]?).getD []) p6_0)) := t6_0c0_ok

private theorem exhaust6_0 : scan t6_0 1 0 [0] :=
  (scanStrict_eq 35 t6_0 1 0 [0]).symm.trans (by decide +kernel)

theorem row6_0 (b7 : Bad7) (b8 : Bad8) : Row 7 1 Eight.codes7 ((Seven.keep6[0]?).getD []) :=
  SmallPackets.row_checked t6_0 p6_0 b7 b8 checks6_0 exhaust6_0


private def p6_1v0 : BulkBits.Packet := ⟨#[0x1000003de,0x20000046a,0x40000046a,0x80000046a,0x401c6a,0x1001c6a,0x2001c6a,0x100f22,0x200f22,0x800f22,0x10001c6a,0x40001c6a,0x80001c6a,0x4000f22,0x8000f22,0x20000f22,0x8826e,0x16516,0x4000006d7a,0x26516,0x10000006d7a,0x46516,0x20000006d7a,0x80000001202,0x100000001202,0x200000001202,0x1000004342,0x2000004342,0x8000004342,0x400000007a2,0x800000001202,0x1000000001202,0x2000000001202,0x4000000007a2,0x40000000007ee],[0x7ffffffff,0x1c00e380,0x1c3fee380,0xfff0,0x7ffffffff,0x2e1ff7df7,0x3ffe038f,0x1c2ae380,0x7ffffffff,0x1c7f1c70,0xf,0x2609f2cb3,0x7ffffffff,0x10070,0x220000001,0xc070410,0x7ffffffff,0x0,0x4000000,0x10000,0x7ffffffff,0x0,0x0,0x0,0x7ffffffff,0x0,0x0,0x0]⟩

private theorem p6_1v0_ok : p6_1v0.check ((Seven.keep6[1]?).getD []) (SmallPackets.proposed 7 Eight.codes7) := by decide +kernel

private theorem p6_1v0_refs : p6_1v0.items.toList.all (fun e => SmallPackets.permitted 7 Eight.codes7 (BulkBits.ref e)) := by decide +kernel

private def p6_1 : Array (SmallPackets.Checked 7 Eight.codes7 ((Seven.keep6[1]?).getD [])) := #[⟨p6_1v0,p6_1v0_ok,p6_1v0_refs⟩]

private def t6_1c0 : Array Cell := #[⟨0,34359738367,words58 35 0x222200000000000808400000000001f2000000000000787c0000000000211e0000000000064740000000000181c000000000005c6c00000000001d1a0000000000058640000000000141800000000000705c00000000001216000000000006c5400000000001a14000000000000c4c000000000002120000000000004440000000000001000000000000303c00000000000b0e000000000003c3400000000000a0c00000000000382c00000000000d0a0000000000018240000000000050800000000000241c000000000004060000000000020140000000000070400000000000400c00000000001502000000000004c0400000000001100⟩]

private theorem t6_1c0_ok : t6_1c0.toList.all (genericCheckCell (SmallPackets.accepts 7 1 Eight.codes7 ((Seven.keep6[1]?).getD []) p6_1)) := by decide +kernel

private def t6_1 : Table := ⟨t6_1c0,#[1,0,0,0,0],1⟩

private theorem checks6_1 : t6_1.cells.toList.all (genericCheckCell (SmallPackets.accepts 7 1 Eight.codes7 ((Seven.keep6[1]?).getD []) p6_1)) := t6_1c0_ok

private theorem exhaust6_1 : scan t6_1 1 0 [0] :=
  (scanStrict_eq 35 t6_1 1 0 [0]).symm.trans (by decide +kernel)

theorem row6_1 (b7 : Bad7) (b8 : Bad8) : Row 7 1 Eight.codes7 ((Seven.keep6[1]?).getD []) :=
  SmallPackets.row_checked t6_1 p6_1 b7 b8 checks6_1 exhaust6_1


private def p6_2v0 : BulkBits.Packet := ⟨#[0x400c2d,0x1000c2d,0x10000c2d,0x40000c2d,0x1000005c2,0x40000073a,0x200000686,0x80000073a,0x200409,0x800409,0x100419,0x2001902,0x8000409,0x20000409,0x80001d06,0x4000e4e,0x10000000b81,0x4000000b81,0x2000000b81,0x882a6,0x8000000b81,0x1651e,0x2651e,0x464de,0x20000006bf2,0x1000000011b2,0x8000000125a,0x2000000011b2,0x10000041ca,0x4000000088e,0x100000000127e,0x8000000011c6,0x200000000127e,0x40000000082a,0x4000000000836],[0x7ffffffff,0x17a03b1b0,0x1cfe19300,0xff03,0x7ffffffff,0x6e7ffcf73,0x3feb00ff,0x30e0b71c,0x7ffffffff,0x11ff4f0f,0xff,0x6a47fb750,0x7ffffffff,0x1f080f,0x220140710,0x103f370f,0x7ffffffff,0x0,0x101f070f,0x1f370f,0x7ffffffff,0x0,0x40005,0x700,0x7ffffffff,0x0,0x0,0x0]⟩

private theorem p6_2v0_ok : p6_2v0.check ((Seven.keep6[2]?).getD []) (SmallPackets.proposed 7 Eight.codes7) := by decide +kernel

private theorem p6_2v0_refs : p6_2v0.items.toList.all (fun e => SmallPackets.permitted 7 Eight.codes7 (BulkBits.ref e)) := by decide +kernel

private def p6_2 : Array (SmallPackets.Checked 7 Eight.codes7 ((Seven.keep6[2]?).getD [])) := #[⟨p6_2v0,p6_2v0_ok,p6_2v0_refs⟩]

private def t6_2c0 : Array Cell := #[⟨0,34359738367,words58 35 0x222200000000000808400000000001e20000000000007c7c0000000000211e000000000006c740000000000191c00000000000686c00000000001d1a0000000000060640000000000101800000000000505c0000000000111600000000000485400000000001c14000000000001c4c000000000005120000000000018440000000000041000000000000383c0000000000030e0000000000034340000000000020c00000000000302c00000000000f0a000000000002c240000000000010800000000000241c0000000000000600000000000201400000000000a04000000000004c0c0000000000170200000000000580400000000001500⟩]

private theorem t6_2c0_ok : t6_2c0.toList.all (genericCheckCell (SmallPackets.accepts 7 1 Eight.codes7 ((Seven.keep6[2]?).getD []) p6_2)) := by decide +kernel

private def t6_2 : Table := ⟨t6_2c0,#[1,0,0,0,0],1⟩

private theorem checks6_2 : t6_2.cells.toList.all (genericCheckCell (SmallPackets.accepts 7 1 Eight.codes7 ((Seven.keep6[2]?).getD []) p6_2)) := t6_2c0_ok

private theorem exhaust6_2 : scan t6_2 1 0 [0] :=
  (scanStrict_eq 35 t6_2 1 0 [0]).symm.trans (by decide +kernel)

theorem row6_2 (b7 : Bad7) (b8 : Bad8) : Row 7 1 Eight.codes7 ((Seven.keep6[2]?).getD []) :=
  SmallPackets.row_checked t6_2 p6_2 b7 b8 checks6_2 exhaust6_2


private def p6_3v0 : BulkBits.Packet := ⟨#[0x100000832,0x200000832,0x40000089a,0x80000089a,0x10058e,0x200702,0x400702,0x800702,0x1000702,0x200075a,0x80001e6e,0x80001d1,0x100001d1,0x200001d1,0x400001d1,0x40007ba,0x40000000832,0x80000000832,0x10000000089a,0x20000000089a,0x4159e,0x8159e,0x20000001e6e,0x10bb2,0x20000001d1,0x40000001d1,0x10000000012ca,0x20bb2,0x80000001d1,0x100000001d1,0x20000000012ca,0x10000007ba,0x4000000008ae,0x8000000008ae,0x40000000008c6],[0x7ffffffff,0xb300f9f0,0x7f807800,0xfff0,0x7ffffffff,0x387779c77,0xf03ff,0x9990a8b0,0x7ffffffff,0x700400,0xf,0x388838013,0x7ffffffff,0x0,0x100010001,0x800000,0x7ffffffff,0x0,0x0,0x0,0x7ffffffff,0x0,0x0,0x0,0x7ffffffff,0x0,0x0,0x0]⟩

private theorem p6_3v0_ok : p6_3v0.check ((Seven.keep6[3]?).getD []) (SmallPackets.proposed 7 Eight.codes7) := by decide +kernel

private theorem p6_3v0_refs : p6_3v0.items.toList.all (fun e => SmallPackets.permitted 7 Eight.codes7 (BulkBits.ref e)) := by decide +kernel

private def p6_3 : Array (SmallPackets.Checked 7 Eight.codes7 ((Seven.keep6[3]?).getD [])) := #[⟨p6_3v0,p6_3v0_ok,p6_3v0_refs⟩]

private def t6_3c0 : Array Cell := #[⟨0,34359738367,words58 35 0x222200000000000788400000000001a2000000000000847c0000000000201e000000000004c740000000000121c00000000000446c0000000000101a00000000000586400000000001d1800000000000705c0000000000191600000000000605400000000001f14000000000000c4c000000000002120000000000004440000000000001000000000000283c00000000000e0e00000000000343400000000000c0c000000000002c2c00000000000f0a00000000000242400000000000808000000000001c1c000000000006060000000000014140000000000040400000000000540c00000000001402000000000006c0400000000001700⟩]

private theorem t6_3c0_ok : t6_3c0.toList.all (genericCheckCell (SmallPackets.accepts 7 1 Eight.codes7 ((Seven.keep6[3]?).getD []) p6_3)) := by decide +kernel

private def t6_3 : Table := ⟨t6_3c0,#[1,0,0,0,0],1⟩

private theorem checks6_3 : t6_3.cells.toList.all (genericCheckCell (SmallPackets.accepts 7 1 Eight.codes7 ((Seven.keep6[3]?).getD []) p6_3)) := t6_3c0_ok

private theorem exhaust6_3 : scan t6_3 1 0 [0] :=
  (scanStrict_eq 35 t6_3 1 0 [0]).symm.trans (by decide +kernel)

theorem row6_3 (b7 : Bad7) (b8 : Bad8) : Row 7 1 Eight.codes7 ((Seven.keep6[3]?).getD []) :=
  SmallPackets.row_checked t6_3 p6_3 b7 b8 checks6_3 exhaust6_3


private def p6_4v0 : BulkBits.Packet := ⟨#[0x1000057b2,0x20000588a,0x40000438e,0x800004d52,0x106972,0x208b52,0x4090d2,0x8069de,0x1007c3e,0x2007cfa,0x8000122e,0x800080e,0x1000080a,0x20002dea,0x40002dee,0x4003766,0x400000057b2,0x8000000588a,0x10000000438e,0x200000004d52,0x40d06,0x80d02,0x2000000122e,0x103c2,0x200000080e,0x400000080a,0x10000000008c2,0x20be2,0x8000002dea,0x10000002dee,0x2000000001f12,0x1000003766,0x400000002f5e,0x8000000003bd,0x4000000001f16],[0x7ffffffff,0xb300f9f0,0x7f807800,0xfff0,0x7ffffffff,0x387779c77,0xf03ff,0x9990a8b0,0x7ffffffff,0x700400,0xf,0x388838013,0x7ffffffff,0x0,0x100010001,0x800000,0x7ffffffff,0x0,0x0,0x0,0x7ffffffff,0x0,0x0,0x0,0x7ffffffff,0x0,0x0,0x0]⟩

private theorem p6_4v0_ok : p6_4v0.check ((Seven.keep6[4]?).getD []) (SmallPackets.proposed 7 Eight.codes7) := by decide +kernel

private theorem p6_4v0_refs : p6_4v0.items.toList.all (fun e => SmallPackets.permitted 7 Eight.codes7 (BulkBits.ref e)) := by decide +kernel

private def p6_4 : Array (SmallPackets.Checked 7 Eight.codes7 ((Seven.keep6[4]?).getD [])) := #[⟨p6_4v0,p6_4v0_ok,p6_4v0_refs⟩]

private def t6_4c0 : Array Cell := #[⟨0,34359738367,words58 35 0x222200000000000788400000000001a2000000000000847c0000000000201e000000000004c740000000000121c00000000000446c0000000000101a00000000000586400000000001d1800000000000705c0000000000191600000000000605400000000001f14000000000000c4c000000000002120000000000004440000000000001000000000000283c00000000000e0e00000000000343400000000000c0c000000000002c2c00000000000f0a00000000000242400000000000808000000000001c1c000000000006060000000000014140000000000040400000000000540c00000000001402000000000006c0400000000001700⟩]

private theorem t6_4c0_ok : t6_4c0.toList.all (genericCheckCell (SmallPackets.accepts 7 1 Eight.codes7 ((Seven.keep6[4]?).getD []) p6_4)) := by decide +kernel

private def t6_4 : Table := ⟨t6_4c0,#[1,0,0,0,0],1⟩

private theorem checks6_4 : t6_4.cells.toList.all (genericCheckCell (SmallPackets.accepts 7 1 Eight.codes7 ((Seven.keep6[4]?).getD []) p6_4)) := t6_4c0_ok

private theorem exhaust6_4 : scan t6_4 1 0 [0] :=
  (scanStrict_eq 35 t6_4 1 0 [0]).symm.trans (by decide +kernel)

theorem row6_4 (b7 : Bad7) (b8 : Bad8) : Row 7 1 Eight.codes7 ((Seven.keep6[4]?).getD []) :=
  SmallPackets.row_checked t6_4 p6_4 b7 b8 checks6_4 exhaust6_4


private def p6_5v0 : BulkBits.Packet := ⟨#[0x10005302,0x1000424,0x40007776,0x200007776,0x400182e,0x85302,0x25d92,0x405302,0x105d92,0x200051e,0x200054c6,0x1000054c6,0x80007776,0x400007776,0x800006a56,0x13f66,0x4182e,0x20182e,0x803602,0x8005d92,0x10000007776,0x80000007776,0x80000054c6,0x400000054c6,0x1000000000424,0x2000000006a56,0x4000000006a56,0x4000005302,0x100000182e,0x20000007776,0x100000007776,0x200000006a56,0x2000005d92,0x80000000051e,0x400000003602],[0x7ffffffff,0x488c44c01,0x2e8f07fed,0x7f08c0e,0x7ffffffff,0x2793033ff,0x1ffdffff7,0x510cf0d50,0x7ffffffff,0x13b7f97ff,0xfffe0,0x2093400af,0x7ffffffff,0x183783ff,0x2,0x1190b81f3,0x7ffffffff,0x1f,0x110081f2,0x18062,0x7ffffffff,0x1000002,0x8000,0x2,0x7ffffffff,0x0,0x0,0x0]⟩

private theorem p6_5v0_ok : p6_5v0.check ((Seven.keep6[5]?).getD []) (SmallPackets.proposed 7 Eight.codes7) := by decide +kernel

private theorem p6_5v0_refs : p6_5v0.items.toList.all (fun e => SmallPackets.permitted 7 Eight.codes7 (BulkBits.ref e)) := by decide +kernel

private def p6_5 : Array (SmallPackets.Checked 7 Eight.codes7 ((Seven.keep6[5]?).getD [])) := #[⟨p6_5v0,p6_5v0_ok,p6_5v0_refs⟩]

private def t6_5c0 : Array Cell := #[⟨0,34359738367,words58 35 0x1a220000000000064840000000000182000000000000847c0000000000221e000000000007c7400000000001e1c00000000000546c0000000000171a0000000000074640000000000141800000000000585c00000000001b1600000000000805400000000001c1400000000000384c00000000000d12000000000000c4400000000000b1000000000000303c0000000000020e0000000000028340000000000000c000000000004c2c0000000000040a0000000000024240000000000010800000000000481c000000000007060000000000044140000000000080400000000000140c0000000000100200000000000180400000000000f00⟩]

private theorem t6_5c0_ok : t6_5c0.toList.all (genericCheckCell (SmallPackets.accepts 7 1 Eight.codes7 ((Seven.keep6[5]?).getD []) p6_5)) := by decide +kernel

private def t6_5 : Table := ⟨t6_5c0,#[1,0,0,0,0],1⟩

private theorem checks6_5 : t6_5.cells.toList.all (genericCheckCell (SmallPackets.accepts 7 1 Eight.codes7 ((Seven.keep6[5]?).getD []) p6_5)) := t6_5c0_ok

private theorem exhaust6_5 : scan t6_5 1 0 [0] :=
  (scanStrict_eq 35 t6_5 1 0 [0]).symm.trans (by decide +kernel)

theorem row6_5 (b7 : Bad7) (b8 : Bad8) : Row 7 1 Eight.codes7 ((Seven.keep6[5]?).getD []) :=
  SmallPackets.row_checked t6_5 p6_5 b7 b8 checks6_5 exhaust6_5


private def p6_6v0 : BulkBits.Packet := ⟨#[0x10000c15,0x40000c15,0x8000b29,0x20000b29,0x800009d1,0x100006876,0x2000090fa,0x400007c8e,0x800007c8e,0x405da6,0x1005da6,0x204a5e,0x100bb5,0x804a5e,0x2000979,0x40004d6,0x10919,0x20919,0x1000000b6d,0x875e6,0x4000004bd2,0x10000004bd2,0x4661a,0x20000008d7e,0x2000007ede,0x8000007ede,0x8000000437e,0x1000000079ea,0x2000000079ea,0x40000005f62,0x400000000589a,0x8000000007e6,0x1000000002f32,0x2000000002f32,0x4000000038ba],[0x7ffffffff,0x30fa80c,0x39ff3b81f,0xffef,0x7ffffffff,0x5acff9ee0,0x7ff479ff,0x347a81f,0x7ffffffff,0x3ff061f,0x1ff,0x4a43f9663,0x7ffffffff,0xff0603,0x420030020,0x11f0205,0x7ffffffff,0x0,0x70000,0xf0000,0x7ffffffff,0x40000,0x10000,0x30000,0x7ffffffff,0x0,0x0,0x0]⟩

private theorem p6_6v0_ok : p6_6v0.check ((Seven.keep6[6]?).getD []) (SmallPackets.proposed 7 Eight.codes7) := by decide +kernel

private theorem p6_6v0_refs : p6_6v0.items.toList.all (fun e => SmallPackets.permitted 7 Eight.codes7 (BulkBits.ref e)) := by decide +kernel

private def p6_6 : Array (SmallPackets.Checked 7 Eight.codes7 ((Seven.keep6[6]?).getD [])) := #[⟨p6_6v0,p6_6v0_ok,p6_6v0_refs⟩]

private def t6_6c0 : Array Cell := #[⟨0,34359738367,words58 35 0x1e2200000000000848400000000002020000000000007c7c0000000000221e00000000000707400000000001b1c00000000000686c00000000001d1a000000000005c640000000000151800000000000645c000000000014160000000000060540000000000121400000000000204c000000000007120000000000018440000000000051000000000000103c0000000000010e000000000000c340000000000000c00000000000082c00000000000f0a00000000000382400000000000a0800000000000341c00000000000906000000000002c1400000000000c04000000000004c0c0000000000160200000000000440400000000001000⟩]

private theorem t6_6c0_ok : t6_6c0.toList.all (genericCheckCell (SmallPackets.accepts 7 1 Eight.codes7 ((Seven.keep6[6]?).getD []) p6_6)) := by decide +kernel

private def t6_6 : Table := ⟨t6_6c0,#[1,0,0,0,0],1⟩

private theorem checks6_6 : t6_6.cells.toList.all (genericCheckCell (SmallPackets.accepts 7 1 Eight.codes7 ((Seven.keep6[6]?).getD []) p6_6)) := t6_6c0_ok

private theorem exhaust6_6 : scan t6_6 1 0 [0] :=
  (scanStrict_eq 35 t6_6 1 0 [0]).symm.trans (by decide +kernel)

theorem row6_6 (b7 : Bad7) (b8 : Bad8) : Row 7 1 Eight.codes7 ((Seven.keep6[6]?).getD []) :=
  SmallPackets.row_checked t6_6 p6_6 b7 b8 checks6_6 exhaust6_6


private def p6_7v0 : BulkBits.Packet := ⟨#[0x400000b39,0x80000b39,0x8000b35,0x8035fa,0x8000002bc,0x20007c86,0x100007c86,0x1000208,0x80134,0x1000000051c,0x27d16,0x45aa6,0x400134,0x8000000051c,0x107d16,0x205aa6,0x400001f8,0x1000000000548,0x2000001f8,0x4000522,0x10002cae,0x1037d,0x4000008dee,0x20000008e1e,0x1000001e96,0x2000008df2,0x100000008e1e,0x80000079c6,0x400000079c6,0x2000000079f2,0x200000000589e,0x400000000589e,0x800000001ea6,0x400000002f0a,0x2003442],[0x3ffffffff,0x100650080,0x3cb8cc85,0x1ffff4,0x7ffffffff,0x407fbff83,0x4fbe73fff,0x51114,0x7ffffffff,0x44fe7ffbf,0x40000007c,0x2a7780,0x7ffffffff,0x407e0ff8b,0x3380,0x3673397,0x7ffffffff,0x3,0x1273390,0x300,0x7ffffffff,0x73390,0x0,0x0,0x7ffffffff,0x0,0x0,0x0]⟩

private theorem p6_7v0_ok : p6_7v0.check ((Seven.keep6[7]?).getD []) (SmallPackets.proposed 7 Eight.codes7) := by decide +kernel

private theorem p6_7v0_refs : p6_7v0.items.toList.all (fun e => SmallPackets.permitted 7 Eight.codes7 (BulkBits.ref e)) := by decide +kernel

private def p6_7 : Array (SmallPackets.Checked 7 Eight.codes7 ((Seven.keep6[7]?).getD [])) := #[⟨p6_7v0,p6_7v0_ok,p6_7v0_refs⟩]

private def t6_7c0 : Array Cell := #[⟨0,34359738367,words58 35 0x1f220000000000078840000000000112000000000000807c0000000000211e00000000000747400000000001a1c00000000000346c00000000001c1a000000000005c6400000000000918000000000006c5c000000000016160000000000064540000000000181400000000000104c000000000000120000000000048440000000000061000000000000043c0000000000100e0000000000014340000000000140c00000000000082c0000000000130a00000000000882400000000000708000000000000c1c00000000000c06000000000003c1400000000000e0400000000000200c00000000000b0200000000000280400000000001500⟩]

private theorem t6_7c0_ok : t6_7c0.toList.all (genericCheckCell (SmallPackets.accepts 7 1 Eight.codes7 ((Seven.keep6[7]?).getD []) p6_7)) := by decide +kernel

private def t6_7 : Table := ⟨t6_7c0,#[1,0,0,0,0],1⟩

private theorem checks6_7 : t6_7.cells.toList.all (genericCheckCell (SmallPackets.accepts 7 1 Eight.codes7 ((Seven.keep6[7]?).getD []) p6_7)) := t6_7c0_ok

private theorem exhaust6_7 : scan t6_7 1 0 [0] :=
  (scanStrict_eq 35 t6_7 1 0 [0]).symm.trans (by decide +kernel)

theorem row6_7 (b7 : Bad7) (b8 : Bad8) : Row 7 1 Eight.codes7 ((Seven.keep6[7]?).getD []) :=
  SmallPackets.row_checked t6_7 p6_7 b7 b8 checks6_7 exhaust6_7


private def p6_8v0 : BulkBits.Packet := ⟨#[0x4000842,0x8003912,0x100001dd,0x2000392e,0x4000123e,0x80002e86,0x10000392e,0x20000123e,0x400002e86,0x800002e8a,0x10d6a,0x817fa,0x20d46,0x41fae,0x1000000842,0x2000003912,0x40000001dd,0x800000392e,0x1000000123e,0x20000002e86,0x4017fa,0x400000003a5e,0x8000000008b6,0x1000000002f62,0x2000000002f66,0x100d46,0x201fae,0x4000000392e,0x8000000123e,0x100000002e86,0x801fc2,0x2001f7a,0x200000002e8a,0x4000000002f66,0x1000c69],[0x3ffffffff,0x46103c00,0x1f00800,0x3ff,0x7ffffffff,0x3efffdff,0x400000000,0x46003400,0x7ffffffff,0x4000ffc3f,0x400000000,0x1a67d4df,0x7ffffffff,0x400000000,0x822c04b,0x1c407,0x7ffffffff,0x0,0x4001,0x0,0x7ffffffff,0x0,0x0,0x0,0x7ffffffff,0x0,0x0,0x0]⟩

private theorem p6_8v0_ok : p6_8v0.check ((Seven.keep6[8]?).getD []) (SmallPackets.proposed 7 Eight.codes7) := by decide +kernel

private theorem p6_8v0_refs : p6_8v0.items.toList.all (fun e => SmallPackets.permitted 7 Eight.codes7 (BulkBits.ref e)) := by decide +kernel

private def p6_8 : Array (SmallPackets.Checked 7 Eight.codes7 ((Seven.keep6[8]?).getD [])) := #[⟨p6_8v0,p6_8v0_ok,p6_8v0_refs⟩]

private def t6_8c0 : Array Cell := #[⟨0,34359738367,words58 35 0x21220000000000060840000000000172000000000000587c0000000000151e00000000000807400000000001d1c00000000000706c00000000001b1a000000000004c640000000000121800000000000445c00000000001016000000000003c5400000000000e1400000000000244c00000000000812000000000001c440000000000061000000000000143c0000000000040e000000000000c340000000000020c00000000000042c0000000000000a000000000007c240000000000220800000000000781c0000000000140600000000000681400000000001904000000000002c0c00000000000d0200000000000300400000000000a00⟩]

private theorem t6_8c0_ok : t6_8c0.toList.all (genericCheckCell (SmallPackets.accepts 7 1 Eight.codes7 ((Seven.keep6[8]?).getD []) p6_8)) := by decide +kernel

private def t6_8 : Table := ⟨t6_8c0,#[1,0,0,0,0],1⟩

private theorem checks6_8 : t6_8.cells.toList.all (genericCheckCell (SmallPackets.accepts 7 1 Eight.codes7 ((Seven.keep6[8]?).getD []) p6_8)) := t6_8c0_ok

private theorem exhaust6_8 : scan t6_8 1 0 [0] :=
  (scanStrict_eq 35 t6_8 1 0 [0]).symm.trans (by decide +kernel)

theorem row6_8 (b7 : Bad7) (b8 : Bad8) : Row 7 1 Eight.codes7 ((Seven.keep6[8]?).getD []) :=
  SmallPackets.row_checked t6_8 p6_8 b7 b8 checks6_8 exhaust6_8


private def p6_9v0 : BulkBits.Packet := ⟨#[0x400c5d,0x1000c5d,0x400084a,0x800391e,0x1000122a,0x2000391e,0x4000122a,0x80002e96,0x10000390a,0x200001242,0x400002e9a,0x800002e9a,0x10d5e,0x20d5e,0x41fb2,0x817da,0x100000084a,0x200000391e,0x400000122a,0x800000391e,0x1000000122a,0x20000002e96,0x201fba,0x400000003a3e,0x8000000008b2,0x10000000003c1,0x801fba,0x20000000003c1,0x100d3e,0x4000000390a,0x80000001242,0x100000002e9a,0x2001f82,0x200000002e9a,0x4000000002f6e],[0x7ffffffff,0x1440f003,0xfc00000,0xffc,0x7ffffffff,0xf3fff7fc,0x3,0x14407000,0x7ffffffff,0x3ff0ff,0x3,0x719f337c,0x7ffffffff,0x3,0x208b012c,0x7101d,0x7ffffffff,0x0,0x10004,0x0,0x7ffffffff,0x0,0x0,0x0,0x7ffffffff,0x0,0x0,0x0]⟩

private theorem p6_9v0_ok : p6_9v0.check ((Seven.keep6[9]?).getD []) (SmallPackets.proposed 7 Eight.codes7) := by decide +kernel

private theorem p6_9v0_refs : p6_9v0.items.toList.all (fun e => SmallPackets.permitted 7 Eight.codes7 (BulkBits.ref e)) := by decide +kernel

private def p6_9 : Array (SmallPackets.Checked 7 Eight.codes7 ((Seven.keep6[9]?).getD [])) := #[⟨p6_9v0,p6_9v0_ok,p6_9v0_refs⟩]

private def t6_9c0 : Array Cell := #[⟨0,34359738367,words58 35 0x2222000000000006c840000000000192000000000000607c0000000000171e00000000000847400000000001f1c00000000000786c00000000001d1a00000000000546400000000001418000000000004c5c0000000000121600000000000445400000000001014000000000002c4c00000000000a1200000000000244400000000000810000000000001c3c0000000000060e0000000000014340000000000040c000000000000c2c0000000000020a0000000000080240000000000010800000000000681c0000000000000600000000000581400000000001c04000000000003c0c00000000000e0200000000000340400000000000c00⟩]

private theorem t6_9c0_ok : t6_9c0.toList.all (genericCheckCell (SmallPackets.accepts 7 1 Eight.codes7 ((Seven.keep6[9]?).getD []) p6_9)) := by decide +kernel

private def t6_9 : Table := ⟨t6_9c0,#[1,0,0,0,0],1⟩

private theorem checks6_9 : t6_9.cells.toList.all (genericCheckCell (SmallPackets.accepts 7 1 Eight.codes7 ((Seven.keep6[9]?).getD []) p6_9)) := t6_9c0_ok

private theorem exhaust6_9 : scan t6_9 1 0 [0] :=
  (scanStrict_eq 35 t6_9 1 0 [0]).symm.trans (by decide +kernel)

theorem row6_9 (b7 : Bad7) (b8 : Bad8) : Row 7 1 Eight.codes7 ((Seven.keep6[9]?).getD []) :=
  SmallPackets.row_checked t6_9 p6_9 b7 b8 checks6_9 exhaust6_9


private def p6_10v0 : BulkBits.Packet := ⟨#[0x20000438a,0x400006062,0x1000006c9,0x800006062,0x108b4e,0x206976,0x407cf6,0x806976,0x1007cf6,0x200097d,0x8000394a,0x800385e,0x100003a5,0x2000385e,0x400003a5,0x4001d92,0x8000000438a,0x100000006062,0x400000006c9,0x200000006062,0x41622,0x2000000394a,0x10bce,0x200000385e,0x1000000003a82,0x40000003a5,0x20bce,0x800000385e,0x2000000003a82,0x100000003a5,0x1000001d92,0x400000003a42,0x8000000012ba,0x4000000003a7e,0x80c69],[0x3ffffffff,0x4cc0a9f0,0x3fc07800,0xfff0,0x7ffffffff,0x1c3b39c73,0x4000f03ff,0x25dfeacbe,0x7ffffffff,0x400300400,0x40000000f,0x1c4418011,0x7ffffffff,0x400000000,0xc0008000,0x400400000,0x7ffffffff,0x0,0x0,0x400000000,0x7ffffffff,0x0,0x0,0x0,0x7ffffffff,0x0,0x0,0x0]⟩

private theorem p6_10v0_ok : p6_10v0.check ((Seven.keep6[10]?).getD []) (SmallPackets.proposed 7 Eight.codes7) := by decide +kernel

private theorem p6_10v0_refs : p6_10v0.items.toList.all (fun e => SmallPackets.permitted 7 Eight.codes7 (BulkBits.ref e)) := by decide +kernel

private def p6_10 : Array (SmallPackets.Checked 7 Eight.codes7 ((Seven.keep6[10]?).getD [])) := #[⟨p6_10v0,p6_10v0_ok,p6_10v0_refs⟩]

private def t6_10c0 : Array Cell := #[⟨0,34359738367,words58 35 0x21220000000000070840000000000182000000000000807c00000000001f1e000000000004c740000000000111c00000000000406c0000000000121a00000000000546400000000001d18000000000006c5c00000000001916000000000005c5400000000001e14000000000000c4c000000000001120000000000000440000000000021000000000000283c00000000000e0e00000000000343400000000000c0c000000000002c2c00000000000f0a00000000000242400000000000808000000000001c1c000000000006060000000000014140000000000040400000000000880c0000000000140200000000000680400000000001600⟩]

private theorem t6_10c0_ok : t6_10c0.toList.all (genericCheckCell (SmallPackets.accepts 7 1 Eight.codes7 ((Seven.keep6[10]?).getD []) p6_10)) := by decide +kernel

private def t6_10 : Table := ⟨t6_10c0,#[1,0,0,0,0],1⟩

private theorem checks6_10 : t6_10.cells.toList.all (genericCheckCell (SmallPackets.accepts 7 1 Eight.codes7 ((Seven.keep6[10]?).getD []) p6_10)) := t6_10c0_ok

private theorem exhaust6_10 : scan t6_10 1 0 [0] :=
  (scanStrict_eq 35 t6_10 1 0 [0]).symm.trans (by decide +kernel)

theorem row6_10 (b7 : Bad7) (b8 : Bad8) : Row 7 1 Eight.codes7 ((Seven.keep6[10]?).getD []) :=
  SmallPackets.row_checked t6_10 p6_10 b7 b8 checks6_10 exhaust6_10


private def p6_11v0 : BulkBits.Packet := ⟨#[0x200004392,0x40000588e,0x10000586e,0x80000588e,0x407cfe,0x100ba9,0x207c1a,0x1007cfe,0x807c1a,0x80002e9e,0x10001e12,0x40007fa,0x8002d9a,0x40001e12,0x20002d9a,0x80000004392,0x10000000588e,0x4000000586e,0x20000000588e,0x10cfa,0x20cfa,0x412ee,0x20000002e9e,0x4000001e12,0x10000007fa,0x2000002d9a,0x1000000002f72,0x10000001e12,0x8000002d9a,0x2000000002f72,0x8000000012be,0x400000002f3e,0x4000000002f7a,0x80c69,0x2007c42],[0x1ffffffff,0x8802490,0x3f807c00,0x400007ff0,0x7ffffffff,0x47f99e73,0x6000781ff,0x0,0x7ffffffff,0x200780200,0x20000000f,0x41188821,0x7ffffffff,0x200000000,0x0,0x200080000,0x7ffffffff,0x0,0x0,0x200000000,0x7ffffffff,0x0,0x0,0x0,0x7ffffffff,0x0,0x0,0x0]⟩

private theorem p6_11v0_ok : p6_11v0.check ((Seven.keep6[11]?).getD []) (SmallPackets.proposed 7 Eight.codes7) := by decide +kernel

private theorem p6_11v0_refs : p6_11v0.items.toList.all (fun e => SmallPackets.permitted 7 Eight.codes7 (BulkBits.ref e)) := by decide +kernel

private def p6_11 : Array (SmallPackets.Checked 7 Eight.codes7 ((Seven.keep6[11]?).getD [])) := #[⟨p6_11v0,p6_11v0_ok,p6_11v0_refs⟩]

private def t6_11c0 : Array Cell := #[⟨0,34359738367,words58 35 0x202200000000000748400000000001a2000000000000787c00000000001f1e0000000000048740000000000101c000000000003c6c0000000000111a00000000000586400000000001b1800000000000705c0000000000171600000000000645400000000001814000000000000c4c000000000001120000000000000440000000000021000000000000243c00000000000d0e00000000000383400000000000a0c00000000000302c00000000000b0a0000000000088240000000000070800000000000201c000000000004060000000000018140000000000050400000000000840c0000000000150200000000000500400000000001300⟩]

private theorem t6_11c0_ok : t6_11c0.toList.all (genericCheckCell (SmallPackets.accepts 7 1 Eight.codes7 ((Seven.keep6[11]?).getD []) p6_11)) := by decide +kernel

private def t6_11 : Table := ⟨t6_11c0,#[1,0,0,0,0],1⟩

private theorem checks6_11 : t6_11.cells.toList.all (genericCheckCell (SmallPackets.accepts 7 1 Eight.codes7 ((Seven.keep6[11]?).getD []) p6_11)) := t6_11c0_ok

private theorem exhaust6_11 : scan t6_11 1 0 [0] :=
  (scanStrict_eq 35 t6_11 1 0 [0]).symm.trans (by decide +kernel)

theorem row6_11 (b7 : Bad7) (b8 : Bad8) : Row 7 1 Eight.codes7 ((Seven.keep6[11]?).getD []) :=
  SmallPackets.row_checked t6_11 p6_11 b7 b8 checks6_11 exhaust6_11


end ThreeProblems.FCExact.Eight.S7
