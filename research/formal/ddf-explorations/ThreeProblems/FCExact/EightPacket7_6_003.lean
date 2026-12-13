import FCExact.BulkSmall
import FCExact.EightData7

namespace ThreeProblems.FCExact.Eight.S7
open ThreeProblems.FCExact ThreeProblems.FCExact.SmallCoverage ThreeProblems.FCSeedEight
set_option maxRecDepth 131072
set_option maxHeartbeats 0


private def p6_36v0 : BulkBits.Packet := ⟨#[0x2000b39,0x40b35,0x40365e,0x10033fe,0x1000011da,0x2000039ca,0x4000039ce,0x8000038d6,0x104a2e,0x204a32,0x804892,0x81746,0x80009422,0x8006dfa,0x10007eaa,0x20006ef6,0x4000809a,0x4004baa,0x80000000608e,0x4000000957a,0x800000079e2,0x1000000079e6,0x200000008e2e,0x20000008146,0x10c52,0x2000005f4e,0x4000004c5e,0x10000000058b2,0x20ca2,0x8000009812,0x10000008f26,0x2000000008fc6,0x1000007e7a,0x4000000095ba,0x4000000008e82],[0x7ffffffff,0x16703e70c,0xff01e002,0x7ff0d,0x7ffffffff,0x30ebe7b75,0x7807ff,0x13382a702,0x7ffffffff,0x801803,0xff,0x3111e0130,0x7ffffffff,0x3,0x200080010,0x1000003,0x7ffffffff,0x1,0x0,0x3,0x7ffffffff,0x0,0x0,0x0,0x7ffffffff,0x0,0x0,0x0]⟩

private theorem p6_36v0_ok : p6_36v0.check ((Seven.keep6[36]?).getD []) (SmallPackets.proposed 7 Eight.codes7) := by decide +kernel

private theorem p6_36v0_refs : p6_36v0.items.toList.all (fun e => SmallPackets.permitted 7 Eight.codes7 (BulkBits.ref e)) := by decide +kernel

private def p6_36 : Array (SmallPackets.Checked 7 Eight.codes7 ((Seven.keep6[36]?).getD [])) := #[⟨p6_36v0,p6_36v0_ok,p6_36v0_refs⟩]

private def t6_36c0 : Array Cell := #[⟨0,34359738367,words58 35 0x2222000000000007c8400000000001b2000000000000487c0000000000211e0000000000058740000000000151c00000000000506c0000000000131a000000000005c6400000000001e1800000000000745c00000000001a1600000000000645400000000002014000000000001c4c000000000006120000000000014440000000000041000000000000303c0000000000100e000000000003c3400000000000e0c00000000000342c0000000000110a0000000000000240000000000030800000000000281c0000000000020600000000000241400000000000804000000000002c0c0000000000010200000000000700400000000001800⟩]

private theorem t6_36c0_ok : t6_36c0.toList.all (genericCheckCell (SmallPackets.accepts 7 1 Eight.codes7 ((Seven.keep6[36]?).getD []) p6_36)) := by decide +kernel

private def t6_36 : Table := ⟨t6_36c0,#[1,0,0,0,0],1⟩

private theorem checks6_36 : t6_36.cells.toList.all (genericCheckCell (SmallPackets.accepts 7 1 Eight.codes7 ((Seven.keep6[36]?).getD []) p6_36)) := t6_36c0_ok

private theorem exhaust6_36 : scan t6_36 1 0 [0] :=
  (scanStrict_eq 35 t6_36 1 0 [0]).symm.trans (by decide +kernel)

theorem row6_36 (b7 : Bad7) (b8 : Bad8) : Row 7 1 Eight.codes7 ((Seven.keep6[36]?).getD []) :=
  SmallPackets.row_checked t6_36 p6_36 b7 b8 checks6_36 exhaust6_36


private def p6_37v0 : BulkBits.Packet := ⟨#[0x1000b39,0x2000b39,0x20b35,0x40b35,0x40000398,0x80000398,0x100002bc,0x10357a,0x20357a,0x8033f2,0x1000038b6,0x400208,0x8000000051c,0x10000000051c,0x2000000000548,0x2000001f8,0x4000001f8,0x11442,0x4007f5a,0x8007f5a,0x20008042,0x800000006092,0x1000000006092,0x400000006152,0x400000000616a,0x40000008e06,0x200000008e32,0x10000007a7a,0x20000007a7a,0x10000056be,0x20000056be,0x8000008eaa,0x4000006c56,0x8000038da,0x82cae],[0x1ffffffff,0x500000840,0xe01c300c,0x401fffbf3,0x7ffffffff,0x5786fb9f3,0x20601ffff,0x1f87c,0x7ffffffff,0x41803f87f,0x2000007ff,0x2827f8f0,0x7ffffffff,0x380f,0x9010,0x3f87f,0x7ffffffff,0x3,0x1f875,0x403f,0x7ffffffff,0x1f870,0x0,0x0,0x7ffffffff,0x0,0x0,0x0]⟩

private theorem p6_37v0_ok : p6_37v0.check ((Seven.keep6[37]?).getD []) (SmallPackets.proposed 7 Eight.codes7) := by decide +kernel

private theorem p6_37v0_refs : p6_37v0.items.toList.all (fun e => SmallPackets.permitted 7 Eight.codes7 (BulkBits.ref e)) := by decide +kernel

private def p6_37 : Array (SmallPackets.Checked 7 Eight.codes7 ((Seven.keep6[37]?).getD [])) := #[⟨p6_37v0,p6_37v0_ok,p6_37v0_refs⟩]

private def t6_37c0 : Array Cell := #[⟨0,34359738367,words58 35 0x18220000000000038840000000000162000000000000547c0000000000171e00000000000687400000000000d1c00000000000306c0000000000191a00000000000706400000000001b18000000000007c5c0000000000201600000000000785400000000001d1400000000000844c00000000001012000000000003c4400000000000a1000000000000143c0000000000040e0000000000050340000000000060c000000000004c2c0000000000120a0000000000004240000000000000800000000000241c00000000000b060000000000020140000000000070400000000000880c0000000000030200000000000080400000000001100⟩]

private theorem t6_37c0_ok : t6_37c0.toList.all (genericCheckCell (SmallPackets.accepts 7 1 Eight.codes7 ((Seven.keep6[37]?).getD []) p6_37)) := by decide +kernel

private def t6_37 : Table := ⟨t6_37c0,#[1,0,0,0,0],1⟩

private theorem checks6_37 : t6_37.cells.toList.all (genericCheckCell (SmallPackets.accepts 7 1 Eight.codes7 ((Seven.keep6[37]?).getD []) p6_37)) := t6_37c0_ok

private theorem exhaust6_37 : scan t6_37 1 0 [0] :=
  (scanStrict_eq 35 t6_37 1 0 [0]).symm.trans (by decide +kernel)

theorem row6_37 (b7 : Bad7) (b8 : Bad8) : Row 7 1 Eight.codes7 ((Seven.keep6[37]?).getD []) :=
  SmallPackets.row_checked t6_37 p6_37 b7 b8 checks6_37 exhaust6_37


private def p6_38v0 : BulkBits.Packet := ⟨#[0x102d9,0x10018b2,0x20018b2,0x80000046e,0x40001c3e,0x80001c3e,0x200001c3e,0x400001c3e,0x100006e2,0x800d22,0x20000411,0x100000411,0x20c11,0x40c11,0x100c11,0x200c11,0x80b19,0x8000000b09,0x400b19,0x40000000b09,0x800094d,0x400094d,0x400000000539,0x40000031ae,0x20000000a11,0x10000000a11,0x1000002cee,0x2000002cee,0x100000000a11,0x80000000a11,0x2000000090de,0x20000000090fe,0x40000000090fe,0x800000005d52,0x1000000005d52],[0x7ffffffff,0xc0f200,0x651b031fe,0x7ff0f0,0x7ffffffff,0x63fbffdf7,0x1cc80ffff,0xc40fe01,0x7ffffffff,0xbfbff33f,0xfff,0x233bf0d53,0x7ffffffff,0x3f8ff20f,0x300c00,0x3fbffd01,0x7ffffffff,0x1,0x4105001,0x3030401,0x7ffffffff,0x0,0x1,0x1,0x7ffffffff,0x0,0x0,0x1]⟩

private theorem p6_38v0_ok : p6_38v0.check ((Seven.keep6[38]?).getD []) (SmallPackets.proposed 7 Eight.codes7) := by decide +kernel

private theorem p6_38v0_refs : p6_38v0.items.toList.all (fun e => SmallPackets.permitted 7 Eight.codes7 (BulkBits.ref e)) := by decide +kernel

private def p6_38 : Array (SmallPackets.Checked 7 Eight.codes7 ((Seven.keep6[38]?).getD [])) := #[⟨p6_38v0,p6_38v0_ok,p6_38v0_refs⟩]

private def t6_38c0 : Array Cell := #[⟨0,34359738367,words58 35 0x2022000000000007c840000000000222000000000000847c0000000000161e00000000000787400000000001c1c00000000000746c0000000000131a0000000000060640000000000191800000000000445c00000000001716000000000006c5400000000001a14000000000000c4c0000000000071200000000000184400000000000b1000000000000143c0000000000040e0000000000028340000000000080c00000000000502c0000000000150a0000000000008240000000000010800000000000241c00000000001206000000000003c1400000000000e0400000000000400c00000000000d0200000000000300400000000000000⟩]

private theorem t6_38c0_ok : t6_38c0.toList.all (genericCheckCell (SmallPackets.accepts 7 1 Eight.codes7 ((Seven.keep6[38]?).getD []) p6_38)) := by decide +kernel

private def t6_38 : Table := ⟨t6_38c0,#[1,0,0,0,0],1⟩

private theorem checks6_38 : t6_38.cells.toList.all (genericCheckCell (SmallPackets.accepts 7 1 Eight.codes7 ((Seven.keep6[38]?).getD []) p6_38)) := t6_38c0_ok

private theorem exhaust6_38 : scan t6_38 1 0 [0] :=
  (scanStrict_eq 35 t6_38 1 0 [0]).symm.trans (by decide +kernel)

theorem row6_38 (b7 : Bad7) (b8 : Bad8) : Row 7 1 Eight.codes7 ((Seven.keep6[38]?).getD []) :=
  SmallPackets.row_checked t6_38 p6_38 b7 b8 checks6_38 exhaust6_38


private def p6_39v0 : BulkBits.Packet := ⟨#[0x100185a,0x20003f6,0x10003532,0x40001a26,0x80001ca2,0x200001a26,0x400001ca2,0x800000706,0x1317e,0x800db6,0x20000439,0x100000439,0x4002a26,0x80c11,0x400c11,0x40bd9,0x20b19,0x200bd9,0x100b19,0x800094d,0x8000000a11,0x40000000a11,0x40000031c2,0x10000005dba,0x20000005d3a,0x80000005dba,0x100000005d3a,0x2000000090d6,0x1000002c86,0x2000002cb2,0x800000005d5a,0x1000000005dc6,0x200000000912e,0x400000008b86,0x400000000912e],[0x7ffffffff,0x708006e80,0x1cfc2a0ff,0xfec00,0x7ffffffff,0xc7ffec7f,0x3fc07fff,0x230029e00,0x7ffffffff,0x31fff31f,0x1fff,0x242ff8e2d,0x7ffffffff,0x37e303,0x378c00,0x307ffd04,0x7ffffffff,0x0,0x1077f104,0x118500,0x7ffffffff,0x0,0x100,0x0,0x7ffffffff,0x0,0x0,0x0]⟩

private theorem p6_39v0_ok : p6_39v0.check ((Seven.keep6[39]?).getD []) (SmallPackets.proposed 7 Eight.codes7) := by decide +kernel

private theorem p6_39v0_refs : p6_39v0.items.toList.all (fun e => SmallPackets.permitted 7 Eight.codes7 (BulkBits.ref e)) := by decide +kernel

private def p6_39 : Array (SmallPackets.Checked 7 Eight.codes7 ((Seven.keep6[39]?).getD [])) := #[⟨p6_39v0,p6_39v0_ok,p6_39v0_refs⟩]

private def t6_39c0 : Array Cell := #[⟨0,34359738367,words58 35 0x222200000000000808400000000001f2000000000000787c0000000000211e000000000006c7400000000001a1c00000000000646c0000000000151a0000000000060640000000000171800000000000505c0000000000161600000000000745400000000001c14000000000001c4c0000000000061200000000000144400000000000b1000000000000103c0000000000030e0000000000028340000000000020c000000000004c2c00000000000c0a0000000000004240000000000000800000000000241c00000000000e060000000000044140000000000120400000000000340c00000000000f0200000000000400400000000000800⟩]

private theorem t6_39c0_ok : t6_39c0.toList.all (genericCheckCell (SmallPackets.accepts 7 1 Eight.codes7 ((Seven.keep6[39]?).getD []) p6_39)) := by decide +kernel

private def t6_39 : Table := ⟨t6_39c0,#[1,0,0,0,0],1⟩

private theorem checks6_39 : t6_39.cells.toList.all (genericCheckCell (SmallPackets.accepts 7 1 Eight.codes7 ((Seven.keep6[39]?).getD []) p6_39)) := t6_39c0_ok

private theorem exhaust6_39 : scan t6_39 1 0 [0] :=
  (scanStrict_eq 35 t6_39 1 0 [0]).symm.trans (by decide +kernel)

theorem row6_39 (b7 : Bad7) (b8 : Bad8) : Row 7 1 Eight.codes7 ((Seven.keep6[39]?).getD []) :=
  SmallPackets.row_checked t6_39 p6_39 b7 b8 checks6_39 exhaust6_39


private def p6_40v0 : BulkBits.Packet := ⟨#[0x82922,0x402922,0x100042e,0x200042e,0x1000322e,0x800009146,0x802792,0x4002c82,0x8002c82,0x40bd9,0x20bd9,0x1094d,0x200bd9,0x100bd9,0x20000b19,0x100000b19,0x40000c11,0x80000c11,0x200000c11,0x400000c11,0x400000322e,0x200000009146,0x8000000a11,0x1000002c82,0x2000002c82,0x40000000a11,0x10000000c11,0x20000000c11,0x2000000009166,0x400000008be2,0x80000000c11,0x100000000c11,0x4000000009166,0x1000000000c69,0x800000000c69],[0x1ffffffff,0x26645d240,0x1c333e3f,0xffe00,0x7ffffffff,0x250fe1f,0x3f0ffff,0x218037c0,0x7ffffffff,0x1d049df,0x1ff,0x250fe17,0x7ffffffff,0x4f,0x240f600,0x1903f93,0x7ffffffff,0x0,0x800080,0x601,0x7ffffffff,0x0,0x0,0x0,0x7ffffffff,0x0,0x0,0x0]⟩

private theorem p6_40v0_ok : p6_40v0.check ((Seven.keep6[40]?).getD []) (SmallPackets.proposed 7 Eight.codes7) := by decide +kernel

private theorem p6_40v0_refs : p6_40v0.items.toList.all (fun e => SmallPackets.permitted 7 Eight.codes7 (BulkBits.ref e)) := by decide +kernel

private def p6_40 : Array (SmallPackets.Checked 7 Eight.codes7 ((Seven.keep6[40]?).getD [])) := #[⟨p6_40v0,p6_40v0_ok,p6_40v0_refs⟩]

private def t6_40c0 : Array Cell := #[⟨0,34359738367,words58 35 0x20220000000000070840000000000212000000000000887c00000000001d1e00000000000547400000000001f1c00000000000786c0000000000191a000000000006c6400000000001a1800000000000585c000000000014160000000000060540000000000171400000000000144c0000000000131200000000000484400000000000f1000000000000443c0000000000100e0000000000038340000000000040c00000000000202c0000000000070a000000000000c240000000000020800000000000181c0000000000010600000000000301400000000000d0400000000000000c0000000000090200000000000280400000000000b00⟩]

private theorem t6_40c0_ok : t6_40c0.toList.all (genericCheckCell (SmallPackets.accepts 7 1 Eight.codes7 ((Seven.keep6[40]?).getD []) p6_40)) := by decide +kernel

private def t6_40 : Table := ⟨t6_40c0,#[1,0,0,0,0],1⟩

private theorem checks6_40 : t6_40.cells.toList.all (genericCheckCell (SmallPackets.accepts 7 1 Eight.codes7 ((Seven.keep6[40]?).getD []) p6_40)) := t6_40c0_ok

private theorem exhaust6_40 : scan t6_40 1 0 [0] :=
  (scanStrict_eq 35 t6_40 1 0 [0]).symm.trans (by decide +kernel)

theorem row6_40 (b7 : Bad7) (b8 : Bad8) : Row 7 1 Eight.codes7 ((Seven.keep6[40]?).getD []) :=
  SmallPackets.row_checked t6_40 p6_40 b7 b8 checks6_40 exhaust6_40


private def p6_41v0 : BulkBits.Packet := ⟨#[0x1000c49,0x20357e,0x1000038c6,0x2000011fe,0x400003a0e,0x800003a16,0x104886,0x404a8e,0x41742,0x8000941e,0x8007eb2,0x10006df2,0x2000809e,0x40006f0e,0x4004b9e,0x40000000608a,0x40000007962,0x8000000957e,0x1000000079f6,0x200000008e62,0x20000007a6e,0x81716,0x10c2e,0x2000004c66,0x4000005f4a,0x10000000058ae,0x20ca6,0x8000008f2a,0x1000000981e,0x2000000008fda,0x1000007e72,0x8000000095be,0x4000000008e92,0x800c4d,0x2000c51],[0x1ffffffff,0x5dc07cc2,0x3fc03c00,0x60000ffc3,0x7ffffffff,0xc3b7cfde,0x6000f00ff,0x76edc5773,0x7ffffffff,0x600300301,0x60000003f,0xc443c04c,0x7ffffffff,0x600000001,0x4001c044,0x400000,0x7ffffffff,0x0,0x0,0x0,0x7ffffffff,0x0,0x0,0x0,0x7ffffffff,0x0,0x0,0x0]⟩

private theorem p6_41v0_ok : p6_41v0.check ((Seven.keep6[41]?).getD []) (SmallPackets.proposed 7 Eight.codes7) := by decide +kernel

private theorem p6_41v0_refs : p6_41v0.items.toList.all (fun e => SmallPackets.permitted 7 Eight.codes7 (BulkBits.ref e)) := by decide +kernel

private def p6_41 : Array (SmallPackets.Checked 7 Eight.codes7 ((Seven.keep6[41]?).getD [])) := #[⟨p6_41v0,p6_41v0_ok,p6_41v0_refs⟩]

private def t6_41c0 : Array Cell := #[⟨0,34359738367,words58 35 0x202200000000000748400000000001920000000000007c7c00000000000f1e000000000004c740000000000121c00000000000446c0000000000101a00000000000506400000000001c18000000000006c5c00000000001816000000000005c5400000000001e1400000000000144c00000000000412000000000000c440000000000021000000000000243c00000000000d0e00000000000303400000000000b0c00000000000282c00000000000e0a0000000000088240000000000000800000000000841c000000000007060000000000004140000000000060400000000000540c0000000000080200000000000680400000000001600⟩]

private theorem t6_41c0_ok : t6_41c0.toList.all (genericCheckCell (SmallPackets.accepts 7 1 Eight.codes7 ((Seven.keep6[41]?).getD []) p6_41)) := by decide +kernel

private def t6_41 : Table := ⟨t6_41c0,#[1,0,0,0,0],1⟩

private theorem checks6_41 : t6_41.cells.toList.all (genericCheckCell (SmallPackets.accepts 7 1 Eight.codes7 ((Seven.keep6[41]?).getD []) p6_41)) := t6_41c0_ok

private theorem exhaust6_41 : scan t6_41 1 0 [0] :=
  (scanStrict_eq 35 t6_41 1 0 [0]).symm.trans (by decide +kernel)

theorem row6_41 (b7 : Bad7) (b8 : Bad8) : Row 7 1 Eight.codes7 ((Seven.keep6[41]?).getD []) :=
  SmallPackets.row_checked t6_41 p6_41 b7 b8 checks6_41 exhaust6_41


private def p6_42v0 : BulkBits.Packet := ⟨#[0x108bb6,0x207d56,0x40699e,0x200766e,0x100007aa6,0x200009826,0x400009436,0x8000080d6,0x807d56,0x100699e,0x10221,0x10000d29,0x80008002,0x416ca,0x816de,0x8008d2e,0x100000000935a,0x20004c92,0x40005ff6,0x40092a6,0x400000006f32,0x8000000094de,0x400000000822a,0x40000007aa6,0x80000009826,0x1000000080d6,0x200000009436,0x20221,0x10000000d29,0x20000008002,0x2000004c92,0x4000005ff6,0x8000008d2e,0x200000000935a,0x10000092a6],[0x7ffffffff,0x5c00e8337,0x3d8079c00,0x7fff0f,0x7ffffffff,0x4fbb9fc77,0x78003ff,0x5400aa103,0x7ffffffff,0x38007c00,0xff,0x419b80c31,0x7ffffffff,0x0,0x900011,0x80c00,0x7ffffffff,0x0,0x0,0x0,0x7ffffffff,0x0,0x0,0x0,0x7ffffffff,0x0,0x0,0x0]⟩

private theorem p6_42v0_ok : p6_42v0.check ((Seven.keep6[42]?).getD []) (SmallPackets.proposed 7 Eight.codes7) := by decide +kernel

private theorem p6_42v0_refs : p6_42v0.items.toList.all (fun e => SmallPackets.permitted 7 Eight.codes7 (BulkBits.ref e)) := by decide +kernel

private def p6_42 : Array (SmallPackets.Checked 7 Eight.codes7 ((Seven.keep6[42]?).getD [])) := #[⟨p6_42v0,p6_42v0_ok,p6_42v0_refs⟩]

private def t6_42c0 : Array Cell := #[⟨0,34359738367,words58 35 0x16220000000000084840000000000102000000000000547c0000000000141e0000000000068740000000000191c00000000000606c0000000000171a00000000000746400000000001c1800000000000805c00000000001f1600000000000785400000000002214000000000001c4c000000000006120000000000014440000000000041000000000000303c0000000000120e00000000000443400000000000b0c000000000003c2c0000000000130a000000000000c240000000000090800000000000201c000000000002060000000000004140000000000000400000000000380c00000000000d02000000000006c0400000000000a00⟩]

private theorem t6_42c0_ok : t6_42c0.toList.all (genericCheckCell (SmallPackets.accepts 7 1 Eight.codes7 ((Seven.keep6[42]?).getD []) p6_42)) := by decide +kernel

private def t6_42 : Table := ⟨t6_42c0,#[1,0,0,0,0],1⟩

private theorem checks6_42 : t6_42.cells.toList.all (genericCheckCell (SmallPackets.accepts 7 1 Eight.codes7 ((Seven.keep6[42]?).getD []) p6_42)) := t6_42c0_ok

private theorem exhaust6_42 : scan t6_42 1 0 [0] :=
  (scanStrict_eq 35 t6_42 1 0 [0]).symm.trans (by decide +kernel)

theorem row6_42 (b7 : Bad7) (b8 : Bad8) : Row 7 1 Eight.codes7 ((Seven.keep6[42]?).getD []) :=
  SmallPackets.row_checked t6_42 p6_42 b7 b8 checks6_42 exhaust6_42


private def p6_43v0 : BulkBits.Packet := ⟨#[0x800008c5a,0x8018a2,0x10018a6,0x20000b25,0x100000b25,0x800009d5,0x400008c9,0x4000009d5,0x2000008c9,0x48bbe,0x88bc6,0x208bbe,0x408bc6,0x209a1,0x1009a1,0x8005d4e,0x10005576,0x4000add,0x1000000c75,0x2000000613e,0x10000000613e,0x2000000092d2,0x10000000ca5,0x2000002d66,0x12f9e,0x400000377a,0x8000008ef6,0x80000000ca5,0x40000008ef6,0x1000000005e9a,0x20000000094c6,0x400000000b85,0x800000000d49,0x40000000094c6,0x2000c61],[0x3ffffffff,0x19c46001e,0x60399e01,0x40003fe18,0x7ffffffff,0x4285dfff8,0x41ffc7fff,0x9486eaba,0x7ffffffff,0x407cc066e,0x1ff,0x8426000,0x7ffffffff,0x400040006,0x0,0x403846000,0x7ffffffff,0x400000000,0x40000,0x2000,0x7ffffffff,0x0,0x0,0x0,0x7ffffffff,0x0,0x0,0x0]⟩

private theorem p6_43v0_ok : p6_43v0.check ((Seven.keep6[43]?).getD []) (SmallPackets.proposed 7 Eight.codes7) := by decide +kernel

private theorem p6_43v0_refs : p6_43v0.items.toList.all (fun e => SmallPackets.permitted 7 Eight.codes7 (BulkBits.ref e)) := by decide +kernel

private def p6_43 : Array (SmallPackets.Checked 7 Eight.codes7 ((Seven.keep6[43]?).getD [])) := #[⟨p6_43v0,p6_43v0_ok,p6_43v0_refs⟩]

private def t6_43c0 : Array Cell := #[⟨0,34359738367,words58 35 0x212200000000000788400000000001d2000000000000807c00000000001f1e0000000000054740000000000141c000000000006c6c00000000001c1a000000000004c640000000000161800000000000685c00000000001916000000000005c540000000000121400000000000004c000000000007120000000000020440000000000041000000000000143c0000000000060e000000000000c340000000000100c000000000003c2c0000000000110a0000000000088240000000000020800000000000041c00000000000c06000000000002c1400000000000e0400000000000280c0000000000090200000000000340400000000001800⟩]

private theorem t6_43c0_ok : t6_43c0.toList.all (genericCheckCell (SmallPackets.accepts 7 1 Eight.codes7 ((Seven.keep6[43]?).getD []) p6_43)) := by decide +kernel

private def t6_43 : Table := ⟨t6_43c0,#[1,0,0,0,0],1⟩

private theorem checks6_43 : t6_43.cells.toList.all (genericCheckCell (SmallPackets.accepts 7 1 Eight.codes7 ((Seven.keep6[43]?).getD []) p6_43)) := t6_43c0_ok

private theorem exhaust6_43 : scan t6_43 1 0 [0] :=
  (scanStrict_eq 35 t6_43 1 0 [0]).symm.trans (by decide +kernel)

theorem row6_43 (b7 : Bad7) (b8 : Bad8) : Row 7 1 Eight.codes7 ((Seven.keep6[43]?).getD []) :=
  SmallPackets.row_checked t6_43 p6_43 b7 b8 checks6_43 exhaust6_43


private def p6_44v0 : BulkBits.Packet := ⟨#[0x10766a,0x208c56,0x2008bba,0x8068d6,0x100009852,0x200007a2a,0x4000081ee,0x800009412,0x408c56,0x10068d6,0x4170e,0x800080be,0x10c12,0x8005e62,0x10004be2,0x10000000056a6,0x20cb6,0x200098ba,0x40008f52,0x2000000009052,0x400929e,0x400000009902,0x4000000009056,0x40000007a2a,0x80000009852,0x1000000081ee,0x200000009412,0x8170e,0x200000080be,0x2000004be2,0x4000005e62,0x8000008f52,0x100000098ba,0x100000929e,0x800000009902],[0x7ffffffff,0x3e016630b,0x1e00ff000,0x7fff0f,0x7ffffffff,0x67bb0ed77,0x78003ff,0x2a0133ccb,0x7ffffffff,0x18000c00,0xff,0x601b11031,0x7ffffffff,0x0,0xb00010,0x1000,0x7ffffffff,0x0,0x0,0x0,0x7ffffffff,0x0,0x0,0x0,0x7ffffffff,0x0,0x0,0x0]⟩

private theorem p6_44v0_ok : p6_44v0.check ((Seven.keep6[44]?).getD []) (SmallPackets.proposed 7 Eight.codes7) := by decide +kernel

private theorem p6_44v0_refs : p6_44v0.items.toList.all (fun e => SmallPackets.permitted 7 Eight.codes7 (BulkBits.ref e)) := by decide +kernel

private def p6_44 : Array (SmallPackets.Checked 7 Eight.codes7 ((Seven.keep6[44]?).getD [])) := #[⟨p6_44v0,p6_44v0_ok,p6_44v0_refs⟩]

private def t6_44c0 : Array Cell := #[⟨0,34359738367,words58 35 0x1622000000000004c8400000000000f2000000000000887c0000000000151e0000000000068740000000000191c00000000000606c0000000000171a00000000000706400000000002018000000000007c5c00000000001e1600000000000745400000000002114000000000001c4c0000000000061200000000000144400000000000410000000000002c3c0000000000120e00000000000443400000000000e0c00000000000342c0000000000140a00000000000082400000000000908000000000000c1c0000000000080600000000000041400000000000004000000000006c0c00000000000a0200000000000400400000000000c00⟩]

private theorem t6_44c0_ok : t6_44c0.toList.all (genericCheckCell (SmallPackets.accepts 7 1 Eight.codes7 ((Seven.keep6[44]?).getD []) p6_44)) := by decide +kernel

private def t6_44 : Table := ⟨t6_44c0,#[1,0,0,0,0],1⟩

private theorem checks6_44 : t6_44.cells.toList.all (genericCheckCell (SmallPackets.accepts 7 1 Eight.codes7 ((Seven.keep6[44]?).getD []) p6_44)) := t6_44c0_ok

private theorem exhaust6_44 : scan t6_44 1 0 [0] :=
  (scanStrict_eq 35 t6_44 1 0 [0]).symm.trans (by decide +kernel)

theorem row6_44 (b7 : Bad7) (b8 : Bad8) : Row 7 1 Eight.codes7 ((Seven.keep6[44]?).getD []) :=
  SmallPackets.row_checked t6_44 p6_44 b7 b8 checks6_44 exhaust6_44


private def p6_45v0 : BulkBits.Packet := ⟨#[0x100002782,0x400000d7e,0x200001856,0x800000d7e,0x2009b5,0x8009b5,0x4069aa,0x10069aa,0x20048d2,0x1075b6,0x80009b5,0x200009b5,0x100069aa,0x400069aa,0x800048d2,0x40075b6,0x834a2,0x1537e,0x40000037be,0x100000037be,0x2537e,0x46696,0x2000000977a,0x1000000091de,0x80000005f6e,0x2000000091de,0x2000008cfa,0x1000001e76,0x8000008cfa,0x40000006d86,0x10000000091de,0x800000005f6e,0x20000000091de,0x400000006d86,0x4000000007e96],[0x7ffffffff,0x37e808e3b,0x1c3febef0,0xfff0,0x7ffffffff,0x6e1fffff7,0x3fff020f,0x23c328e31,0x7ffffffff,0x1c7f75d0,0xf,0x6b517bef5,0x7ffffffff,0x101c0,0x220000c31,0xc0f1c70,0x7ffffffff,0x0,0x80d0000,0x10c30,0x7ffffffff,0x0,0x0,0x30,0x7ffffffff,0x0,0x0,0x0]⟩

private theorem p6_45v0_ok : p6_45v0.check ((Seven.keep6[45]?).getD []) (SmallPackets.proposed 7 Eight.codes7) := by decide +kernel

private theorem p6_45v0_refs : p6_45v0.items.toList.all (fun e => SmallPackets.permitted 7 Eight.codes7 (BulkBits.ref e)) := by decide +kernel

private def p6_45 : Array (SmallPackets.Checked 7 Eight.codes7 ((Seven.keep6[45]?).getD [])) := #[⟨p6_45v0,p6_45v0_ok,p6_45v0_refs⟩]

private def t6_45c0 : Array Cell := #[⟨0,34359738367,words58 35 0x222200000000000808400000000001e20000000000007c7c0000000000211e0000000000064740000000000171c00000000000606c00000000001d1a0000000000058640000000000131800000000000705c0000000000121600000000000685400000000001b14000000000000c4c000000000001120000000000008440000000000001000000000000383c00000000000d0e000000000002c3400000000000c0c00000000000282c00000000000f0a0000000000020240000000000070800000000000141c000000000006060000000000010140000000000090400000000000400c0000000000150200000000000500400000000001100⟩]

private theorem t6_45c0_ok : t6_45c0.toList.all (genericCheckCell (SmallPackets.accepts 7 1 Eight.codes7 ((Seven.keep6[45]?).getD []) p6_45)) := by decide +kernel

private def t6_45 : Table := ⟨t6_45c0,#[1,0,0,0,0],1⟩

private theorem checks6_45 : t6_45.cells.toList.all (genericCheckCell (SmallPackets.accepts 7 1 Eight.codes7 ((Seven.keep6[45]?).getD []) p6_45)) := t6_45c0_ok

private theorem exhaust6_45 : scan t6_45 1 0 [0] :=
  (scanStrict_eq 35 t6_45 1 0 [0]).symm.trans (by decide +kernel)

theorem row6_45 (b7 : Bad7) (b8 : Bad8) : Row 7 1 Eight.codes7 ((Seven.keep6[45]?).getD []) :=
  SmallPackets.row_checked t6_45 p6_45 b7 b8 checks6_45 exhaust6_45


private def p6_46v0 : BulkBits.Packet := ⟨#[0x4003e8,0x100003e8,0x800b1d,0x20008c9,0x800008c9,0x20000b1d,0x100000dc2,0x2000027aa,0x400000de6,0x8000027ae,0x100bd9,0x2009a1,0x2000000003e8,0x1000b19,0x1094d,0x20000000003e8,0x40add,0x4000bd9,0x80009a1,0x40000b19,0x80000000a11,0x100000000ca5,0x85af2,0x400000377e,0x25376,0x10000005e7e,0x1000001e7e,0x2000000c75,0x8000000b85,0x20000000d49,0x400000077d2,0x800000000a11,0x1000000000ca5,0x4000000077d2,0x40000000092ce],[0x7ffffffff,0x59c39b224,0x3c24400,0xffc1b,0x7ffffffff,0x3c3faf5ff,0x7f81d3ff,0x25d070c40,0x7ffffffff,0x1bff9f03f,0x3ff,0x2d3de6cff,0x7ffffffff,0x70700f,0x240004043,0xcc6dc03,0x7ffffffff,0x3,0x4809003,0x464c03,0x7ffffffff,0x9003,0x3,0xc01,0x7ffffffff,0x0,0x0,0x0]⟩

private theorem p6_46v0_ok : p6_46v0.check ((Seven.keep6[46]?).getD []) (SmallPackets.proposed 7 Eight.codes7) := by decide +kernel

private theorem p6_46v0_refs : p6_46v0.items.toList.all (fun e => SmallPackets.permitted 7 Eight.codes7 (BulkBits.ref e)) := by decide +kernel

private def p6_46 : Array (SmallPackets.Checked 7 Eight.codes7 ((Seven.keep6[46]?).getD [])) := #[⟨p6_46v0,p6_46v0_ok,p6_46v0_refs⟩]

private def t6_46c0 : Array Cell := #[⟨0,34359738367,words58 35 0x2222000000000003c8400000000002020000000000007c7c0000000000211e0000000000030740000000000151c00000000000506c00000000001e1a0000000000074640000000000191800000000000705c00000000001716000000000006c5400000000001a1400000000000244c00000000000812000000000001c440000000000061000000000000103c0000000000130e0000000000014340000000000010c00000000000482c0000000000110a000000000000c2400000000000d0800000000000081c00000000000006000000000002c1400000000000a0400000000000580c0000000000100200000000000600400000000000e00⟩]

private theorem t6_46c0_ok : t6_46c0.toList.all (genericCheckCell (SmallPackets.accepts 7 1 Eight.codes7 ((Seven.keep6[46]?).getD []) p6_46)) := by decide +kernel

private def t6_46 : Table := ⟨t6_46c0,#[1,0,0,0,0],1⟩

private theorem checks6_46 : t6_46.cells.toList.all (genericCheckCell (SmallPackets.accepts 7 1 Eight.codes7 ((Seven.keep6[46]?).getD []) p6_46)) := t6_46c0_ok

private theorem exhaust6_46 : scan t6_46 1 0 [0] :=
  (scanStrict_eq 35 t6_46 1 0 [0]).symm.trans (by decide +kernel)

theorem row6_46 (b7 : Bad7) (b8 : Bad8) : Row 7 1 Eight.codes7 ((Seven.keep6[46]?).getD []) :=
  SmallPackets.row_checked t6_46 p6_46 b7 b8 checks6_46 exhaust6_46


private def p6_47v0 : BulkBits.Packet := ⟨#[0x103772,0x4003772,0x100003a72,0x200003a72,0x4000012c6,0x2022e,0x800003aa6,0x204bb6,0x404bb6,0x805e76,0x1005e76,0x2004bca,0x8004bb6,0x10004bb6,0x20005e76,0x40005e76,0x80004bca,0x40000007a02,0x80000007a02,0x1000000095ca,0x200000008e8a,0x10272,0x1000006c5e,0x2000007e82,0x4000007e82,0x400000007a02,0x800000007a02,0x10000000095ca,0x8000008d46,0x10000008d46,0x2000000008e8a,0x4000000008e96,0x40366,0x80366,0x2000000963a],[0x7ffffffff,0x311e07383,0x0,0x1ff81,0x7ffffffff,0xfee319f,0x1e0fff,0x1f676c66f,0x7ffffffff,0x0,0x7f,0xf7f6f7ef,0x7ffffffff,0x0,0x2821084,0x200000,0x7ffffffff,0x0,0x0,0x0,0x7ffffffff,0x0,0x0,0x0,0x7ffffffff,0x0,0x0,0x0]⟩

private theorem p6_47v0_ok : p6_47v0.check ((Seven.keep6[47]?).getD []) (SmallPackets.proposed 7 Eight.codes7) := by decide +kernel

private theorem p6_47v0_refs : p6_47v0.items.toList.all (fun e => SmallPackets.permitted 7 Eight.codes7 (BulkBits.ref e)) := by decide +kernel

private def p6_47 : Array (SmallPackets.Checked 7 Eight.codes7 ((Seven.keep6[47]?).getD [])) := #[⟨p6_47v0,p6_47v0_ok,p6_47v0_refs⟩]

private def t6_47c0 : Array Cell := #[⟨0,34359738367,words58 35 0x1f2200000000000788400000000001b2000000000000687c0000000000191e0000000000050740000000000131c00000000000486c0000000000111a00000000000886400000000001d1800000000000705c00000000001816000000000005c540000000000161400000000000184c00000000000412000000000000c440000000000021000000000000403c00000000000f0e00000000000383400000000000d0c00000000000302c0000000000010a000000000002c2400000000000a0800000000000241c00000000000806000000000001c140000000000000400000000000840c0000000000200200000000000140400000000001500⟩]

private theorem t6_47c0_ok : t6_47c0.toList.all (genericCheckCell (SmallPackets.accepts 7 1 Eight.codes7 ((Seven.keep6[47]?).getD []) p6_47)) := by decide +kernel

private def t6_47 : Table := ⟨t6_47c0,#[1,0,0,0,0],1⟩

private theorem checks6_47 : t6_47.cells.toList.all (genericCheckCell (SmallPackets.accepts 7 1 Eight.codes7 ((Seven.keep6[47]?).getD []) p6_47)) := t6_47c0_ok

private theorem exhaust6_47 : scan t6_47 1 0 [0] :=
  (scanStrict_eq 35 t6_47 1 0 [0]).symm.trans (by decide +kernel)

theorem row6_47 (b7 : Bad7) (b8 : Bad8) : Row 7 1 Eight.codes7 ((Seven.keep6[47]?).getD []) :=
  SmallPackets.row_checked t6_47 p6_47 b7 b8 checks6_47 exhaust6_47


end ThreeProblems.FCExact.Eight.S7
