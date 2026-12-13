import FCExact.BulkSmall
import FCExact.EightData7

namespace ThreeProblems.FCExact.Eight.S7
open ThreeProblems.FCExact ThreeProblems.FCExact.SmallCoverage ThreeProblems.FCSeedEight
set_option maxRecDepth 131072
set_option maxHeartbeats 0


private def p6_12v0 : BulkBits.Packet := ⟨#[0x800007aaa,0x808c7e,0x800058a2,0x20006146,0x400058e6,0x4000058a2,0x100006146,0x2000058e6,0x47756,0x29086,0x207756,0x109086,0x800380e,0x4001d5e,0x200000007aaa,0x200000058a2,0x8000006146,0x100000058e6,0x1000000058a2,0x40000006146,0x800000058e6,0x200000380e,0x108d2,0x1000000002f76,0x2000000002f82,0x1000001d5e,0x400000003a3a,0x800000002f52,0x4000000002f82,0x1000c69,0x200916a,0x87cfe,0x407cfe,0x10002582,0x4000002582],[0x1fffffff,0x2002a00,0x601e05001,0x380003f00,0x7ffffffff,0x780e49524,0x1e01fcfff,0x429154a,0x7ffffffff,0xe003831e,0x600000ff,0x0,0x7ffffffff,0x60000002,0x0,0x0,0x7ffffffff,0x0,0x0,0x0,0x7ffffffff,0x0,0x0,0x0,0x7ffffffff,0x0,0x0,0x0]⟩

private theorem p6_12v0_ok : p6_12v0.check ((Seven.keep6[12]?).getD []) (SmallPackets.proposed 7 Eight.codes7) := by decide +kernel

private theorem p6_12v0_refs : p6_12v0.items.toList.all (fun e => SmallPackets.permitted 7 Eight.codes7 (BulkBits.ref e)) := by decide +kernel

private def p6_12 : Array (SmallPackets.Checked 7 Eight.codes7 ((Seven.keep6[12]?).getD [])) := #[⟨p6_12v0,p6_12v0_ok,p6_12v0_refs⟩]

private def t6_12c0 : Array Cell := #[⟨0,34359738367,words58 35 0x1c2200000000000608400000000001720000000000006c7c00000000001a1e0000000000038740000000000121c00000000000506c0000000000131a000000000003c640000000000111800000000000405c000000000022160000000000054540000000000191400000000000004c00000000000512000000000001c440000000000061000000000000083c0000000000040e000000000000c340000000000210c00000000000302c00000000000d0a00000000000782400000000001d0800000000000041c0000000000200600000000000281400000000000b04000000000007c0c0000000000080200000000000240400000000001600⟩]

private theorem t6_12c0_ok : t6_12c0.toList.all (genericCheckCell (SmallPackets.accepts 7 1 Eight.codes7 ((Seven.keep6[12]?).getD []) p6_12)) := by decide +kernel

private def t6_12 : Table := ⟨t6_12c0,#[1,0,0,0,0],1⟩

private theorem checks6_12 : t6_12.cells.toList.all (genericCheckCell (SmallPackets.accepts 7 1 Eight.codes7 ((Seven.keep6[12]?).getD []) p6_12)) := t6_12c0_ok

private theorem exhaust6_12 : scan t6_12 1 0 [0] :=
  (scanStrict_eq 35 t6_12 1 0 [0]).symm.trans (by decide +kernel)

theorem row6_12 (b7 : Bad7) (b8 : Bad8) : Row 7 1 Eight.codes7 ((Seven.keep6[12]?).getD []) :=
  SmallPackets.row_checked t6_12 p6_12 b7 b8 checks6_12 exhaust6_12


private def p6_13v0 : BulkBits.Packet := ⟨#[0x10000c09,0x40431,0x1000502,0x80271e,0x100d0d,0x40000c25,0x8000ac1,0x804e6,0x20431,0x402902,0x2000502,0x2000054ca,0x4000054b6,0x800033f6,0x40009a9,0x8000000009c5,0x800007d02,0x200d0d,0x10789,0x200009b9,0x1000009b9,0x4000000007682,0x800000054b6,0x1000000054ca,0x80000009b9,0x400000009b9,0x4000000004be,0x200000000362e,0x4000000c09,0x20000000c25,0x1000000ac1,0x100000033f6,0x20000009a9,0x10000000009c5,0x200000007d02],[0x7ffffffff,0x13fd1801,0x7ccc1ffce,0xff81982,0x7ffffffff,0x3f4faffff,0x7b3ffffbf,0x471c0042,0x7ffffffff,0xf00627ff,0x3fff9e,0x75acbda,0x7ffffffff,0x700607ff,0x402011a,0xb71e26b5,0x7ffffffff,0x7f,0x800402b5,0x10c0080,0x7ffffffff,0x0,0x40080,0x0,0x7ffffffff,0x0,0x0,0x0]⟩

private theorem p6_13v0_ok : p6_13v0.check ((Seven.keep6[13]?).getD []) (SmallPackets.proposed 7 Eight.codes7) := by decide +kernel

private theorem p6_13v0_refs : p6_13v0.items.toList.all (fun e => SmallPackets.permitted 7 Eight.codes7 (BulkBits.ref e)) := by decide +kernel

private def p6_13 : Array (SmallPackets.Checked 7 Eight.codes7 ((Seven.keep6[13]?).getD [])) := #[⟨p6_13v0,p6_13v0_ok,p6_13v0_refs⟩]

private def t6_13c0 : Array Cell := #[⟨0,34359738367,words58 35 0x1522000000000006c8400000000002120000000000003c7c00000000001a1e0000000000088740000000000171c00000000000586c0000000000191a00000000000746400000000001f1800000000000605c00000000001c1600000000000805400000000001e1400000000000404c00000000000c12000000000002c440000000000141000000000000343c0000000000050e000000000004c340000000000000c00000000000182c00000000000e0a00000000000282400000000000208000000000000c1c0000000000090600000000000441400000000000404000000000001c0c0000000000010200000000000200400000000001200⟩]

private theorem t6_13c0_ok : t6_13c0.toList.all (genericCheckCell (SmallPackets.accepts 7 1 Eight.codes7 ((Seven.keep6[13]?).getD []) p6_13)) := by decide +kernel

private def t6_13 : Table := ⟨t6_13c0,#[1,0,0,0,0],1⟩

private theorem checks6_13 : t6_13.cells.toList.all (genericCheckCell (SmallPackets.accepts 7 1 Eight.codes7 ((Seven.keep6[13]?).getD []) p6_13)) := t6_13c0_ok

private theorem exhaust6_13 : scan t6_13 1 0 [0] :=
  (scanStrict_eq 35 t6_13 1 0 [0]).symm.trans (by decide +kernel)

theorem row6_13 (b7 : Bad7) (b8 : Bad8) : Row 7 1 Eight.codes7 ((Seven.keep6[13]?).getD []) :=
  SmallPackets.row_checked t6_13 p6_13 b7 b8 checks6_13 exhaust6_13


private def p6_14v0 : BulkBits.Packet := ⟨#[0x1000432,0x20439,0x100439,0x8290e,0x40290e,0x2000432,0x802762,0x40007d3e,0x80005a66,0x200007d3e,0x400005a66,0x800007d0a,0x40439,0x200439,0x10789,0x200009b9,0x1000009b9,0x400556a,0x800291a,0x80000009b9,0x400000009b9,0x80000000367a,0x2000000003632,0x400000001c0e,0x4000000003632,0x10000005a66,0x20000007d3e,0x80000005a66,0x100000007d3e,0x200000007d0a,0x100000291a,0x200000556a,0x100000000367a,0x10000c69,0x4000000c69],[0x1ffffffff,0x99c840,0x13e600ff9,0x1f98000,0x7ffffffff,0x71e21b7bf,0x6fe1fffff,0xc09ff046,0x7ffffffff,0x6c60671ff,0x7ffff,0xa39b29f,0x7ffffffff,0x60000707f,0x3006,0x6c01ff01e,0x7ffffffff,0x200000007,0x24002401e,0x8d00a,0x7ffffffff,0x0,0x4000,0x0,0x7ffffffff,0x0,0x0,0x0]⟩

private theorem p6_14v0_ok : p6_14v0.check ((Seven.keep6[14]?).getD []) (SmallPackets.proposed 7 Eight.codes7) := by decide +kernel

private theorem p6_14v0_refs : p6_14v0.items.toList.all (fun e => SmallPackets.permitted 7 Eight.codes7 (BulkBits.ref e)) := by decide +kernel

private def p6_14 : Array (SmallPackets.Checked 7 Eight.codes7 ((Seven.keep6[14]?).getD [])) := #[⟨p6_14v0,p6_14v0_ok,p6_14v0_refs⟩]

private def t6_14c0 : Array Cell := #[⟨0,34359738367,words58 35 0x18220000000000058840000000000202000000000000547c0000000000171e00000000000747400000000001c1c000000000006c6c0000000000141a00000000000686400000000001918000000000004c5c00000000002216000000000007c5400000000001e14000000000002c4c00000000000a120000000000024440000000000101000000000000203c0000000000070e000000000003c340000000000210c00000000000482c0000000000110a0000000000014240000000000000800000000000181c0000000000040600000000000341400000000000204000000000000c0c00000000000c0200000000000040400000000000e00⟩]

private theorem t6_14c0_ok : t6_14c0.toList.all (genericCheckCell (SmallPackets.accepts 7 1 Eight.codes7 ((Seven.keep6[14]?).getD []) p6_14)) := by decide +kernel

private def t6_14 : Table := ⟨t6_14c0,#[1,0,0,0,0],1⟩

private theorem checks6_14 : t6_14.cells.toList.all (genericCheckCell (SmallPackets.accepts 7 1 Eight.codes7 ((Seven.keep6[14]?).getD []) p6_14)) := t6_14c0_ok

private theorem exhaust6_14 : scan t6_14 1 0 [0] :=
  (scanStrict_eq 35 t6_14 1 0 [0]).symm.trans (by decide +kernel)

theorem row6_14 (b7 : Bad7) (b8 : Bad8) : Row 7 1 Eight.codes7 ((Seven.keep6[14]?).getD []) :=
  SmallPackets.row_checked t6_14 p6_14 b7 b8 checks6_14 exhaust6_14


private def p6_15v0 : BulkBits.Packet := ⟨#[0x20c09,0x40000c25,0x100c09,0x200000c25,0x2009a9,0x809c5,0x409a9,0x4009c5,0x10bb5,0x800ac1,0x4000e26,0x10003242,0x8000fa6,0x800036c2,0x20000431,0x4000036c2,0x8000035e2,0x100000431,0x80000000d0d,0x1000000b6d,0x10000000d0d,0x100834a,0x20082f6,0x80000007d1,0x4000007e86,0x200000434e,0x20000007e8e,0x400000007d1,0x100000007e8e,0x200000007f4e,0x4000000007ca,0x8000000037da,0x10000000039f2,0x20000000039c2,0x40000000039c2],[0x7ffffffff,0x6289d0205,0x3ff844bf0,0x3fff0,0x7ffffffff,0x1dffcbff0,0x3fbc035f,0x488800ff,0x7ffffffff,0x7fc3dff,0xf,0xcb801fff,0x7ffffffff,0x7c00ff,0x42001550,0x33c1dff,0x7ffffffff,0x0,0x13c040f,0x33,0x7ffffffff,0x0,0x0,0x0,0x7ffffffff,0x0,0x0,0x0]⟩

private theorem p6_15v0_ok : p6_15v0.check ((Seven.keep6[15]?).getD []) (SmallPackets.proposed 7 Eight.codes7) := by decide +kernel

private theorem p6_15v0_refs : p6_15v0.items.toList.all (fun e => SmallPackets.permitted 7 Eight.codes7 (BulkBits.ref e)) := by decide +kernel

private def p6_15 : Array (SmallPackets.Checked 7 Eight.codes7 ((Seven.keep6[15]?).getD [])) := #[⟨p6_15v0,p6_15v0_ok,p6_15v0_refs⟩]

private def t6_15c0 : Array Cell := #[⟨0,34359738367,words58 35 0x222200000000000848400000000002020000000000007c7c00000000001e1e00000000000747400000000001c1c00000000000486c00000000001b1a00000000000686400000000001418000000000005c5c000000000018160000000000064540000000000131400000000000404c00000000000f12000000000000c440000000000111000000000000343c0000000000010e00000000000383400000000000b0c00000000000302c00000000000a0a0000000000058240000000000150800000000000241c000000000007060000000000010140000000000020400000000000140c0000000000060200000000000000400000000000800⟩]

private theorem t6_15c0_ok : t6_15c0.toList.all (genericCheckCell (SmallPackets.accepts 7 1 Eight.codes7 ((Seven.keep6[15]?).getD []) p6_15)) := by decide +kernel

private def t6_15 : Table := ⟨t6_15c0,#[1,0,0,0,0],1⟩

private theorem checks6_15 : t6_15.cells.toList.all (genericCheckCell (SmallPackets.accepts 7 1 Eight.codes7 ((Seven.keep6[15]?).getD []) p6_15)) := t6_15c0_ok

private theorem exhaust6_15 : scan t6_15 1 0 [0] :=
  (scanStrict_eq 35 t6_15 1 0 [0]).symm.trans (by decide +kernel)

theorem row6_15 (b7 : Bad7) (b8 : Bad8) : Row 7 1 Eight.codes7 ((Seven.keep6[15]?).getD []) :=
  SmallPackets.row_checked t6_15 p6_15 b7 b8 checks6_15 exhaust6_15


private def p6_16v0 : BulkBits.Packet := ⟨#[0x800003e8,0x2000003e8,0x200000003e8,0x800000003e8,0x40c59,0x2000c61,0x100004232,0x40000607a,0x8000060c2,0x107ba6,0x207baa,0x406af6,0x806ac6,0x1007bbe,0x8001e0e,0x10003852,0x20001de2,0x40003862,0x4001d9a,0x40000004232,0x10000000607a,0x2000000060c2,0x8161e,0x10bca,0x2000001e0e,0x4000003852,0x1000000003a7a,0x20bda,0x8000001de2,0x10000003862,0x2000000003a96,0x1000001d9a,0x4000000012aa,0x800000003a6a,0x4000000003a9a],[0x7ffffffff,0xb307fe0f,0x7f83c000,0x7fe1f,0x7ffffffff,0x3875ccecf,0x383fff,0x9985561a,0x7ffffffff,0x40003f,0x1ff,0x3888c024f,0x7ffffffff,0x3f,0x10008004a,0x80003f,0x7ffffffff,0x3,0xf,0x35,0x7ffffffff,0xf,0x5,0x0,0x7ffffffff,0x0,0x0,0x0]⟩

private theorem p6_16v0_ok : p6_16v0.check ((Seven.keep6[16]?).getD []) (SmallPackets.proposed 7 Eight.codes7) := by decide +kernel

private theorem p6_16v0_refs : p6_16v0.items.toList.all (fun e => SmallPackets.permitted 7 Eight.codes7 (BulkBits.ref e)) := by decide +kernel

private def p6_16 : Array (SmallPackets.Checked 7 Eight.codes7 ((Seven.keep6[16]?).getD [])) := #[⟨p6_16v0,p6_16v0_ok,p6_16v0_refs⟩]

private def t6_16c0 : Array Cell := #[⟨0,34359738367,words58 35 0x222200000000000788400000000001a2000000000000847c0000000000201e0000000000054740000000000141c000000000000c6c0000000000131a00000000000086400000000001d1800000000000705c0000000000191600000000000605400000000001f1400000000000204c000000000007120000000000004440000000000061000000000000003c0000000000110e00000000000403400000000000f0c00000000000382c0000000000120a00000000000142400000000000d0800000000000301c00000000000b060000000000028140000000000090400000000000580c00000000000402000000000006c0400000000001700⟩]

private theorem t6_16c0_ok : t6_16c0.toList.all (genericCheckCell (SmallPackets.accepts 7 1 Eight.codes7 ((Seven.keep6[16]?).getD []) p6_16)) := by decide +kernel

private def t6_16 : Table := ⟨t6_16c0,#[1,0,0,0,0],1⟩

private theorem checks6_16 : t6_16.cells.toList.all (genericCheckCell (SmallPackets.accepts 7 1 Eight.codes7 ((Seven.keep6[16]?).getD []) p6_16)) := t6_16c0_ok

private theorem exhaust6_16 : scan t6_16 1 0 [0] :=
  (scanStrict_eq 35 t6_16 1 0 [0]).symm.trans (by decide +kernel)

theorem row6_16 (b7 : Bad7) (b8 : Bad8) : Row 7 1 Eight.codes7 ((Seven.keep6[16]?).getD []) :=
  SmallPackets.row_checked t6_16 p6_16 b7 b8 checks6_16 exhaust6_16


private def p6_17v0 : BulkBits.Packet := ⟨#[0x100003e8,0x8000003e8,0x40000003e8,0x2000000003e8,0x2000c61,0x10000429a,0x200006006,0x40000607e,0x1068a6,0x207c2e,0x4069e2,0x1008b9a,0x80003932,0x8001e0a,0x20001e1e,0x40003866,0x4001d82,0x4000000429a,0x80000006006,0x10000000607e,0x4160a,0x8161a,0x20000003932,0x10bd6,0x2000001e0a,0x1000000003a76,0x20bde,0x8000001e1e,0x10000003866,0x2000000003aae,0x1000001d82,0x4000000012b2,0x800000003a5a,0x4000000003ab2,0x800c69],[0x3ffffffff,0x5901ef0f,0x3f80e000,0x1ff1f,0x7ffffffff,0x1c37f37ef,0x4000e0fff,0x44d916300,0x7ffffffff,0x40070101f,0x4000000ff,0x1c4870165,0x7ffffffff,0x40000001f,0x80020025,0x80000f,0x7ffffffff,0x3,0xf,0x5,0x7ffffffff,0xf,0x5,0x0,0x7ffffffff,0x0,0x0,0x0]⟩

private theorem p6_17v0_ok : p6_17v0.check ((Seven.keep6[17]?).getD []) (SmallPackets.proposed 7 Eight.codes7) := by decide +kernel

private theorem p6_17v0_refs : p6_17v0.items.toList.all (fun e => SmallPackets.permitted 7 Eight.codes7 (BulkBits.ref e)) := by decide +kernel

private def p6_17 : Array (SmallPackets.Checked 7 Eight.codes7 ((Seven.keep6[17]?).getD [])) := #[⟨p6_17v0,p6_17v0_ok,p6_17v0_refs⟩]

private def t6_17c0 : Array Cell := #[⟨0,34359738367,words58 35 0x21220000000000074840000000000192000000000000807c00000000001f1e000000000000c740000000000131c00000000000486c0000000000111a00000000000586400000000001c18000000000006c5c0000000000021600000000000605400000000001e1400000000000044c000000000007120000000000018440000000000051000000000000303c00000000000f0e0000000000038340000000000000c00000000000342c0000000000100a00000000000102400000000000b0800000000000881c00000000000a060000000000024140000000000080400000000000540c0000000000140200000000000680400000000001700⟩]

private theorem t6_17c0_ok : t6_17c0.toList.all (genericCheckCell (SmallPackets.accepts 7 1 Eight.codes7 ((Seven.keep6[17]?).getD []) p6_17)) := by decide +kernel

private def t6_17 : Table := ⟨t6_17c0,#[1,0,0,0,0],1⟩

private theorem checks6_17 : t6_17.cells.toList.all (genericCheckCell (SmallPackets.accepts 7 1 Eight.codes7 ((Seven.keep6[17]?).getD []) p6_17)) := t6_17c0_ok

private theorem exhaust6_17 : scan t6_17 1 0 [0] :=
  (scanStrict_eq 35 t6_17 1 0 [0]).symm.trans (by decide +kernel)

theorem row6_17 (b7 : Bad7) (b8 : Bad8) : Row 7 1 Eight.codes7 ((Seven.keep6[17]?).getD []) :=
  SmallPackets.row_checked t6_17 p6_17 b7 b8 checks6_17 exhaust6_17


private def p6_18v0 : BulkBits.Packet := ⟨#[0x400003e8,0x4000003e8,0x8000081f2,0x100000003e8,0x1000000003e8,0x1008c7a,0x800c5d,0x2008c7a,0x20004d76,0x8000613a,0x100004d76,0x20000613a,0x290c2,0x88c06,0x48b32,0x108b32,0x2090c2,0x408c06,0x4002d02,0x1000371e,0x8002d02,0x2000000081f2,0x8000004d76,0x2000000613a,0x40000004d76,0x8000000613a,0x1000002d02,0x400000001f02,0x800000003a56,0x2000000003ab6,0x10012,0x400000371e,0x2000002d02,0x1000000003a56,0x4000000003ab6],[0x7ffffffff,0x3b402d7b,0xfc2c0004,0x1ff03b,0x7ffffffff,0x1b,0x3e3ffff,0x10d55d540,0x7ffffffff,0xe073ff,0xfff,0x444911b,0x7ffffffff,0xfb,0x9,0x1b,0x7ffffffff,0x3,0x1b,0x9,0x7ffffffff,0x1b,0x0,0x0,0x7ffffffff,0x0,0x0,0x0]⟩

private theorem p6_18v0_ok : p6_18v0.check ((Seven.keep6[18]?).getD []) (SmallPackets.proposed 7 Eight.codes7) := by decide +kernel

private theorem p6_18v0_refs : p6_18v0.items.toList.all (fun e => SmallPackets.permitted 7 Eight.codes7 (BulkBits.ref e)) := by decide +kernel

private def p6_18 : Array (SmallPackets.Checked 7 Eight.codes7 ((Seven.keep6[18]?).getD [])) := #[⟨p6_18v0,p6_18v0_ok,p6_18v0_refs⟩]

private def t6_18c0 : Array Cell := #[⟨0,34359738367,words58 35 0x22220000000000074840000000000212000000000000707c00000000001b1e0000000000054740000000000041c00000000000646c0000000000181a000000000005c640000000000031800000000000585c00000000001f1600000000000805400000000001a1400000000000084c00000000000112000000000002c4400000000000a1000000000000243c0000000000000e0000000000020340000000000130c00000000000502c0000000000120a000000000001c240000000000050800000000000181c0000000000110600000000000401400000000000f0400000000000340c00000000000e0200000000000300400000000001e00⟩]

private theorem t6_18c0_ok : t6_18c0.toList.all (genericCheckCell (SmallPackets.accepts 7 1 Eight.codes7 ((Seven.keep6[18]?).getD []) p6_18)) := by decide +kernel

private def t6_18 : Table := ⟨t6_18c0,#[1,0,0,0,0],1⟩

private theorem checks6_18 : t6_18.cells.toList.all (genericCheckCell (SmallPackets.accepts 7 1 Eight.codes7 ((Seven.keep6[18]?).getD []) p6_18)) := t6_18c0_ok

private theorem exhaust6_18 : scan t6_18 1 0 [0] :=
  (scanStrict_eq 35 t6_18 1 0 [0]).symm.trans (by decide +kernel)

theorem row6_18 (b7 : Bad7) (b8 : Bad8) : Row 7 1 Eight.codes7 ((Seven.keep6[18]?).getD []) :=
  SmallPackets.row_checked t6_18 p6_18 b7 b8 checks6_18 exhaust6_18


private def p6_19v0 : BulkBits.Packet := ⟨#[0x100003e8,0x8000003e8,0x4000016c,0x8000016c,0x20000016c,0x40000016c,0x80254,0x400254,0x40000003e8,0x2000000003e8,0x1000c61,0x2000c61,0x100006172,0x1000000016c,0x2000000016c,0x8000000016c,0x10000000016c,0x107cd2,0x207cd2,0x40037f2,0x80037f2,0x200037fe,0x40000006172,0x2132a,0x4132a,0x10000037f2,0x20000037f2,0x80000037fe,0x400000003a2a,0x10c65,0x800c65,0x800000003a8e,0x1000000003a8e,0x2000000003aaa,0x4000000003abe],[0x1fffffff,0x703,0x38e3800c0,0x3fe3ff,0x7ffffffff,0x1879fe3ff,0x6047ffff,0x40,0x7ffffffff,0x6181efff,0x60001fc3,0x828be1fd,0x7ffffffff,0x6001efff,0xa1d5,0x2001e3ff,0x7ffffffff,0x3f,0x2001e3ff,0x200061cd,0x7ffffffff,0x1e3ff,0x200001c1,0x0,0x7ffffffff,0x0,0x0,0x0]⟩

private theorem p6_19v0_ok : p6_19v0.check ((Seven.keep6[19]?).getD []) (SmallPackets.proposed 7 Eight.codes7) := by decide +kernel

private theorem p6_19v0_refs : p6_19v0.items.toList.all (fun e => SmallPackets.permitted 7 Eight.codes7 (BulkBits.ref e)) := by decide +kernel

private def p6_19 : Array (SmallPackets.Checked 7 Eight.codes7 ((Seven.keep6[19]?).getD [])) := #[⟨p6_19v0,p6_19v0_ok,p6_19v0_refs⟩]

private def t6_19c0 : Array Cell := #[⟨0,34359738367,words58 35 0x222200000000000848400000000002020000000000007c7c00000000001c1e0000000000024740000000000101c000000000003c6c0000000000161a00000000000386400000000000d18000000000006c5c000000000008160000000000068540000000000191400000000000044c0000000000051200000000000104400000000000c10000000000000c3c0000000000020e0000000000054340000000000000c00000000000502c0000000000130a000000000002c2400000000000a0800000000000781c000000000007060000000000048140000000000110400000000000180c00000000001802000000000005c0400000000001d00⟩]

private theorem t6_19c0_ok : t6_19c0.toList.all (genericCheckCell (SmallPackets.accepts 7 1 Eight.codes7 ((Seven.keep6[19]?).getD []) p6_19)) := by decide +kernel

private def t6_19 : Table := ⟨t6_19c0,#[1,0,0,0,0],1⟩

private theorem checks6_19 : t6_19.cells.toList.all (genericCheckCell (SmallPackets.accepts 7 1 Eight.codes7 ((Seven.keep6[19]?).getD []) p6_19)) := t6_19c0_ok

private theorem exhaust6_19 : scan t6_19 1 0 [0] :=
  (scanStrict_eq 35 t6_19 1 0 [0]).symm.trans (by decide +kernel)

theorem row6_19 (b7 : Bad7) (b8 : Bad8) : Row 7 1 Eight.codes7 ((Seven.keep6[19]?).getD []) :=
  SmallPackets.row_checked t6_19 p6_19 b7 b8 checks6_19 exhaust6_19


private def p6_20v0 : BulkBits.Packet := ⟨#[0x100003e8,0x800003e8,0x8000003e8,0x2000003e8,0x4000002b4,0x4000f4,0x803a8,0x10003a8,0x40000304,0x40000003e8,0x200000003e8,0x2000000003e8,0x800000003e8,0x10000000304,0x800c59,0x2000c61,0x200058e2,0x1000058d2,0x1000000002b4,0x800000000068,0x47cee,0x28b0e,0x207752,0x10908a,0x8002dbe,0x4003712,0x80000058e2,0x400000058d2,0x2000002dbe,0x108de,0x2000000003aba,0x1000003712,0x400000002f4e,0x1000000003a92,0x4000000003ac2],[0x1ffffffff,0x82ac1e1f,0x2710401d0,0x3fc7fff,0x7ffffffff,0x2315c1eff,0xcffffff,0x11d5b4201,0x7ffffffff,0x43dffff,0x3ffef,0x166b,0x7ffffffff,0x4ffff,0x1209,0xc3fff,0x7ffffffff,0x3f,0xc3fff,0x2fe7,0x7ffffffff,0xc3fff,0x201,0x20,0x7ffffffff,0x0,0x0,0x0]⟩

private theorem p6_20v0_ok : p6_20v0.check ((Seven.keep6[20]?).getD []) (SmallPackets.proposed 7 Eight.codes7) := by decide +kernel

private theorem p6_20v0_refs : p6_20v0.items.toList.all (fun e => SmallPackets.permitted 7 Eight.codes7 (BulkBits.ref e)) := by decide +kernel

private def p6_20 : Array (SmallPackets.Checked 7 Eight.codes7 ((Seven.keep6[20]?).getD [])) := #[⟨p6_20v0,p6_20v0_ok,p6_20v0_refs⟩]

private def t6_20c0 : Array Cell := #[⟨0,34359738367,words58 35 0x222200000000000788400000000002120000000000004c7c0000000000201e000000000002c740000000000121c00000000000306c00000000001b1a00000000000286400000000000d1800000000000685c0000000000091600000000000705400000000001f1400000000000084c00000000000412000000000000c440000000000111000000000000043c0000000000080e0000000000040340000000000000c00000000000602c0000000000190a000000000003c240000000000070800000000000381c000000000005060000000000058140000000000170400000000000180c0000000000140200000000000540400000000001d00⟩]

private theorem t6_20c0_ok : t6_20c0.toList.all (genericCheckCell (SmallPackets.accepts 7 1 Eight.codes7 ((Seven.keep6[20]?).getD []) p6_20)) := by decide +kernel

private def t6_20 : Table := ⟨t6_20c0,#[1,0,0,0,0],1⟩

private theorem checks6_20 : t6_20.cells.toList.all (genericCheckCell (SmallPackets.accepts 7 1 Eight.codes7 ((Seven.keep6[20]?).getD []) p6_20)) := t6_20c0_ok

private theorem exhaust6_20 : scan t6_20 1 0 [0] :=
  (scanStrict_eq 35 t6_20 1 0 [0]).symm.trans (by decide +kernel)

theorem row6_20 (b7 : Bad7) (b8 : Bad8) : Row 7 1 Eight.codes7 ((Seven.keep6[20]?).getD []) :=
  SmallPackets.row_checked t6_20 p6_20 b7 b8 checks6_20 exhaust6_20


private def p6_21v0 : BulkBits.Packet := ⟨#[0x1000b39,0x800b35,0x2000055de,0x10000767a,0x400008c1a,0x800006a52,0x109b5,0x400faa,0x2000f92,0x1035b6,0x2004d2,0x1000530a,0x80009b5,0x40004002,0x800055f2,0x40047c6,0x200054c2,0x87602,0x265a6,0x100000078a6,0x4000004cf2,0x4484a,0x20000004bea,0x80000002f2a,0x1000000007ea,0x200000002f2e,0x1000007e8a,0x20000011d2,0x8000007fb6,0x400000038c2,0x8000000078aa,0x1000000004366,0x20000000078f2,0x40000000605a,0x40000000057d6],[0x7ffffffff,0x51e018620,0x1c3ff8e82,0x1ffc6,0x7ffffffff,0x2e1feffdd,0x3ffc067f,0x23c25864a,0x7ffffffff,0x1c7e79c3,0x3f,0x2709fbacf,0x7ffffffff,0xe01c3,0x220001048,0xc1218c0,0x7ffffffff,0x1,0x4100040,0x20040,0x7ffffffff,0x0,0x40,0x40,0x7ffffffff,0x0,0x0,0x0]⟩

private theorem p6_21v0_ok : p6_21v0.check ((Seven.keep6[21]?).getD []) (SmallPackets.proposed 7 Eight.codes7) := by decide +kernel

private theorem p6_21v0_refs : p6_21v0.items.toList.all (fun e => SmallPackets.permitted 7 Eight.codes7 (BulkBits.ref e)) := by decide +kernel

private def p6_21 : Array (SmallPackets.Checked 7 Eight.codes7 ((Seven.keep6[21]?).getD [])) := #[⟨p6_21v0,p6_21v0_ok,p6_21v0_refs⟩]

private def t6_21c0 : Array Cell := #[⟨0,34359738367,words58 35 0x222200000000000808400000000001f2000000000000787c0000000000211e0000000000064740000000000181c000000000005c6c00000000001d1a0000000000058640000000000131800000000000705c00000000001416000000000006c5400000000001a1400000000000144c000000000004120000000000008440000000000031000000000000383c00000000000d0e00000000000403400000000000b0c00000000000302c00000000000f0a0000000000020240000000000000800000000000041c000000000007060000000000028140000000000090400000000000440c0000000000150200000000000480400000000000600⟩]

private theorem t6_21c0_ok : t6_21c0.toList.all (genericCheckCell (SmallPackets.accepts 7 1 Eight.codes7 ((Seven.keep6[21]?).getD []) p6_21)) := by decide +kernel

private def t6_21 : Table := ⟨t6_21c0,#[1,0,0,0,0],1⟩

private theorem checks6_21 : t6_21.cells.toList.all (genericCheckCell (SmallPackets.accepts 7 1 Eight.codes7 ((Seven.keep6[21]?).getD []) p6_21)) := t6_21c0_ok

private theorem exhaust6_21 : scan t6_21 1 0 [0] :=
  (scanStrict_eq 35 t6_21 1 0 [0]).symm.trans (by decide +kernel)

theorem row6_21 (b7 : Bad7) (b8 : Bad8) : Row 7 1 Eight.codes7 ((Seven.keep6[21]?).getD []) :=
  SmallPackets.row_checked t6_21 p6_21 b7 b8 checks6_21 exhaust6_21


private def p6_22v0 : BulkBits.Packet := ⟨#[0x8009d1,0x1000c15,0x80c09,0x2000c25,0x100006886,0x2000090f2,0x400007c66,0x800007c7a,0x1088d,0x20ac1,0x400e2a,0x100431,0x800009c5,0x203216,0x10005d9a,0x40009a9,0x40005daa,0x8004a56,0x20004a5a,0x10000007d1,0x2000000d0d,0x4000004b82,0x46622,0x10000004bee,0x20000008df6,0x800000007ce,0x100000002d56,0x200000002eae,0x8000007eda,0x400000039ee,0x80000000437a,0x10000000079da,0x20000000079ee,0x400000005f6a,0x4000000005896],[0x7ffffffff,0x100e2107,0x1cfeeba03,0x7ff02,0x7ffffffff,0x2e7fbff7c,0x3ff833ff,0x104e2301,0x7ffffffff,0x11f9df0f,0xff,0x262b9cd30,0x7ffffffff,0x100f0d,0x220100910,0x78450c,0x7ffffffff,0x0,0x80000,0x18010c,0x7ffffffff,0x80000,0x0,0x80000,0x7ffffffff,0x0,0x0,0x0]⟩

private theorem p6_22v0_ok : p6_22v0.check ((Seven.keep6[22]?).getD []) (SmallPackets.proposed 7 Eight.codes7) := by decide +kernel

private theorem p6_22v0_refs : p6_22v0.items.toList.all (fun e => SmallPackets.permitted 7 Eight.codes7 (BulkBits.ref e)) := by decide +kernel

private def p6_22 : Array (SmallPackets.Checked 7 Eight.codes7 ((Seven.keep6[22]?).getD [])) := #[⟨p6_22v0,p6_22v0_ok,p6_22v0_refs⟩]

private def t6_22c0 : Array Cell := #[⟨0,34359738367,words58 35 0x222200000000000808400000000001f2000000000000787c0000000000211e000000000006c7400000000001a1c00000000000646c00000000001d1a0000000000060640000000000171800000000000705c0000000000151600000000000505400000000001314000000000001c4c000000000006120000000000014440000000000041000000000000303c0000000000100e00000000000483400000000000e0c00000000000442c00000000000f0a000000000000c240000000000010800000000000001c00000000000a0600000000000341400000000000b0400000000000080c0000000000160200000000000240400000000000800⟩]

private theorem t6_22c0_ok : t6_22c0.toList.all (genericCheckCell (SmallPackets.accepts 7 1 Eight.codes7 ((Seven.keep6[22]?).getD []) p6_22)) := by decide +kernel

private def t6_22 : Table := ⟨t6_22c0,#[1,0,0,0,0],1⟩

private theorem checks6_22 : t6_22.cells.toList.all (genericCheckCell (SmallPackets.accepts 7 1 Eight.codes7 ((Seven.keep6[22]?).getD []) p6_22)) := t6_22c0_ok

private theorem exhaust6_22 : scan t6_22 1 0 [0] :=
  (scanStrict_eq 35 t6_22 1 0 [0]).symm.trans (by decide +kernel)

theorem row6_22 (b7 : Bad7) (b8 : Bad8) : Row 7 1 Eight.codes7 ((Seven.keep6[22]?).getD []) :=
  SmallPackets.row_checked t6_22 p6_22 b7 b8 checks6_22 exhaust6_22


private def p6_23v0 : BulkBits.Packet := ⟨#[0x100e4a,0x2030b6,0x8030b6,0x100003736,0x2000011c2,0x4000037aa,0x8000037aa,0x4030b6,0x10030b6,0x4174a,0x8000947e,0x10c72,0x800806a,0x10006eaa,0x1000000007a5a,0x20c72,0x2000806a,0x40006eaa,0x2000000007a5a,0x4004b76,0x400000005e16,0x40000000056aa,0x400000011c2,0x80000003736,0x1000000037aa,0x2000000037aa,0x8174a,0x2000000947e,0x2000006eaa,0x400000806a,0x8000006eaa,0x1000000806a,0x1000004b76,0x800000005e16,0x2000d51],[0x3ffffffff,0x5f00b3187,0xf007f800,0x3fff87,0x3ffffffff,0x73dd876bb,0x403c001ff,0x150099e67,0x3ffffffff,0x40c000600,0x40000007f,0x300d88819,0x7ffffffff,0x400000000,0x580008,0x400000800,0x7ffffffff,0x400000000,0x0,0x400000000,0x3ffffffff,0x0,0x0,0x0,0x3ffffffff,0x0,0x0,0x0]⟩

private theorem p6_23v0_ok : p6_23v0.check ((Seven.keep6[23]?).getD []) (SmallPackets.proposed 7 Eight.codes7) := by decide +kernel

private theorem p6_23v0_refs : p6_23v0.items.toList.all (fun e => SmallPackets.permitted 7 Eight.codes7 (BulkBits.ref e)) := by decide +kernel

private def p6_23 : Array (SmallPackets.Checked 7 Eight.codes7 ((Seven.keep6[23]?).getD [])) := #[⟨p6_23v0,p6_23v0_ok,p6_23v0_refs⟩]

private def t6_23c0 : Array Cell := #[⟨0,34359738367,words58 35 0x152200000000000488400000000000e2000000000000847c0000000000141e0000000000064740000000000181c000000000005c6c0000000000161a000000000006c6400000000001f1800000000000785c00000000001d160000000000070540000000000201400000000000184c000000000005120000000000010440000000000031000000000000283c0000000000110e00000000000403400000000000d0c00000000000302c0000000000130a0000000000088240000000000080800000000000081c000000000007060000000000004140000000000000400000000000680c00000000000902000000000003c0400000000000b00⟩]

private theorem t6_23c0_ok : t6_23c0.toList.all (genericCheckCell (SmallPackets.accepts 7 1 Eight.codes7 ((Seven.keep6[23]?).getD []) p6_23)) := by decide +kernel

private def t6_23 : Table := ⟨t6_23c0,#[1,0,0,0,0],1⟩

private theorem checks6_23 : t6_23.cells.toList.all (genericCheckCell (SmallPackets.accepts 7 1 Eight.codes7 ((Seven.keep6[23]?).getD []) p6_23)) := t6_23c0_ok

private theorem exhaust6_23 : scan t6_23 1 0 [0] :=
  (scanStrict_eq 35 t6_23 1 0 [0]).symm.trans (by decide +kernel)

theorem row6_23 (b7 : Bad7) (b8 : Bad8) : Row 7 1 Eight.codes7 ((Seven.keep6[23]?).getD []) :=
  SmallPackets.row_checked t6_23 p6_23 b7 b8 checks6_23 exhaust6_23


end ThreeProblems.FCExact.Eight.S7
