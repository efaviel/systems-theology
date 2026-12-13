import FCExact.BulkSmall
import FCExact.EightData7

namespace ThreeProblems.FCExact.Eight.S7
open ThreeProblems.FCExact ThreeProblems.FCExact.SmallCoverage ThreeProblems.FCSeedEight
set_option maxRecDepth 131072
set_option maxHeartbeats 0


private def p6_48v0 : BulkBits.Packet := ⟨#[0x4003e8,0x10003e8,0x100003e8,0x400003e8,0x200000068,0x20002b4,0x800002b4,0x100002f56,0x1000000003e8,0x2000000003e8,0x800f4,0x200000002fc,0x40000003a8,0x100000003a8,0x80000000304,0x10000000003e8,0x20000000003e8,0x800000000304,0x105e3e,0x205652,0x805652,0x4005e3e,0x8005652,0x20005652,0x4000000975e,0x10172,0x1000007dea,0x200000960a,0x20172,0x4036e,0x800000960a,0x40000000975e,0x400003aba,0x800003aba,0x40000000097a6],[0xffffffff,0x12018370,0x7010,0xffff7f,0x7ffffffff,0x10e6dbf6f,0x3011fffff,0xe9d80090,0x7ffffffff,0x3ff7f,0x3000000ff,0x4249d0f,0x7ffffffff,0xf2f,0xf,0x3ff7f,0x7ffffffff,0xf,0x3ff7f,0xc0f,0x7ffffffff,0x3ff7f,0x5,0x3,0x7ffffffff,0x0,0x0,0x0]⟩

private theorem p6_48v0_ok : p6_48v0.check ((Seven.keep6[48]?).getD []) (SmallPackets.proposed 7 Eight.codes7) := by decide +kernel

private theorem p6_48v0_refs : p6_48v0.items.toList.all (fun e => SmallPackets.permitted 7 Eight.codes7 (BulkBits.ref e)) := by decide +kernel

private def p6_48 : Array (SmallPackets.Checked 7 Eight.codes7 ((Seven.keep6[48]?).getD [])) := #[⟨p6_48v0,p6_48v0_ok,p6_48v0_refs⟩]

private def t6_48c0 : Array Cell := #[⟨0,34359738367,words58 35 0x222200000000000408400000000000f2000000000000447c00000000001f1e0000000000024740000000000081c00000000000386c0000000000181a000000000002c6400000000000d1800000000000785c00000000000c16000000000006c5400000000001a1400000000000844c000000000020120000000000010440000000000071000000000000183c0000000000030e000000000005c340000000000020c00000000000582c0000000000150a0000000000014240000000000010800000000000501c00000000000006000000000004c140000000000120400000000000280c00000000001d0200000000000700400000000001900⟩]

private theorem t6_48c0_ok : t6_48c0.toList.all (genericCheckCell (SmallPackets.accepts 7 1 Eight.codes7 ((Seven.keep6[48]?).getD []) p6_48)) := by decide +kernel

private def t6_48 : Table := ⟨t6_48c0,#[1,0,0,0,0],1⟩

private theorem checks6_48 : t6_48.cells.toList.all (genericCheckCell (SmallPackets.accepts 7 1 Eight.codes7 ((Seven.keep6[48]?).getD []) p6_48)) := t6_48c0_ok

private theorem exhaust6_48 : scan t6_48 1 0 [0] :=
  (scanStrict_eq 35 t6_48 1 0 [0]).symm.trans (by decide +kernel)

theorem row6_48 (b7 : Bad7) (b8 : Bad8) : Row 7 1 Eight.codes7 ((Seven.keep6[48]?).getD []) :=
  SmallPackets.row_checked t6_48 p6_48 b7 b8 checks6_48 exhaust6_48


private def p6_49v0 : BulkBits.Packet := ⟨#[0x80000614a,0x8009d1,0x1000b29,0x2364a,0x108c0a,0x20003a06,0x400039be,0x80001e8e,0x1000081e2,0x2000081fa,0x400006fb6,0x2000c15,0x45562,0x854b2,0x208b3e,0x4090c6,0x4007d8e,0x80077ca,0x100077ce,0x200000009022,0x8000008e5e,0x10000008e56,0x2000000969a,0x40000009016,0x8000000901a,0x1000000099c6,0x2000000008e8e,0x400000008fb6,0x1000008ca2,0x800000008fba,0x4000000008fde,0x20000091ae,0x1006e,0x40000091b2,0x100000000989e],[0x7ffffffff,0x38896f12a,0x4080801,0x7f81a,0x7ffffffff,0x0,0x3f8ffff,0xfdbb537f,0x7ffffffff,0x7030ee,0x7ff,0x7db9037f,0x7ffffffff,0x6,0x0,0x0,0x7ffffffff,0x0,0x0,0x0,0x7ffffffff,0x0,0x0,0x0,0x7ffffffff,0x0,0x0,0x0]⟩

private theorem p6_49v0_ok : p6_49v0.check ((Seven.keep6[49]?).getD []) (SmallPackets.proposed 7 Eight.codes7) := by decide +kernel

private theorem p6_49v0_refs : p6_49v0.items.toList.all (fun e => SmallPackets.permitted 7 Eight.codes7 (BulkBits.ref e)) := by decide +kernel

private def p6_49 : Array (SmallPackets.Checked 7 Eight.codes7 ((Seven.keep6[49]?).getD [])) := #[⟨p6_49v0,p6_49v0_ok,p6_49v0_refs⟩]

private def t6_49c0 : Array Cell := #[⟨0,34359738367,words58 35 0x1e220000000000068840000000000222000000000000747c00000000001b1e000000000004c740000000000191c00000000000606c0000000000171a0000000000058640000000000151800000000000505c00000000002116000000000007c5400000000001c1400000000000004c00000000000a1200000000000244400000000000810000000000001c3c0000000000060e0000000000014340000000000120c00000000000442c0000000000100a000000000002c240000000000020800000000000041c00000000000f060000000000038140000000000040400000000000340c00000000000c02000000000000c0400000000002000⟩]

private theorem t6_49c0_ok : t6_49c0.toList.all (genericCheckCell (SmallPackets.accepts 7 1 Eight.codes7 ((Seven.keep6[49]?).getD []) p6_49)) := by decide +kernel

private def t6_49 : Table := ⟨t6_49c0,#[1,0,0,0,0],1⟩

private theorem checks6_49 : t6_49.cells.toList.all (genericCheckCell (SmallPackets.accepts 7 1 Eight.codes7 ((Seven.keep6[49]?).getD []) p6_49)) := t6_49c0_ok

private theorem exhaust6_49 : scan t6_49 1 0 [0] :=
  (scanStrict_eq 35 t6_49 1 0 [0]).symm.trans (by decide +kernel)

theorem row6_49 (b7 : Bad7) (b8 : Bad8) : Row 7 1 Eight.codes7 ((Seven.keep6[49]?).getD []) :=
  SmallPackets.row_checked t6_49 p6_49 b7 b8 checks6_49 exhaust6_49


private def p6_50v0 : BulkBits.Packet := ⟨#[0x800008c3e,0x2000dea,0x802796,0x100184a,0x80007d72,0x400007d72,0x20bd9,0x1094d,0x44a96,0x84a42,0x100bd9,0x204a96,0x404a42,0x20000b19,0x100000b19,0x80055ce,0x10005d86,0x40000c11,0x4008b3a,0x200000c11,0x2000000969e,0x10000000969e,0x20000000963e,0x8000000a11,0x200000974a,0x4000009776,0x1000000939a,0x40000000a11,0x8000000939a,0x1000000009796,0x20000000099ae,0x1000008cb6,0x4000000094ba,0x8000000094ce,0x40000000099ae],[0x7ffffffff,0x39c8e600c,0x60739fc1,0xfffc0,0x7ffffffff,0x28b1fff2,0x1ff07fff,0x5c1448d47,0x7ffffffff,0x790239e,0x3f,0x888464c0,0x7ffffffff,0xe,0x8806440,0x30004c0,0x7ffffffff,0x0,0x0,0x40,0x7ffffffff,0x0,0x0,0x0,0x7ffffffff,0x0,0x0,0x0]⟩

private theorem p6_50v0_ok : p6_50v0.check ((Seven.keep6[50]?).getD []) (SmallPackets.proposed 7 Eight.codes7) := by decide +kernel

private theorem p6_50v0_refs : p6_50v0.items.toList.all (fun e => SmallPackets.permitted 7 Eight.codes7 (BulkBits.ref e)) := by decide +kernel

private def p6_50 : Array (SmallPackets.Checked 7 Eight.codes7 ((Seven.keep6[50]?).getD [])) := #[⟨p6_50v0,p6_50v0_ok,p6_50v0_refs⟩]

private def t6_50c0 : Array Cell := #[⟨0,34359738367,words58 35 0x222200000000000788400000000001d2000000000000847c0000000000201e0000000000058740000000000151c00000000000706c00000000001b1a00000000000506400000000001a18000000000005c5c0000000000191600000000000605400000000001f1400000000000004c00000000000512000000000004c4400000000000e1000000000000103c0000000000110e0000000000034340000000000100c000000000003c2c0000000000120a0000000000004240000000000030800000000000081c00000000000c06000000000002c1400000000000a0400000000000240c0000000000080200000000000180400000000000700⟩]

private theorem t6_50c0_ok : t6_50c0.toList.all (genericCheckCell (SmallPackets.accepts 7 1 Eight.codes7 ((Seven.keep6[50]?).getD []) p6_50)) := by decide +kernel

private def t6_50 : Table := ⟨t6_50c0,#[1,0,0,0,0],1⟩

private theorem checks6_50 : t6_50.cells.toList.all (genericCheckCell (SmallPackets.accepts 7 1 Eight.codes7 ((Seven.keep6[50]?).getD []) p6_50)) := t6_50c0_ok

private theorem exhaust6_50 : scan t6_50 1 0 [0] :=
  (scanStrict_eq 35 t6_50 1 0 [0]).symm.trans (by decide +kernel)

theorem row6_50 (b7 : Bad7) (b8 : Bad8) : Row 7 1 Eight.codes7 ((Seven.keep6[50]?).getD []) :=
  SmallPackets.row_checked t6_50 p6_50 b7 b8 checks6_50 exhaust6_50


private def p6_51v0 : BulkBits.Packet := ⟨#[0x2008a5a,0x46722,0x86722,0x20000009e96,0x20742a,0x40742a,0x10000000a4b2,0x80742a,0x100742a,0x20000000a4b2,0x13eea,0x200000a82e,0x400000a82e,0x23eea,0x800000a82e,0x1000000a82e,0x105042,0x40000009ab6,0x80000009ab6,0x80008a5a,0x800742a,0x1000742a,0x100000000a4b2,0x2000742a,0x4000742a,0x200000000a4b2,0x4005042,0x1000000d5d,0x1000084fa,0x400000009ab6,0x2000084fa,0x800000009ab6,0x4000086f6,0x8000086f6,0x4000000009eb2],[0x7ffffffff,0xdb1d9b0,0x3f003fe,0x0,0x7ffffffff,0x1fc7f007f,0x7fffe,0xc916c92,0x7ffffffff,0x8fc0f,0x0,0xfc072400,0x7ffffffff,0x1,0x30020000,0x1c00,0x7ffffffff,0x0,0x0,0x0,0x7ffffffff,0x0,0x0,0x0,0x7ffffffff,0x0,0x0,0x0]⟩

private theorem p6_51v0_ok : p6_51v0.check ((Seven.keep6[51]?).getD []) (SmallPackets.proposed 7 Eight.codes7) := by decide +kernel

private theorem p6_51v0_refs : p6_51v0.items.toList.all (fun e => SmallPackets.permitted 7 Eight.codes7 (BulkBits.ref e)) := by decide +kernel

private def p6_51 : Array (SmallPackets.Checked 7 Eight.codes7 ((Seven.keep6[51]?).getD [])) := #[⟨p6_51v0,p6_51v0_ok,p6_51v0_refs⟩]

private def t6_51c0 : Array Cell := #[⟨0,34359738367,words58 35 0x222200000000000648400000000001620000000000007c7c00000000001d1e0000000000024740000000000061c00000000000486c0000000000111a000000000000c6400000000000f1800000000000385c00000000000c16000000000002c5400000000001b1400000000000844c0000000000201200000000000784400000000001c10000000000004c3c0000000000180e000000000005c340000000000150c00000000000502c00000000001a0a00000000000002400000000000808000000000001c1c000000000005060000000000010140000000000100400000000000080c0000000000010200000000000340400000000000a00⟩]

private theorem t6_51c0_ok : t6_51c0.toList.all (genericCheckCell (SmallPackets.accepts 7 1 Eight.codes7 ((Seven.keep6[51]?).getD []) p6_51)) := by decide +kernel

private def t6_51 : Table := ⟨t6_51c0,#[1,0,0,0,0],1⟩

private theorem checks6_51 : t6_51.cells.toList.all (genericCheckCell (SmallPackets.accepts 7 1 Eight.codes7 ((Seven.keep6[51]?).getD []) p6_51)) := t6_51c0_ok

private theorem exhaust6_51 : scan t6_51 1 0 [0] :=
  (scanStrict_eq 35 t6_51 1 0 [0]).symm.trans (by decide +kernel)

theorem row6_51 (b7 : Bad7) (b8 : Bad8) : Row 7 1 Eight.codes7 ((Seven.keep6[51]?).getD []) :=
  SmallPackets.row_checked t6_51 p6_51 b7 b8 checks6_51 exhaust6_51


private def p6_52v0 : BulkBits.Packet := ⟨#[0x80a9d,0x400a9d,0x4000000e19,0x2000a9d,0x200000000e19,0x1000a9d,0x10a9d,0x800a9d,0x10000a9d,0x2729e,0x471fa,0x1000000a002,0x20000009aae,0x1071fa,0x20729e,0x80000009aae,0x10000000a002,0x800000a9d,0x100000a03a,0x8000a9d,0x200000a03a,0x800000a03a,0x100000a9d,0x400000000e19,0x4000000a03a,0x4000a9d,0x800000009efa,0x1000000009efa,0x20000a9d,0x40008686,0x800085b2,0x2000085b2,0x400008686,0x2000000009efa,0x4000000009efa],[0x7ffffffff,0x2061e673f,0x3f603ff07,0x0,0x7ffffffff,0x1ff3c1fff,0x1ffff1f,0x23e6700,0x7ffffffff,0x7effffff,0x0,0xbf3c01e7,0x7ffffffff,0xff,0x133400c0,0xeddff47,0x7ffffffff,0x0,0x2ccab46,0x40041,0x7ffffffff,0xc80000,0x40,0x0,0x7ffffffff,0x0,0x0,0x0]⟩

private theorem p6_52v0_ok : p6_52v0.check ((Seven.keep6[52]?).getD []) (SmallPackets.proposed 7 Eight.codes7) := by decide +kernel

private theorem p6_52v0_refs : p6_52v0.items.toList.all (fun e => SmallPackets.permitted 7 Eight.codes7 (BulkBits.ref e)) := by decide +kernel

private def p6_52 : Array (SmallPackets.Checked 7 Eight.codes7 ((Seven.keep6[52]?).getD [])) := #[⟨p6_52v0,p6_52v0_ok,p6_52v0_refs⟩]

private def t6_52c0 : Array Cell := #[⟨0,34359738367,words58 35 0x222200000000000848400000000001b2000000000000687c0000000000171e0000000000010740000000000101c000000000003c6c0000000000181a00000000000306400000000000b1800000000000545c000000000002160000000000050540000000000121400000000000444c00000000002012000000000007c440000000000161000000000000783c00000000001d0e0000000000070340000000000080c000000000004c2c0000000000190a000000000000c2400000000000508000000000001c1c0000000000010600000000000381400000000000d0400000000000000c00000000000a0200000000000240400000000000600⟩]

private theorem t6_52c0_ok : t6_52c0.toList.all (genericCheckCell (SmallPackets.accepts 7 1 Eight.codes7 ((Seven.keep6[52]?).getD []) p6_52)) := by decide +kernel

private def t6_52 : Table := ⟨t6_52c0,#[1,0,0,0,0],1⟩

private theorem checks6_52 : t6_52.cells.toList.all (genericCheckCell (SmallPackets.accepts 7 1 Eight.codes7 ((Seven.keep6[52]?).getD []) p6_52)) := t6_52c0_ok

private theorem exhaust6_52 : scan t6_52 1 0 [0] :=
  (scanStrict_eq 35 t6_52 1 0 [0]).symm.trans (by decide +kernel)

theorem row6_52 (b7 : Bad7) (b8 : Bad8) : Row 7 1 Eight.codes7 ((Seven.keep6[52]?).getD []) :=
  SmallPackets.row_checked t6_52 p6_52 b7 b8 checks6_52 exhaust6_52


private def p6_53v0 : BulkBits.Packet := ⟨#[0x8675a,0x20000009f8e,0x4679a,0x2008966,0x13ebe,0x200000a362,0x400000a60a,0x23eb2,0x10000009d4e,0x207462,0x4074aa,0x10000000a64e,0x8073d6,0x10072b6,0x200000009f5a,0x1000000e31,0x8000000e31,0x10509a,0x10000860a,0x40000009b7a,0x8000000a062,0x400008806,0x400000000a162,0x8000087b6,0x80008826,0x8007282,0x100073da,0x100000000a0da,0x20007446,0x400074c2,0x200000000a6a6,0x40050a2,0x400000009aca,0x20000882e,0x80000000a186],[0x7ffffffff,0x7b61e37e0,0x7f007fff,0x0,0x7ffffffff,0x78f7f8e0f,0xfffff7,0x920292b4,0x7ffffffff,0x10181ff,0x0,0x7801f8090,0x7ffffffff,0xf,0x1000d8000,0x80028073,0x7ffffffff,0x0,0x8000,0x0,0x7ffffffff,0x0,0x0,0x0,0x7ffffffff,0x0,0x0,0x0]⟩

private theorem p6_53v0_ok : p6_53v0.check ((Seven.keep6[53]?).getD []) (SmallPackets.proposed 7 Eight.codes7) := by decide +kernel

private theorem p6_53v0_refs : p6_53v0.items.toList.all (fun e => SmallPackets.permitted 7 Eight.codes7 (BulkBits.ref e)) := by decide +kernel

private def p6_53 : Array (SmallPackets.Checked 7 Eight.codes7 ((Seven.keep6[53]?).getD [])) := #[⟨p6_53v0,p6_53v0_ok,p6_53v0_refs⟩]

private def t6_53c0 : Array Cell := #[⟨0,34359738367,words58 35 0x162200000000000788400000000001b2000000000000887c0000000000201e00000000000387400000000000b1c00000000000506c0000000000131a0000000000004640000000000081800000000000405c0000000000061600000000000145400000000000f14000000000005c4c000000000015120000000000084440000000000121000000000000603c00000000001d0e00000000000703400000000001a0c00000000000642c00000000001f0a000000000000c2400000000000d0800000000000301c00000000000a060000000000024140000000000110400000000000000c00000000000202000000000001c0400000000000400⟩]

private theorem t6_53c0_ok : t6_53c0.toList.all (genericCheckCell (SmallPackets.accepts 7 1 Eight.codes7 ((Seven.keep6[53]?).getD []) p6_53)) := by decide +kernel

private def t6_53 : Table := ⟨t6_53c0,#[1,0,0,0,0],1⟩

private theorem checks6_53 : t6_53.cells.toList.all (genericCheckCell (SmallPackets.accepts 7 1 Eight.codes7 ((Seven.keep6[53]?).getD []) p6_53)) := t6_53c0_ok

private theorem exhaust6_53 : scan t6_53 1 0 [0] :=
  (scanStrict_eq 35 t6_53 1 0 [0]).symm.trans (by decide +kernel)

theorem row6_53 (b7 : Bad7) (b8 : Bad8) : Row 7 1 Eight.codes7 ((Seven.keep6[53]?).getD []) :=
  SmallPackets.row_checked t6_53 p6_53 b7 b8 checks6_53 exhaust6_53


private def p6_54v0 : BulkBits.Packet := ⟨#[0x20085ea,0x466de,0x866da,0x20000009c92,0x2073aa,0x4073ae,0x100000009d36,0x8073aa,0x10073ae,0x200000009d36,0x13eda,0x200000a512,0x400000a4f2,0x23eda,0x800000a512,0x1000000a4f2,0x1050ae,0x40000009b66,0x8000000a156,0x80008aba,0x8007452,0x100074b6,0x100000000a6d2,0x20007452,0x400074b6,0x200000000a6d2,0x4005082,0x1000009c72,0x100008572,0x400000009af2,0x2000087f2,0x80000000a0ca,0x40000883a,0x80000883a,0x400000000a1be],[0x7ffffffff,0xdb1d9b0,0x3f003fe,0x0,0x7ffffffff,0x1fc7f007f,0x7fffe,0xc916c92,0x7ffffffff,0x8fc0f,0x0,0xfc072400,0x7ffffffff,0x1,0x30020000,0x1c00,0x7ffffffff,0x0,0x0,0x0,0x7ffffffff,0x0,0x0,0x0,0x7ffffffff,0x0,0x0,0x0]⟩

private theorem p6_54v0_ok : p6_54v0.check ((Seven.keep6[54]?).getD []) (SmallPackets.proposed 7 Eight.codes7) := by decide +kernel

private theorem p6_54v0_refs : p6_54v0.items.toList.all (fun e => SmallPackets.permitted 7 Eight.codes7 (BulkBits.ref e)) := by decide +kernel

private def p6_54 : Array (SmallPackets.Checked 7 Eight.codes7 ((Seven.keep6[54]?).getD [])) := #[⟨p6_54v0,p6_54v0_ok,p6_54v0_refs⟩]

private def t6_54c0 : Array Cell := #[⟨0,34359738367,words58 35 0x222200000000000648400000000001620000000000007c7c00000000001d1e0000000000024740000000000061c00000000000486c0000000000111a000000000000c6400000000000f1800000000000385c00000000000c16000000000002c5400000000001b1400000000000844c0000000000201200000000000784400000000001c10000000000004c3c0000000000180e000000000005c340000000000150c00000000000502c00000000001a0a00000000000002400000000000808000000000001c1c000000000005060000000000010140000000000100400000000000080c0000000000010200000000000340400000000000a00⟩]

private theorem t6_54c0_ok : t6_54c0.toList.all (genericCheckCell (SmallPackets.accepts 7 1 Eight.codes7 ((Seven.keep6[54]?).getD []) p6_54)) := by decide +kernel

private def t6_54 : Table := ⟨t6_54c0,#[1,0,0,0,0],1⟩

private theorem checks6_54 : t6_54.cells.toList.all (genericCheckCell (SmallPackets.accepts 7 1 Eight.codes7 ((Seven.keep6[54]?).getD []) p6_54)) := t6_54c0_ok

private theorem exhaust6_54 : scan t6_54 1 0 [0] :=
  (scanStrict_eq 35 t6_54 1 0 [0]).symm.trans (by decide +kernel)

theorem row6_54 (b7 : Bad7) (b8 : Bad8) : Row 7 1 Eight.codes7 ((Seven.keep6[54]?).getD []) :=
  SmallPackets.row_checked t6_54 p6_54 b7 b8 checks6_54 exhaust6_54


private def p6_55v0 : BulkBits.Packet := ⟨#[0x400398,0x1000398,0x20002bc,0x80000000548,0x4000001f8,0x8000001f8,0x10000134,0x100000000051c,0x40000134,0x200000000051c,0x80000208,0x163c2,0x263c2,0x4631a,0x20636a,0x100000009f5e,0x10647a,0x80636a,0x200000009f5e,0x200000a50a,0x100000a16e,0x800000a50a,0x4000000a126,0x2000000a78e,0x8006492,0x40063da,0x20006492,0x1000063d6,0x40000000a0b6,0x400000000a0de,0x88dee,0x400000a0aa,0x1000000a0aa,0x80000000a0e2,0x200008e32],[0x3fffffff,0x52ec407,0x38707fbc0,0x7ff,0x7ffffffff,0x7fbc1fffd,0x1c07fffff,0x14b,0x7ffffffff,0x1c0b83fff,0x7,0x6fa4108db,0x7ffffffff,0x40000034,0x8,0x1c0181fff,0x7ffffffff,0x0,0x1c0101fff,0x4000000b,0x7ffffffff,0x7ff,0x0,0xb,0x7ffffffff,0x0,0x0,0x0]⟩

private theorem p6_55v0_ok : p6_55v0.check ((Seven.keep6[55]?).getD []) (SmallPackets.proposed 7 Eight.codes7) := by decide +kernel

private theorem p6_55v0_refs : p6_55v0.items.toList.all (fun e => SmallPackets.permitted 7 Eight.codes7 (BulkBits.ref e)) := by decide +kernel

private def p6_55 : Array (SmallPackets.Checked 7 Eight.codes7 ((Seven.keep6[55]?).getD [])) := #[⟨p6_55v0,p6_55v0_ok,p6_55v0_refs⟩]

private def t6_55c0 : Array Cell := #[⟨0,34359738367,words58 35 0x1d220000000000024840000000000072000000000000847c00000000001c1e00000000000487400000000000f1c000000000000c6c0000000000161a000000000005c640000000000201800000000000545c00000000001f16000000000004c540000000000141400000000000144c0000000000041200000000000884400000000001b1000000000000283c0000000000080e0000000000068340000000000060c00000000000602c0000000000190a0000000000008240000000000010800000000000441c000000000000060000000000038140000000000100400000000000780c00000000000d0200000000000300400000000000b00⟩]

private theorem t6_55c0_ok : t6_55c0.toList.all (genericCheckCell (SmallPackets.accepts 7 1 Eight.codes7 ((Seven.keep6[55]?).getD []) p6_55)) := by decide +kernel

private def t6_55 : Table := ⟨t6_55c0,#[1,0,0,0,0],1⟩

private theorem checks6_55 : t6_55.cells.toList.all (genericCheckCell (SmallPackets.accepts 7 1 Eight.codes7 ((Seven.keep6[55]?).getD []) p6_55)) := t6_55c0_ok

private theorem exhaust6_55 : scan t6_55 1 0 [0] :=
  (scanStrict_eq 35 t6_55 1 0 [0]).symm.trans (by decide +kernel)

theorem row6_55 (b7 : Bad7) (b8 : Bad8) : Row 7 1 Eight.codes7 ((Seven.keep6[55]?).getD []) :=
  SmallPackets.row_checked t6_55 p6_55 b7 b8 checks6_55 exhaust6_55


private def p6_56v0 : BulkBits.Packet := ⟨#[0x10a91,0x2008962,0x4671e,0x8671a,0x20000009e92,0x2073d2,0x4072be,0x100000009f56,0x807472,0x10074ae,0x20000000a65e,0x2000000e15,0x400000a346,0x23eee,0x800000a832,0x1000000a83e,0x10508e,0x100008616,0x40000009b7e,0x8000000a05e,0x10000841,0x80008aca,0x8007456,0x100000000a6de,0x2000745a,0x400074ba,0x200000000a6f2,0x400507e,0x1000009c6e,0x400000009af6,0x2000087e2,0x80000000a0ba,0x400008846,0x80000884a,0x400000000a1d6],[0x7ffffffff,0x1b51d360,0x7d007fd,0x0,0x7ffffffff,0x1f8ff08ff,0xffffd,0x19416125,0x7ffffffff,0x30f81f,0x0,0xf80f2801,0x7ffffffff,0x3,0x20060801,0x1801,0x7ffffffff,0x0,0x1,0x1,0x7ffffffff,0x1,0x1,0x1,0x7ffffffff,0x0,0x0,0x0]⟩

private theorem p6_56v0_ok : p6_56v0.check ((Seven.keep6[56]?).getD []) (SmallPackets.proposed 7 Eight.codes7) := by decide +kernel

private theorem p6_56v0_refs : p6_56v0.items.toList.all (fun e => SmallPackets.permitted 7 Eight.codes7 (BulkBits.ref e)) := by decide +kernel

private def p6_56 : Array (SmallPackets.Checked 7 Eight.codes7 ((Seven.keep6[56]?).getD [])) := #[⟨p6_56v0,p6_56v0_ok,p6_56v0_refs⟩]

private def t6_56c0 : Array Cell := #[⟨0,34359738367,words58 35 0x222200000000000688400000000001720000000000007c7c00000000001d1e0000000000028740000000000071c000000000004c6c0000000000121a00000000000106400000000000f1800000000000385c00000000000c16000000000002c5400000000001c1400000000000844c000000000020120000000000078440000000000111000000000000543c0000000000190e0000000000060340000000000140c00000000000582c00000000001b0a0000000000004240000000000090800000000000201c0000000000060600000000000141400000000001004000000000000c0c0000000000020200000000000340400000000000000⟩]

private theorem t6_56c0_ok : t6_56c0.toList.all (genericCheckCell (SmallPackets.accepts 7 1 Eight.codes7 ((Seven.keep6[56]?).getD []) p6_56)) := by decide +kernel

private def t6_56 : Table := ⟨t6_56c0,#[1,0,0,0,0],1⟩

private theorem checks6_56 : t6_56.cells.toList.all (genericCheckCell (SmallPackets.accepts 7 1 Eight.codes7 ((Seven.keep6[56]?).getD []) p6_56)) := t6_56c0_ok

private theorem exhaust6_56 : scan t6_56 1 0 [0] :=
  (scanStrict_eq 35 t6_56 1 0 [0]).symm.trans (by decide +kernel)

theorem row6_56 (b7 : Bad7) (b8 : Bad8) : Row 7 1 Eight.codes7 ((Seven.keep6[56]?).getD []) :=
  SmallPackets.row_checked t6_56 p6_56 b7 b8 checks6_56 exhaust6_56


private def p6_57v0 : BulkBits.Packet := ⟨#[0x80000000518,0x801e0,0x400204,0x20001e0,0x1000204,0x10000204,0x4000000518,0x200000000518,0x2000001e0,0x400001e0,0x800000204,0x2000000000518,0x1000000000518,0x80000204,0x4000001e0,0x26346,0x1635e,0x46346,0x100000a606,0x800000a826,0x10649e,0x2063ce,0x8064a6,0x200000a606,0x4000000a1ae,0x100006436,0x40063ce,0x800649e,0x200064a6,0x40000000a1ae,0x1000000a3da,0x10000000a0ce,0x2000000a3da,0x400000000a1a2,0x80000000a0ce],[0x3fffffff,0x140221e,0x49c7f8e8c,0x7fff,0x7ffffffff,0x5cc33ffff,0x3c3ffffff,0x1293,0x7ffffffff,0x1408fffff,0x0,0x44411d167,0x7ffffffff,0x400081fe,0x167,0x857fff,0x7ffffffff,0x0,0x57fff,0x1067,0x7ffffffff,0x7fff,0x66,0x1,0x7ffffffff,0x0,0x0,0x0]⟩

private theorem p6_57v0_ok : p6_57v0.check ((Seven.keep6[57]?).getD []) (SmallPackets.proposed 7 Eight.codes7) := by decide +kernel

private theorem p6_57v0_refs : p6_57v0.items.toList.all (fun e => SmallPackets.permitted 7 Eight.codes7 (BulkBits.ref e)) := by decide +kernel

private def p6_57 : Array (SmallPackets.Checked 7 Eight.codes7 ((Seven.keep6[57]?).getD [])) := #[⟨p6_57v0,p6_57v0_ok,p6_57v0_refs⟩]

private def t6_57c0 : Array Cell := #[⟨0,34359738367,words58 35 0x2122000000000002c8400000000000c2000000000000887c00000000001d1e000000000001c7400000000001f1c00000000000006c0000000000181a00000000000806400000000001e18000000000004c5c00000000000616000000000005c540000000000121400000000000284c00000000000e120000000000020440000000000191000000000000343c0000000000090e0000000000070340000000000050c000000000006c2c00000000001a0a000000000000c240000000000040800000000000581c000000000002060000000000054140000000000140400000000000040c00000000001102000000000003c0400000000001000⟩]

private theorem t6_57c0_ok : t6_57c0.toList.all (genericCheckCell (SmallPackets.accepts 7 1 Eight.codes7 ((Seven.keep6[57]?).getD []) p6_57)) := by decide +kernel

private def t6_57 : Table := ⟨t6_57c0,#[1,0,0,0,0],1⟩

private theorem checks6_57 : t6_57.cells.toList.all (genericCheckCell (SmallPackets.accepts 7 1 Eight.codes7 ((Seven.keep6[57]?).getD []) p6_57)) := t6_57c0_ok

private theorem exhaust6_57 : scan t6_57 1 0 [0] :=
  (scanStrict_eq 35 t6_57 1 0 [0]).symm.trans (by decide +kernel)

theorem row6_57 (b7 : Bad7) (b8 : Bad8) : Row 7 1 Eight.codes7 ((Seven.keep6[57]?).getD []) :=
  SmallPackets.row_checked t6_57 p6_57 b7 b8 checks6_57 exhaust6_57


private def p6_58v0 : BulkBits.Packet := ⟨#[0x1000398,0x40000398,0x8000002bc,0x400134,0x20001f8,0x10000000051c,0x10000000548,0x800001f8,0x400000208,0x10000134,0x100000000051c,0x4672a,0x2067c2,0x8067c6,0x20000000a6fa,0x200000a82a,0x13bce,0x23d2a,0x800000a84e,0x2000000a862,0x103c9e,0x40000009f9a,0x80067c2,0x200067c6,0x200000000a6fa,0x4003c9e,0x1000009a2a,0x100006792,0x400000009f9a,0x86c56,0x400000a78e,0x8000000a18e,0x2000079f2,0x80000000a18e,0x400000000a1e2],[0x1fffffff,0x3861204b3,0x21c07990,0x7ff,0x7ffffffff,0x20401ff9,0xe03fffff,0x18e4ba0b,0x7ffffffff,0x600f8fff,0x7,0x768,0x7ffffffff,0x77,0x40,0x400187ff,0x7ffffffff,0x0,0x7ff,0x24f,0x7ffffffff,0x7ff,0x0,0x8,0x7ffffffff,0x0,0x0,0x0]⟩

private theorem p6_58v0_ok : p6_58v0.check ((Seven.keep6[58]?).getD []) (SmallPackets.proposed 7 Eight.codes7) := by decide +kernel

private theorem p6_58v0_refs : p6_58v0.items.toList.all (fun e => SmallPackets.permitted 7 Eight.codes7 (BulkBits.ref e)) := by decide +kernel

private def p6_58 : Array (SmallPackets.Checked 7 Eight.codes7 ((Seven.keep6[58]?).getD [])) := #[⟨p6_58v0,p6_58v0_ok,p6_58v0_refs⟩]

private def t6_58c0 : Array Cell := #[⟨0,34359738367,words58 35 0x222200000000000608400000000000a2000000000000847c00000000001c1e0000000000038740000000000051c000000000007c6c0000000000151a000000000004c640000000000061800000000000485c00000000001e16000000000003c5400000000001a1400000000000084c0000000000081200000000000804400000000001b10000000000001c3c0000000000010e000000000005c340000000000090c00000000000582c0000000000190a0000000000010240000000000000800000000000341c000000000003060000000000030140000000000140400000000000740c00000000000b0200000000000440400000000001000⟩]

private theorem t6_58c0_ok : t6_58c0.toList.all (genericCheckCell (SmallPackets.accepts 7 1 Eight.codes7 ((Seven.keep6[58]?).getD []) p6_58)) := by decide +kernel

private def t6_58 : Table := ⟨t6_58c0,#[1,0,0,0,0],1⟩

private theorem checks6_58 : t6_58.cells.toList.all (genericCheckCell (SmallPackets.accepts 7 1 Eight.codes7 ((Seven.keep6[58]?).getD []) p6_58)) := t6_58c0_ok

private theorem exhaust6_58 : scan t6_58 1 0 [0] :=
  (scanStrict_eq 35 t6_58 1 0 [0]).symm.trans (by decide +kernel)

theorem row6_58 (b7 : Bad7) (b8 : Bad8) : Row 7 1 Eight.codes7 ((Seven.keep6[58]?).getD []) :=
  SmallPackets.row_checked t6_58 p6_58 b7 b8 checks6_58 exhaust6_58


private def p6_59v0 : BulkBits.Packet := ⟨#[0x20006f1a,0x400080a6,0x800080a6,0x4004bce,0x8004bce,0x10005e7a,0x10000433a,0x200006126,0x400006126,0x80000612e,0x10509e,0x20509e,0x4050f2,0x40000009b86,0x8000000a066,0x10000000a066,0x8050b6,0x10050f6,0x20050f6,0x20000000a166,0x20cc6,0x8000000df1,0x1000000a3de,0x40cc6,0x80cca,0x2000000a3de,0x200000000a732,0x1038e,0x1000009c82,0x2000009c82,0x4000009d9e,0x400000009b8e,0x80000000a206,0x100000000a206,0x400000000a226],[0x7ffffffff,0x70631c3b,0x7f00007,0x3ff,0x7ffffffff,0x3f000fdf8,0xffc00,0x38b10c19,0x7ffffffff,0x0,0x0,0x1981064c8,0x7ffffffff,0x0,0x80002040,0x8000000,0x7ffffffff,0x0,0x0,0x0,0x7ffffffff,0x0,0x0,0x0,0x7ffffffff,0x0,0x0,0x0]⟩

private theorem p6_59v0_ok : p6_59v0.check ((Seven.keep6[59]?).getD []) (SmallPackets.proposed 7 Eight.codes7) := by decide +kernel

private theorem p6_59v0_refs : p6_59v0.items.toList.all (fun e => SmallPackets.permitted 7 Eight.codes7 (BulkBits.ref e)) := by decide +kernel

private def p6_59 : Array (SmallPackets.Checked 7 Eight.codes7 ((Seven.keep6[59]?).getD [])) := #[⟨p6_59v0,p6_59v0_ok,p6_59v0_refs⟩]

private def t6_59c0 : Array Cell := #[⟨0,34359738367,words58 35 0x22220000000000068840000000000212000000000000807c00000000001f1e000000000004c7400000000000f1c00000000000386c00000000000d1a0000000000064640000000000161800000000000545c00000000001e1600000000000745400000000001c1400000000000244c00000000000812000000000001c440000000000061000000000000083c0000000000010e0000000000000340000000000050c00000000000102c0000000000030a0000000000048240000000000110800000000000401c00000000000c06000000000002c1400000000000a0400000000000600c0000000000170200000000000500400000000001b00⟩]

private theorem t6_59c0_ok : t6_59c0.toList.all (genericCheckCell (SmallPackets.accepts 7 1 Eight.codes7 ((Seven.keep6[59]?).getD []) p6_59)) := by decide +kernel

private def t6_59 : Table := ⟨t6_59c0,#[1,0,0,0,0],1⟩

private theorem checks6_59 : t6_59.cells.toList.all (genericCheckCell (SmallPackets.accepts 7 1 Eight.codes7 ((Seven.keep6[59]?).getD []) p6_59)) := t6_59c0_ok

private theorem exhaust6_59 : scan t6_59 1 0 [0] :=
  (scanStrict_eq 35 t6_59 1 0 [0]).symm.trans (by decide +kernel)

theorem row6_59 (b7 : Bad7) (b8 : Bad8) : Row 7 1 Eight.codes7 ((Seven.keep6[59]?).getD []) :=
  SmallPackets.row_checked t6_59 p6_59 b7 b8 checks6_59 exhaust6_59


end ThreeProblems.FCExact.Eight.S7
