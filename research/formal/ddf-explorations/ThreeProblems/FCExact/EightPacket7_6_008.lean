import FCExact.BulkSmall
import FCExact.EightData7

namespace ThreeProblems.FCExact.Eight.S7
open ThreeProblems.FCExact ThreeProblems.FCExact.SmallCoverage ThreeProblems.FCSeedEight
set_option maxRecDepth 131072
set_option maxHeartbeats 0


private def p6_96v0 : BulkBits.Packet := ⟨#[0x2092c6,0x4092c6,0x100000d45,0x109722,0x200000d45,0x8092c6,0x10092c6,0x2006d6a,0x4006d6a,0x80092c6,0x100092c6,0x400000d45,0x200092c6,0x400092c6,0x80009722,0x800000d45,0x103a6,0x10000000a726,0x1000009e6a,0x2000009e1a,0x4000009e1a,0x4000000a8fe,0x8000000a8fe,0x203a6,0x20000000a726,0x8000009e1a,0x10000009e1a,0x400000000a3c6,0x100000000a8fe,0x403a6,0x40000000a726,0x803a6,0x80000000a726,0x200000000a8fe,0x20000009e6a],[0x7ffffffff,0x61c371c,0x0,0xffff,0x7ffffffff,0x1e07c0f7f,0xfff00ff,0x2138f137f,0x7ffffffff,0x0,0x0,0x3f1e7017f,0x7ffffffff,0x0,0x60200025,0x10030003,0x7ffffffff,0x0,0x0,0x0,0x7ffffffff,0x0,0x0,0x0,0x7ffffffff,0x0,0x0,0x0]⟩

private theorem p6_96v0_ok : p6_96v0.check ((Seven.keep6[96]?).getD []) (SmallPackets.proposed 7 Eight.codes7) := by decide +kernel

private theorem p6_96v0_refs : p6_96v0.items.toList.all (fun e => SmallPackets.permitted 7 Eight.codes7 (BulkBits.ref e)) := by decide +kernel

private def p6_96 : Array (SmallPackets.Checked 7 Eight.codes7 ((Seven.keep6[96]?).getD [])) := #[⟨p6_96v0,p6_96v0_ok,p6_96v0_refs⟩]

private def t6_96c0 : Array Cell := #[⟨0,34359738367,words58 35 0x1b2200000000000848400000000001c2000000000000807c00000000001e1e0000000000060740000000000111c00000000000586c0000000000151a00000000000886400000000001a1800000000000645c00000000001416000000000004c5400000000001214000000000003c4c00000000000b120000000000010440000000000021000000000000383c00000000000d0e00000000000303400000000000a0c00000000000242c0000000000080a000000000001c240000000000060800000000000141c0000000000010600000000000001400000000000304000000000007c0c00000000001d02000000000005c0400000000001000⟩]

private theorem t6_96c0_ok : t6_96c0.toList.all (genericCheckCell (SmallPackets.accepts 7 1 Eight.codes7 ((Seven.keep6[96]?).getD []) p6_96)) := by decide +kernel

private def t6_96 : Table := ⟨t6_96c0,#[1,0,0,0,0],1⟩

private theorem checks6_96 : t6_96.cells.toList.all (genericCheckCell (SmallPackets.accepts 7 1 Eight.codes7 ((Seven.keep6[96]?).getD []) p6_96)) := t6_96c0_ok

private theorem exhaust6_96 : scan t6_96 1 0 [0] :=
  (scanStrict_eq 35 t6_96 1 0 [0]).symm.trans (by decide +kernel)

theorem row6_96 (b7 : Bad7) (b8 : Bad8) : Row 7 1 Eight.codes7 ((Seven.keep6[96]?).getD []) :=
  SmallPackets.row_checked t6_96 p6_96 b7 b8 checks6_96 exhaust6_96


private def p6_97v0 : BulkBits.Packet := ⟨#[0x10000330,0x40000330,0x800003a0,0x40000039c,0x80000039c,0x8013c,0x2000140,0x20000000528,0x400130,0x1000130,0x80000000510,0x2000001f4,0x80097f6,0x200097f6,0x4007e5e,0x1000097f2,0x1045b2,0x204752,0x804752,0x4000000a4fa,0x4178e,0x10b96,0x200000a2b6,0x20b96,0x800000a2b6,0x1000009c1a,0x40000000a9ee,0x10000000a6b2,0x20000000a6b2,0x400000a52e,0x100000000aa2a,0x1000000a52e,0x200000000aa2a,0x800000000e45,0x400000000aa2e],[0x7ffffff,0xa0a00c07,0x1e1e03400,0xffff,0x7ffffffff,0x26a7353ff,0x180f0fff,0x55ebf20,0x7ffffffff,0x100fff,0x1f,0x2020141e9,0x7ffffffff,0x3e0,0x0,0xfff,0x7ffffffff,0x0,0xfff,0xe0,0x7ffffffff,0xfff,0x0,0x0,0x7ffffffff,0x0,0x0,0x0]⟩

private theorem p6_97v0_ok : p6_97v0.check ((Seven.keep6[97]?).getD []) (SmallPackets.proposed 7 Eight.codes7) := by decide +kernel

private theorem p6_97v0_refs : p6_97v0.items.toList.all (fun e => SmallPackets.permitted 7 Eight.codes7 (BulkBits.ref e)) := by decide +kernel

private def p6_97 : Array (SmallPackets.Checked 7 Eight.codes7 ((Seven.keep6[97]?).getD [])) := #[⟨p6_97v0,p6_97v0_ok,p6_97v0_refs⟩]

private def t6_97c0 : Array Cell := #[⟨0,34359738367,words58 35 0x222200000000000808400000000001e2000000000000847c00000000001a1e00000000000707400000000001b1c00000000000286c0000000000131a000000000001c6400000000001f1800000000000605c00000000001d160000000000058540000000000191400000000000104c00000000000312000000000002c4400000000000f1000000000000083c0000000000010e0000000000034340000000000000c00000000000302c00000000000e0a0000000000018240000000000090800000000000481c000000000008060000000000044140000000000100400000000000140c00000000001402000000000005c0400000000001500⟩]

private theorem t6_97c0_ok : t6_97c0.toList.all (genericCheckCell (SmallPackets.accepts 7 1 Eight.codes7 ((Seven.keep6[97]?).getD []) p6_97)) := by decide +kernel

private def t6_97 : Table := ⟨t6_97c0,#[1,0,0,0,0],1⟩

private theorem checks6_97 : t6_97.cells.toList.all (genericCheckCell (SmallPackets.accepts 7 1 Eight.codes7 ((Seven.keep6[97]?).getD []) p6_97)) := t6_97c0_ok

private theorem exhaust6_97 : scan t6_97 1 0 [0] :=
  (scanStrict_eq 35 t6_97 1 0 [0]).symm.trans (by decide +kernel)

theorem row6_97 (b7 : Bad7) (b8 : Bad8) : Row 7 1 Eight.codes7 ((Seven.keep6[97]?).getD []) :=
  SmallPackets.row_checked t6_97 p6_97 b7 b8 checks6_97 exhaust6_97


private def p6_98v0 : BulkBits.Packet := ⟨#[0x4005f32,0x80097b6,0x200097b6,0x1000097be,0x1045b6,0x20458a,0x80458a,0x4000000a676,0x1152e,0x2152e,0x41572,0x1000009fda,0x200000a25a,0x800000a25a,0x40000000a9e6],[0x0,0x0,0x3807,0xf,0x7fff,0x1f33,0xf0,0x0,0x7fff,0x700,0x0,0xb11,0x7fff,0x0,0x0,0x100,0x7fff,0x0,0x0,0x0,0x7fff,0x0,0x0,0x0,0x7fff,0x0,0x0,0x0]⟩

private theorem p6_98v0_ok : p6_98v0.check ((Seven.keep6[98]?).getD []) (SmallPackets.proposed 7 Eight.codes7) := by decide +kernel

private theorem p6_98v0_refs : p6_98v0.items.toList.all (fun e => SmallPackets.permitted 7 Eight.codes7 (BulkBits.ref e)) := by decide +kernel

private def p6_98 : Array (SmallPackets.Checked 7 Eight.codes7 ((Seven.keep6[98]?).getD [])) := #[⟨p6_98v0,p6_98v0_ok,p6_98v0_refs⟩]

private def t6_98c0 : Array Cell := #[⟨0,34359738367,words58 35 0xe2000000000000384000000000000e000000000000037c00000000000e1e000000000000374000000000000dc00000000000036c0000000000071a000000000000364000000000000d800000000000345c000000000000d600000000000305400000000000b1400000000000034c000000000000d20000000000003440000000000031000000000000033c000000000000ce000000000000834000000000000cc00000000000042c0000000000000a000000000000324000000000000c800000000000181c000000000000c60000000000014140000000000040400000000000030c00000000000a0200000000000240400000000000800⟩]

private theorem t6_98c0_ok : t6_98c0.toList.all (genericCheckCell (SmallPackets.accepts 7 1 Eight.codes7 ((Seven.keep6[98]?).getD []) p6_98)) := by decide +kernel

private def t6_98 : Table := ⟨t6_98c0,#[1,0,0,0,0],1⟩

private theorem checks6_98 : t6_98.cells.toList.all (genericCheckCell (SmallPackets.accepts 7 1 Eight.codes7 ((Seven.keep6[98]?).getD []) p6_98)) := t6_98c0_ok

private theorem exhaust6_98 : scan t6_98 1 0 [0] :=
  (scanStrict_eq 35 t6_98 1 0 [0]).symm.trans (by decide +kernel)

theorem row6_98 (b7 : Bad7) (b8 : Bad8) : Row 7 1 Eight.codes7 ((Seven.keep6[98]?).getD []) :=
  SmallPackets.row_checked t6_98 p6_98 b7 b8 checks6_98 exhaust6_98


private def p6_99v0 : BulkBits.Packet := ⟨#[0x200093f2,0x400093f2,0x800098de,0x4006d62,0x80092be,0x100092be,0x1000081b6,0x2000081b6,0x40000998a,0x80000998e,0x10526e,0x2051da,0x4051da,0x4000000a566,0x8000000a566,0x10000000a4ae,0x8052aa,0x10052aa,0x20052a2,0x20000000a88e,0x20cd6,0x800000a44a,0x1000000a44a,0x40ce6,0x80ce6,0x2000000a45e,0x200000000aa36,0x103aa,0x1000009dea,0x2000009e52,0x4000009e52,0x100000000aa1e,0x400000000e89,0x800000000e89,0x400000000aa3a],[0x7ffffffff,0x370631c3b,0x7f00007,0x3ff,0x7ffffffff,0xf000fdf8,0xffc00,0x138b10419,0x7ffffffff,0x0,0x0,0x18107cc8,0x7ffffffff,0x0,0x2840,0x8000000,0x7ffffffff,0x0,0x0,0x0,0x7ffffffff,0x0,0x0,0x0,0x7ffffffff,0x0,0x0,0x0]⟩

private theorem p6_99v0_ok : p6_99v0.check ((Seven.keep6[99]?).getD []) (SmallPackets.proposed 7 Eight.codes7) := by decide +kernel

private theorem p6_99v0_refs : p6_99v0.items.toList.all (fun e => SmallPackets.permitted 7 Eight.codes7 (BulkBits.ref e)) := by decide +kernel

private def p6_99 : Array (SmallPackets.Checked 7 Eight.codes7 ((Seven.keep6[99]?).getD [])) := #[⟨p6_99v0,p6_99v0_ok,p6_99v0_refs⟩]

private def t6_99c0 : Array Cell := #[⟨0,34359738367,words58 35 0x222200000000000688400000000001f2000000000000847c0000000000201e000000000004c7400000000000f1c00000000000386c00000000000d1a0000000000064640000000000161800000000000545c00000000001e1600000000000745400000000001c1400000000000244c00000000000812000000000001c440000000000061000000000000083c0000000000010e0000000000000340000000000050c00000000000102c0000000000030a0000000000048240000000000110800000000000401c00000000000c06000000000002c1400000000000a0400000000000600c0000000000170200000000000500400000000001b00⟩]

private theorem t6_99c0_ok : t6_99c0.toList.all (genericCheckCell (SmallPackets.accepts 7 1 Eight.codes7 ((Seven.keep6[99]?).getD []) p6_99)) := by decide +kernel

private def t6_99 : Table := ⟨t6_99c0,#[1,0,0,0,0],1⟩

private theorem checks6_99 : t6_99.cells.toList.all (genericCheckCell (SmallPackets.accepts 7 1 Eight.codes7 ((Seven.keep6[99]?).getD []) p6_99)) := t6_99c0_ok

private theorem exhaust6_99 : scan t6_99 1 0 [0] :=
  (scanStrict_eq 35 t6_99 1 0 [0]).symm.trans (by decide +kernel)

theorem row6_99 (b7 : Bad7) (b8 : Bad8) : Row 7 1 Eight.codes7 ((Seven.keep6[99]?).getD []) :=
  SmallPackets.row_checked t6_99 p6_99 b7 b8 checks6_99 exhaust6_99


private def p6_100v0 : BulkBits.Packet := ⟨#[0x8000039c,0x40000330,0x40000039c,0x200000330,0x8000003a0,0x80130,0x400130,0x100013c,0x2000140,0x200000000528,0x4000000510,0x100001f4,0x80097ee,0x200097fa,0x4007e5a,0x1000097fe,0x10459e,0x20475e,0x804786,0x4000000a8a6,0x4178a,0x10b9a,0x200000a2b2,0x20b9e,0x800000a2be,0x1000009c0e,0x100000000aa2a,0x40000000a9f6,0x8000000a6e6,0x10000000a6fe,0x1000000a53a,0x2000000a56a,0x200000000aa32,0x80000000a716,0x400000000aa42],[0xfffffff,0x40a00c05,0x1c1e03460,0xffff,0x7ffffffff,0x236735fe3,0x300f0fff,0x95ebce0,0x7ffffffff,0x100fff,0x1f,0x212014c60,0x7ffffffff,0x3e0,0x0,0xfff,0x7ffffffff,0x0,0xfff,0x20,0x7ffffffff,0xfff,0x0,0x0,0x7ffffffff,0x0,0x0,0x0]⟩

private theorem p6_100v0_ok : p6_100v0.check ((Seven.keep6[100]?).getD []) (SmallPackets.proposed 7 Eight.codes7) := by decide +kernel

private theorem p6_100v0_refs : p6_100v0.items.toList.all (fun e => SmallPackets.permitted 7 Eight.codes7 (BulkBits.ref e)) := by decide +kernel

private def p6_100 : Array (SmallPackets.Checked 7 Eight.codes7 ((Seven.keep6[100]?).getD [])) := #[⟨p6_100v0,p6_100v0_ok,p6_100v0_refs⟩]

private def t6_100c0 : Array Cell := #[⟨0,34359738367,words58 35 0x222200000000000808400000000001a2000000000000847c00000000001b1e00000000000247400000000001d1c00000000000706c0000000000131a000000000007c6400000000001e1800000000000605c00000000000a160000000000058540000000000191400000000000104c00000000000212000000000000c4400000000000f1000000000000003c0000000000010e00000000000343400000000000b0c00000000000302c00000000000e0a0000000000020240000000000070800000000000481c000000000006060000000000044140000000000100400000000000140c00000000001402000000000005c0400000000001500⟩]

private theorem t6_100c0_ok : t6_100c0.toList.all (genericCheckCell (SmallPackets.accepts 7 1 Eight.codes7 ((Seven.keep6[100]?).getD []) p6_100)) := by decide +kernel

private def t6_100 : Table := ⟨t6_100c0,#[1,0,0,0,0],1⟩

private theorem checks6_100 : t6_100.cells.toList.all (genericCheckCell (SmallPackets.accepts 7 1 Eight.codes7 ((Seven.keep6[100]?).getD []) p6_100)) := t6_100c0_ok

private theorem exhaust6_100 : scan t6_100 1 0 [0] :=
  (scanStrict_eq 35 t6_100 1 0 [0]).symm.trans (by decide +kernel)

theorem row6_100 (b7 : Bad7) (b8 : Bad8) : Row 7 1 Eight.codes7 ((Seven.keep6[100]?).getD []) :=
  SmallPackets.row_checked t6_100 p6_100 b7 b8 checks6_100 exhaust6_100


private def p6_101v0 : BulkBits.Packet := ⟨#[0x400003e0,0x800003e0,0x800000400,0x100033c,0x2000294,0x802ec,0x100002ec,0x200000294,0x40000033c,0x10000000544,0x400088,0x4000000458,0x1000000000544,0x200093fa,0x4008cba,0x1000093f6,0x8009542,0x80750e,0x23f16,0x800000a8ba,0x43ef6,0x103efe,0x4000000a866,0x203f06,0x200000000aa3e,0x1000009a52,0x40000000a9a2,0x2000009a5e,0x100de,0x20000000a982,0x8000000a976,0x10000000a97a,0x2000000a572,0x80000000a9c6,0x400000000aa46],[0x1fffffff,0x2444ab260,0x121022607,0x1ffff,0x7ffffffff,0x125e,0xe0fe1fff,0xeffeaa9,0x7ffffffff,0x1c1fff,0x1ff,0x2244800,0x7ffffffff,0x39,0x0,0x1fff,0x7ffffffff,0x0,0x1fff,0x839,0x7ffffffff,0x1fff,0x0,0x0,0x7ffffffff,0x0,0x0,0x0]⟩

private theorem p6_101v0_ok : p6_101v0.check ((Seven.keep6[101]?).getD []) (SmallPackets.proposed 7 Eight.codes7) := by decide +kernel

private theorem p6_101v0_refs : p6_101v0.items.toList.all (fun e => SmallPackets.permitted 7 Eight.codes7 (BulkBits.ref e)) := by decide +kernel

private def p6_101 : Array (SmallPackets.Checked 7 Eight.codes7 ((Seven.keep6[101]?).getD [])) := #[⟨p6_101v0,p6_101v0_ok,p6_101v0_refs⟩]

private def t6_101c0 : Array Cell := #[⟨0,34359738367,words58 35 0x222200000000000608400000000000c2000000000000847c00000000001a1e00000000000747400000000001f1c00000000000786c0000000000161a00000000000806400000000000918000000000004c5c00000000000b16000000000006c540000000000191400000000000084c00000000000812000000000001c4400000000000f1000000000000043c0000000000000e0000000000034340000000000060c00000000000402c00000000000e0a0000000000010240000000000030800000000000441c00000000000a06000000000005c140000000000150400000000000140c0000000000140200000000000480400000000001c00⟩]

private theorem t6_101c0_ok : t6_101c0.toList.all (genericCheckCell (SmallPackets.accepts 7 1 Eight.codes7 ((Seven.keep6[101]?).getD []) p6_101)) := by decide +kernel

private def t6_101 : Table := ⟨t6_101c0,#[1,0,0,0,0],1⟩

private theorem checks6_101 : t6_101.cells.toList.all (genericCheckCell (SmallPackets.accepts 7 1 Eight.codes7 ((Seven.keep6[101]?).getD []) p6_101)) := t6_101c0_ok

private theorem exhaust6_101 : scan t6_101 1 0 [0] :=
  (scanStrict_eq 35 t6_101 1 0 [0]).symm.trans (by decide +kernel)

theorem row6_101 (b7 : Bad7) (b8 : Bad8) : Row 7 1 Eight.codes7 ((Seven.keep6[101]?).getD []) :=
  SmallPackets.row_checked t6_101 p6_101 b7 b8 checks6_101 exhaust6_101


private def p6_102v0 : BulkBits.Packet := ⟨#[0x40000420,0x100000420,0x80334,0x1000334,0x200334,0x800334,0x10000334,0x8000334,0x20000334,0x200000334,0x400fc,0x4000fc,0x40000004f4,0x20000004f4,0x10000000534,0x80000004f4,0x800000004f4,0x40000000534,0x800000000534,0x400000000534,0x4009526,0x23be6,0x103be6,0x10932,0x1000009a0e,0x200043c,0x8000043c,0x40000043c,0x80000043c,0x200000000aa4a,0x400000000aa4a,0x20000000a7ee,0x2000000a57a,0x10000000a57a,0x100000000aa1a],[0x101ffffff,0x780001040,0x4a193f003,0x1e1fffff,0x7fffffff,0x79e84fdfd,0x39e6fffff,0x20200000,0x77fffffff,0x79eafffff,0x3ff,0xe003cd4,0x5ffffffff,0x79e000c3c,0x0,0x1e0fffff,0x7fffffff,0x79e000000,0x1e0fffff,0x600040c,0x7fffffff,0x55a4d,0x0,0x2000000,0x7fffffff,0x0,0x0,0x0]⟩

private theorem p6_102v0_ok : p6_102v0.check ((Seven.keep6[102]?).getD []) (SmallPackets.proposed 7 Eight.codes7) := by decide +kernel

private theorem p6_102v0_refs : p6_102v0.items.toList.all (fun e => SmallPackets.permitted 7 Eight.codes7 (BulkBits.ref e)) := by decide +kernel

private def p6_102 : Array (SmallPackets.Checked 7 Eight.codes7 ((Seven.keep6[102]?).getD [])) := #[⟨p6_102v0,p6_102v0_ok,p6_102v0_refs⟩]

private def t6_102c0 : Array Cell := #[⟨0,34359738367,words58 35 0x1e220000000000074840000000000222000000000000487c0000000000131e000000000007c740000000000211c00000000000406c0000000000111a00000000000806400000000000e18000000000003c5c00000000000c160000000000034540000000000181400000000000704c00000000001b120000000000024440000000000011000000000000683c0000000000000e0000000000020340000000000060c000000000001c2c0000000000140a0000000000064240000000000030800000000000141c00000000000b060000000000010140000000000160400000000000080c00000000000a0200000000000540400000000001700⟩]

private theorem t6_102c0_ok : t6_102c0.toList.all (genericCheckCell (SmallPackets.accepts 7 1 Eight.codes7 ((Seven.keep6[102]?).getD []) p6_102)) := by decide +kernel

private def t6_102 : Table := ⟨t6_102c0,#[1,0,0,0,0],1⟩

private theorem checks6_102 : t6_102.cells.toList.all (genericCheckCell (SmallPackets.accepts 7 1 Eight.codes7 ((Seven.keep6[102]?).getD []) p6_102)) := t6_102c0_ok

private theorem exhaust6_102 : scan t6_102 1 0 [0] :=
  (scanStrict_eq 35 t6_102 1 0 [0]).symm.trans (by decide +kernel)

theorem row6_102 (b7 : Bad7) (b8 : Bad8) : Row 7 1 Eight.codes7 ((Seven.keep6[102]?).getD []) :=
  SmallPackets.row_checked t6_102 p6_102 b7 b8 checks6_102 exhaust6_102


private def p6_103v0 : BulkBits.Packet := ⟨#[0x2000003e0,0x4000003e0,0x800000400,0x100033c,0x2000294,0x4002ec,0x40000294,0x8000033c,0x100002ec,0x100009046,0x80088,0x80000000544,0x4000000458,0x1000000000544,0x100cd5,0x207892,0x800cd9,0x4007892,0x8000cd5,0x20000cd9,0x101a2,0x1000000d91,0x4000000a9a6,0x203ba,0x8000009e46,0x2000000d91,0x40000000a9a6,0x403ba,0x10000000a742,0x10000009fa6,0x20000000aa3e,0x400000000a9da,0x80000000a742,0x20000009fa6,0x200000000aa3e],[0xfffffff,0x65502b20,0xc07,0xfffff,0x7ffffffff,0x11236c4d8,0xf1f1ffff,0xfefda69,0x7ffffffff,0x3dff,0x3ff,0x100e35000,0x7ffffffff,0x39,0x0,0x3dff,0x7ffffffff,0x0,0x3dff,0x0,0x7ffffffff,0x3dff,0x0,0x0,0x7ffffffff,0x0,0x0,0x0]⟩

private theorem p6_103v0_ok : p6_103v0.check ((Seven.keep6[103]?).getD []) (SmallPackets.proposed 7 Eight.codes7) := by decide +kernel

private theorem p6_103v0_refs : p6_103v0.items.toList.all (fun e => SmallPackets.permitted 7 Eight.codes7 (BulkBits.ref e)) := by decide +kernel

private def p6_103 : Array (SmallPackets.Checked 7 Eight.codes7 ((Seven.keep6[103]?).getD [])) := #[⟨p6_103v0,p6_103v0_ok,p6_103v0_refs⟩]

private def t6_103c0 : Array Cell := #[⟨0,34359738367,words58 35 0x1f2200000000000888400000000000d2000000000000807c00000000001a1e00000000000787400000000001c1c000000000002c6c0000000000161a00000000000846400000000001d1800000000000605c00000000000c160000000000064540000000000151400000000000084c0000000000011200000000000004400000000000910000000000001c3c0000000000060e000000000004c340000000000080c00000000000482c0000000000110a0000000000010240000000000030800000000000401c00000000000506000000000003c1400000000000e0400000000000280c00000000001b02000000000005c0400000000001400⟩]

private theorem t6_103c0_ok : t6_103c0.toList.all (genericCheckCell (SmallPackets.accepts 7 1 Eight.codes7 ((Seven.keep6[103]?).getD []) p6_103)) := by decide +kernel

private def t6_103 : Table := ⟨t6_103c0,#[1,0,0,0,0],1⟩

private theorem checks6_103 : t6_103.cells.toList.all (genericCheckCell (SmallPackets.accepts 7 1 Eight.codes7 ((Seven.keep6[103]?).getD []) p6_103)) := t6_103c0_ok

private theorem exhaust6_103 : scan t6_103 1 0 [0] :=
  (scanStrict_eq 35 t6_103 1 0 [0]).symm.trans (by decide +kernel)

theorem row6_103 (b7 : Bad7) (b8 : Bad8) : Row 7 1 Eight.codes7 ((Seven.keep6[103]?).getD []) :=
  SmallPackets.row_checked t6_103 p6_103 b7 b8 checks6_103 exhaust6_103


private def p6_104v0 : BulkBits.Packet := ⟨#[0x200000420,0x100000420,0x400334,0x200334,0x1000334,0x800334,0x10000334,0x8000334,0x40000334,0x20000334,0x800fc,0x400fc,0x40000004f4,0x20000004f4,0x100000004f4,0x80000004f4,0x80000000534,0x40000000534,0x800000000534,0x400000000534,0x10952e,0x400952e,0x10116,0x20116,0x1000009a16,0x200043c,0x8000043c,0x40000043c,0x80000043c,0x10000000aa4a,0x20000000aa4a,0x100000000aa4a,0x2000000a1e6,0x200000000aa4a,0x400000000aa4e],[0x1ffffff,0x7e0000000,0x3f003,0x1e3fffff,0x1fffffff,0x7fe40fffc,0x7e1fffff,0x0,0xbfffffff,0x7fe0fffff,0x3ff,0xe003ccc,0x1fffffff,0x7fe000c3c,0x0,0x1e0fffff,0x1fffffff,0x7fe000000,0x1e0fffff,0x6000c00,0x1fffffff,0x55555,0x0,0x2000000,0x1fffffff,0x0,0x0,0x0]⟩

private theorem p6_104v0_ok : p6_104v0.check ((Seven.keep6[104]?).getD []) (SmallPackets.proposed 7 Eight.codes7) := by decide +kernel

private theorem p6_104v0_refs : p6_104v0.items.toList.all (fun e => SmallPackets.permitted 7 Eight.codes7 (BulkBits.ref e)) := by decide +kernel

private def p6_104 : Array (SmallPackets.Checked 7 Eight.codes7 ((Seven.keep6[104]?).getD [])) := #[⟨p6_104v0,p6_104v0_ok,p6_104v0_refs⟩]

private def t6_104c0 : Array Cell := #[⟨0,34359738367,words58 35 0x222200000000000848400000000001f2000000000000487c0000000000131e00000000000787400000000001d1c00000000000406c0000000000111a00000000000806400000000000e18000000000003c5c00000000000c160000000000034540000000000181400000000000704c00000000001b120000000000000440000000000011000000000000683c0000000000080e0000000000024340000000000060c000000000001c2c0000000000150a0000000000064240000000000040800000000000141c00000000000206000000000000c140000000000140400000000000280c00000000000b02000000000005c0400000000001600⟩]

private theorem t6_104c0_ok : t6_104c0.toList.all (genericCheckCell (SmallPackets.accepts 7 1 Eight.codes7 ((Seven.keep6[104]?).getD []) p6_104)) := by decide +kernel

private def t6_104 : Table := ⟨t6_104c0,#[1,0,0,0,0],1⟩

private theorem checks6_104 : t6_104.cells.toList.all (genericCheckCell (SmallPackets.accepts 7 1 Eight.codes7 ((Seven.keep6[104]?).getD []) p6_104)) := t6_104c0_ok

private theorem exhaust6_104 : scan t6_104 1 0 [0] :=
  (scanStrict_eq 35 t6_104 1 0 [0]).symm.trans (by decide +kernel)

theorem row6_104 (b7 : Bad7) (b8 : Bad8) : Row 7 1 Eight.codes7 ((Seven.keep6[104]?).getD []) :=
  SmallPackets.row_checked t6_104 p6_104 b7 b8 checks6_104 exhaust6_104


private def p6_105v0 : BulkBits.Packet := ⟨#[0x400a802,0x1000a7f6,0x800a802,0x20000e65,0x4000a812,0x8000a80a,0x80000a81a,0x100000e65,0x20000a80a,0x40000a812,0x12682,0x100000a802,0x226ae,0x8269e,0x4268a,0x400000a7f6,0x200000a802,0x40000000aa66,0x80000000aa7a,0x8000000e65,0x1000000a812,0x2000000a80a,0x100000000aa7a,0x802696,0x10026b2,0x200000000aa92,0x20000000a81a,0x10268a,0x2026ae,0x40269e,0x40000000e65,0x8000000a80a,0x10000000a812,0x20026b2,0x400000000aa92],[0x7ffffffff,0x3b807c01,0x7c68442,0x3ff,0x7ffffffff,0x1f87fffbf,0x0,0x18885408,0x7ffffffff,0x3ffc3f,0x0,0xc81fbd9f,0x7ffffffff,0x0,0x400b0c8d,0x18c07,0x7ffffffff,0x0,0xc01,0x0,0x7ffffffff,0x0,0x0,0x0,0x7ffffffff,0x0,0x0,0x0]⟩

private theorem p6_105v0_ok : p6_105v0.check ((Seven.keep6[105]?).getD []) (SmallPackets.proposed 7 Eight.codes7) := by decide +kernel

private theorem p6_105v0_refs : p6_105v0.items.toList.all (fun e => SmallPackets.permitted 7 Eight.codes7 (BulkBits.ref e)) := by decide +kernel

private def p6_105 : Array (SmallPackets.Checked 7 Eight.codes7 ((Seven.keep6[105]?).getD [])) := #[⟨p6_105v0,p6_105v0_ok,p6_105v0_refs⟩]

private def t6_105c0 : Array Cell := #[⟨0,34359738367,words58 35 0x22220000000000064840000000000162000000000000487c0000000000111e0000000000068740000000000201c000000000007c6c00000000001e1a00000000000546400000000001418000000000004c5c00000000000f1600000000000405400000000000b1400000000000184c000000000009120000000000020440000000000071000000000000143c0000000000040e000000000000c340000000000010c00000000000082c0000000000000a00000000000842400000000001808000000000005c1c00000000001d0600000000000701400000000001b0400000000000340c00000000000e0200000000000300400000000000a00⟩]

private theorem t6_105c0_ok : t6_105c0.toList.all (genericCheckCell (SmallPackets.accepts 7 1 Eight.codes7 ((Seven.keep6[105]?).getD []) p6_105)) := by decide +kernel

private def t6_105 : Table := ⟨t6_105c0,#[1,0,0,0,0],1⟩

private theorem checks6_105 : t6_105.cells.toList.all (genericCheckCell (SmallPackets.accepts 7 1 Eight.codes7 ((Seven.keep6[105]?).getD []) p6_105)) := t6_105c0_ok

private theorem exhaust6_105 : scan t6_105 1 0 [0] :=
  (scanStrict_eq 35 t6_105 1 0 [0]).symm.trans (by decide +kernel)

theorem row6_105 (b7 : Bad7) (b8 : Bad8) : Row 7 1 Eight.codes7 ((Seven.keep6[105]?).getD []) :=
  SmallPackets.row_checked t6_105 p6_105 b7 b8 checks6_105 exhaust6_105


private def p6_106v0 : BulkBits.Packet := ⟨#[0x10000a81e,0x4000dad,0x8000dad,0x10009e72,0x20000a81e,0x40000a81e,0x20009e72,0x40000dad,0x80000dad,0x80000a81e,0x103be,0x4000000a81e,0x40000000aa86,0x1026aa,0x1000000dad,0x2026aa,0x2000000dad,0x4026a2,0x4000009e72,0x400000000aa6a,0x203be,0x8000000a81e,0x80000000aa86,0x10026aa,0x403be,0x10000000a81e,0x100000000aa86,0x20026aa,0x8026a2,0x8000009e72,0x10000000dad,0x803be,0x20000000dad,0x20000000a81e,0x200000000aa86],[0x7ffffffff,0x700fe0ce,0x0,0x3ff,0x7ffffffff,0xffffc3f,0x0,0x37717c77,0x7ffffffff,0x0,0x0,0xf0fc13,0x7ffffffff,0x0,0xbc01,0x1c01,0x7ffffffff,0x0,0x0,0x0,0x7ffffffff,0x0,0x0,0x0,0x7ffffffff,0x0,0x0,0x0]⟩

private theorem p6_106v0_ok : p6_106v0.check ((Seven.keep6[106]?).getD []) (SmallPackets.proposed 7 Eight.codes7) := by decide +kernel

private theorem p6_106v0_refs : p6_106v0.items.toList.all (fun e => SmallPackets.permitted 7 Eight.codes7 (BulkBits.ref e)) := by decide +kernel

private def p6_106 : Array (SmallPackets.Checked 7 Eight.codes7 ((Seven.keep6[106]?).getD [])) := #[⟨p6_106v0,p6_106v0_ok,p6_106v0_refs⟩]

private def t6_106c0 : Array Cell := #[⟨0,34359738367,words58 35 0x132200000000000888400000000001a2000000000000587c00000000000c1e0000000000084740000000000191c00000000000546c00000000000b1a00000000000806400000000001e1800000000000745c0000000000121600000000000405400000000000e1400000000000244c000000000005120000000000010440000000000001000000000000203c0000000000070e0000000000018340000000000030c00000000000082c0000000000010a000000000006c240000000000170800000000000701c00000000001106000000000003c1400000000000d04000000000007c0c0000000000180200000000000500400000000000a00⟩]

private theorem t6_106c0_ok : t6_106c0.toList.all (genericCheckCell (SmallPackets.accepts 7 1 Eight.codes7 ((Seven.keep6[106]?).getD []) p6_106)) := by decide +kernel

private def t6_106 : Table := ⟨t6_106c0,#[1,0,0,0,0],1⟩

private theorem checks6_106 : t6_106.cells.toList.all (genericCheckCell (SmallPackets.accepts 7 1 Eight.codes7 ((Seven.keep6[106]?).getD []) p6_106)) := t6_106c0_ok

private theorem exhaust6_106 : scan t6_106 1 0 [0] :=
  (scanStrict_eq 35 t6_106 1 0 [0]).symm.trans (by decide +kernel)

theorem row6_106 (b7 : Bad7) (b8 : Bad8) : Row 7 1 Eight.codes7 ((Seven.keep6[106]?).getD []) :=
  SmallPackets.row_checked t6_106 p6_106 b7 b8 checks6_106 exhaust6_106


private def p6_107v0 : BulkBits.Packet := ⟨#[0x8000a816,0x400a262,0x800a2c6,0x2000a2c6,0x10000a2c2,0x1158a,0x2158a,0x4179a,0x2000000a816,0x100000a262,0x201792,0x200000a2c6,0x100000000aa96,0x801792,0x800000a2c6,0x200000000aa96,0x10158e,0x4000000a2c2,0x40000000aa62,0x1000a8ee,0x4000a8ee,0x20000a912,0x40000a916,0x80000a916,0x82f52,0x400000a8ee,0x1000000a8ee,0x80000000aa8a,0x402f72,0x8000000a912,0x10000000a916,0x1002f72,0x2002f76,0x20000000a916,0x400000000aa9a],[0x7ffff,0x91000000,0x800fe0e,0xf8001f,0x7ffffffff,0x7f791fe7,0x0,0x66c9c,0x7ffffffff,0x71801e1,0x0,0x2e390262,0x7ffffffff,0x0,0x0,0x2080020,0x7ffffffff,0x0,0x0,0x0,0x7ffffffff,0x0,0x0,0x0,0x7ffffffff,0x0,0x0,0x0]⟩

private theorem p6_107v0_ok : p6_107v0.check ((Seven.keep6[107]?).getD []) (SmallPackets.proposed 7 Eight.codes7) := by decide +kernel

private theorem p6_107v0_refs : p6_107v0.items.toList.all (fun e => SmallPackets.permitted 7 Eight.codes7 (BulkBits.ref e)) := by decide +kernel

private def p6_107 : Array (SmallPackets.Checked 7 Eight.codes7 ((Seven.keep6[107]?).getD [])) := #[⟨p6_107v0,p6_107v0_ok,p6_107v0_refs⟩]

private def t6_107c0 : Array Cell := #[⟨0,34359738367,words58 35 0x2222000000000003c8400000000000c20000000000006c7c0000000000121e00000000000847400000000001e1c00000000000746c0000000000111a00000000000206400000000001a1800000000000385c00000000001916000000000002c5400000000000914000000000005c4c000000000016120000000000054440000000000041000000000000003c0000000000140e000000000000c340000000000130c00000000000082c0000000000010a00000000000802400000000001f0800000000000341c00000000001c060000000000028140000000000100400000000000600c0000000000070200000000000180400000000000500⟩]

private theorem t6_107c0_ok : t6_107c0.toList.all (genericCheckCell (SmallPackets.accepts 7 1 Eight.codes7 ((Seven.keep6[107]?).getD []) p6_107)) := by decide +kernel

private def t6_107 : Table := ⟨t6_107c0,#[1,0,0,0,0],1⟩

private theorem checks6_107 : t6_107.cells.toList.all (genericCheckCell (SmallPackets.accepts 7 1 Eight.codes7 ((Seven.keep6[107]?).getD []) p6_107)) := t6_107c0_ok

private theorem exhaust6_107 : scan t6_107 1 0 [0] :=
  (scanStrict_eq 35 t6_107 1 0 [0]).symm.trans (by decide +kernel)

theorem row6_107 (b7 : Bad7) (b8 : Bad8) : Row 7 1 Eight.codes7 ((Seven.keep6[107]?).getD []) :=
  SmallPackets.row_checked t6_107 p6_107 b7 b8 checks6_107 exhaust6_107


end ThreeProblems.FCExact.Eight.S7
