import FCExact.BulkSmall
import FCExact.EightData7

namespace ThreeProblems.FCExact.Eight.S7
open ThreeProblems.FCExact ThreeProblems.FCExact.SmallCoverage ThreeProblems.FCSeedEight
set_option maxRecDepth 131072
set_option maxHeartbeats 0


private def p6_84v0 : BulkBits.Packet := ⟨#[0x1000420,0x8000420,0x80334,0x400334,0x40334,0x200334,0x40000334,0x200000334,0x20000334,0x100000334,0x40000004f4,0x10000000534,0x80000000534,0x8000fc,0x80000004f4,0x2000000534,0x400000004f4,0x100000fc,0x400000000534,0x8000000004f4,0x2000000a57a,0x13bda,0x10000000a57a,0x10000099ea,0x23bda,0x200000000a57a,0x103bda,0x400000000a57a,0x4003bda,0x200043c,0x8000043c,0x40000043c,0x80000043c,0x20000000a1e6,0x100000000a1e6],[0x1fffffff,0x1470c,0x600d1cc03,0x1e00fffff,0x7ffffffff,0x5e576fd3f,0x3efbfffff,0x205000000,0x7ffffffff,0x1e37fffff,0x3ff,0xe006841e,0x7ffffffff,0x1e0703cfd,0x0,0x1e02fffff,0x7ffffffff,0x1e0000000,0x1e00fffff,0x60000074,0x7ffffffff,0xa1ccd,0x30,0x20000000,0x7ffffffff,0x0,0x0,0x0]⟩

private theorem p6_84v0_ok : p6_84v0.check ((Seven.keep6[84]?).getD []) (SmallPackets.proposed 7 Eight.codes7) := by decide +kernel

private theorem p6_84v0_refs : p6_84v0.items.toList.all (fun e => SmallPackets.permitted 7 Eight.codes7 (BulkBits.ref e)) := by decide +kernel

private def p6_84 : Array (SmallPackets.Checked 7 Eight.codes7 ((Seven.keep6[84]?).getD [])) := #[⟨p6_84v0,p6_84v0_ok,p6_84v0_refs⟩]

private def t6_84c0 : Array Cell := #[⟨0,34359738367,words58 35 0x1b2200000000000648400000000002220000000000004c7c0000000000121e0000000000084740000000000161c00000000000306c0000000000101a00000000000506400000000000b1800000000000385c00000000000a16000000000003c540000000000171400000000000804c00000000001f12000000000001c440000000000091000000000000783c0000000000060e0000000000020340000000000110c00000000000042c00000000001c0a0000000000074240000000000000800000000000341c0000000000030600000000000141400000000001a0400000000000080c0000000000040200000000000600400000000001500⟩]

private theorem t6_84c0_ok : t6_84c0.toList.all (genericCheckCell (SmallPackets.accepts 7 1 Eight.codes7 ((Seven.keep6[84]?).getD []) p6_84)) := by decide +kernel

private def t6_84 : Table := ⟨t6_84c0,#[1,0,0,0,0],1⟩

private theorem checks6_84 : t6_84.cells.toList.all (genericCheckCell (SmallPackets.accepts 7 1 Eight.codes7 ((Seven.keep6[84]?).getD []) p6_84)) := t6_84c0_ok

private theorem exhaust6_84 : scan t6_84 1 0 [0] :=
  (scanStrict_eq 35 t6_84 1 0 [0]).symm.trans (by decide +kernel)

theorem row6_84 (b7 : Bad7) (b8 : Bad8) : Row 7 1 Eight.codes7 ((Seven.keep6[84]?).getD []) :=
  SmallPackets.row_checked t6_84 p6_84 b7 b8 checks6_84 exhaust6_84


private def p6_85v0 : BulkBits.Packet := ⟨#[0x163b6,0x264c6,0x4642a,0x80643a,0x10642a,0x2064c6,0x100000a176,0x200000a176,0x800000a6ba,0x4000000a6ba,0x4006452,0x8006452,0x200064ca,0x40000000a92a,0x1000064ca],[0x0,0x1100,0x3c3f,0x0,0x7fff,0xc77,0x3ff,0x0,0x7fff,0x5cf,0x0,0x413,0x7fff,0x0,0x0,0xc1,0x7fff,0x0,0x41,0x0,0x7fff,0x0,0x0,0x0,0x7fff,0x0,0x0,0x0]⟩

private theorem p6_85v0_ok : p6_85v0.check ((Seven.keep6[85]?).getD []) (SmallPackets.proposed 7 Eight.codes7) := by decide +kernel

private theorem p6_85v0_refs : p6_85v0.items.toList.all (fun e => SmallPackets.permitted 7 Eight.codes7 (BulkBits.ref e)) := by decide +kernel

private def p6_85 : Array (SmallPackets.Checked 7 Eight.codes7 ((Seven.keep6[85]?).getD [])) := #[⟨p6_85v0,p6_85v0_ok,p6_85v0_refs⟩]

private def t6_85c0 : Array Cell := #[⟨0,34359738367,words58 35 0xe2000000000000384000000000000e000000000000037c00000000000d1e000000000000374000000000000dc00000000000036c0000000000091a000000000000364000000000000d800000000000205c000000000000d6000000000001c540000000000061400000000000034c000000000000d200000000000034400000000000e1000000000000033c000000000000ce000000000003034000000000000cc000000000002c2c00000000000a0a000000000000324000000000000c8000000000000c1c000000000000c60000000000014140000000000040400000000000030c0000000000020200000000000040400000000000000⟩]

private theorem t6_85c0_ok : t6_85c0.toList.all (genericCheckCell (SmallPackets.accepts 7 1 Eight.codes7 ((Seven.keep6[85]?).getD []) p6_85)) := by decide +kernel

private def t6_85 : Table := ⟨t6_85c0,#[1,0,0,0,0],1⟩

private theorem checks6_85 : t6_85.cells.toList.all (genericCheckCell (SmallPackets.accepts 7 1 Eight.codes7 ((Seven.keep6[85]?).getD []) p6_85)) := t6_85c0_ok

private theorem exhaust6_85 : scan t6_85 1 0 [0] :=
  (scanStrict_eq 35 t6_85 1 0 [0]).symm.trans (by decide +kernel)

theorem row6_85 (b7 : Bad7) (b8 : Bad8) : Row 7 1 Eight.codes7 ((Seven.keep6[85]?).getD []) :=
  SmallPackets.row_checked t6_85 p6_85 b7 b8 checks6_85 exhaust6_85


private def p6_86v0 : BulkBits.Packet := ⟨#[0x16486,0x2644e,0x4644e,0x10644e,0x20644e,0x8064ce,0x100000a09e,0x200000a09e,0x8000000e85,0x40000000e85,0x400644e,0x800644e,0x200064ce,0x1000064ce,0x400000000e85],[0x0,0x0,0x1c3f,0x0,0x7fff,0xc1f,0x3ff,0x0,0x7fff,0x1c7,0x0,0x40b,0x7fff,0x0,0x0,0xc1,0x7fff,0x0,0x40,0x0,0x7fff,0x0,0x0,0x0,0x7fff,0x0,0x0,0x0]⟩

private theorem p6_86v0_ok : p6_86v0.check ((Seven.keep6[86]?).getD []) (SmallPackets.proposed 7 Eight.codes7) := by decide +kernel

private theorem p6_86v0_refs : p6_86v0.items.toList.all (fun e => SmallPackets.permitted 7 Eight.codes7 (BulkBits.ref e)) := by decide +kernel

private def p6_86 : Array (SmallPackets.Checked 7 Eight.codes7 ((Seven.keep6[86]?).getD [])) := #[⟨p6_86v0,p6_86v0_ok,p6_86v0_refs⟩]

private def t6_86c0 : Array Cell := #[⟨0,34359738367,words58 35 0xe2000000000000384000000000000e000000000000037c00000000000e1e000000000000374000000000000dc00000000000036c0000000000091a000000000000364000000000000d800000000000205c000000000000d6000000000001c540000000000061400000000000034c000000000000d200000000000034400000000000d1000000000000033c000000000000ce000000000003034000000000000cc000000000002c2c00000000000a0a000000000000324000000000000c800000000000141c000000000000c60000000000010140000000000030400000000000030c0000000000020200000000000040400000000000000⟩]

private theorem t6_86c0_ok : t6_86c0.toList.all (genericCheckCell (SmallPackets.accepts 7 1 Eight.codes7 ((Seven.keep6[86]?).getD []) p6_86)) := by decide +kernel

private def t6_86 : Table := ⟨t6_86c0,#[1,0,0,0,0],1⟩

private theorem checks6_86 : t6_86.cells.toList.all (genericCheckCell (SmallPackets.accepts 7 1 Eight.codes7 ((Seven.keep6[86]?).getD []) p6_86)) := t6_86c0_ok

private theorem exhaust6_86 : scan t6_86 1 0 [0] :=
  (scanStrict_eq 35 t6_86 1 0 [0]).symm.trans (by decide +kernel)

theorem row6_86 (b7 : Bad7) (b8 : Bad8) : Row 7 1 Eight.codes7 ((Seven.keep6[86]?).getD []) :=
  SmallPackets.row_checked t6_86 p6_86 b7 b8 checks6_86 exhaust6_86


private def p6_87v0 : BulkBits.Packet := ⟨#[0x4000949a,0x400818a,0x8004326,0x1000612a,0x20007a92,0x8000819e,0x20000949a,0x100007a92,0x40000819e,0x800009002,0x124d6,0x82512,0x2262a,0x1000000a7a6,0x42562,0x100000a5b2,0x80000000a712,0x2000009b32,0x400000a10e,0x800000a4e2,0x2000000a5ca,0x402512,0x400000009fae,0x100000000a1fa,0x200000000a996,0x10262a,0x8000000a7a6,0x202562,0x4000000a4e2,0x10000000a5ca,0x802602,0x1002656,0x20000000a766,0x200262e,0x400000000a996],[0x7ffffffff,0xce207c41,0x1e10800,0x3ff,0x7ffffffff,0x3efffdff,0x0,0x14a005600,0x7ffffffff,0x1ffc3f,0x0,0x164fb4df,0x7ffffffff,0x0,0x104a8096,0x7840e,0x7ffffffff,0x0,0x8002,0x0,0x7ffffffff,0x0,0x0,0x0,0x7ffffffff,0x0,0x0,0x0]⟩

private theorem p6_87v0_ok : p6_87v0.check ((Seven.keep6[87]?).getD []) (SmallPackets.proposed 7 Eight.codes7) := by decide +kernel

private theorem p6_87v0_refs : p6_87v0.items.toList.all (fun e => SmallPackets.permitted 7 Eight.codes7 (BulkBits.ref e)) := by decide +kernel

private def p6_87 : Array (SmallPackets.Checked 7 Eight.codes7 ((Seven.keep6[87]?).getD [])) := #[⟨p6_87v0,p6_87v0_ok,p6_87v0_refs⟩]

private def t6_87c0 : Array Cell := #[⟨0,34359738367,words58 35 0x22220000000000060840000000000172000000000000407c0000000000161e00000000000807400000000001d1c00000000000686c00000000001c1a00000000000506400000000000d18000000000004c5c0000000000121600000000000445400000000000f1400000000000244c000000000008120000000000018440000000000071000000000000143c0000000000000e0000000000010340000000000030c00000000000082c0000000000010a00000000000842400000000001f0800000000000781c00000000001506000000000006c1400000000001904000000000002c0c00000000000e0200000000000300400000000000a00⟩]

private theorem t6_87c0_ok : t6_87c0.toList.all (genericCheckCell (SmallPackets.accepts 7 1 Eight.codes7 ((Seven.keep6[87]?).getD []) p6_87)) := by decide +kernel

private def t6_87 : Table := ⟨t6_87c0,#[1,0,0,0,0],1⟩

private theorem checks6_87 : t6_87.cells.toList.all (genericCheckCell (SmallPackets.accepts 7 1 Eight.codes7 ((Seven.keep6[87]?).getD []) p6_87)) := t6_87c0_ok

private theorem exhaust6_87 : scan t6_87 1 0 [0] :=
  (scanStrict_eq 35 t6_87 1 0 [0]).symm.trans (by decide +kernel)

theorem row6_87 (b7 : Bad7) (b8 : Bad8) : Row 7 1 Eight.codes7 ((Seven.keep6[87]?).getD []) :=
  SmallPackets.row_checked t6_87 p6_87 b7 b8 checks6_87 exhaust6_87


private def p6_88v0 : BulkBits.Packet := ⟨#[0x400818e,0x800431e,0x1000611e,0x20007a96,0x40009962,0x800081ae,0x20000949e,0x100007a8e,0x4000081be,0x80000900a,0x124e6,0x8250a,0x225c2,0x4257e,0x100000a5b6,0x2000009b2a,0x400000a106,0x800000a4e6,0x1000000a7ca,0x2000000a5e6,0x80000000a9b6,0x100000000a212,0x802606,0x400000000e7d,0x200000000a90a,0x102622,0x8000000a7aa,0x20254a,0x4025ce,0x4000000a4da,0x10000000a5f2,0x1002672,0x20000000a77a,0x2002642,0x400000000a9c2],[0x7ffffffff,0x9ed03c40,0x1f00800,0x3ff,0x7ffffffff,0x7e3ffdff,0x0,0x10bc03600,0x7ffffffff,0xffc3f,0x0,0x2617d4df,0x7ffffffff,0x0,0x2002d08b,0x1c407,0x7ffffffff,0x0,0x4001,0x0,0x7ffffffff,0x0,0x0,0x0,0x7ffffffff,0x0,0x0,0x0]⟩

private theorem p6_88v0_ok : p6_88v0.check ((Seven.keep6[88]?).getD []) (SmallPackets.proposed 7 Eight.codes7) := by decide +kernel

private theorem p6_88v0_refs : p6_88v0.items.toList.all (fun e => SmallPackets.permitted 7 Eight.codes7 (BulkBits.ref e)) := by decide +kernel

private def p6_88 : Array (SmallPackets.Checked 7 Eight.codes7 ((Seven.keep6[88]?).getD [])) := #[⟨p6_88v0,p6_88v0_ok,p6_88v0_refs⟩]

private def t6_88c0 : Array Cell := #[⟨0,34359738367,words58 35 0x22220000000000060840000000000152000000000000507c0000000000171e00000000000807400000000001e1c00000000000686c00000000001d1a000000000004c640000000000121800000000000445c00000000001016000000000003c5400000000000e1400000000000244c000000000008120000000000018440000000000071000000000000143c0000000000040e000000000000c340000000000020c00000000000042c0000000000000a00000000000842400000000001f0800000000000581c00000000001c06000000000006c1400000000001904000000000002c0c00000000000d0200000000000300400000000000a00⟩]

private theorem t6_88c0_ok : t6_88c0.toList.all (genericCheckCell (SmallPackets.accepts 7 1 Eight.codes7 ((Seven.keep6[88]?).getD []) p6_88)) := by decide +kernel

private def t6_88 : Table := ⟨t6_88c0,#[1,0,0,0,0],1⟩

private theorem checks6_88 : t6_88.cells.toList.all (genericCheckCell (SmallPackets.accepts 7 1 Eight.codes7 ((Seven.keep6[88]?).getD []) p6_88)) := t6_88c0_ok

private theorem exhaust6_88 : scan t6_88 1 0 [0] :=
  (scanStrict_eq 35 t6_88 1 0 [0]).symm.trans (by decide +kernel)

theorem row6_88 (b7 : Bad7) (b8 : Bad8) : Row 7 1 Eight.codes7 ((Seven.keep6[88]?).getD []) :=
  SmallPackets.row_checked t6_88 p6_88 b7 b8 checks6_88 exhaust6_88


private def p6_89v0 : BulkBits.Packet := ⟨#[0x20008f5e,0x400098da,0x80008f5a,0x4007f42,0x8006d66,0x10007f4a,0x100007a9a,0x20000997a,0x4000081ca,0x800009012,0x1051ca,0x2052ba,0x40529a,0x4000000a69a,0x8000000a30e,0x10000000a8c2,0x80527a,0x10051e6,0x200527e,0x20000000a6ea,0x20ce2,0x40cce,0x800000a41a,0x1000000a45a,0x2000000a416,0x200000000a902,0x80cda,0x103ae,0x1000009e2a,0x2000009df2,0x4000009e32,0x40000000a586,0x80000000aa06,0x100000000a71e,0x400000000a91a],[0x7ffffffff,0x70f31c3b,0x7f00007,0x3ff,0x7ffffffff,0x3f800fdf8,0xffc00,0x43b7d0e1d,0x7ffffffff,0x0,0x0,0x1981064c8,0x7ffffffff,0x0,0x90002448,0x8000000,0x7ffffffff,0x0,0x0,0x0,0x7ffffffff,0x0,0x0,0x0,0x7ffffffff,0x0,0x0,0x0]⟩

private theorem p6_89v0_ok : p6_89v0.check ((Seven.keep6[89]?).getD []) (SmallPackets.proposed 7 Eight.codes7) := by decide +kernel

private theorem p6_89v0_refs : p6_89v0.items.toList.all (fun e => SmallPackets.permitted 7 Eight.codes7 (BulkBits.ref e)) := by decide +kernel

private def p6_89 : Array (SmallPackets.Checked 7 Eight.codes7 ((Seven.keep6[89]?).getD [])) := #[⟨p6_89v0,p6_89v0_ok,p6_89v0_refs⟩]

private def t6_89c0 : Array Cell := #[⟨0,34359738367,words58 35 0x22220000000000064840000000000212000000000000807c00000000001f1e000000000004c7400000000000f1c00000000000386c00000000000d1a0000000000060640000000000171800000000000585c00000000001e1600000000000745400000000001c1400000000000244c00000000000812000000000001c440000000000061000000000000083c0000000000010e0000000000000340000000000050c00000000000102c0000000000030a0000000000048240000000000110800000000000401c00000000000c06000000000002c1400000000000a0400000000000680c0000000000150200000000000500400000000001b00⟩]

private theorem t6_89c0_ok : t6_89c0.toList.all (genericCheckCell (SmallPackets.accepts 7 1 Eight.codes7 ((Seven.keep6[89]?).getD []) p6_89)) := by decide +kernel

private def t6_89 : Table := ⟨t6_89c0,#[1,0,0,0,0],1⟩

private theorem checks6_89 : t6_89.cells.toList.all (genericCheckCell (SmallPackets.accepts 7 1 Eight.codes7 ((Seven.keep6[89]?).getD []) p6_89)) := t6_89c0_ok

private theorem exhaust6_89 : scan t6_89 1 0 [0] :=
  (scanStrict_eq 35 t6_89 1 0 [0]).symm.trans (by decide +kernel)

theorem row6_89 (b7 : Bad7) (b8 : Bad8) : Row 7 1 Eight.codes7 ((Seven.keep6[89]?).getD []) :=
  SmallPackets.row_checked t6_89 p6_89 b7 b8 checks6_89 exhaust6_89


private def p6_90v0 : BulkBits.Packet := ⟨#[0x4000003e0,0x800000400,0x2000003e0,0x1000294,0x200033c,0x4002ec,0x4000033c,0x80000294,0x100002ec,0x80088,0x4000000458,0x100000000544,0x800000000544,0x8005782,0x20008eda,0x4009236,0x100008ede,0x10452e,0x20478a,0x80477a,0x4000000a6c2,0x20000000a572,0x41776,0x10b8a,0x2000009eea,0x20ba2,0x800000a2a2,0x200000000a9c6,0x1000009c26,0x400000000a742,0x40000000a8ea,0x8000000a3e2,0x2000000a15e,0x100000000a22a,0x1000000a54e],[0x7fffffff,0x492829920,0x70f806e07,0x1ffff,0x7ffffffff,0x3b1c6a2d8,0x803e1fff,0x455d754c,0x7ffffffff,0x100401fff,0x1ff,0x90028400,0x7ffffffff,0x23b,0x0,0x1fff,0x7ffffffff,0x0,0x1fff,0x0,0x7ffffffff,0x1fff,0x0,0x0,0x7ffffffff,0x0,0x0,0x0]⟩

private theorem p6_90v0_ok : p6_90v0.check ((Seven.keep6[90]?).getD []) (SmallPackets.proposed 7 Eight.codes7) := by decide +kernel

private theorem p6_90v0_refs : p6_90v0.items.toList.all (fun e => SmallPackets.permitted 7 Eight.codes7 (BulkBits.ref e)) := by decide +kernel

private def p6_90 : Array (SmallPackets.Checked 7 Eight.codes7 ((Seven.keep6[90]?).getD [])) := #[⟨p6_90v0,p6_90v0_ok,p6_90v0_refs⟩]

private def t6_90c0 : Array Cell := #[⟨0,34359738367,words58 35 0x1d22000000000006c840000000000212000000000000307c00000000001e1e00000000000547400000000000b1c000000000007c6c0000000000141a0000000000080640000000000221800000000000685c00000000000a1600000000000605400000000001c1400000000000044c0000000000001200000000000084400000000001010000000000001c3c0000000000060e0000000000038340000000000080c00000000000342c00000000000f0a00000000000102400000000000308000000000004c1c000000000005060000000000048140000000000110400000000000240c0000000000160200000000000640400000000001700⟩]

private theorem t6_90c0_ok : t6_90c0.toList.all (genericCheckCell (SmallPackets.accepts 7 1 Eight.codes7 ((Seven.keep6[90]?).getD []) p6_90)) := by decide +kernel

private def t6_90 : Table := ⟨t6_90c0,#[1,0,0,0,0],1⟩

private theorem checks6_90 : t6_90.cells.toList.all (genericCheckCell (SmallPackets.accepts 7 1 Eight.codes7 ((Seven.keep6[90]?).getD []) p6_90)) := t6_90c0_ok

private theorem exhaust6_90 : scan t6_90 1 0 [0] :=
  (scanStrict_eq 35 t6_90 1 0 [0]).symm.trans (by decide +kernel)

theorem row6_90 (b7 : Bad7) (b8 : Bad8) : Row 7 1 Eight.codes7 ((Seven.keep6[90]?).getD []) :=
  SmallPackets.row_checked t6_90 p6_90 b7 b8 checks6_90 exhaust6_90


private def p6_91v0 : BulkBits.Packet := ⟨#[0x4008192,0x8004336,0x10006116,0x20007a86,0x40009986,0x800081b2,0x100007a86,0x200009986,0x4000081b2,0x8000094b2,0x124de,0x22632,0x42572,0x825ca,0x100000a5ba,0x2000009b4e,0x400000a0f6,0x800000a4d2,0x1000000a7e6,0x2000000a5ea,0x80000000aa22,0x100000000a20a,0x200000000a9d2,0x102632,0x202572,0x4025ca,0x4000000a4d2,0x8000000a7e6,0x10000000a5ea,0x8025fe,0x400000000e79,0x100267e,0x2002646,0x20000000a7ba,0x400000000a9d2],[0x7ffffffff,0xe3803c00,0x700000,0x3ff,0x7ffffffff,0x1fbffdff,0x0,0x61801c00,0x7ffffffff,0xffc3f,0x0,0xc97ccdf,0x7ffffffff,0x0,0x402c04b,0x1c407,0x7ffffffff,0x0,0x4001,0x0,0x7ffffffff,0x0,0x0,0x0,0x7ffffffff,0x0,0x0,0x0]⟩

private theorem p6_91v0_ok : p6_91v0.check ((Seven.keep6[91]?).getD []) (SmallPackets.proposed 7 Eight.codes7) := by decide +kernel

private theorem p6_91v0_refs : p6_91v0.items.toList.all (fun e => SmallPackets.permitted 7 Eight.codes7 (BulkBits.ref e)) := by decide +kernel

private def p6_91 : Array (SmallPackets.Checked 7 Eight.codes7 ((Seven.keep6[91]?).getD [])) := #[⟨p6_91v0,p6_91v0_ok,p6_91v0_refs⟩]

private def t6_91c0 : Array Cell := #[⟨0,34359738367,words58 35 0x22220000000000058840000000000152000000000000507c00000000001e1e00000000000847400000000001c1c000000000006c6c00000000001a1a000000000004c640000000000121800000000000445c00000000001016000000000003c5400000000000e1400000000000244c00000000000812000000000001c440000000000061000000000000143c0000000000040e000000000000c340000000000020c00000000000042c0000000000000a00000000000802400000000001f0800000000000741c000000000019060000000000060140000000000170400000000000340c00000000000c02000000000002c0400000000000a00⟩]

private theorem t6_91c0_ok : t6_91c0.toList.all (genericCheckCell (SmallPackets.accepts 7 1 Eight.codes7 ((Seven.keep6[91]?).getD []) p6_91)) := by decide +kernel

private def t6_91 : Table := ⟨t6_91c0,#[1,0,0,0,0],1⟩

private theorem checks6_91 : t6_91.cells.toList.all (genericCheckCell (SmallPackets.accepts 7 1 Eight.codes7 ((Seven.keep6[91]?).getD []) p6_91)) := t6_91c0_ok

private theorem exhaust6_91 : scan t6_91 1 0 [0] :=
  (scanStrict_eq 35 t6_91 1 0 [0]).symm.trans (by decide +kernel)

theorem row6_91 (b7 : Bad7) (b8 : Bad8) : Row 7 1 Eight.codes7 ((Seven.keep6[91]?).getD []) :=
  SmallPackets.row_checked t6_91 p6_91 b7 b8 checks6_91 exhaust6_91


private def p6_92v0 : BulkBits.Packet := ⟨#[0x40000398,0x200000398,0x8000002bc,0x2000208,0x80134,0x2000000051c,0x400134,0x10000000051c,0x800001f8,0x800000000548,0x4000001f8,0x8005786,0x20008ed2,0x4009606,0x100008ed6,0x104586,0x20477e,0x804756,0x4000000a546,0x4177a,0x2000009eee,0x20ba6,0x800000a29e,0x10059,0x1000009c2a,0x100000000a72a,0x40000000a8e6,0x10006092,0x8000000a6ae,0x100589e,0x20000000a6fa,0x1000000a562,0x200000000a9ce,0x4000009f5e,0x400000000a9d6],[0x7ffffff,0x2a8a0050b,0x188701808,0x8007fff,0x7ffffffff,0x21b99abf9,0x700787ff,0x45f5853,0x7ffffffff,0x807ff,0x7,0x1100a2f8,0x7ffffffff,0xf8,0x200,0x7ff,0x7ffffffff,0x0,0x7ff,0x30,0x7ffffffff,0x7ff,0x0,0x0,0x7ffffffff,0x0,0x0,0x0]⟩

private theorem p6_92v0_ok : p6_92v0.check ((Seven.keep6[92]?).getD []) (SmallPackets.proposed 7 Eight.codes7) := by decide +kernel

private theorem p6_92v0_refs : p6_92v0.items.toList.all (fun e => SmallPackets.permitted 7 Eight.codes7 (BulkBits.ref e)) := by decide +kernel

private def p6_92 : Array (SmallPackets.Checked 7 Eight.codes7 ((Seven.keep6[92]?).getD [])) := #[⟨p6_92v0,p6_92v0_ok,p6_92v0_refs⟩]

private def t6_92c0 : Array Cell := #[⟨0,34359738367,words58 35 0x22220000000000080840000000000192000000000000247c00000000001a1e0000000000078740000000000071c00000000000706c0000000000121a00000000000146400000000001f1800000000000585c000000000021160000000000050540000000000181400000000000084c00000000000a1200000000000044400000000000e1000000000000203c0000000000000e00000000000303400000000001b0c000000000002c2c00000000000d0a000000000000c2400000000001d0800000000000441c0000000000060600000000000401400000000000f0400000000000100c0000000000130200000000000540400000000001700⟩]

private theorem t6_92c0_ok : t6_92c0.toList.all (genericCheckCell (SmallPackets.accepts 7 1 Eight.codes7 ((Seven.keep6[92]?).getD []) p6_92)) := by decide +kernel

private def t6_92 : Table := ⟨t6_92c0,#[1,0,0,0,0],1⟩

private theorem checks6_92 : t6_92.cells.toList.all (genericCheckCell (SmallPackets.accepts 7 1 Eight.codes7 ((Seven.keep6[92]?).getD []) p6_92)) := t6_92c0_ok

private theorem exhaust6_92 : scan t6_92 1 0 [0] :=
  (scanStrict_eq 35 t6_92 1 0 [0]).symm.trans (by decide +kernel)

theorem row6_92 (b7 : Bad7) (b8 : Bad8) : Row 7 1 Eight.codes7 ((Seven.keep6[92]?).getD []) :=
  SmallPackets.row_checked t6_92 p6_92 b7 b8 checks6_92 exhaust6_92


private def p6_93v0 : BulkBits.Packet := ⟨#[0x80081aa,0x400431a,0x100081aa,0x200081ba,0x400081a2,0x80009976,0x80000997e,0x1000081a2,0x2000081ba,0x400009976,0x1255e,0x200000a5e2,0x22546,0x4263a,0x82626,0x1000009b26,0x400000a5e2,0x40000000a20e,0x100000000aa02,0x800000a5ee,0x1000000a5ce,0x2000000a7de,0x80000000a20e,0x80263e,0x200000000aa0e,0x200266e,0x20000000a7e2,0x102546,0x202626,0x40263a,0x4000000a5ce,0x8000000a5ee,0x10000000a7de,0x100263e,0x400000000aa0e],[0x7ffffffff,0x238807c01,0x7c68042,0x3ff,0x7ffffffff,0x1f87fffbf,0x0,0x19a03420,0x7ffffffff,0x3ffc3f,0x0,0xc85b9d9f,0x7ffffffff,0x0,0x400a9c8b,0x18c07,0x7ffffffff,0x0,0x8002,0x0,0x7ffffffff,0x0,0x0,0x0,0x7ffffffff,0x0,0x0,0x0]⟩

private theorem p6_93v0_ok : p6_93v0.check ((Seven.keep6[93]?).getD []) (SmallPackets.proposed 7 Eight.codes7) := by decide +kernel

private theorem p6_93v0_refs : p6_93v0.items.toList.all (fun e => SmallPackets.permitted 7 Eight.codes7 (BulkBits.ref e)) := by decide +kernel

private def p6_93 : Array (SmallPackets.Checked 7 Eight.codes7 ((Seven.keep6[93]?).getD [])) := #[⟨p6_93v0,p6_93v0_ok,p6_93v0_refs⟩]

private def t6_93c0 : Array Cell := #[⟨0,34359738367,words58 35 0x22220000000000060840000000000122000000000000587c0000000000111e0000000000068740000000000201c000000000007c6c00000000001e1a00000000000546400000000001418000000000004c5c00000000001016000000000002c5400000000000f1400000000000184c000000000009120000000000020440000000000071000000000000143c0000000000040e000000000000c340000000000020c00000000000002c0000000000010a00000000000642400000000002108000000000005c1c00000000001d0600000000000701400000000001b0400000000000380c00000000000d0200000000000300400000000000a00⟩]

private theorem t6_93c0_ok : t6_93c0.toList.all (genericCheckCell (SmallPackets.accepts 7 1 Eight.codes7 ((Seven.keep6[93]?).getD []) p6_93)) := by decide +kernel

private def t6_93 : Table := ⟨t6_93c0,#[1,0,0,0,0],1⟩

private theorem checks6_93 : t6_93.cells.toList.all (genericCheckCell (SmallPackets.accepts 7 1 Eight.codes7 ((Seven.keep6[93]?).getD []) p6_93)) := t6_93c0_ok

private theorem exhaust6_93 : scan t6_93 1 0 [0] :=
  (scanStrict_eq 35 t6_93 1 0 [0]).symm.trans (by decide +kernel)

theorem row6_93 (b7 : Bad7) (b8 : Bad8) : Row 7 1 Eight.codes7 ((Seven.keep6[93]?).getD []) :=
  SmallPackets.row_checked t6_93 p6_93 b7 b8 checks6_93 exhaust6_93


private def p6_94v0 : BulkBits.Packet := ⟨#[0x8000039c,0x40000330,0x40000039c,0x200000330,0x8000003a0,0x80130,0x400130,0x100013c,0x2000140,0x200000000528,0x4000000510,0x100001f4,0x800805a,0x20008056,0x4005f2e,0x100008056,0x41556,0x2000000a7ae,0x114de,0x200000a24a,0x1000000000e45,0x21526,0x800000a242,0x200000000a716,0x1000009fd6,0x40000000a1ea,0x201556,0x10000000a7ae,0x101526,0x4000000a242,0x400000000a716,0x80155e,0x1000000a15a,0x8000000a15a,0x80000000a216],[0xffffffff,0x8c030c05,0x703044460,0xffff,0x7ffffffff,0x77fffffe3,0xfff,0xce0,0x7ffffffff,0x100ff3fff,0x1f,0x773fcfc60,0x7ffffffff,0x3e0,0x0,0x1c1fff,0x7ffffffff,0x0,0xfff,0x20,0x7ffffffff,0xfff,0x0,0x0,0x7ffffffff,0x0,0x0,0x0]⟩

private theorem p6_94v0_ok : p6_94v0.check ((Seven.keep6[94]?).getD []) (SmallPackets.proposed 7 Eight.codes7) := by decide +kernel

private theorem p6_94v0_refs : p6_94v0.items.toList.all (fun e => SmallPackets.permitted 7 Eight.codes7 (BulkBits.ref e)) := by decide +kernel

private def p6_94 : Array (SmallPackets.Checked 7 Eight.codes7 ((Seven.keep6[94]?).getD [])) := #[⟨p6_94v0,p6_94v0_ok,p6_94v0_refs⟩]

private def t6_94c0 : Array Cell := #[⟨0,34359738367,words58 35 0x1e22000000000005c840000000000142000000000000887c0000000000191e00000000000247400000000001b1c00000000000846c00000000001d1a0000000000044640000000000201800000000000585c00000000000a16000000000004c540000000000181400000000000104c00000000000212000000000000c4400000000000f1000000000000003c0000000000010e00000000000343400000000000b0c00000000000302c00000000000e0a00000000000202400000000000708000000000007c1c0000000000060600000000000681400000000001c0400000000000140c0000000000100200000000000540400000000001200⟩]

private theorem t6_94c0_ok : t6_94c0.toList.all (genericCheckCell (SmallPackets.accepts 7 1 Eight.codes7 ((Seven.keep6[94]?).getD []) p6_94)) := by decide +kernel

private def t6_94 : Table := ⟨t6_94c0,#[1,0,0,0,0],1⟩

private theorem checks6_94 : t6_94.cells.toList.all (genericCheckCell (SmallPackets.accepts 7 1 Eight.codes7 ((Seven.keep6[94]?).getD []) p6_94)) := t6_94c0_ok

private theorem exhaust6_94 : scan t6_94 1 0 [0] :=
  (scanStrict_eq 35 t6_94 1 0 [0]).symm.trans (by decide +kernel)

theorem row6_94 (b7 : Bad7) (b8 : Bad8) : Row 7 1 Eight.codes7 ((Seven.keep6[94]?).getD []) :=
  SmallPackets.row_checked t6_94 p6_94 b7 b8 checks6_94 exhaust6_94


private def p6_95v0 : BulkBits.Packet := ⟨#[0x20008f62,0x40008f62,0x800098d6,0x4006d5e,0x8007f46,0x10007f46,0x1000081c2,0x2000081c2,0x400009982,0x80000900e,0x1051f6,0x205262,0x405262,0x4000000a64a,0x8000000a64a,0x10000000a3a6,0x805266,0x1005266,0x20000000a656,0x200520e,0x800000a422,0x20cd2,0x1000000a422,0x200000000a90e,0x40cde,0x80cde,0x2000000a456,0x103b2,0x1000009dda,0x2000009e2e,0x4000009e2e,0x40000000a70e,0x80000000a70e,0x100000000aa0a,0x400000000a906],[0x7ffffffff,0x73111c39,0x7f00007,0x3ff,0x7ffffffff,0x3f000fdf8,0xffc00,0x419f7060b,0x7ffffffff,0x0,0x0,0x5f8f77efb,0x7ffffffff,0x0,0xa0002850,0x8000000,0x7ffffffff,0x0,0x0,0x0,0x7ffffffff,0x0,0x0,0x0,0x7ffffffff,0x0,0x0,0x0]⟩

private theorem p6_95v0_ok : p6_95v0.check ((Seven.keep6[95]?).getD []) (SmallPackets.proposed 7 Eight.codes7) := by decide +kernel

private theorem p6_95v0_refs : p6_95v0.items.toList.all (fun e => SmallPackets.permitted 7 Eight.codes7 (BulkBits.ref e)) := by decide +kernel

private def p6_95 : Array (SmallPackets.Checked 7 Eight.codes7 ((Seven.keep6[95]?).getD [])) := #[⟨p6_95v0,p6_95v0_ok,p6_95v0_refs⟩]

private def t6_95c0 : Array Cell := #[⟨0,34359738367,words58 35 0x2222000000000005c840000000000212000000000000807c00000000001f1e00000000000487400000000000f1c00000000000386c00000000000d1a0000000000068640000000000161800000000000505c00000000001e1600000000000745400000000001c1400000000000244c00000000000812000000000001c440000000000061000000000000083c0000000000010e0000000000000340000000000050c00000000000102c0000000000030a000000000004c240000000000110800000000000401c00000000000c06000000000002c1400000000000a0400000000000640c0000000000180200000000000540400000000001b00⟩]

private theorem t6_95c0_ok : t6_95c0.toList.all (genericCheckCell (SmallPackets.accepts 7 1 Eight.codes7 ((Seven.keep6[95]?).getD []) p6_95)) := by decide +kernel

private def t6_95 : Table := ⟨t6_95c0,#[1,0,0,0,0],1⟩

private theorem checks6_95 : t6_95.cells.toList.all (genericCheckCell (SmallPackets.accepts 7 1 Eight.codes7 ((Seven.keep6[95]?).getD []) p6_95)) := t6_95c0_ok

private theorem exhaust6_95 : scan t6_95 1 0 [0] :=
  (scanStrict_eq 35 t6_95 1 0 [0]).symm.trans (by decide +kernel)

theorem row6_95 (b7 : Bad7) (b8 : Bad8) : Row 7 1 Eight.codes7 ((Seven.keep6[95]?).getD []) :=
  SmallPackets.row_checked t6_95 p6_95 b7 b8 checks6_95 exhaust6_95


end ThreeProblems.FCExact.Eight.S7
