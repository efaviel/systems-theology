import FCExact.BulkSmall
import FCExact.EightData7

namespace ThreeProblems.FCExact.Eight.S7
open ThreeProblems.FCExact ThreeProblems.FCExact.SmallCoverage ThreeProblems.FCSeedEight
set_option maxRecDepth 131072
set_option maxHeartbeats 0


private def p6_108v0 : BulkBits.Packet := ⟨#[0x400a266,0x800a266,0x2000a266,0x10000a266,0x11592,0x21592,0x41592,0x100000a266,0x200000a266,0x800000a266,0x101592,0x201592,0x801592,0x4000000a266,0x40000000aa5a],[0x0,0x0,0x387,0xf,0x7fff,0xdf3,0x0,0x0,0x7fff,0x70,0x0,0x4b1,0x7fff,0x0,0x0,0x10,0x7fff,0x0,0x0,0x0,0x7fff,0x0,0x0,0x0,0x7fff,0x0,0x0,0x0]⟩

private theorem p6_108v0_ok : p6_108v0.check ((Seven.keep6[108]?).getD []) (SmallPackets.proposed 7 Eight.codes7) := by decide +kernel

private theorem p6_108v0_refs : p6_108v0.items.toList.all (fun e => SmallPackets.permitted 7 Eight.codes7 (BulkBits.ref e)) := by decide +kernel

private def p6_108 : Array (SmallPackets.Checked 7 Eight.codes7 ((Seven.keep6[108]?).getD [])) := #[⟨p6_108v0,p6_108v0_ok,p6_108v0_refs⟩]

private def t6_108c0 : Array Cell := #[⟨0,34359738367,words58 35 0xe2000000000000384000000000000e000000000000037c00000000000e1e000000000000374000000000000dc00000000000036c00000000000d1a000000000000364000000000000d800000000000245c000000000000d60000000000020540000000000071400000000000034c000000000000d20000000000003440000000000031000000000000033c000000000000ce000000000000834000000000000cc00000000000042c0000000000000a000000000000324000000000000c800000000000301c000000000000c6000000000002c1400000000000a0400000000000030c0000000000060200000000000140400000000000400⟩]

private theorem t6_108c0_ok : t6_108c0.toList.all (genericCheckCell (SmallPackets.accepts 7 1 Eight.codes7 ((Seven.keep6[108]?).getD []) p6_108)) := by decide +kernel

private def t6_108 : Table := ⟨t6_108c0,#[1,0,0,0,0],1⟩

private theorem checks6_108 : t6_108.cells.toList.all (genericCheckCell (SmallPackets.accepts 7 1 Eight.codes7 ((Seven.keep6[108]?).getD []) p6_108)) := t6_108c0_ok

private theorem exhaust6_108 : scan t6_108 1 0 [0] :=
  (scanStrict_eq 35 t6_108 1 0 [0]).symm.trans (by decide +kernel)

theorem row6_108 (b7 : Bad7) (b8 : Bad8) : Row 7 1 Eight.codes7 ((Seven.keep6[108]?).getD []) :=
  SmallPackets.row_checked t6_108 p6_108 b7 b8 checks6_108 exhaust6_108


private def p6_109v0 : BulkBits.Packet := ⟨#[0x400a7fa,0x800a7fa,0x1000a7fa,0x2000a80e,0x4000a80e,0x8000a80e,0x10000a80e,0x20000a80e,0x40000a80e,0x80000a822,0x126a6,0x2268e,0x4268e,0x8268e,0x100000a7fa,0x200000a7fa,0x400000a7fa,0x800000a80e,0x1000000a80e,0x2000000a80e,0x40000000aa76,0x80000000aa76,0x100000000aa76,0x200000000aaa6,0x10268e,0x20268e,0x40268e,0x4000000a80e,0x8000000a80e,0x10000000a80e,0x8026b6,0x10026b6,0x20026b6,0x20000000a822,0x400000000aaa6],[0x7ffffffff,0xc7003c00,0xf00000,0x3ff,0x7ffffffff,0x3f7ffdff,0x0,0x43001c00,0x7ffffffff,0xffc3f,0x0,0x1937ccdf,0x7ffffffff,0x0,0x812c04b,0x1c407,0x7ffffffff,0x0,0x4001,0x0,0x7ffffffff,0x0,0x0,0x0,0x7ffffffff,0x0,0x0,0x0]⟩

private theorem p6_109v0_ok : p6_109v0.check ((Seven.keep6[109]?).getD []) (SmallPackets.proposed 7 Eight.codes7) := by decide +kernel

private theorem p6_109v0_refs : p6_109v0.items.toList.all (fun e => SmallPackets.permitted 7 Eight.codes7 (BulkBits.ref e)) := by decide +kernel

private def p6_109 : Array (SmallPackets.Checked 7 Eight.codes7 ((Seven.keep6[109]?).getD [])) := #[⟨p6_109v0,p6_109v0_ok,p6_109v0_refs⟩]

private def t6_109c0 : Array Cell := #[⟨0,34359738367,words58 35 0x2222000000000005c840000000000162000000000000547c0000000000141e00000000000847400000000001d1c00000000000706c00000000001b1a000000000004c640000000000121800000000000445c00000000001016000000000003c5400000000000e1400000000000244c00000000000812000000000001c440000000000061000000000000143c0000000000040e000000000000c340000000000020c00000000000042c0000000000000a00000000000802400000000001f0800000000000781c00000000001a060000000000064140000000000180400000000000340c00000000000c02000000000002c0400000000000a00⟩]

private theorem t6_109c0_ok : t6_109c0.toList.all (genericCheckCell (SmallPackets.accepts 7 1 Eight.codes7 ((Seven.keep6[109]?).getD []) p6_109)) := by decide +kernel

private def t6_109 : Table := ⟨t6_109c0,#[1,0,0,0,0],1⟩

private theorem checks6_109 : t6_109.cells.toList.all (genericCheckCell (SmallPackets.accepts 7 1 Eight.codes7 ((Seven.keep6[109]?).getD []) p6_109)) := t6_109c0_ok

private theorem exhaust6_109 : scan t6_109 1 0 [0] :=
  (scanStrict_eq 35 t6_109 1 0 [0]).symm.trans (by decide +kernel)

theorem row6_109 (b7 : Bad7) (b8 : Bad8) : Row 7 1 Eight.codes7 ((Seven.keep6[109]?).getD []) :=
  SmallPackets.row_checked t6_109 p6_109 b7 b8 checks6_109 exhaust6_109


private def p6_110v0 : BulkBits.Packet := ⟨#[0x2000a466,0x4009c6a,0x8009c6a,0x10000a46a,0x20cea,0x800000a466,0x40cea,0x101d6,0x101796,0x1000009c6a,0x201796,0x2000009c6a,0x8026ba,0x4000000a46a,0x40000000aa6e,0x4000a58a,0x8000a58a,0x10009fb2,0x20000a91e,0x40000a91e,0x80000a922,0x1000000a58a,0x812be,0x2000000a58a,0x200000000aaa2,0x402f7a,0x4000009fb2,0x8000000a91e,0x80000000aa96,0x10000000a91e,0x100000000aa96,0x1002f82,0x2002f82,0x20000000a922,0x400000000aaae],[0x7fff,0x8622f0a9,0x1e18071,0x1f800f,0x7ffffffff,0x7e0e0f86,0x0,0x7f7f,0x7ffffffff,0x0,0x0,0x18040312,0x7ffffffff,0x0,0x0,0x0,0x7ffffffff,0x0,0x0,0x0,0x7ffffffff,0x0,0x0,0x0,0x7ffffffff,0x0,0x0,0x0]⟩

private theorem p6_110v0_ok : p6_110v0.check ((Seven.keep6[110]?).getD []) (SmallPackets.proposed 7 Eight.codes7) := by decide +kernel

private theorem p6_110v0_refs : p6_110v0.items.toList.all (fun e => SmallPackets.permitted 7 Eight.codes7 (BulkBits.ref e)) := by decide +kernel

private def p6_110 : Array (SmallPackets.Checked 7 Eight.codes7 ((Seven.keep6[110]?).getD [])) := #[⟨p6_110v0,p6_110v0_ok,p6_110v0_refs⟩]

private def t6_110c0 : Array Cell := #[⟨0,34359738367,words58 35 0x222200000000000608400000000001e2000000000000707c00000000000e1e00000000000847400000000001d1c000000000006c6c00000000000d1a000000000005c640000000000151800000000000145c00000000001a16000000000002c540000000000091400000000000504c000000000013120000000000048440000000000031000000000000403c00000000000f0e0000000000000340000000000110c00000000000082c0000000000010a00000000000802400000000001f0800000000000301c000000000019060000000000028140000000000080400000000000580c0000000000060200000000000100400000000000700⟩]

private theorem t6_110c0_ok : t6_110c0.toList.all (genericCheckCell (SmallPackets.accepts 7 1 Eight.codes7 ((Seven.keep6[110]?).getD []) p6_110)) := by decide +kernel

private def t6_110 : Table := ⟨t6_110c0,#[1,0,0,0,0],1⟩

private theorem checks6_110 : t6_110.cells.toList.all (genericCheckCell (SmallPackets.accepts 7 1 Eight.codes7 ((Seven.keep6[110]?).getD []) p6_110)) := t6_110c0_ok

private theorem exhaust6_110 : scan t6_110 1 0 [0] :=
  (scanStrict_eq 35 t6_110 1 0 [0]).symm.trans (by decide +kernel)

theorem row6_110 (b7 : Bad7) (b8 : Bad8) : Row 7 1 Eight.codes7 ((Seven.keep6[110]?).getD []) :=
  SmallPackets.row_checked t6_110 p6_110 b7 b8 checks6_110 exhaust6_110


end ThreeProblems.FCExact.Eight.S7
