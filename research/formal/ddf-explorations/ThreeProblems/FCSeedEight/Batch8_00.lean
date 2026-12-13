import FCSeedEight.Fast

namespace ThreeProblems.FCSeedEight
open ThreeProblems.FCExact ThreeProblems.FCSeedEight.Fast
set_option maxRecDepth 131072
set_option maxHeartbeats 0

private theorem joinChecks {f : Nat → Nat → Bool} {x y : Array Cell}
    (hx : x.toList.all (genericCheckCell f)) (hy : y.toList.all (genericCheckCell f)) :
    (x ++ y).toList.all (genericCheckCell f) := by
  rw [Array.toList_append,List.all_append,Bool.and_eq_true]
  exact ⟨hx,hy⟩

private def t8_0p0 : Array Cell := #[⟨0,34359738367,words 35 0x1abcdc809c1ba26af37202706685abbd0e09cef600357538273bd7c006ae471cef5e6af3720271dd75abcdc809c745c03579a4271d16c006af319c745a0350438273a56400696e09ce9580000d15c73a55da8392f09c7456035070de71d155a5a46a41c745402f3720271dd4c0bcdc809c745200179a4271d1440002f319c74500010438273a53c00016e09ce94e0000015c73a53408392f09c744c001070de71d12c05a46a41c744a001348507ba92400026e11eea48001372027ba91c003d0e09e5f460000789c797d1400282941e5f44011183dcdc690c28c1ee3871a4200c520da2c69040d5de249c0c80⟩]
private theorem t8_0p0_ok : t8_0p0.toList.all (genericCheckCell (acceptsFast ((Seven.keep8[0]?).getD []))) := by decide +kernel
private def t8_0 : Table := ⟨t8_0p0,#[1,0,0,0,0],1⟩
private theorem words8_0 : t8_0.cells.toList.all (genericCheckCell (acceptsFast ((Seven.keep8[0]?).getD []))) := by
  exact t8_0p0_ok
private theorem hit8_0 : scan t8_0 1 0 [0] := by decide +kernel
theorem row8_0 (b7 : Bad7) (b8 : Bad8) : RowCovered ((Seven.keep8[0]?).getD []) 1 :=
  checked_fast t8_0 b7 b8 words8_0 hit8_0
theorem evidence8_0 : ∃ t : Table,
    t.cells.toList.all (genericCheckCell (acceptsFast ((Seven.keep8[0]?).getD []))) ∧ scan t 1 0 [0] :=
  ⟨t8_0,words8_0,hit8_0⟩

private def t8_1p0 : Array Cell := #[⟨0,34359738367,words 35 0x1abcdc809c2fa20354720270b284006a0809c2ca0034b0a5070b27c0068a941c2c9e03579a427e6575abbd0e09f995c035750507e656c006ae441f995a6af372027dad640d5e6909f6b58001abcc67dad5dabbd0e09f6b560357789c7dad55aba82941f6b5400179a427e654c0bbd0e09f9952001750507e65440002e441f995002f372027dad3c005e6909f6b4e0000bcc67dad340bbd0e09f6b4c0017789c7dad2c0ba82941f6b4a6af37202735d240d5e6909cd348001abcc6734d1dabbd0e09cd3460357789c734d15aba82941cd74403544bc273490c006a8379cd242034b0a90734905a5850f49cd240⟩]
private theorem t8_1p0_ok : t8_1p0.toList.all (genericCheckCell (acceptsFast ((Seven.keep8[1]?).getD []))) := by decide +kernel
private def t8_1 : Table := ⟨t8_1p0,#[1,0,0,0,0],1⟩
private theorem words8_1 : t8_1.cells.toList.all (genericCheckCell (acceptsFast ((Seven.keep8[1]?).getD []))) := by
  exact t8_1p0_ok
private theorem hit8_1 : scan t8_1 1 0 [0] := by decide +kernel
theorem row8_1 (b7 : Bad7) (b8 : Bad8) : RowCovered ((Seven.keep8[1]?).getD []) 1 :=
  checked_fast t8_1 b7 b8 words8_1 hit8_1
theorem evidence8_1 : ∃ t : Table,
    t.cells.toList.all (genericCheckCell (acceptsFast ((Seven.keep8[1]?).getD []))) ∧ scan t 1 0 [0] :=
  ⟨t8_1,words8_1,hit8_1⟩

private def t8_2p0 : Array Cell := #[⟨0,34359738367,words 35 0x1abcdc809c32a20354720270ca84006a0809c2da00000d2c270b67c006af319fa95e0000000074e4740d51c809f6b5c001aa2427dad6c00035721f995a6af372027dad640d5e6909f6b58001aa0e67e655c0d414249f99560357789c7dad55aba82941f6b540000003474e44c0051c809f6b520000a2427dad4400001721f995002f372027dad3c005e6909f6b4e0000a0e67e653400414249f994c0017789c7dad2c0ba82941f6b4a0000000070342400000041c0d08001abcc673591c00000849c0d06001abbc47289140d5d4141ca2440000721470340c0d51d311ca2426a899850728905a821ee09c1f80⟩]
private theorem t8_2p0_ok : t8_2p0.toList.all (genericCheckCell (acceptsFast ((Seven.keep8[2]?).getD []))) := by decide +kernel
private def t8_2 : Table := ⟨t8_2p0,#[1,0,0,0,0],1⟩
private theorem words8_2 : t8_2.cells.toList.all (genericCheckCell (acceptsFast ((Seven.keep8[2]?).getD []))) := by
  exact t8_2p0_ok
private theorem hit8_2 : scan t8_2 1 0 [0] := by decide +kernel
theorem row8_2 (b7 : Bad7) (b8 : Bad8) : RowCovered ((Seven.keep8[2]?).getD []) 1 :=
  checked_fast t8_2 b7 b8 words8_2 hit8_2
theorem evidence8_2 : ∃ t : Table,
    t.cells.toList.all (genericCheckCell (acceptsFast ((Seven.keep8[2]?).getD []))) ∧ scan t 1 0 [0] :=
  ⟨t8_2,words8_2,hit8_2⟩

end ThreeProblems.FCSeedEight
