import FCExact.SmallCoverage
import FCExact.EightData8

namespace ThreeProblems.FCExact.Eight.S8
open ThreeProblems.FCExact ThreeProblems.FCExact.SmallCoverage ThreeProblems.FCSeedEight
set_option maxRecDepth 131072
set_option maxHeartbeats 0

private def t7_0c0 : Array Cell := #[⟨0,34359738367,words58 35 0x1abcd2141c283a203544850715ce85aa392251c104600000a0d4704397c00506951c10e5e62774850715ce740c3d2259c1045c001350d6704396c00008959c10e5a00157202705396400552141d0b9980000a8d0742e65c0ab85479c2535655c8a3c27094d55aba82941c2239402984850701a14c0be9e809c1859202fa50507071244005f4441c1c4900161aa9070b093c00530909c0744e0000a606701d13408610e09c0744c0010c09c701d12c0586aa41c2c64a0004aad070b09240bd30909c074480017a606701d11d78610e09c0744602f0c09c701d1140012ab41c2c644000002427799e0c00000019de678202f84850779920400002c49c0b640⟩]

private theorem t7_0c0_ok : t7_0c0.toList.all (genericCheckCell (SmallCoverage.accepts Eight.codes8 8 1 ((Seven.keep7[0]?).getD []))) := by decide +kernel

private def t7_0 : Table := ⟨t7_0c0,#[1,0,0,0,0],1⟩

private theorem checks7_0 : t7_0.cells.toList.all (genericCheckCell (SmallCoverage.accepts Eight.codes8 8 1 ((Seven.keep7[0]?).getD []))) := t7_0c0_ok

private theorem exhaust7_0 : scan t7_0 1 0 [0] := by decide +kernel

theorem row7_0 (b7 : Bad7) (b8 : Bad8) : Row 8 1 Eight.codes8 ((Seven.keep7[0]?).getD []) :=
  SmallCoverage.checked_row t7_0 b7 b8 checks7_0 exhaust7_0

end ThreeProblems.FCExact.Eight.S8
