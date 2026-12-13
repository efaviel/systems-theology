import FCExact.SmallCoverage
import FCExact.EightData8

namespace ThreeProblems.FCExact.Eight.S8
open ThreeProblems.FCExact ThreeProblems.FCExact.SmallCoverage ThreeProblems.FCSeedEight
set_option maxRecDepth 131072
set_option maxHeartbeats 0


private def t7_12c0 : Array Cell := #[⟨0,34359738367,words58 35 0x1abcdc809e324a20354720278c9284006a0809e31fa00000d2c278c7e7c00001a29e3189e6af3720278b8675abbd0e09c3995c0357538270e656c00035721e2de9a03544bc270e6565aa25cf09c39958001aa0e678b7a5c0d414249c39956035013dc78b7e55a5854941e2df9402f3720278b864c0bbd0e09c399520017538270e654400001721e2de9000144bc270e653c0a25cf09c3994e0000a0e678b7a3400414249c3994c001013dc78b7e2c05854941e2df8a6af3720272dfe240d5e6909cb7f88001abcc672de21dabbd0e09cb7786001a809c72dda140d2c2941cb768403544bc272dde0c0d41c379cb768269691a9072dda05a8202f49cb7d80⟩]

private theorem t7_12c0_ok : t7_12c0.toList.all (genericCheckCell (SmallCoverage.accepts Eight.codes8 8 1 ((Seven.keep7[12]?).getD []))) := by decide +kernel

private def t7_12 : Table := ⟨t7_12c0,#[1,0,0,0,0],1⟩

private theorem checks7_12 : t7_12.cells.toList.all (genericCheckCell (SmallCoverage.accepts Eight.codes8 8 1 ((Seven.keep7[12]?).getD []))) := t7_12c0_ok

private theorem exhaust7_12 : scan t7_12 1 0 [0] :=
  (scanStrict_eq 35 t7_12 1 0 [0]).symm.trans (by decide +kernel)

theorem row7_12 (b7 : Bad7) (b8 : Bad8) : Row 8 1 Eight.codes8 ((Seven.keep7[12]?).getD []) :=
  SmallCoverage.checked_row t7_12 b7 b8 checks7_12 exhaust7_12


private def t7_13c0 : Array Cell := #[⟨0,34359738367,words58 35 0xd5de809e320a20354720278c968400035011e325a0001aba8278c7a7c006ae471e31e9e6af3720278b8a74006aef11e2e29c0357538270e656c00035721c3995a6af3720270dad640d5e6909c36b5803541cd070e655c0d414249c399560357789c70dad55aba82941c36b5402f3720278b8a4c0002ef11e2e2920017538270e654400001721c3995002f3720270dad3c005e6909c36b4e00141cd070e653400414249c3994c0017789c70dad2c0ba82941c36b4a03577a0272dfa240d5e6909cb8088001abcc672dea1dabbd0e09cb7a860357789c72e02140d5c8941cb74846a8e9a0271e760c006a1311c79d820354485071192040d404849c46480⟩]

private theorem t7_13c0_ok : t7_13c0.toList.all (genericCheckCell (SmallCoverage.accepts Eight.codes8 8 1 ((Seven.keep7[13]?).getD []))) := by decide +kernel

private def t7_13 : Table := ⟨t7_13c0,#[1,0,0,0,0],1⟩

private theorem checks7_13 : t7_13.cells.toList.all (genericCheckCell (SmallCoverage.accepts Eight.codes8 8 1 ((Seven.keep7[13]?).getD []))) := t7_13c0_ok

private theorem exhaust7_13 : scan t7_13 1 0 [0] :=
  (scanStrict_eq 35 t7_13 1 0 [0]).symm.trans (by decide +kernel)

theorem row7_13 (b7 : Bad7) (b8 : Bad8) : Row 8 1 Eight.codes8 ((Seven.keep7[13]?).getD []) :=
  SmallCoverage.checked_row t7_13 b7 b8 checks7_13 exhaust7_13


private def t7_14c0 : Array Cell := #[⟨0,34359738367,words58 35 0xd5e6e436327a2001aa390d8c8e84000350436323a000000696d8c8e7dabcdc809e3139e00000000704e47400000071c1391c00000250704e46dabcdc809e1e29a0000039e704e46400012a41c1391803547202787865c00000f49c13916001a8202787865400034b09e1e19400000034704e44c00001a71c139120000d250704e4440bcdc809e1e2900000d39e704e43c00692a41c1390e00147202787863400034f49c1390c00008202787862c00000b09e1e18a00000000700342400000041c00d086af3720271a7e1c00000849c00d0603577a0271a7e14006aea09c69f8400007214700340daa3a6809c69b8203544cc271a6e05a821ee09c69b80⟩]

private theorem t7_14c0_ok : t7_14c0.toList.all (genericCheckCell (SmallCoverage.accepts Eight.codes8 8 1 ((Seven.keep7[14]?).getD []))) := by decide +kernel

private def t7_14 : Table := ⟨t7_14c0,#[1,0,0,0,0],1⟩

private theorem checks7_14 : t7_14.cells.toList.all (genericCheckCell (SmallCoverage.accepts Eight.codes8 8 1 ((Seven.keep7[14]?).getD []))) := t7_14c0_ok

private theorem exhaust7_14 : scan t7_14 1 0 [0] :=
  (scanStrict_eq 35 t7_14 1 0 [0]).symm.trans (by decide +kernel)

theorem row7_14 (b7 : Bad7) (b8 : Bad8) : Row 8 1 Eight.codes8 ((Seven.keep7[14]?).getD []) :=
  SmallCoverage.checked_row t7_14 b7 b8 checks7_14 exhaust7_14


private def t7_15c0 : Array Cell := #[⟨0,34359738367,words58 35 0x1abcdc809e329a20354720278ca685abcdc809e31da003579a4278c767c006af319e31d9e6af3720278b8e75abcdc809e2649c03579a42789926c006af319e2649a035472027899264006a8909e264980000d506789925dabcdc809dfd49603579b8477f5255abcd2141dfd49402f3720278b8e4c0bcdc809e2649200179a4278992440002f319e2649000147202789923c00028909e2648e0000050678992340bcdc809dfd48c00179b8477f522c0bcd2141dfd48a6af3720272e06240d5e6909cb8188001abcc672e061dabcdc809c4658603579b847119615abcd2141c4658403547202711960c006a8e11c46582035448507119605abcdc809c03b80⟩]

private theorem t7_15c0_ok : t7_15c0.toList.all (genericCheckCell (SmallCoverage.accepts Eight.codes8 8 1 ((Seven.keep7[15]?).getD []))) := by decide +kernel

private def t7_15 : Table := ⟨t7_15c0,#[1,0,0,0,0],1⟩

private theorem checks7_15 : t7_15.cells.toList.all (genericCheckCell (SmallCoverage.accepts Eight.codes8 8 1 ((Seven.keep7[15]?).getD []))) := t7_15c0_ok

private theorem exhaust7_15 : scan t7_15 1 0 [0] :=
  (scanStrict_eq 35 t7_15 1 0 [0]).symm.trans (by decide +kernel)

theorem row7_15 (b7 : Bad7) (b8 : Bad8) : Row 8 1 Eight.codes8 ((Seven.keep7[15]?).getD []) :=
  SmallCoverage.checked_row t7_15 b7 b8 checks7_15 exhaust7_15


end ThreeProblems.FCExact.Eight.S8
