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

private theorem exhaust7_0 : scan t7_0 1 0 [0] :=
  (scanStrict_eq 35 t7_0 1 0 [0]).symm.trans (by decide +kernel)

theorem row7_0 (b7 : Bad7) (b8 : Bad8) : Row 8 1 Eight.codes8 ((Seven.keep7[0]?).getD []) :=
  SmallCoverage.checked_row t7_0 b7 b8 checks7_0 exhaust7_0


private def t7_1c0 : Array Cell := #[⟨0,34359738367,words58 35 0x1abbd0e09c2dca2001aa0de703c185a8392f09c0f060034b73c2703c17c00034579c0f05e6af3720270b3e74006aef11c2cf9c0357505070b3e6c0d5c8849c2cf9a6af3720270dad640d5e6909c36b58001aa0e6724b25da821ee09c92c960357789c70dad55aba82941c36b5402f3720270b3e4c0002ef11c2cf920017505070b3e44005c8849c2cf9002f3720270dad3c005e6909c36b4e0000a0e6724b2340821ee09c92c8c0017789c70dad2c0ba82941c36b4a3ab49a0270c5d2404d69309c31748001abcc67069e1dabbd0e09c1a786005183dc70c5d14162d4941c3174403544bc2725da0c0d41c379c9768269691a90725da040068af49c97680⟩]

private theorem t7_1c0_ok : t7_1c0.toList.all (genericCheckCell (SmallCoverage.accepts Eight.codes8 8 1 ((Seven.keep7[1]?).getD []))) := by decide +kernel

private def t7_1 : Table := ⟨t7_1c0,#[1,0,0,0,0],1⟩

private theorem checks7_1 : t7_1.cells.toList.all (genericCheckCell (SmallCoverage.accepts Eight.codes8 8 1 ((Seven.keep7[1]?).getD []))) := t7_1c0_ok

private theorem exhaust7_1 : scan t7_1 1 0 [0] :=
  (scanStrict_eq 35 t7_1 1 0 [0]).symm.trans (by decide +kernel)

theorem row7_1 (b7 : Bad7) (b8 : Bad8) : Row 8 1 Eight.codes8 ((Seven.keep7[1]?).getD []) :=
  SmallCoverage.checked_row t7_1 b7 b8 checks7_1 exhaust7_1


private def t7_2c0 : Array Cell := #[⟨0,34359738367,words58 35 0xd5de249cee9a20354720270b8284006a0249ceeaa0034b409273baa7c0068a849ceea9e6af37202701dd7400614149c1b25c030f1212706c96c0061e249c1b25a03504382703a56400696e09c0e9580000d15c703a55c0d414249cec9966a027a1273b26540d2c2a49cec99402f37202701dd4c0be94149c1b2525f4f1212706c9440be9e249c1b25000104382703a53c00016e09c0e94e0000015c703a53400414249cec98c02027a1273b262c002c2a49cec98a03577a0271ede24006aea09c7b7880000d5c871ede1c003d0e09c25f460000789c7097d1400282941c25f44011183dcd0c690c28c1ee38431a4200c520da20c6905a8202f49c98d80⟩]

private theorem t7_2c0_ok : t7_2c0.toList.all (genericCheckCell (SmallCoverage.accepts Eight.codes8 8 1 ((Seven.keep7[2]?).getD []))) := by decide +kernel

private def t7_2 : Table := ⟨t7_2c0,#[1,0,0,0,0],1⟩

private theorem checks7_2 : t7_2.cells.toList.all (genericCheckCell (SmallCoverage.accepts Eight.codes8 8 1 ((Seven.keep7[2]?).getD []))) := t7_2c0_ok

private theorem exhaust7_2 : scan t7_2 1 0 [0] :=
  (scanStrict_eq 35 t7_2 1 0 [0]).symm.trans (by decide +kernel)

theorem row7_2 (b7 : Bad7) (b8 : Bad8) : Row 8 1 Eight.codes8 ((Seven.keep7[2]?).getD []) :=
  SmallCoverage.checked_row t7_2 b7 b8 checks7_2 exhaust7_2


private def t7_3c0 : Array Cell := #[⟨0,34359738367,words58 35 0x1abcdc809c5c9a20354720270b8684006a0809c947a00000d2c27251e7c006ae471c0ef5e6af37202701dd75abcdc809c0745c03579a42701d16c006af319c0745a6a8e9a0270b46640d513309c2d1980000d50670af65da8392f09c07456035070de701d155a5a46a41c0745402f37202701dd4c0bcdc809c0745200179a42701d1440002f319c07450028e9a0270b463c00513309c2d18e0000050670af63408392f09c0744c001070de701d12c05a46a41c0744a6af372027123e240d5e6909c48f880013720270ba91dabbd0e09c97786001abbc471ab2140d5d4141c6ac84011183dcd0c690c0d51d311c18b826a8998507062e05a821ee09c5f080⟩]

private theorem t7_3c0_ok : t7_3c0.toList.all (genericCheckCell (SmallCoverage.accepts Eight.codes8 8 1 ((Seven.keep7[3]?).getD []))) := by decide +kernel

private def t7_3 : Table := ⟨t7_3c0,#[1,0,0,0,0],1⟩

private theorem checks7_3 : t7_3.cells.toList.all (genericCheckCell (SmallCoverage.accepts Eight.codes8 8 1 ((Seven.keep7[3]?).getD []))) := t7_3c0_ok

private theorem exhaust7_3 : scan t7_3 1 0 [0] :=
  (scanStrict_eq 35 t7_3 1 0 [0]).symm.trans (by decide +kernel)

theorem row7_3 (b7 : Bad7) (b8 : Bad8) : Row 8 1 Eight.codes8 ((Seven.keep7[3]?).getD []) :=
  SmallCoverage.checked_row t7_3 b7 b8 checks7_3 exhaust7_3


private def t7_4c0 : Array Cell := #[⟨0,34359738367,words58 35 0x1abcdc809c93fa203547202724fe84006a0809c2b4a000005250705487c0d5e6e11c9349e627772027670e740001f071c1471c6aef4382701d16c0d5de271c0745a0000051e7051c640d512f09c07458001aa0de701d15c08a1ee09c2ab960000044470aaa5400034b09ccdf9400000034702bc4c00000071c07e12000ba54270b3944005de271c074500000039e701f83c05de7509c2ce4e0000a0de701d1340821ee09c1f78c00000404707ba2c005f0141c2cd4a0000002070208240c4ee909da0f880313bb8475f6e1c003e0849c04d0600048212709b51400030a09d11f840000a214701340c070a8851c26d4200154cc27447e0400451009c0df40⟩]

private theorem t7_4c0_ok : t7_4c0.toList.all (genericCheckCell (SmallCoverage.accepts Eight.codes8 8 1 ((Seven.keep7[4]?).getD []))) := by decide +kernel

private def t7_4 : Table := ⟨t7_4c0,#[1,0,0,0,0],1⟩

private theorem checks7_4 : t7_4.cells.toList.all (genericCheckCell (SmallCoverage.accepts Eight.codes8 8 1 ((Seven.keep7[4]?).getD []))) := t7_4c0_ok

private theorem exhaust7_4 : scan t7_4 1 0 [0] :=
  (scanStrict_eq 35 t7_4 1 0 [0]).symm.trans (by decide +kernel)

theorem row7_4 (b7 : Bad7) (b8 : Bad8) : Row 8 1 Eight.codes8 ((Seven.keep7[4]?).getD []) :=
  SmallCoverage.checked_row t7_4 b7 b8 checks7_4 exhaust7_4


private def t7_5c0 : Array Cell := #[⟨0,34359738367,words58 35 0x1abcdc809cd1da26af37202703bd840d5de809c0ef60001aba82717227c00035721cee89e03137202757aa740061e809d5ea9c0000c2827445a6c00626e11c1b25a6af372027335a640d51c809c0e958001abcc673a465c006a0809c0e9560357789c73a4655aba82941c592945f537202757aa4c0be9e809d5ea920017d2827445a440bea6e11c1b25002f372027335a3c0051c809c0e94e0000bcc673a463400020809c0e94c0017789c73a462c0ba82941c5928a001372027097d2400026909dc9288000004c6765321c003d0e09dc92860000789c765321400000a09c2ea4401d5a4d0d0c690c0d5e6e11c0e4826af3485070342040d5de249c0d080⟩]

private theorem t7_5c0_ok : t7_5c0.toList.all (genericCheckCell (SmallCoverage.accepts Eight.codes8 8 1 ((Seven.keep7[5]?).getD []))) := by decide +kernel

private def t7_5 : Table := ⟨t7_5c0,#[1,0,0,0,0],1⟩

private theorem checks7_5 : t7_5.cells.toList.all (genericCheckCell (SmallCoverage.accepts Eight.codes8 8 1 ((Seven.keep7[5]?).getD []))) := t7_5c0_ok

private theorem exhaust7_5 : scan t7_5 1 0 [0] :=
  (scanStrict_eq 35 t7_5 1 0 [0]).symm.trans (by decide +kernel)

theorem row7_5 (b7 : Bad7) (b8 : Bad8) : Row 8 1 Eight.codes8 ((Seven.keep7[5]?).getD []) :=
  SmallCoverage.checked_row t7_5 b7 b8 checks7_5 exhaust7_5


private def t7_6c0 : Array Cell := #[⟨0,34359738367,words58 35 0x1abcdc809d9c2a20354720274e9284006a0809d3a4a00000d2c277aba7c00001a29deae9e6277720274e92740c3ee809d3a49c001855c277aba6c000304b9deae9a55d49a0270aa2640aa69309ccda9800151d267336a5d1441ee09ccda96022283dc7336a5400547051c357546af37202764f64c0d5de809d93d92001aba82774324400035721dd0c906a8e9a027429e3c0d513309d5528e001aa0e67554a35a821ee09d5528c035013dc7554a2da5854941dd438a030fa2027429e2400615409d552880000c1287554a1c0c2a0e09d552860018241c7554a140c116941dd43846af37202700950c0d5e6e11c025425521a290738e60408896f49ce3980⟩]

private theorem t7_6c0_ok : t7_6c0.toList.all (genericCheckCell (SmallCoverage.accepts Eight.codes8 8 1 ((Seven.keep7[6]?).getD []))) := by decide +kernel

private def t7_6 : Table := ⟨t7_6c0,#[1,0,0,0,0],1⟩

private theorem checks7_6 : t7_6.cells.toList.all (genericCheckCell (SmallCoverage.accepts Eight.codes8 8 1 ((Seven.keep7[6]?).getD []))) := t7_6c0_ok

private theorem exhaust7_6 : scan t7_6 1 0 [0] :=
  (scanStrict_eq 35 t7_6 1 0 [0]).symm.trans (by decide +kernel)

theorem row7_6 (b7 : Bad7) (b8 : Bad8) : Row 8 1 Eight.codes8 ((Seven.keep7[6]?).getD []) :=
  SmallCoverage.checked_row t7_6 b7 b8 checks7_6 exhaust7_6


private def t7_7c0 : Array Cell := #[⟨0,34359738367,words58 35 0x1abcdc809c3916203579b90d0e4584006a0809e308a00000d2c278c227c0d404f71c3875e0000002e70510740d5de809e2d49c001aba8278b526c00035721e21a9a6a8e9a02786fa640d513309e1be980000d506782665c00216f49c14a16001a809c7894e540d2c2941e2539400000000701f44c0069e849c0e7120000d2927039c4400001721d9f8900000d3d2703303c00690f49c0cc0e0000050674e823400034f49c0e80c02080bd270c952c002c2f49c3254a00007c1c701302400296941c04c08001abcc672d0e1c00216f49c050060357789c72d7e15aba82941cb5f84000083947013c0c006a1311c79182034b985071e46040d414249c79c80⟩]

private theorem t7_7c0_ok : t7_7c0.toList.all (genericCheckCell (SmallCoverage.accepts Eight.codes8 8 1 ((Seven.keep7[7]?).getD []))) := by decide +kernel

private def t7_7 : Table := ⟨t7_7c0,#[1,0,0,0,0],1⟩

private theorem checks7_7 : t7_7.cells.toList.all (genericCheckCell (SmallCoverage.accepts Eight.codes8 8 1 ((Seven.keep7[7]?).getD []))) := t7_7c0_ok

private theorem exhaust7_7 : scan t7_7 1 0 [0] :=
  (scanStrict_eq 35 t7_7 1 0 [0]).symm.trans (by decide +kernel)

theorem row7_7 (b7 : Bad7) (b8 : Bad8) : Row 8 1 Eight.codes8 ((Seven.keep7[7]?).getD []) :=
  SmallCoverage.checked_row t7_7 b7 b8 checks7_7 exhaust7_7


private def t7_8c0 : Array Cell := #[⟨0,34359738367,words58 35 0x1abcdc809e2b4a2035472027874a84006a0809e309a000000292705487c0d404f71c3875e000004e87051c740d5de809e2d59c03579a42788f26c006af319c37c5a0000751e7051c64006a8909e194980000d5067826a5c006a0809e1f2960000d404787be55abcd2141dfc59400000000701f84c00001a71c0af120000069270398440002f319d9f2900000001e701f83c00028909d6d48e0000050674e863400034f49c0e60c0000040477bda2c002c2f49c3254a000003a0702082400027441c04d08001abcc672d121c0d5de809c79b86001abbc471e6215abcd2141c44b84000ea214701340c0d51d311c77b8203579a427005904006a0809c33880⟩]

private theorem t7_8c0_ok : t7_8c0.toList.all (genericCheckCell (SmallCoverage.accepts Eight.codes8 8 1 ((Seven.keep7[8]?).getD []))) := by decide +kernel

private def t7_8 : Table := ⟨t7_8c0,#[1,0,0,0,0],1⟩

private theorem checks7_8 : t7_8.cells.toList.all (genericCheckCell (SmallCoverage.accepts Eight.codes8 8 1 ((Seven.keep7[8]?).getD []))) := t7_8c0_ok

private theorem exhaust7_8 : scan t7_8 1 0 [0] :=
  (scanStrict_eq 35 t7_8 1 0 [0]).symm.trans (by decide +kernel)

theorem row7_8 (b7 : Bad7) (b8 : Bad8) : Row 8 1 Eight.codes8 ((Seven.keep7[8]?).getD []) :=
  SmallCoverage.checked_row t7_8 b7 b8 checks7_8 exhaust7_8


private def t7_9c0 : Array Cell := #[⟨0,34359738367,words58 35 0x1abcdc809e2eda20354720278bb684006a0809c376600000d2c270dd97c00001a29c3765e6277720278162740061e249c38c5c030a409270e316c00608849c38c5a02ae489470e31640055c251c38c5802a3721470e315d89bd3009c35756031378e070d5d5589a86b41c357546af37202779624c0d5de809de3092001aba82778c24400035721de30906a8e9a02778c23c0d513309de308e001aa0e6778c2351441ee09c29f4c022283dc70a7d2cc0ad4941c29f4a030fa202775ca2400615409dd72880000c128775ca1c0c2a0e09dde3860018241c7778e140c116941dde38455c8a3c27778e0c0ab85479dde3825521a2907778e0408896f49dd6980⟩]

private theorem t7_9c0_ok : t7_9c0.toList.all (genericCheckCell (SmallCoverage.accepts Eight.codes8 8 1 ((Seven.keep7[9]?).getD []))) := by decide +kernel

private def t7_9 : Table := ⟨t7_9c0,#[1,0,0,0,0],1⟩

private theorem checks7_9 : t7_9.cells.toList.all (genericCheckCell (SmallCoverage.accepts Eight.codes8 8 1 ((Seven.keep7[9]?).getD []))) := t7_9c0_ok

private theorem exhaust7_9 : scan t7_9 1 0 [0] :=
  (scanStrict_eq 35 t7_9 1 0 [0]).symm.trans (by decide +kernel)

theorem row7_9 (b7 : Bad7) (b8 : Bad8) : Row 8 1 Eight.codes8 ((Seven.keep7[9]?).getD []) :=
  SmallCoverage.checked_row t7_9 b7 b8 checks7_9 exhaust7_9


private def t7_10c0 : Array Cell := #[⟨0,34359738367,words58 35 0x1abcdc809e2f1a20354720278bc684006a0809e125a000005250705487c00054941c1521e627772027847e74003e0e09c1471c03137202789b26c00626e11e26c9a0000a3c27051c640055c809e26c980000ab84789b25c00022809e11d96000004447847655a8202f49c3575400000682702bc4c00000e09c07e120000d250703984400682941c0e610000073c2701f83c00692a41c0e60e03491a907039834006a0809d88c8c0000d404762322dabcdc809cf3c8a00000402702082589ddc809d88a880313bb847622a1c003e0849c04d06014f589270134140c4dc809cf2f840000a214701340c00228251c04d020015720273cbe0400022809cf2180⟩]

private theorem t7_10c0_ok : t7_10c0.toList.all (genericCheckCell (SmallCoverage.accepts Eight.codes8 8 1 ((Seven.keep7[10]?).getD []))) := by decide +kernel

private def t7_10 : Table := ⟨t7_10c0,#[1,0,0,0,0],1⟩

private theorem checks7_10 : t7_10.cells.toList.all (genericCheckCell (SmallCoverage.accepts Eight.codes8 8 1 ((Seven.keep7[10]?).getD []))) := t7_10c0_ok

private theorem exhaust7_10 : scan t7_10 1 0 [0] :=
  (scanStrict_eq 35 t7_10 1 0 [0]).symm.trans (by decide +kernel)

theorem row7_10 (b7 : Bad7) (b8 : Bad8) : Row 8 1 Eight.codes8 ((Seven.keep7[10]?).getD []) :=
  SmallCoverage.checked_row t7_10 b7 b8 checks7_10 exhaust7_10


private def t7_11c0 : Array Cell := #[⟨0,34359738367,words58 35 0x1abcdc809e30aa203579b8478bea840d5de809e2b2a000000250705447c00035721e28c9e00189b8478aaa7400001771c1511c00185382789d66c00001821e2a39a6af372027840e640d5e6909e10798001abcc6783f25c0002e849c116160000c3c470d91540d5d4141c3645400179a4270d454c000000c1c0f8120000ba8270d454400000471c35150000006a6702943c00035341c0cf0e02f3485070cd93400034941c0bb0c0017789c766f62c005d4141c3354a0000c4e87033c2400627441c0a50800009b8470cd91c00031771c0bb06000003c470cd51400608941d4c38400000028700880c0d5e6e11c16a82035798d0705ae040d5de249c15f80⟩]

private theorem t7_11c0_ok : t7_11c0.toList.all (genericCheckCell (SmallCoverage.accepts Eight.codes8 8 1 ((Seven.keep7[11]?).getD []))) := by decide +kernel

private def t7_11 : Table := ⟨t7_11c0,#[1,0,0,0,0],1⟩

private theorem checks7_11 : t7_11.cells.toList.all (genericCheckCell (SmallCoverage.accepts Eight.codes8 8 1 ((Seven.keep7[11]?).getD []))) := t7_11c0_ok

private theorem exhaust7_11 : scan t7_11 1 0 [0] :=
  (scanStrict_eq 35 t7_11 1 0 [0]).symm.trans (by decide +kernel)

theorem row7_11 (b7 : Bad7) (b8 : Bad8) : Row 8 1 Eight.codes8 ((Seven.keep7[11]?).getD []) :=
  SmallCoverage.checked_row t7_11 b7 b8 checks7_11 exhaust7_11


end ThreeProblems.FCExact.Eight.S8
