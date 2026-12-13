import FCDesign.RobustKernel
import FCStructure.RobustScore

/-! A signed transfer certificate for one robust triple family. -/
namespace FCDesign.Score25
open ThreeProblems ThreeProblems.FCBulk ThreeProblems.FCDual ThreeProblems.FCDual.Residual
open FCPositive
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
set_option maxRecDepth 100000
set_option maxHeartbeats 0

abbrev generators : List ℕ := [0x7,0x19,0x2c,0x32]
abbrev weights : List ℕ := [0x1,0x1,0x1,0x1,0x1,0x1]
private def codeData : Array ℕ := #[0x543210,0x534120,0x521430,0x512340,0x345201,0x435102,0x215304,0x125403,0x354021,0x453012,0x251034,0x152043,0x320451,0x230154,0x410352,0x140253,0x302541,0x203514,0x401532,0x104523,0x23415,0x32145,0x41235,0x14325]
private def tableData : Array ℕ := #[0xffef7cefae78df6d74cf2c70beeb6caeaa689e69648e28607de75c6da6585d65544d24503ce34c2ca2481c61440c2040,0xffeefaf7ce78beeaeab6ca68df6cf2d74c709e68e29648607de6da75c6583ce2ca34c2485d64d25544501c60c2144040,0xffedf6bee9e6f7cd74b6c964efacf2aea8e2e78c70a688607de5d63ce1c675c55434c1446da4d22ca0c2658450248040,0xffebeedf69e6efaaeacf28e2f7cb6cd74964e78a68c708607de3ce5d61c66da2ca4d20c275c34c554144658248450040,0xffdfbcef9eb87dd79c6d9698bedbacae9aa83cd38c2c9288df5db4cf1cb05d55944d14909e59a48e18a01c51840c1080,0xffdef9fbceb8bedae9bacaa87dd6d979c6983cd2c938c288df5cf1db4cb09e58e19a48a05d54d15944901c50c1184080,0xffdbed7dd3cdef9ae96d92c9fbcbac79c38ceb8aa8698288df59e55d51c5cf18e14d10c1db49a4594184cb08a0490080,0xffd7ddbed3cdfbc79cbac38cef96d9ae92c9eb8698aa8288df55d59e51c5db45949a4184cf14d18e10c1cb04908a0080,0xffbfbaf79f387db79a759718df3db2d71d305d3592551510bebbaab69b283cb38a3493089e39a29619201c3182141100,0xffbf79fbaf38df3d71db2d307db75979a7185d3551592510bebb69baab289e39619a29203cb34938a3081c3141182100,0xffbdf37db5d3f79d71759551fbadb279a592f38d30718510beb9e33cb1c3b69961349141baa9a238a182b28920308100,0xffb7dbdf35d3fba79adb2592f79759d71551f38718d30510beb3cb9e31c3baa38a9a2182b69349961141b28308920100,0xff7fb6be7ba67d77963c7386ef3eb2ae3aa26d36922c3282f75f34b65b24755714345304e71e30a61a20651610241200,0xff7ef37d76d3be7ae33c72c3fb6eb2796692ba6aa2386282f75e71755651b65a61345241f34e30714610b24a20304200,0xff7be7fb6ba6ef3ae3eb2aa27d73c77963866d32c3692282f75b65f34b24e71a61e30a20755345714304651241610200,0xff77d7ef36d3fb6796eb2692be73c7ae32c3ba6386aa2282f75755e71651f34714e30610b65345a61241b24304a20200,0xfeffaede7da67cf78e5c7586f6df2cd65d2474d70c545504eebeaace3ca26cb68a4c3482e69e28c61c20649608441400,0xfeff6d7cf74dde7d655c7545faef2c78e70cda6d24586504eebe696cb649ce3c614c3441eaae2868a608ca2c20482400,0xfefde7faeda6f6dd65f2cd247cf5c778e58674d54570c504eebce3eaaca2e69c61e28c206cb4c368a482649441608400,0xfef7cff6d74dfae78ef2c70cde75c7d65545da6586d24504eeb6cbe69649eaa68ae28608ce34c3c61441ca2482c20400,0xfdff5dbcfb4ddd7d559c7945edbe59acba49cd3c518c3841f9ef1cb8eb0cd96d14986904e9ae18a8aa08c92c10882800,0xfdfedbdd7cd3bcfacb9c78c3f5de59d55c51b4da49945841f9ee9ad96c92b8ea8a986882f1ce18d14c10b0ca08904800,0xfdfdd7edbcd3f5dd55e59c51bcf9c7acb8c3b4d945a49841f9ed96e9ac92f1cd14e18c10b8e986a8a882b0c904a08800,0xfdfbcff5db4dedbacbe59a49dd79c7d55945cd38c3c51841f9eb8ef1cb0ce9aa8ae18a08d96986d14904c92882c10800]
private def group := List.range 24
private def code (i : ℕ) := codeData[i]?.getD 0
private def table (i : ℕ) := tableData[i]?.getD 0
private abbrev m := signedTableMachine 6 generators table
private def raw (i : ℕ) : ℤ :=
  Int.ofNat ((0xa995984094805000a440404044000000 >>> (2*i)) % 4) - Int.ofNat ((0x110101011a000502160126566a >>> (2*i)) % 4)

private def c0 : Decisions := ⟨0x0, 0x0⟩
private def g0 : List ℕ := [0x0,0x1,0x2,0x3,0x4,0x5,0x6,0x7,0x8,0x9,0xa,0xb,0xc,0xd,0xe,0xf,0x10,0x11,0x12,0x13,0x14,0x15,0x16,0x17]
private def b0 : Balance := ⟨0x2000000000200000000020000000001000000000200000000010000000001000000000100000000020000000001000000000200000000000000000000fffffffffeffffffffffffffffffff000000000200000000010000000000ffffffffff0000000001ffffffffffffffffffffffffffffff00000000010000000000fffffffffffffffffffefffffffffffffffffffefffffffffdfffffffffe00000000020000000002000000000100000000000000000000fffffffffffffffffffeffffffffff0000000000fffffffffffffffffffffffffffffe0000000000fffffffffefffffffffefffffffffe000000000100000000000000000000fffffffffefffffffffffffffffffdfffffffffefffffffffdfffffffffefffffffffefffffffffefffffffffdfffffffffefffffffffdfffffffffdfffffffffe, 72⟩
private def piece0 : Piece m := (.update (words 15 16 0x43a32c7d327ab19995cac19322ac9b4c86b21d583c1c043e487b10eca647) (.split 10 (.update (words 15 10 0x2150c29456149929324ac9b591087215812642) (.split 1 (.update (words 14 7 0x204c872a05299821e0b206b01) (.split 4 (.update (words 14 6 0x84c6070848ab1db212644) (.split 16 (.update (words 14 7 0x3298909606490a2657ac421d0) (.leaf ())) (.update (words 14 7 0x3e10f5432a8ca92b18872a64f) (.leaf ())))) (.update (words 14 12 0xf843d50f513984cac32a2ace6668b292b18872a64f) (.leaf ())))) (.update (words 14 17 0x3e20f583d50f343b44e6134c1cd06b3999c2668b2921e2ac621d28732657) (.leaf ())))) (.update (words 14 6 0xf8866708792b22ac76657) (.split 1 (.update (words 15 22 0x2eb0bae175a8e652bc52052597281310e4a6584cd101810e82b105908991164421c856049909640ab01) (.leaf ())) (.update (words 15 21 0x3da1bac0f351dca3b5075a0eb29cc557886e88db11ae134c26782cd056542b184c9287313292c9b) (.leaf ()))))))
private theorem ok0 : m.accept piece0.full c0 g0 b0 = true :=
  Piece.sound _ (by decide +kernel)

abbrev signed := FCStructure.RobustLift.signedCost (maskFamily 6 generators)
  (fun i : Fin 6 => (pointWeight weights i.val : ℤ)) 1

theorem certified : ∀ B, StableTest (maskFamily 6 generators) B → 0 ≤ ∑ s ∈ B, signed s :=
  RobustKernel.checked (w := weights) (codes := code) (tables := table) (group := group)
    (seed := b0) signed raw (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ok0

end FCDesign.Score25
