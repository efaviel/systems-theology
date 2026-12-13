import FCDesign.RobustKernel
import FCStructure.RobustScore

/-! A signed transfer certificate for one robust triple family. -/
namespace FCDesign.Score04
open ThreeProblems ThreeProblems.FCBulk ThreeProblems.FCDual ThreeProblems.FCDual.Residual
open FCPositive
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
set_option maxRecDepth 100000
set_option maxHeartbeats 0

abbrev generators : List ℕ := [0x7,0xd,0x19,0x23]
abbrev weights : List ℕ := [0xc,0x8,0x8,0x8,0x4,0x4]
private def codeData : Array ℕ := #[0x543210,0x451230]
private def tableData : Array ℕ := #[0xffef7cefae78df6d74cf2c70beeb6caeaa689e69648e28607de75c6da6585d65544d24503ce34c2ca2481c61440c2040,0xffedf6efacf2f7cd74e78c707de5d66da4d275c554658450bee9e6aea8e2b6c964a688603ce1c62ca0c234c144248040]
private def group := List.range 2
private def code (i : ℕ) := codeData[i]?.getD 0
private def table (i : ℕ) := tableData[i]?.getD 0
private abbrev m := signedTableMachine 6 generators table
private def raw (i : ℕ) : ℤ :=
  Int.ofNat ((0xa146846842c06843002c000084c4c04c01004801000c000084c4804c00c04c01001000006842c03000002c0000000000 >>> (6*i)) % 64) - Int.ofNat ((0xb00000c00b11a00000400401300301301232100000300401200401301332100000b00c11a00b11a11a528 >>> (6*i)) % 64)

private def c0 : Decisions := ⟨0x0, 0x0⟩
private def g0 : List ℕ := [0x0,0x1]
private def b0 : Balance := ⟨0x280000000014000000001a0000000004000000001a0000000004000000000afffffffff5000000001a0000000004000000000bfffffffff4000000000afffffffff4fffffffffbffffffffe60000000021000000000c0000000012fffffffffc0000000012fffffffffc0000000003ffffffffed0000000011fffffffffd0000000003ffffffffed0000000002ffffffffedfffffffff3ffffffffdf0000000021000000000c0000000011fffffffffd0000000012fffffffffc0000000002ffffffffee0000000012fffffffffc0000000003ffffffffed0000000003ffffffffecfffffffff3ffffffffdf000000001a0000000004000000000afffffffff5000000000bfffffffff3fffffffffbffffffffe6000000000afffffffff4fffffffffbffffffffe5fffffffffbffffffffe5ffffffffebffffffffd8, 944⟩
private def piece0 : Piece m := (.update (words 19 19 0x6198c6471061dd783f691960a46f9c37948ce0099b450f6928d7103a250d5c40edd88d93868e607d0b1a01e1c0) (.split 20 (.update (words 18 22 0x41486a1c4214e08531214a8852208de50670199b4836720758a1d42a35de3578190583477079243545a342c1d01a3006640) (.split 2 (.update (words 18 22 0x254c841e358719a5288233c80ac202248091802f080b820230a1c4194e108e211968e66d08da261d25876e0347e19082640) (.split 8 (.update (words 18 18 0x1c8c8720c242308221207aca0a440898c8c720205020361428635c11968a36849922e8c811908e1c0) (.split 32 (.update (words 19 6 0x4a990880510a22207b440ea42360) (.leaf ())) (.update (words 18 7 0x3bb602658092322141481eb2074488c8) (.leaf ())))) (.update (words 19 28 0x2371016b204d2409948225901d4c84859041c2086c82a3a0228d188ca28138394304321841c10c3cc20d844282868cf143da207442320863470c3c908d8031aa0e640) (.leaf ())))) (.update (words 19 19 0x265084a61112c22ea181541933290836c0d19218d708285041c110a0a687b560ea101d11c6ae1190450f242360) (.split 8 (.update (words 18 27 0x3f824ee08f5382d418b5042080c82211889868c7394c9e236208c882060992461eb39920850a41488865a399b66368407b481d420d5e68c83230041c0) (.leaf ())) (.update (words 17 20 0x1f4426e20b4905a4249c124b0aea64552210e3399e1d19e61e641b0a190c5192a1c4647138de5c68f0640) (.split 40 (.update (words 18 9 0x21f881fa210a067a3a0850a219688368207b481db) (.leaf ())) (.update (words 18 12 0x87ea07ea846e217ac82541888ca2146881c62233c81d420d5c8347) (.leaf ())))))))) (.update (words 18 27 0x3fa41ee50995435e5061e31071828f058d32464d7a31d81ca7874b46423992061eb0992668c82196983611a324635c1070588e2587b501d15876d01c0) (.split 16 (.update (words 18 25 0x3da417590d79424e5192d42d0e1743221014e34161940840321948842c1909b4404210a841c1099b541ed2a35de357d0d8148d0d8740c1c0) (.split 40 (.update (words 18 16 0x7fe915d54268e05438250c4f4304a8188a0122859265039982e36828705466d207b481d0) (.leaf ())) (.update (words 18 16 0x9fea15d642ee909b9416d509a54319e0867120759264120d9d21c62231d4379399c0e360) (.leaf ())))) (.update (words 18 43 0x25fa40fe809f2027a809da0675811ba00ee503b5426950d7901d740955025340939064b4061e320735e64f487196678287cc88ea5a3c888f11879868c020db086431990261c438d1083452075a464150d9c88c72074881eb98da16379399c16347) (.leaf ()))))))
private theorem ok0 : m.accept piece0.full c0 g0 b0 = true :=
  Piece.sound _ (by decide +kernel)

abbrev signed := FCStructure.RobustLift.signedCost (maskFamily 6 generators)
  (fun i : Fin 6 => (pointWeight weights i.val : ℤ)) 1

theorem certified : ∀ B, StableTest (maskFamily 6 generators) B → 0 ≤ ∑ s ∈ B, signed s :=
  RobustKernel.checked (w := weights) (codes := code) (tables := table) (group := group)
    (seed := b0) signed raw (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ok0

end FCDesign.Score04
