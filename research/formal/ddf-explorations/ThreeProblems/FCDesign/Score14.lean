import FCDesign.RobustKernel
import FCStructure.RobustScore

/-! A signed transfer certificate for one robust triple family. -/
namespace FCDesign.Score14
open ThreeProblems ThreeProblems.FCBulk ThreeProblems.FCDual ThreeProblems.FCDual.Residual
open FCPositive
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
set_option maxRecDepth 100000
set_option maxHeartbeats 0

abbrev generators : List ℕ := [0x7,0xb,0x13,0x2c]
abbrev weights : List ℕ := [0x10,0x10,0x10,0x10,0x4,0x8]
private def codeData : Array ℕ := #[0x543210,0x542310,0x543201,0x542301]
private def tableData : Array ℕ := #[0xffef7cefae78df6d74cf2c70beeb6caeaa689e69648e28607de75c6da6585d65544d24503ce34c2ca2481c61440c2040,0xffef7cdf6d74efae78cf2c70beeb6c9e6964aeaa688e28607de75c5d65546da6584d24503ce34c1c61442ca2480c2040,0xffdfbcef9eb8df5db4cf1cb0bedbacae9aa89e59a48e18a07dd79c6d96985d55944d14903cd38c2c92881c51840c1080,0xffdfbcdf5db4ef9eb8cf1cb0bedbac9e59a4ae9aa88e18a07dd79c5d55946d96984d14903cd38c1c51842c92880c1080]
private def group := List.range 4
private def code (i : ℕ) := codeData[i]?.getD 0
private def table (i : ℕ) := tableData[i]?.getD 0
private abbrev m := signedTableMachine 6 generators table
private def raw (i : ℕ) : ℤ :=
  Int.ofNat ((0x90ad58b543060054306001600000828d1844610200461020008000007270e003400000340000000000006450a00260000026000000000000 >>> (7*i)) % 128) - Int.ofNat ((0x1300000130050a320000000000001a000001a0070e39000000400102230010223088d1c1000000b003062a003062a16ad5c8 >>> (7*i)) % 128)

private def c0 : Decisions := ⟨0x0, 0x0⟩
private def g0 : List ℕ := [0x0,0x1,0x2,0x3]
private def b0 : Balance := ⟨0x48000000002b000000002b000000000b000000002a000000000c000000000bffffffffed000000002a000000000c000000000bffffffffed000000000affffffffebffffffffebffffffffce0000000041000000002300000000230000000004000000002300000000040000000003ffffffffe6000000002300000000040000000003ffffffffe60000000003ffffffffe3ffffffffe3ffffffffc70000000039000000001c000000001bfffffffffc0000000019fffffffffbfffffffffbffffffffdd0000000019fffffffffbfffffffffbffffffffdcfffffffffbffffffffdcffffffffdcffffffffbf000000003200000000140000000013fffffffff50000000012fffffffff3fffffffff3ffffffffd60000000012fffffffff3fffffffff3ffffffffd5fffffffff4ffffffffd4ffffffffd4ffffffffb8, 1668⟩
private def piece0 : Piece m := (.update (words 20 21 0x82f3164f0181cb204cf0e1c324b30142e8121db1a2d7901fc08b0618b05541ec622c70e1f408b15081d346b1108b001e2c05a1c0) (.split 4 (.update (words 19 24 0x203882046845990811911662204884090a01e430264604c4c08518109305907933c3174204eb4c9cf52c109163981f41162d187504160081c0) (.split 1 (.update (words 19 18 0x48988507008582a132d802e1807820098404204034081cb405902133cf275844e7303da40704d170c6b01) (.split 2 (.update (words 19 25 0x9132160e02c190f04e080a820118382e0f160c61183c99638bcc4031101c61038648b88b0f1044e72c3dc087088163964e1685c0d0782358954b02) (.split 16 (.update (words 20 13 0x7130170700a42a1240e0a0a81208c061c40c2c10c1080a1e4062c70a2e082b10) (.leaf ())) (.update (words 19 9 0x67f1017d204de405832061cc1859072cc051740a1e0) (.leaf ())))) (.update (words 20 16 0x37821138215130062e728b22021c4141cc044f0141e40c2c8122e810b06101ec10b04122e182b10) (.split 18 (.update (words 19 20 0x17d041ee084d412d7821226409230725c021c43c5b0a046071798e4f0100c42070c2273822c7089c2b0b8230f046b12) (.leaf ())) (.update (words 16 4 0x7130e2f821cc8b32) (.split 32 (.update (words 19 9 0x9e920e2601a00c3591061c4089ce113856170461e0) (.split 24 (.update (words 18 10 0xffe48fe8226a0af7820c4c026220a00c21c478b628118) (.leaf ())) (.update (words 18 12 0xffe609e9827a489a92bde4a970275b0830700818822c10932c21c3) (.leaf ())))) (.update (words 18 16 0xffe819ea01ee817ae05eb489a92a674979c2bde0841f310784806278b628118213c081c3) (.leaf ())))))))) (.update (words 19 20 0x56f0435d0489c0913412626008bcc52782eb215d644bac2090e2081dc4c5f058730a0f21a2e82160cb87b2358974b10) (.split 24 (.update (words 19 12 0xef0295d0418980f10804c4409884431908631085e6113c2316c0eb10) (.split 32 (.update (words 19 10 0x7f410fe421350426908489808803103882139d9170401e0) (.leaf ())) (.update (words 18 11 0xfea03f9833ae026a809a605678259c22630881f3213c081c3) (.leaf ())))) (.update (words 19 23 0x67a60cf2c09a98134b01e3601c61077824ae84adb044899091311c5a6393407265822e1045c438b2040e18eb30089d62139d9170401e0) (.leaf ())))))) (.update (words 20 17 0x102f3181f32a4f0082ca18b282cb24062c90a1ed161ee101c60e2f8081c32c2e0461e038b1282b1008b00) (.split 1 (.update (words 19 30 0x149c213344120e4841c4402e08064100d020188c03c180742c09840b2880f0a61c104384387b4f0f1064e18d60352c091170922e2203969933d7275ae4e74058e22c58758908b00) (.split 20 (.update (words 19 15 0x67a204d44099885af1015e10bba212509245822146845990851911662614ca316c461d4) (.leaf ())) (.update (words 18 18 0x67a619d9826a6099981de63379455d51d748e5b20f6c4357121072241c7a4c722c648b1a48b27a1c1) (.leaf ())))) (.update (words 19 44 0x33d1067920cec40dd481ba8836e104d4209a4413308265104c62157844af04cdd083ba0a93815268232c3c7269082da103ac7acc810f58a4f22c5e6a13c5c591161f37164242c28b0e6081dc1163222c909164982f88c5b020ba040ed962d7303e91875070e9881c0) (.leaf ()))))))
private theorem ok0 : m.accept piece0.full c0 g0 b0 = true :=
  Piece.sound _ (by decide +kernel)

abbrev signed := FCStructure.RobustLift.signedCost (maskFamily 6 generators)
  (fun i : Fin 6 => (pointWeight weights i.val : ℤ)) 1

theorem certified : ∀ B, StableTest (maskFamily 6 generators) B → 0 ≤ ∑ s ∈ B, signed s :=
  RobustKernel.checked (w := weights) (codes := code) (tables := table) (group := group)
    (seed := b0) signed raw (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ok0

end FCDesign.Score14
