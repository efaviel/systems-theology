import FCDesign.RobustKernel
import FCStructure.RobustScore

/-! A signed transfer certificate for one robust triple family. -/
namespace FCDesign.Score27
open ThreeProblems ThreeProblems.FCBulk ThreeProblems.FCDual ThreeProblems.FCDual.Residual
open FCPositive
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
set_option maxRecDepth 100000
set_option maxHeartbeats 0

abbrev generators : List ℕ := [0x7,0xb,0x34,0x38]
abbrev weights : List ℕ := [0x4,0x4,0x5,0x5,0x4,0x4]
private def codeData : Array ℕ := #[0x543210,0x453210,0x542310,0x452310,0x543201,0x453201,0x542301,0x452301,0x103254,0x103245,0x102354,0x102345,0x13254,0x13245,0x12354,0x12345]
private def tableData : Array ℕ := #[0xffef7cefae78df6d74cf2c70beeb6caeaa689e69648e28607de75c6da6585d65544d24503ce34c2ca2481c61440c2040,0xffef7cefae78df6d74cf2c707de75c6da6585d65544d2450beeb6caeaa689e69648e28603ce34c2ca2481c61440c2040,0xffef7cdf6d74efae78cf2c70beeb6c9e6964aeaa688e28607de75c5d65546da6584d24503ce34c1c61442ca2480c2040,0xffef7cdf6d74efae78cf2c707de75c5d65546da6584d2450beeb6c9e6964aeaa688e28603ce34c1c61442ca2480c2040,0xffdfbcef9eb8df5db4cf1cb0bedbacae9aa89e59a48e18a07dd79c6d96985d55944d14903cd38c2c92881c51840c1080,0xffdfbcef9eb8df5db4cf1cb07dd79c6d96985d55944d1490bedbacae9aa89e59a48e18a03cd38c2c92881c51840c1080,0xffdfbcdf5db4ef9eb8cf1cb0bedbac9e59a4ae9aa88e18a07dd79c5d55946d96984d14903cd38c1c51842c92880c1080,0xffdfbcdf5db4ef9eb8cf1cb07dd79c5d55946d96984d1490bedbac9e59a4ae9aa88e18a03cd38c1c51842c92880c1080,0xfef7cfeeb6cbde75c7ce34c3fae78eeaa68ada6586ca2482f6d74de69649d65545c61441f2c70ce28608d24504c20400,0xfef7cfeeb6cbde75c7ce34c3f6d74de69649d65545c61441fae78eeaa68ada6586ca2482f2c70ce28608d24504c20400,0xfef7cfde75c7eeb6cbce34c3fae78eda6586eaa68aca2482f6d74dd65545e69649c61441f2c70cd24504e28608c20400,0xfef7cfde75c7eeb6cbce34c3f6d74dd65545e69649c61441fae78eda6586eaa68aca2482f2c70cd24504e28608c20400,0xfdfbcfedbacbdd79c7cd38c3f9eb8ee9aa8ad96986c92882f5db4de59a49d55945c51841f1cb0ce18a08d14904c10800,0xfdfbcfedbacbdd79c7cd38c3f5db4de59a49d55945c51841f9eb8ee9aa8ad96986c92882f1cb0ce18a08d14904c10800,0xfdfbcfdd79c7edbacbcd38c3f9eb8ed96986e9aa8ac92882f5db4dd55945e59a49c51841f1cb0cd14904e18a08c10800,0xfdfbcfdd79c7edbacbcd38c3f5db4dd55945e59a49c51841f9eb8ed96986e9aa8ac92882f1cb0cd14904e18a08c10800]
private def group := List.range 16
private def code (i : ℕ) := codeData[i]?.getD 0
private def table (i : ℕ) := tableData[i]?.getD 0
private abbrev m := signedTableMachine 6 generators table
private def raw (i : ℕ) : ℤ :=
  Int.ofNat ((0xb420871ce071ce030000829423800038000000008294238000380000000040840000000000000000 >>> (5*i)) % 32) - Int.ofNat ((0x84800000000070000712950000000000700007129500000601cee01cee44216 >>> (5*i)) % 32)

private def c0 : Decisions := ⟨0x0, 0x0⟩
private def g0 : List ℕ := [0x0,0x1,0x2,0x3,0x4,0x5,0x6,0x7,0x8,0x9,0xa,0xb,0xc,0xd,0xe,0xf]
private def b0 : Balance := ⟨0x16000000001000000000100000000008000000000e000000000700000000070000000000000000000e0000000007000000000700000000000000000005fffffffffdfffffffffdfffffffff80000000010000000000a000000000a00000000020000000006fffffffffffffffffffffffffffff90000000006fffffffffffffffffffffffffffff8fffffffffdfffffffff5fffffffff5fffffffff00000000010000000000a000000000a00000000020000000006fffffffffffffffffffffffffffff90000000006fffffffffffffffffffffffffffff8fffffffffdfffffffff5fffffffff5fffffffff0000000000800000000020000000001fffffffff9fffffffffffffffffff8fffffffff8fffffffff1fffffffffffffffffff8fffffffff8fffffffff1fffffffff7ffffffffefffffffffefffffffffea, 480⟩
private def piece0 : Piece m := (.update (words 18 26 0x6072cc1c4b343cc1e180b9c61d180b5ced3a3b4e52e364b8d50e34134104e0b30b01cd0760b1d81c038b8121e038b4121d03b808ed023b804ed01) (.split 5 (.update (words 16 5 0xe168e1582d06ed0542c1) (.split 18 (.update (words 16 9 0xc48cc1c541c34d1281d282c342c2c2c781c0) (.split 8 (.update (words 17 18 0xa2e44486210318894c2c88216224a18854c2a84224210a1052305908d1270e8bb829dc138e0b) (.split 34 (.update (words 17 15 0x145c0a2a6c88c6102334c0911c4d22245610818844884a122519070c9a6301e2) (.leaf ())) (.update (words 16 7 0x5ba244b141e441e14d064d05cd04) (.split 48 (.update (words 17 7 0x46e8a22e041e326019304c838a41e1) (.leaf ())) (.update (words 17 7 0x46ec133c4916228a991284894641c3) (.leaf ())))))) (.update (words 17 19 0xec20ae10338827089075105f08e30271590b8885a6ce1b4169134c5094244a380f11070d9a0cad04) (.split 10 (.update (words 16 14 0x7b887b483b0877485172917022842d14e2a482944149a1d1ee0aae09) (.leaf ())) (.update (words 16 9 0xfb8a9788338894b034a49164ae124e322d04) (.split 9 (.update (words 16 9 0x7b883b483b085154426462544149a1d1ae09) (.leaf ())) (.update (words 16 8 0x7b897b493b09774853485164ae11a1d4) (.leaf ())))))))) (.update (words 16 14 0x9ba24d3241e441e341d441d3ee0aee094d3181e1e1d18d06cd048e0b) (.split 8 (.update (words 17 15 0x25e48a4604206311298590c42a61542112108518399c2c820a44382d03804d02) (.split 3 (.update (words 16 5 0xdba2d792c0f081c382c3) (.leaf ())) (.update (words 16 8 0xdce2db92d78352c35230917081c542c8) (.leaf ())))) (.update (words 17 17 0xdce26dc91ed496f10774829c41c590e2a8c1c5817c438c0858481c3268320b0d058042c7) (.split 12 (.update (words 16 6 0x3792978843244314414c81cc) (.leaf ())) (.update (words 16 9 0x3b123b0cb78c570853485164515481c582c7) (.leaf ())))))))) (.update (words 17 34 0x1b7489b983dac3ed50b614b78a5bc495d25ee8c37452b8294e14a68a42f826909078c9a2241d327191b888da4481d240f13344b8590c1cc26989078543a2cd04a705a07009c044d01) (.split 3 (.update (words 16 6 0xfe683d64c0f04e3081c382c3) (.leaf ())) (.update (words 16 8 0xfe703e303e283d68bce83ce492c391c3) (.leaf ()))))))
private theorem ok0 : m.accept piece0.full c0 g0 b0 = true :=
  Piece.sound _ (by decide +kernel)

abbrev signed := FCStructure.RobustLift.signedCost (maskFamily 6 generators)
  (fun i : Fin 6 => (pointWeight weights i.val : ℤ)) 1

theorem certified : ∀ B, StableTest (maskFamily 6 generators) B → 0 ≤ ∑ s ∈ B, signed s :=
  RobustKernel.checked (w := weights) (codes := code) (tables := table) (group := group)
    (seed := b0) signed raw (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ok0

end FCDesign.Score27
