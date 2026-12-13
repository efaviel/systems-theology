import FCDesign.RobustKernel
import FCStructure.RobustScore

/-! A signed transfer certificate for one robust triple family. -/
namespace FCDesign.Score05
open ThreeProblems ThreeProblems.FCBulk ThreeProblems.FCDual ThreeProblems.FCDual.Residual
open FCPositive
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
set_option maxRecDepth 100000
set_option maxHeartbeats 0

abbrev generators : List ℕ := [0x7,0xb,0xd,0x31]
abbrev weights : List ℕ := [0xc,0x8,0x8,0x8,0x4,0x4]
private def codeData : Array ℕ := #[0x543210,0x453210,0x542310,0x452310,0x543120,0x453120,0x542130,0x452130,0x541320,0x451320,0x541230,0x451230]
private def tableData : Array ℕ := #[0xffef7cefae78df6d74cf2c70beeb6caeaa689e69648e28607de75c6da6585d65544d24503ce34c2ca2481c61440c2040,0xffef7cefae78df6d74cf2c707de75c6da6585d65544d2450beeb6caeaa689e69648e28603ce34c2ca2481c61440c2040,0xffef7cdf6d74efae78cf2c70beeb6c9e6964aeaa688e28607de75c5d65546da6584d24503ce34c1c61442ca2480c2040,0xffef7cdf6d74efae78cf2c707de75c5d65546da6584d2450beeb6c9e6964aeaa688e28603ce34c1c61442ca2480c2040,0xffeefaf7ce78df6cf2d74c70beeaeab6ca689e68e29648607de6da75c6585d64d25544503ce2ca34c2481c60c2144040,0xffeefaf7ce78df6cf2d74c707de6da75c6585d64d2554450beeaeab6ca689e68e29648603ce2ca34c2481c60c2144040,0xffeefadf6cf2f7ce78d74c70beeaea9e68e2b6ca689648607de6da5d64d275c6585544503ce2ca1c60c234c248144040,0xffeefadf6cf2f7ce78d74c707de6da5d64d275c658554450beeaea9e68e2b6ca689648603ce2ca1c60c234c248144040,0xffedf6f7cd74efacf2e78c70bee9e6b6c964aea8e2a688607de5d675c5546da4d26584503ce1c634c1442ca0c2248040,0xffedf6f7cd74efacf2e78c707de5d675c5546da4d2658450bee9e6b6c964aea8e2a688603ce1c634c1442ca0c2248040,0xffedf6efacf2f7cd74e78c70bee9e6aea8e2b6c964a688607de5d66da4d275c5546584503ce1c62ca0c234c144248040,0xffedf6efacf2f7cd74e78c707de5d66da4d275c554658450bee9e6aea8e2b6c964a688603ce1c62ca0c234c144248040]
private def group := List.range 12
private def code (i : ℕ) := codeData[i]?.getD 0
private def table (i : ℕ) := tableData[i]?.getD 0
private abbrev m := signedTableMachine 6 generators table
private def raw (i : ℕ) : ℤ :=
  Int.ofNat ((0xa146846842c06842c02c000084c4c04c01004c010010000084c4c04c01004c01001000006452c02c00002c0000000000 >>> (6*i)) % 64) - Int.ofNat ((0xb00000b00b15900000400401300401301332100000400401300401301332100000b00b11a00b11a11a528 >>> (6*i)) % 64)

private def c0 : Decisions := ⟨0x0, 0x0⟩
private def g0 : List ℕ := [0x0,0x1,0x2,0x3,0x4,0x5,0x6,0x7,0x8,0x9,0xa,0xb]
private def b0 : Balance := ⟨0x280000000014000000001a0000000004000000001a0000000004000000000afffffffff5000000001a0000000004000000000afffffffff5000000000afffffffff4fffffffffaffffffffe70000000021000000000c0000000012fffffffffc0000000012fffffffffc0000000003ffffffffed0000000012fffffffffc0000000003ffffffffed0000000003ffffffffecfffffffff3ffffffffdf0000000021000000000c0000000012fffffffffc0000000012fffffffffc0000000003ffffffffed0000000012fffffffffc0000000003ffffffffed0000000003ffffffffecfffffffff3ffffffffdf00000000190000000005000000000afffffffff5000000000afffffffff4fffffffffbffffffffe6000000000afffffffff4fffffffffbffffffffe5fffffffffbffffffffe5ffffffffebffffffffd8, 948⟩
private def piece0 : Piece m := (.update (words 19 29 0x8371458e02073440e5a6c4f2c38c187ac40f3362e7183b620759716b8c34c2c5945b12c21a288c4d103863311d00e0c82c7143e260b8100f01c2d0303a058d00b160241c0) (.split 2 (.update (words 18 15 0x237120244a08c2028480b8202d080ac2027041eb9878a61d27b12de1c27b11d6c42) (.split 4 (.update (words 18 26 0x18d40809840468811198bdc81213b1c0613a202a08138404a88368182e122e83879162d83875043458b135e3442070661f160d9042e060d516c44) (.split 8 (.update (words 18 19 0x21f50b1d06360208448221888d9613220d4042f70b1c0c0b4087ac42e82076c82d820b25e2c8087c56c48) (.leaf ())) (.update (words 18 19 0x23f880f9209a4825920f0b45c2c830b0131a08c582312662c208b848351131bc636118b9c82d71878081d0) (.leaf ())))) (.update (words 18 24 0x2591170b2242c04c4560dc482ea78b08ec783b1d02c6d08b4482da20b260c5f08b84e3512b1bce361187ac62e76876ce2d728780e1d0) (.split 20 (.update (words 18 20 0xa7e209f0816e20db8426910994445e1090b0214044c64231a08c6d28da142e82879262d83875081c260d918354) (.leaf ())) (.update (words 18 22 0x9fea03fa427c909e64175911ba46ed60dad826b509a542e750995415e50d78865d2116c85db10f5c4255108371231c081c1) (.leaf ())))))) (.update (words 18 34 0x2550834c22ce088379231e0c2f1431c08c6d20db082ea4b1ac6c5d5b1d16c7208774835c10b4482da20b26ac5f28b84e35138d8462e78876ce2d728d3043453b13481c1787c442e018780e1d0) (.split 18 (.update (words 18 23 0x29f8827c205d88176119b842691099442631197822590874b81924462d2212e16c6840ba0e1e49878a62d83875261d260d918354) (.leaf ())) (.update (words 18 28 0x9fea03fa427c909ea4279909da416e915ba24ed887b5846b609a582676279d41e748995226349179225e21974855b2136c425911b5c46d70874c23b1e062d1) (.leaf ()))))))
private theorem ok0 : m.accept piece0.full c0 g0 b0 = true :=
  Piece.sound _ (by decide +kernel)

abbrev signed := FCStructure.RobustLift.signedCost (maskFamily 6 generators)
  (fun i : Fin 6 => (pointWeight weights i.val : ℤ)) 1

theorem certified : ∀ B, StableTest (maskFamily 6 generators) B → 0 ≤ ∑ s ∈ B, signed s :=
  RobustKernel.checked (w := weights) (codes := code) (tables := table) (group := group)
    (seed := b0) signed raw (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ok0

end FCDesign.Score05
