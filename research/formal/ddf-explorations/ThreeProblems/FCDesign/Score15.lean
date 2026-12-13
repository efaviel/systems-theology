import FCDesign.RobustKernel
import FCStructure.RobustScore

/-! A signed transfer certificate for one robust triple family. -/
namespace FCDesign.Score15
open ThreeProblems ThreeProblems.FCBulk ThreeProblems.FCDual ThreeProblems.FCDual.Residual
open FCPositive
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
set_option maxRecDepth 100000
set_option maxHeartbeats 0

abbrev generators : List ℕ := [0x7,0xb,0x13,0x1c]
abbrev weights : List ℕ := [0x2,0x2,0x2,0x2,0x2]
private def codeData : Array ℕ := #[0x43210,0x34210,0x42310,0x32410,0x24310,0x23410,0x43201,0x34201,0x42301,0x32401,0x24301,0x23401]
private def tableData : Array ℕ := #[0xffbbcdeb38bdab49ca307b9ac5a928398a418820,0xffbbcdeb387b9ac5a928bdab49ca30398a418820,0xffbbcbdab4deb389ca307b9ac398a45a92818820,0xffbbcbdab47b9ac398a4deb389ca305a92818820,0xffbbc7b9acdeb385a928bdab4398a49ca3018820,0xffbbc7b9acbdab4398a4deb385a9289ca3018820,0xff7dcde758bd6d49c6507b5cc5a548394c418440,0xff7dcde7587b5cc5a548bd6d49c650394c418440,0xff7dcbd6d4de7589c6507b5cc394c45a54818440,0xff7dcbd6d47b5cc394c4de7589c6505a54818440,0xff7dc7b5ccde7585a548bd6d4394c49c65018440,0xff7dc7b5ccbd6d4394c4de7585a5489c65018440]
private def group := List.range 12
private def code (i : ℕ) := codeData[i]?.getD 0
private def table (i : ℕ) := tableData[i]?.getD 0
private abbrev m := signedTableMachine 5 generators table
private def raw (i : ℕ) : ℤ :=
  Int.ofNat ((0xd69890890200890200200000 >>> (3*i)) % 8) - Int.ofNat ((0x100109400109409436e >>> (3*i)) % 8)

private def c0 : Decisions := ⟨0x0, 0x0⟩
private def g0 : List ℕ := [0x0,0x1,0x2,0x3,0x4,0x5,0x6,0x7,0x8,0x9,0xa,0xb]
private def b0 : Balance := ⟨0x6000000000500000000050000000001000000000400000000020000000001ffffffffff000000000400000000020000000001ffffffffff0000000000fffffffffdfffffffffdfffffffffc000000000400000000020000000001ffffffffff0000000000fffffffffdfffffffffdfffffffffc0000000000fffffffffdfffffffffdfffffffffbfffffffffefffffffffafffffffffafffffffffa, 88⟩
private def piece0 : Piece m := (.update (words 13 10 0x34d73869c2c99d1c796747a23b17018e0) (.split 4 (.update (words 13 10 0x212509184542261f8b84533e3914c0960) (.split 1 (.update (words 14 4 0x20e097343f6b81) (.split 8 (.update (words 13 5 0x91141829c1711968) (.split 2 (.update (words 14 4 0x416111043fab82) (.leaf ())) (.update (words 13 4 0xfe15d0a7210fc) (.leaf ())))) (.update (words 14 7 0xf905d40f3039a1d6843fab82) (.leaf ())))) (.update (words 14 10 0x7f097a23e857415c8639025e0b8865a20fc) (.leaf ())))) (.update (words 14 17 0x17505cc16c85aa15c4569139223cd27145a916943f60fe25e2b82ae050e0) (.leaf ()))))
private theorem ok0 : m.accept piece0.full c0 g0 b0 = true :=
  Piece.sound _ (by decide +kernel)

abbrev signed := FCStructure.RobustLift.signedCost (maskFamily 5 generators)
  (fun i : Fin 5 => (pointWeight weights i.val : ℤ)) 1

theorem certified : ∀ B, StableTest (maskFamily 5 generators) B → 0 ≤ ∑ s ∈ B, signed s :=
  RobustKernel.checked (w := weights) (codes := code) (tables := table) (group := group)
    (seed := b0) signed raw (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ok0

end FCDesign.Score15
