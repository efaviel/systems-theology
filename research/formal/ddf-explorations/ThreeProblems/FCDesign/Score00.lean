import FCDesign.RobustKernel
import FCStructure.RobustScore

/-! A signed transfer certificate for one robust triple family. -/
namespace FCDesign.Score00
open ThreeProblems ThreeProblems.FCBulk ThreeProblems.FCDual ThreeProblems.FCDual.Residual
open FCPositive
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
set_option maxRecDepth 100000
set_option maxHeartbeats 0

abbrev generators : List ℕ := [0xd,0x13,0x15,0x19]
abbrev weights : List ℕ := [0xc,0x4,0x8,0x8,0x8]
private def codeData : Array ℕ := #[0x43210,0x42310]
private def tableData : Array ℕ := #[0xffbbcdeb38bdab49ca307b9ac5a928398a418820,0xffbbcbdab4deb389ca307b9ac398a45a92818820]
private def group := List.range 2
private def code (i : ℕ) := codeData[i]?.getD 0
private def table (i : ℕ) := tableData[i]?.getD 0
private abbrev m := signedTableMachine 5 generators table
private def raw (i : ℕ) : ℤ :=
  Int.ofNat ((0x9107485803c05803c01c00005c03c0200000200000000000 >>> (6*i)) % 64) - Int.ofNat ((0x800000800f01700000700f01600f01621d424 >>> (6*i)) % 64)

private def c0 : Decisions := ⟨0x0, 0x0⟩
private def g0 : List ℕ := [0x0,0x1]
private def b0 : Balance := ⟨0x240000000010000000001d000000000800000000160000000000000000000efffffffff800000000160000000000000000000efffffffff80000000006fffffffff0ffffffffffffffffffe900000000170000000000000000000efffffffff90000000007fffffffff0ffffffffffffffffffea0000000007fffffffff0ffffffffffffffffffe9fffffffff7ffffffffe2ffffffffefffffffffdc, 448⟩
private def piece0 : Piece m := (.update (words 17 11 0xe6dc73587a7d39598c9c2955a726f1d333a688764279a0) (.split 4 (.update (words 16 10 0x408341a6409842b382701aadb1a40b2132a03a60) (.split 10 (.update (words 16 12 0x3d520c9241410aa439563892089049543b2879a8b26a42a0) (.leaf ())) (.update (words 15 7 0xff299397b331542e9e45383b21) (.split 8 (.update (words 15 7 0x115aa15a49169124eca3cd44260) (.leaf ())) (.update (words 15 10 0x23e50fc87e50d6a22b44494192509ca4d242a0) (.leaf ())))))) (.update (words 16 18 0x87c83788178425a4456444e419b552b049a1433842b47a723b3041a37a6a3a794266a9a0) (.leaf ()))))
private theorem ok0 : m.accept piece0.full c0 g0 b0 = true :=
  Piece.sound _ (by decide +kernel)

abbrev signed := FCStructure.RobustLift.signedCost (maskFamily 5 generators)
  (fun i : Fin 5 => (pointWeight weights i.val : ℤ)) 1

theorem certified : ∀ B, StableTest (maskFamily 5 generators) B → 0 ≤ ∑ s ∈ B, signed s :=
  RobustKernel.checked (w := weights) (codes := code) (tables := table) (group := group)
    (seed := b0) signed raw (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ok0

end FCDesign.Score00
