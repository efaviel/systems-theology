import DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCDesign.RobustKernel
import DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCStructure.RobustScore

/-! A signed transfer certificate for one robust triple family. -/
namespace FCDesign.Score11
open DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCBulk DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCDual DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCDual.Residual
open FCPositive
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
set_option maxRecDepth 100000
set_option maxHeartbeats 0

abbrev generators : List ℕ := [0x13,0x16,0x19]
abbrev weights : List ℕ := [0x3,0x3,0x2,0x2,0x4]
private def codeData : Array ℕ := #[0x43210,0x42301]
private def tableData : Array ℕ := #[0xffbbcdeb38bdab49ca307b9ac5a928398a418820,0xff7dcbd6d4de7589c6507b5cc394c45a54818440]
private def group := List.range 2
private def code (i : ℕ) := codeData[i]?.getD 0
private def table (i : ℕ) := tableData[i]?.getD 0
private abbrev m := signedTableMachine 5 generators table
private def raw (i : ℕ) : ℤ :=
  Int.ofNat ((0xb7728430834050006000200020000000 >>> (4*i)) % 16) - Int.ofNat ((0x200020006000504380348277b >>> (4*i)) % 16)

private def c0 : Decisions := ⟨0x0, 0x0⟩
private def g0 : List ℕ := [0x0,0x1]
private def b0 : Balance := ⟨0xb000000000700000000070000000002000000000800000000040000000002fffffffffe000000000800000000030000000003fffffffffe0000000004fffffffffffffffffffffffffffffa0000000005fffffffffffffffffffffffffffffb0000000001fffffffffbfffffffffcfffffffff80000000001fffffffffcfffffffffbfffffffff7fffffffffdfffffffff8fffffffff8fffffffff5, 144⟩
private def piece0 : Piece m := (.update (words 14 7 0x126329fa3338b4db206b02a60) (.split 1 (.update (words 14 6 0x40d132540993334b4fa61) (.split 2 (.update (words 14 11 0xa762b1a84da0b2b3741612ca4127a628b4f2c8) (.split 16 (.update (words 13 6 0x240ba7090529e56672d3) (.split 4 (.update (words 15 8 0x29204260904088b1660212553ed324) (.leaf ())) (.update (words 14 9 0x2fa45e10de42ca5a706cdd27e6b4d2c8) (.leaf ())))) (.update (words 13 5 0x126593549f64fd2c8) (.split 4 (.update (words 15 7 0x5e40ba816b0111629f4424c324) (.leaf ())) (.update (words 14 9 0x37b03e917845d116a43790adb29e4b29) (.leaf ())))))) (.update (words 14 7 0x1de249e532969c102a6b3227e) (.split 4 (.update (words 15 12 0x3e843240644909821164244818102a2598499553ed324) (.split 8 (.update (words 15 5 0xf42120e209853f42c8) (.leaf ())) (.update (words 14 6 0xff20f483788c8629f4b24) (.leaf ())))) (.update (words 15 20 0x1f485e113a20ea41d447788996133735b629e45948a76158c49a896c1a70264a29f8d69c2c8) (.leaf ())))))) (.update (words 15 12 0x1d447784ab092792652c9c0d3e92d85598e9fa1644324) (.split 5 (.update (words 14 12 0x5e0a7423a84de132a4ca642a90b44c950a6899526a) (.leaf ())) (.update (words 13 13 0x178a7b53d2be8aee5f51778a9c2a79594e9db58d334) (.leaf ()))))))
private theorem ok0 : m.accept piece0.full c0 g0 b0 = true :=
  Piece.sound _ (by decide +kernel)

abbrev signed := FCStructure.RobustLift.signedCost (maskFamily 5 generators)
  (fun i : Fin 5 => (pointWeight weights i.val : ℤ)) 1

theorem certified : ∀ B, StableTest (maskFamily 5 generators) B → 0 ≤ ∑ s ∈ B, signed s :=
  RobustKernel.checked (w := weights) (codes := code) (tables := table) (group := group)
    (seed := b0) signed raw (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ok0

end FCDesign.Score11
