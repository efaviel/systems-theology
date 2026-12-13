import DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCDesign.RobustKernel
import DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCStructure.RobustScore

/-! A signed transfer certificate for one robust triple family. -/
namespace FCDesign.Score10
open DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCBulk DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCDual DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCDual.Residual
open FCPositive
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
set_option maxRecDepth 100000
set_option maxHeartbeats 0

abbrev generators : List ℕ := [0xb,0xd,0xe]
abbrev weights : List ℕ := [0x2,0x2,0x2,0x3]
private def codeData : Array ℕ := #[0x3210,0x3120,0x3201,0x3102,0x3021,0x3012]
private def tableData : Array ℕ := #[0xfedcba9876543210,0xfebadc9876325410,0xfdecb9a875643120,0xfdb9eca875316420,0xfbead9c873625140,0xfbd9eac873516240]
private def group := List.range 6
private def code (i : ℕ) := codeData[i]?.getD 0
private def table (i : ℕ) := tableData[i]?.getD 0
private abbrev m := signedTableMachine 4 generators table
private def raw (i : ℕ) : ℤ :=
  Int.ofNat ((0xd21848600000 >>> (3*i)) % 8) - Int.ofNat ((0x304c326 >>> (3*i)) % 8)

private def c0 : Decisions := ⟨0x0, 0x0⟩
private def g0 : List ℕ := [0x0,0x1,0x2,0x3,0x4,0x5]
private def b0 : Balance := ⟨0x6000000000400000000040000000001000000000400000000010000000000fffffffffd0000000002fffffffffefffffffffefffffffffbfffffffffefffffffffbfffffffffbfffffffffa, 48⟩
private def piece0 : Piece m := (.update (words 12 5 0x6bd2b36db4d08b0) (.split 1 (.update (words 11 4 0x43085a58cd1) (.split 2 (.update (words 12 3 0x2284258e2) (.split 4 (.update (words 11 3 0x9210a6d4) (.leaf ())) (.update (words 11 4 0xba8f11aa2d8) (.leaf ())))) (.update (words 12 6 0x9e43c23a25724d82d5) (.leaf ())))) (.update (words 11 11 0x1f91ea5d2784e89c8f715b12e1732d5) (.leaf ()))))
private theorem ok0 : m.accept piece0.full c0 g0 b0 = true :=
  Piece.sound _ (by decide +kernel)

abbrev signed := FCStructure.RobustLift.signedCost (maskFamily 4 generators)
  (fun i : Fin 4 => (pointWeight weights i.val : ℤ)) 1

theorem certified : ∀ B, StableTest (maskFamily 4 generators) B → 0 ≤ ∑ s ∈ B, signed s :=
  RobustKernel.checked (w := weights) (codes := code) (tables := table) (group := group)
    (seed := b0) signed raw (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ok0

end FCDesign.Score10
