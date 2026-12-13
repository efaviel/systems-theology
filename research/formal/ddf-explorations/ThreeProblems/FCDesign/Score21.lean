import FCDesign.RobustKernel
import FCStructure.RobustScore

/-! A signed transfer certificate for one robust triple family. -/
namespace FCDesign.Score21
open ThreeProblems ThreeProblems.FCBulk ThreeProblems.FCDual ThreeProblems.FCDual.Residual
open FCPositive
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
set_option maxRecDepth 100000
set_option maxHeartbeats 0

abbrev generators : List ℕ := [0x7,0xb,0x1c]
abbrev weights : List ℕ := [0x4,0x4,0x5,0x5,0x3]
private def codeData : Array ℕ := #[0x43210,0x42310,0x43201,0x42301]
private def tableData : Array ℕ := #[0xffbbcdeb38bdab49ca307b9ac5a928398a418820,0xffbbcbdab4deb389ca307b9ac398a45a92818820,0xff7dcde758bd6d49c6507b5cc5a548394c418440,0xff7dcbd6d4de7589c6507b5cc394c45a54818440]
private def group := List.range 4
private def code (i : ℕ) := codeData[i]?.getD 0
private def table (i : ℕ) := tableData[i]?.getD 0
private abbrev m := signedTableMachine 5 generators table
private def raw (i : ℕ) : ℤ :=
  Int.ofNat ((0x9318450c6050c600800069ce0200002000000000 >>> (5*i)) % 32) - Int.ofNat ((0x40000401ced0000100c6a00c6a23192 >>> (5*i)) % 32)

private def c0 : Decisions := ⟨0x0, 0x0⟩
private def g0 : List ℕ := [0x0,0x1,0x2,0x3]
private def b0 : Balance := ⟨0x12000000000c000000000c0000000004000000000a00000000030000000002fffffffffc000000000a00000000030000000002fffffffffc0000000000fffffffff8fffffffff8fffffffff3000000000d00000000070000000006ffffffffff0000000003fffffffffcfffffffffcfffffffff60000000003fffffffffcfffffffffcfffffffff5fffffffffbfffffffff3fffffffff3ffffffffee, 228⟩
private def piece0 : Piece m := (.update (words 15 5 0x50fc31c7859d1c050e0) (.split 4 (.update (words 15 8 0x31226248c45188921f90e108722160) (.split 8 (.update (words 15 15 0x22085c90881172263d10832105322285e0c89538861f823b2dc15b81) (.split 16 (.update (words 14 5 0xc94280c8e4c5c38f0) (.leaf ())) (.update (words 14 5 0x3770dbc0e7023d08e3) (.leaf ())))) (.update (words 15 9 0x239431fa6e14c7f1b8632e4238ccb850f0) (.split 1 (.update (words 15 12 0x3e909720ed40c98105860e0419217111c8259f1c16381) (.leaf ())) (.update (words 15 12 0xaf903f0a3d11f423e4239852e0a5a1472285e05c908ec) (.leaf ())))))) (.update (words 15 20 0x1d5039a12e41dc47b4843c84b5196947308e51cb888ec11fa2e1547f08e3c7058e049c010e0) (.split 16 (.update (words 15 9 0xf483e5048148bb920a340cae48cb850f0) (.leaf ())) (.update (words 14 12 0x7dc1f507cc1ef03b416c85aa28f26e1938a43f5385) (.leaf ()))))))
private theorem ok0 : m.accept piece0.full c0 g0 b0 = true :=
  Piece.sound _ (by decide +kernel)

abbrev signed := FCStructure.RobustLift.signedCost (maskFamily 5 generators)
  (fun i : Fin 5 => (pointWeight weights i.val : ℤ)) 1

theorem certified : ∀ B, StableTest (maskFamily 5 generators) B → 0 ≤ ∑ s ∈ B, signed s :=
  RobustKernel.checked (w := weights) (codes := code) (tables := table) (group := group)
    (seed := b0) signed raw (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ok0

end FCDesign.Score21
