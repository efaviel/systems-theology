import FCDesign.RobustKernel
import FCStructure.RobustScore

/-! A signed transfer certificate for one robust triple family. -/
namespace FCDesign.Score01
open ThreeProblems ThreeProblems.FCBulk ThreeProblems.FCDual ThreeProblems.FCDual.Residual
open FCPositive
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
set_option maxRecDepth 100000
set_option maxHeartbeats 0

abbrev generators : List ℕ := [0x7,0xd,0x13,0x19]
abbrev weights : List ℕ := [0xc,0x8,0x8,0x8,0x8]
private def codeData : Array ℕ := #[0x43210,0x23410,0x34120,0x32140,0x41230,0x21430,0x14320,0x12340]
private def tableData : Array ℕ := #[0xffbbcdeb38bdab49ca307b9ac5a928398a418820,0xffbbc7b9acbdab4398a4deb385a9289ca3018820,0xffb7aef3387b96a6b128bda72ad2303986229020,0xffb7abda727b96a39862ef338ad2306b12829020,0xffaf6dea72ef2b4ce2307b8e65a8626b0a44a020,0xffaf67b8e6ef2b46b0a4dea725a862ce2304a020,0xff9eeef1acde96ace128bd8e6ad0a49c8628c020,0xff9eebd8e6de96a9c862ef1acad0a4ce1288c020]
private def group := List.range 8
private def code (i : ℕ) := codeData[i]?.getD 0
private def table (i : ℕ) := tableData[i]?.getD 0
private abbrev m := signedTableMachine 5 generators table
private def raw (i : ℕ) : ℤ :=
  Int.ofNat ((0xa146846842c06843002c00006842c03000002c0000000000 >>> (6*i)) % 64) - Int.ofNat ((0xb00000c00b11a00000b00c11a00b11a11a528 >>> (6*i)) % 64)

private def c0 : Decisions := ⟨0x0, 0x0⟩
private def g0 : List ℕ := [0x0,0x1,0x2,0x3,0x4,0x5,0x6,0x7]
private def b0 : Balance := ⟨0x280000000014000000001a0000000004000000001a0000000004000000000afffffffff5000000001a0000000004000000000bfffffffff4000000000afffffffff4fffffffffbffffffffe6000000001a0000000004000000000afffffffff5000000000bfffffffff3fffffffffbffffffffe6000000000afffffffff4fffffffffbffffffffe5fffffffffbffffffffe5ffffffffebffffffffd8, 496⟩
private def piece0 : Piece m := (.update (words 17 12 0x1cd62e3b4b1cd426f213cb4cb52666726774d398384b34058e0) (.split 2 (.update (words 15 6 0x1079a04940b0813393160e2) (.split 10 (.update (words 16 10 0x415421412143205440f391a8432860ea3b205a60) (.split 4 (.update (words 16 6 0x3152609a2098209110edd1a4) (.split 16 (.update (words 16 8 0x1c582c522081420531502330827040e2) (.leaf ())) (.update (words 15 8 0x6ea03cc23585e703670a9c9072a0e1) (.leaf ())))) (.update (words 16 14 0x67d0279056b016a4c5a415580c5823385a72227120e50a6220e110ea) (.leaf ())))) (.update (words 16 18 0x47ca66aa456a0c582c522331d0485b30226323217a7020e510edd1a460e261a720e191a0) (.split 20 (.update (words 15 7 0x15f29a29129a453103d102a1058) (.leaf ())) (.update (words 15 7 0x19f513c516ea4d94d16193930f3) (.leaf ())))))) (.update (words 16 27 0xa7d027901750174826c866a825c825a8d5a435a2656244e25b385a72227121a960ea526023202263232160f420e521ac10ed20e120e0) (.leaf ()))))
private theorem ok0 : m.accept piece0.full c0 g0 b0 = true :=
  Piece.sound _ (by decide +kernel)

abbrev signed := FCStructure.RobustLift.signedCost (maskFamily 5 generators)
  (fun i : Fin 5 => (pointWeight weights i.val : ℤ)) 1

theorem certified : ∀ B, StableTest (maskFamily 5 generators) B → 0 ≤ ∑ s ∈ B, signed s :=
  RobustKernel.checked (w := weights) (codes := code) (tables := table) (group := group)
    (seed := b0) signed raw (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ok0

end FCDesign.Score01
