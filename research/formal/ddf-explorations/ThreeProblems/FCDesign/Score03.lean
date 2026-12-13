import FCDesign.RobustKernel
import FCStructure.RobustScore

/-! A signed transfer certificate for one robust triple family. -/
namespace FCDesign.Score03
open ThreeProblems ThreeProblems.FCBulk ThreeProblems.FCDual ThreeProblems.FCDual.Residual
open FCPositive
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
set_option maxRecDepth 100000
set_option maxHeartbeats 0

abbrev generators : List ℕ := [0x15,0x19,0x23,0x31]
abbrev weights : List ℕ := [0x10,0x8,0x4,0x4,0xc,0xc]
private def codeData : Array ℕ := #[0x543210,0x542310]
private def tableData : Array ℕ := #[0xffef7cefae78df6d74cf2c70beeb6caeaa689e69648e28607de75c6da6585d65544d24503ce34c2ca2481c61440c2040,0xffef7cdf6d74efae78cf2c70beeb6c9e6964aeaa688e28607de75c5d65546da6584d24503ce34c1c61442ca2480c2040]
private def group := List.range 2
private def code (i : ℕ) := codeData[i]?.getD 0
private def table (i : ℕ) := tableData[i]?.getD 0
private abbrev m := signedTableMachine 6 generators table
private def raw (i : ℕ) : ℤ :=
  Int.ofNat ((0xd18948b50780b507809885c07c04005c02005c02003c00007803805c01c05c01c0400000200000000000000000000000 >>> (6*i)) % 64) - Int.ofNat ((0x800001000701700701700e01e00000f00801700801701001f01722601e42d01e42d225634 >>> (6*i)) % 64)

private def c0 : Decisions := ⟨0x0, 0x0⟩
private def g0 : List ℕ := [0x0,0x1]
private def b0 : Balance := ⟨0x34000000001800000000250000000008000000002d0000000010000000001e0000000000000000002d0000000010000000001e0000000000000000002600000000080000000016fffffffff8000000001f0000000000000000000ffffffffff00000000016fffffffff90000000007ffffffffe90000000016fffffffff90000000007ffffffffe9000000000efffffffff1ffffffffffffffffffe2000000001e0000000000000000000dfffffffff10000000016fffffffff80000000006ffffffffe90000000016fffffffff80000000006ffffffffe9000000000fffffffffefffffffffffffffffffe10000000007ffffffffe8fffffffff7ffffffffd9ffffffffffffffffffe1ffffffffefffffffffd2ffffffffffffffffffe1ffffffffefffffffffd2fffffffff7ffffffffdaffffffffe7ffffffffcc, 1248⟩
private def piece0 : Piece m := (.update (words 19 22 0x532a9655b411be39570c478aac5d98cd67995de2a3148c508ace5318ce62c8ec5534a9cc233072a64c8c8091887b100732002540) (.split 36 (.update (words 19 23 0x1196072aa168e00d2244242484809091a2123039558832a8a55c151e23231642b396c6340ad8b959074660e8c8ad1884310074600c540) (.split 16 (.update (words 18 25 0x993016451490e523f54675810b8c90a32488e42a4100da6526909904223a3e5a65809940255669540e55b195722c504316545647192908c0) (.split 2 (.update (words 18 16 0x44251008d4232920b8499c52c604024504014238109095156f48df3a35e0657b190ae542) (.split 40 (.update (words 17 9 0x99306a0a42806485108e82470319418cd0464a) (.leaf ())) (.update (words 17 12 0x9f1436ba234d09914284a231c09182c6412465319c498c04642) (.leaf ())))) (.update (words 19 19 0x4fa088d21096c22298444f084c98279203b2283a3d484649090d3ccd0523046320b48fd68cea423a212b21464a) (.leaf ())))) (.update (words 18 10 0x8b180e8ea4190c48c131905a55462448c9181a37d454e) (.split 2 (.update (words 19 23 0x853407853050a22011a4232864710691c40178402c0146d8e8d75ca84195502470109091d2301995512adc28df40caea992963210c640) (.split 40 (.update (words 18 11 0x1fe900a848291642804c8e20950ac668323e428e80992848c0) (.leaf ())) (.update (words 18 13 0x21ea83f9a0fe5046940d0a20a328c8db423042912095584c59399084640) (.leaf ())))) (.update (words 18 26 0x87e419e908530913c2264c1d922164807914b99d7a8fd315f0e8e642325090d0a3a0e8f9b19a108c139960291209558655c3959c2c59b959108c0) (.split 10 (.update (words 18 7 0x7c902f2091a4220ac0855b2237fc64a) (.leaf ())) (.update (words 17 10 0xfd203e8a8e454692b6d95b6c24c98219d511fa8564) (.leaf ())))))))) (.update (words 19 19 0x47ea072a08c65a4caa063140246ba454230c84823248321928c11cc828956e446fa0657418b2bb15482a70454c) (.split 32 (.update (words 19 43 0x87ea06f5411ea423b4856d908d3211964429c844f90847a90571218e072389c2b99081620aa442049e4701081c1901a3a0207475568041d1cc12069732c2e5540919a2a35c746d8a54208c840a304e32a8c8c5b18c6815b022a70a8cc78c9443100f4600c540) (.leaf ())) (.update (words 19 6 0x94691055608cb44157242b3c88c4) (.split 20 (.update (words 18 22 0x27ea0dea82f290bb64369811960414b0e52a11499c522b9962e5541190828c1419550c5d32315056c3a320e8c443101e8c0) (.split 10 (.update (words 18 19 0x5ea81f2a17b641699214e012339028d28ad902b029498e8d22a35ce8db29508c6551156ca8ccf1928c540) (.leaf ())) (.update (words 18 23 0xbfa857a907ca45ed805a601db80d6ca8532913ca2a398e6523a3e4e671431c0254d3a334a6420a3c4a5673318c454e29530c8c0) (.leaf ())))) (.update (words 18 30 0x1fc91dea4676811ca026d80db584696119580d361f4d444f5025443a39848c2431c0e6483a3a9c8e23a36c254d3a334e8d22a35ca54209904454e29533c64a79901c540) (.split 44 (.update (words 18 8 0x7fea03fa42fc905ea027680cb05815b0c8c4) (.leaf ())) (.update (words 18 10 0x87eb15f682fca05ea427690db6031510c65533174c8c5) (.leaf ()))))))))))
private theorem ok0 : m.accept piece0.full c0 g0 b0 = true :=
  Piece.sound _ (by decide +kernel)

abbrev signed := FCStructure.RobustLift.signedCost (maskFamily 6 generators)
  (fun i : Fin 6 => (pointWeight weights i.val : ℤ)) 1

theorem certified : ∀ B, StableTest (maskFamily 6 generators) B → 0 ≤ ∑ s ∈ B, signed s :=
  RobustKernel.checked (w := weights) (codes := code) (tables := table) (group := group)
    (seed := b0) signed raw (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ok0

end FCDesign.Score03
