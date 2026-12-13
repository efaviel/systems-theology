import DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KProof.MedianTests

/-! # Kernel replay of the finite median tests for every size from 10 through 65 -/

namespace DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KProof.Median

set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

private theorem sizes10 : Covered 10 14 :=
  of_block 10 4 (by decide +kernel)

private theorem sizes14 : Covered 14 18 :=
  of_block 14 4 (by decide +kernel)

private theorem sizes18 : Covered 18 22 :=
  of_block 18 4 (by decide +kernel)

private theorem sizes22 : Covered 22 26 :=
  of_block 22 4 (by decide +kernel)

private theorem sizes26 : Covered 26 30 :=
  of_block 26 4 (by decide +kernel)

private theorem sizes30 : Covered 30 34 :=
  of_block 30 4 (by decide +kernel)

private theorem sizes34 : Covered 34 38 :=
  of_block 34 4 (by decide +kernel)

private theorem sizes38 : Covered 38 42 :=
  of_block 38 4 (by decide +kernel)

private theorem sizes42 : Covered 42 46 :=
  of_block 42 4 (by decide +kernel)

private theorem sizes46 : Covered 46 50 :=
  of_block 46 4 (by decide +kernel)

private theorem sizes50 : Covered 50 54 :=
  of_block 50 4 (by decide +kernel)

private theorem sizes54 : Covered 54 58 :=
  of_block 54 4 (by decide +kernel)

private theorem sizes58 : Covered 58 62 :=
  of_block 58 4 (by decide +kernel)

private theorem sizes62 : Covered 62 66 :=
  of_block 62 4 (by decide +kernel)

theorem median_covered : Covered 10 66 :=
  (((((((((((((sizes10.join sizes14).join sizes18).join sizes22).join sizes26).join sizes30).join sizes34).join sizes38).join sizes42).join sizes46).join sizes50).join sizes54).join sizes58).join sizes62)

end DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KProof.Median
