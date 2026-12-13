import FCExact.WeakConclusion
import FCBulk.AnchorSeeds

/-! All fifty residual nine-point families and all four residual eight-point
families have now been reduced to the six named positive proofs. -/

namespace ThreeProblems.FCExact.Weak

open ThreeProblems.FCExact.Catalogue
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny

theorem all_four_positive : ∀ r∈residual8, ¬HasDeficientExtension (unpack 8 r) :=
  positive8 ThreeProblems.FCBulk.AnchorSeeds.eight

theorem all_fifty_positive : ∀ r∈residual9, ¬HasDeficientExtension (unpack 9 r) :=
  positive9 ThreeProblems.FCBulk.AnchorSeeds.nine

theorem eight_of_residual (cover : Covers 8 12 residual8) : fcFour 8=12 :=
  eight_exact cover ThreeProblems.FCBulk.AnchorSeeds.eight

theorem nine_of_residual (cover : Covers 9 16 residual9) : fcFour 9=16 :=
  nine_exact cover ThreeProblems.FCBulk.AnchorSeeds.nine

#print axioms all_fifty_positive
#print axioms nine_of_residual

end ThreeProblems.FCExact.Weak
