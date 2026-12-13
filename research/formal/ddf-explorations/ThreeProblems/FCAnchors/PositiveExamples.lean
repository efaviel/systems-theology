import FCAnchors.LeadingImages
import FCAnchors.Anchor13Source0
import FCAnchors.Anchor13Source78

/-! Kernel-positive proofs for two nine-point patterns and their catalogue images. -/

namespace ThreeProblems.FCAnchors

open ThreeProblems.FCNineCover
open ThreeProblems.FCDual
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny

theorem leading_source_positive : ¬HasDeficientExtension (maskFamily 9 leadingSource) :=
  FCPositive.Anchor13Source0.positive

theorem leading13_positive (i : ℕ) (h : i ∈ leading13Ids) :
    ¬HasDeficientExtension (maskFamily 9 (keep13[i-1]!)) :=
  leading13_covered leading_source_positive i h

theorem leading14_positive (i : ℕ) (h : i ∈ leading14Ids) :
    ¬HasDeficientExtension (maskFamily 9 (keep14[i-1]!)) :=
  leading14_covered leading_source_positive i h

private theorem source78_index :
    keep13[1842]! = FCPositive.Anchor13Source78.generators := by decide +kernel

theorem thirteen_1843_positive : ¬HasDeficientExtension (maskFamily 9 (keep13[1842]!)) := by
  rw [source78_index]
  exact FCPositive.Anchor13Source78.positive

#print axioms leading13_positive
#print axioms leading14_positive
#print axioms thirteen_1843_positive

end ThreeProblems.FCAnchors

