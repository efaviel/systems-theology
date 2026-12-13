import FCDual.SingleCoordinate
import FCDual.Masks

/-!
# Local obstructions for the affine five-point line construction

The first four generators are all four-sets through point zero in a
five-point line. The last generator meets the line in its center or a leaf.
-/

namespace FCProjection.Local

open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open ThreeProblems.FCDual

def gluedCenter := maskFamily 8 [29,27,23,15,225]
def gluedLeaf := maskFamily 8 [29,27,23,15,226]

private def a : Fin 8 → ℕ := ![128,65,65,65,65,23,23,23]
private def b : Fin 8 → ℕ := ![5618,4544,3535,3535,3535,1029,1029,1029]

theorem center_deficient : HasDeficientExtension gluedCenter := by
  apply (deficient_extension_iff_strict_separator gluedCenter).2
  refine ⟨8, canonical gluedCenter, a, stable_canonical gluedCenter, ?_⟩
  decide +kernel

theorem leaf_deficient : HasDeficientExtension gluedLeaf := by
  apply (deficient_extension_iff_strict_separator gluedLeaf).2
  refine ⟨8, canonical gluedLeaf, b, stable_canonical gluedLeaf, ?_⟩
  decide +kernel

#print axioms center_deficient
#print axioms leaf_deficient

end FCProjection.Local

