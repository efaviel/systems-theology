import DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCDesign.CasePromotion
import DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCProjection.ModelRealization

/-! The numerical mask convention and the graph classification describe the
same embedded point families. -/

namespace FCDesign

open DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCDual DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCDual.Residual FCProjection FCAsym
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny

variable {α : Type} [DecidableEq α]

theorem family_eq_mask (M : SourceModel) : M.family = maskFamily M.width M.masks := rfl

theorem no_occurs_iff (H : Family α) (M : SourceModel) :
    ¬ M.Occurs H ↔ NoMask H M.width M.masks := by
  rw [M.occurs_iff_family, family_eq_mask]
  simp only [not_exists, NoMask]

theorem no_occurs_of_score [Fintype α] {M : SourceModel} {w : List ℕ}
    {cap : ℕ} {H G : Family α}
    (positive : ∃ i : Fin M.width, 0 < pointWeight w i.val)
    (checked : ∀ B, StableTest M.family B → 0 ≤ ∑ s ∈ B,
      FCStructure.RobustLift.signedCost M.family
        (fun i : Fin M.width => (pointWeight w i.val : ℤ)) 1 s)
    (tri : ∀ T ∈ M.family, T.card = 3)
    (threshold : 49 * 2 ^ M.width * (M.family.card + ∑ i : Fin M.width,
      pointWeight w i.val) ≤ cap)
    (nf : PoonenNonFC G) (rich : ∀ T ∈ H, cap ≤ (leafSet G T).card) :
    ¬ M.Occurs H :=
  (no_occurs_iff H M).2 (noMask_of_score positive checked tri threshold nf rich)


end FCDesign
