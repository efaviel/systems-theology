import DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCStructure.RobustPromotion
import DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCDesign.RobustKernel

/-! One signed mask certificate excludes every copy of its rows among the
triples of a non-FC family with sufficiently many leaves. -/

namespace FCDesign

open DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCDual DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCDual.Residual FCAsym Finset
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny

variable {α : Type} [DecidableEq α]

def NoMask (H : Family α) (n : ℕ) (A : List ℕ) : Prop :=
  ∀ e : Fin n ↪ α, (∀ T ∈ maskFamily n A, T.map e ∈ H) → False

variable [Fintype α]

theorem noMask_of_score {n cap : ℕ} {A w : List ℕ} {H G : Family α}
    (positive : ∃ i : Fin n, 0 < pointWeight w i.val)
    (checked : ∀ B, StableTest (maskFamily n A) B →
      0 ≤ ∑ s ∈ B, FCStructure.RobustLift.signedCost (maskFamily n A)
        (fun i : Fin n => (pointWeight w i.val : ℤ)) 1 s)
    (tri : ∀ T ∈ maskFamily n A, T.card = 3)
    (threshold : 49 * 2 ^ n * ((maskFamily n A).card + ∑ i : Fin n, pointWeight w i.val) ≤ cap)
    (nf : PoonenNonFC G) (rich : ∀ T ∈ H, cap ≤ (leafSet G T).card) : NoMask H n A := by
  intro e rows
  apply FCStructure.RobustLift.promotes_certified_unit (fun i : Fin n => pointWeight w i.val)
    positive checked tri e G _ nf
  intro T hT
  simpa only [Fintype.card_fin] using threshold.trans (rich _ (rows T hT))


end FCDesign
