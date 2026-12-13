import DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCDesign.ModelBridge
import DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCDesign.ConeResidualScores

/-! The first ten models in the degree-two graph classification have a
common rich-triple cutoff. The separate long-path premise names its exact
finite score, for which the deposited native certificate is independently
replayable. -/

namespace FCDesign

set_option maxRecDepth 100000
set_option maxHeartbeats 0

open DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCDual DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCDual.Residual FCProjection FCAsym
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny

abbrev longModel : SourceModel := ⟨10, [7,35,76,152,784]⟩

abbrev longWeights : List ℕ := [24,24,34,33,25,15,22,19,12,12]

def LongPathScore : Prop :=
  ∀ B, StableTest longModel.family B → 0 ≤ ∑ s ∈ B,
    FCStructure.RobustLift.signedCost longModel.family
      (fun i : Fin 10 => (pointWeight longWeights i.val : ℤ)) 1 s

theorem no_residual_sources {α : Type} [Fintype α] [DecidableEq α]
    {G H : Family α} (nf : PoonenNonFC G)
    (rich : ∀ T ∈ H, 11289600 ≤ (leafSet G T).card) (long : LongPathScore) :
    ∀ M ∈ sourceModels.take 10, ¬M.Occurs H := by
  intro M hM
  simp [sourceModels] at hM
  rcases hM with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact no_occurs_of_score (w:=ConeRows.Row21.weights) (by decide +kernel) ConeRows.Row21.certified
      (by decide +kernel) (by decide +kernel) nf rich
  · exact no_occurs_of_score (w:=ConeRows.Row22.weights) (by decide +kernel) ConeRows.Row22.certified
      (by decide +kernel) (by decide +kernel) nf rich
  · exact no_occurs_of_score (w:=ConeRows.Row23.weights) (by decide +kernel) ConeRows.Row23.certified
      (by decide +kernel) (by decide +kernel) nf rich
  · exact no_occurs_of_score (w:=ConeRows.Row24.weights) (by decide +kernel) ConeRows.Row24.certified
      (by decide +kernel) (by decide +kernel) nf rich
  · exact no_occurs_of_score (w:=ConeRows.Row25.weights) (by decide +kernel) ConeRows.Row25.certified
      (by decide +kernel) (by decide +kernel) nf rich
  · exact no_occurs_of_score (w:=ConeRows.Row26.weights) (by decide +kernel) ConeRows.Row26.certified
      (by decide +kernel) (by decide +kernel) nf rich
  · exact no_occurs_of_score (w:=ConeRows.Row27.weights) (by decide +kernel) ConeRows.Row27.certified
      (by decide +kernel) (by decide +kernel) nf rich
  · exact no_occurs_of_score (w:=ConeRows.Row28.weights) (by decide +kernel) ConeRows.Row28.certified
      (by decide +kernel) (by decide +kernel) nf rich
  · exact no_occurs_of_score (w:=ConeRows.Row29.weights) (by decide +kernel) ConeRows.Row29.certified
      (by decide +kernel) (by decide +kernel) nf rich
  · exact no_occurs_of_score (w:=longWeights) (by decide +kernel) long
      (by decide +kernel) (by decide +kernel) nf rich


end FCDesign
