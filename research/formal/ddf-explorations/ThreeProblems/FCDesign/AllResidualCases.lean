import FCDesign.ResidualCases
import DeckGraphs.LongPathScore

/-! All ten globally excluded source models at the original common cutoff. -/

namespace FCDesign

open FCProjection FCAsym
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny

theorem no_residual_sources_unconditional {α : Type} [Fintype α] [DecidableEq α] {G H : Family α}
    (nf : PoonenNonFC G) (rich : ∀ T ∈ H, 11289600 ≤ (leafSet G T).card) :
    ∀ M ∈ sourceModels.take 10, ¬M.Occurs H :=
  no_residual_sources nf rich DeckGraphs.longPathScore

#print axioms no_residual_sources_unconditional

end FCDesign
