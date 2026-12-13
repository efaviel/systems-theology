import FCAnchors.Join
import FCAnchors.PositiveExamples

/-! The exact classification follows from the remaining distinct positive sources. -/

namespace ThreeProblems.FCAnchors

open ThreeProblems.FCNineCover
open ThreeProblems.FCDual
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny

set_option maxRecDepth 65536
set_option maxHeartbeats 0

def remainingSources : Finset (List ℕ) :=
  (((positive13Rows.toList ++ positive14Rows.toList).toFinset).erase leadingSource).erase
    FCPositive.Anchor13Source78.generators

theorem remainingSources_card : remainingSources.card = 355 := by decide +kernel

private theorem classified_source
    (verified : ∀ f ∈ remainingSources, ¬HasDeficientExtension (maskFamily 9 f))
    (f : List ℕ) (h : f ∈ positive13Rows ∨ f ∈ positive14Rows) :
    ¬HasDeficientExtension (maskFamily 9 f) := by
  by_cases h₀ : f = leadingSource
  · subst f
    exact leading_source_positive
  by_cases h₁ : f = FCPositive.Anchor13Source78.generators
  · subst f
    exact FCPositive.Anchor13Source78.positive
  apply verified f
  simpa [remainingSources,h₀,h₁] using h

theorem reduced_thirteen
    (verified : ∀ f ∈ remainingSources, ¬HasDeficientExtension (maskFamily 9 f))
    (row : List ℕ) (h : row ∈ keep13) :
    HasDeficientExtension (maskFamily 9 row) ↔ row ∈ deficient13Rows :=
  exact_thirteen_classification (fun f hf => classified_source verified f (Or.inl hf)) row h

theorem reduced_fourteen
    (verified : ∀ f ∈ remainingSources, ¬HasDeficientExtension (maskFamily 9 f))
    (row : List ℕ) (h : row ∈ keep14) :
    HasDeficientExtension (maskFamily 9 row) ↔ row ∈ deficient14Rows :=
  exact_fourteen_classification (fun f hf => classified_source verified f (Or.inr hf)) row h

#print axioms reduced_thirteen
#print axioms reduced_fourteen

end ThreeProblems.FCAnchors

