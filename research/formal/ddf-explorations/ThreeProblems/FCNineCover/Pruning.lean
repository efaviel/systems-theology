import FCNineCover.Seed

/-! # Removing positive eight-point bases before adding the last point -/

namespace ThreeProblems.FCNineCover

open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open ThreeProblems.FCExact.Catalogue ThreeProblems.FCSearch.Augment ThreeProblems.FCDual

theorem positive_old_row (A : List Nat) (d : Nat) (target : List (List Nat))
    (positive : ¬HasDeficientExtension (unpack 8 A)) : Augment13 A d target := by
  intro T _ _ H _ _ bad
  refine (positive (pullback_deficient Fin.castSuccEmb ?_ bad)).elim
  intro a ha
  exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨a,ha,rfl⟩)

theorem check_remaining (rows positives target : List (List Nat)) (d : Nat)
    (red : ∀ r∈positives, ¬HasDeficientExtension (unpack 8 r))
    (test : ∀ A∈rows, A ∉ positives → Augment13 A d target) :
    ∀ A∈rows, Augment13 A d target := by
  intro A ha
  by_cases hp : A ∈ positives
  · exact positive_old_row A d target (red _ hp)
  · exact test _ ha hp

end ThreeProblems.FCNineCover
