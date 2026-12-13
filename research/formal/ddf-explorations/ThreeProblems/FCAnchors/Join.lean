import FCAnchors.FourteenCover
import FCAnchors.ThirteenCover
import FCAnchors.Negative
import FCAnchors.NegativeThirteen

/-! The two exact anchor classifications after supplying the positive source witnesses. -/

namespace ThreeProblems.FCAnchors

open ThreeProblems.FCDual
open ThreeProblems.FCNineCover
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny

theorem deficient14_sound (row : List ℕ) (h : row ∈ deficient14Rows) :
    HasDeficientExtension (maskFamily 9 row) := by
  change row ∈ [anchor22, anchor56, anchor187, anchor215] at h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · exact deficient22
  · exact deficient56
  · exact deficient187
  · exact deficient215

theorem deficient13_sound (row : List ℕ) (h : row ∈ deficient13Rows) :
    HasDeficientExtension (maskFamily 9 row) :=
  signed13_deficient row h

theorem exact_fourteen_classification
    (verified : ∀ f ∈ positive14Rows, ¬HasDeficientExtension (maskFamily 9 f))
    (row : List ℕ) (h : row ∈ keep14) :
    HasDeficientExtension (maskFamily 9 row) ↔ row ∈ deficient14Rows := by
  refine ⟨fun bad => ?_, deficient14_sound row⟩
  by_contra hn
  exact (fourteen_complement verified row h hn) bad

theorem exact_thirteen_classification
    (verified : ∀ f ∈ positive13Rows, ¬HasDeficientExtension (maskFamily 9 f))
    (row : List ℕ) (h : row ∈ keep13) :
    HasDeficientExtension (maskFamily 9 row) ↔ row ∈ deficient13Rows := by
  refine ⟨fun bad => ?_, deficient13_sound row⟩
  by_contra hn
  exact (thirteen_complement verified row h hn) bad

#print axioms exact_fourteen_classification
#print axioms exact_thirteen_classification

end ThreeProblems.FCAnchors

