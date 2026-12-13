import FCBulk.ConeRegistry

namespace ThreeProblems.FCBulk
open ThreeProblems.FCDual
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny

set_option maxRecDepth 200000
set_option maxHeartbeats 0

theorem fromFullIndex {i : Nat} (all : goodSources (List.range' 1 2699))
    (lo : 1 ≤ i) (hi : i ≤ 2699) : goodSource i :=
  all i (List.mem_range'.mpr ⟨i-1,by omega,by simp; omega⟩)

theorem foundation_seven_of_checked (all : goodSources (List.range' 1 2699))
    (A : List Nat) (ha : A ∈ FCExact.Seven.positive) :
    ¬HasDeficientExtension (maskFamily 7 A) := by
  obtain ⟨i,hi,rfl⟩ := Array.mem_iff_getElem.mp ha
  have ie : i < 344 := hi
  have h := fromFullIndex (i := i+1) all (by omega) (by omega)
  simpa [goodSource,show i+1<345 by omega,Array.getElem?_eq_getElem hi] using h

theorem foundation_seven_of_seven (all : goodSources (List.range' 1 344))
    (A : List Nat) (ha : A ∈ FCExact.Seven.positive) :
    ¬HasDeficientExtension (maskFamily 7 A) := by
  obtain ⟨i,hi,rfl⟩ := Array.mem_iff_getElem.mp ha
  have ie : i < 344 := hi
  have h := all (i+1) (List.mem_range'.mpr ⟨i,ie,by simp; omega⟩)
  simpa [goodSource,show i+1<345 by omega,Array.getElem?_eq_getElem hi] using h

theorem foundation_eight_of_checked (all : goodSources (List.range' 1 2699))
    (A : List Nat) (ha : A ∈ FCExact.Eight.positive) :
    ¬HasDeficientExtension (maskFamily 8 A) := by
  obtain ⟨i,hi,rfl⟩ := Array.mem_iff_getElem.mp ha
  have ie : i < 939 := hi
  have h := sourceOnEight (i := 345+i) (by omega)
    (fromFullIndex all (by omega) (by omega))
  simpa [smallEightRow,show 345+i<1284 by omega, Array.getElem?_eq_getElem hi] using h

theorem foundation_eight_of_eight (all : goodSources (List.range' 345 939))
    (A : List Nat) (ha : A ∈ FCExact.Eight.positive) :
    ¬HasDeficientExtension (maskFamily 8 A) := by
  obtain ⟨i,hi,rfl⟩ := Array.mem_iff_getElem.mp ha
  have ie : i < 939 := hi
  have h := sourceOnEight (i := 345+i) (by omega)
    (all _ (List.mem_range'.mpr ⟨i,ie,by simp⟩))
  simpa [smallEightRow,show 345+i<1284 by omega,Array.getElem?_eq_getElem hi] using h

theorem supplement_of_checked (all : goodSources (List.range' 1 2699))
    (A : List Nat) (ha : A ∈ supplement) :
    ¬HasDeficientExtension (maskFamily 8 A) := by
  obtain ⟨i,hi,rfl⟩ := Array.mem_iff_getElem.mp ha
  have ie : i < 1416 := hi
  have h := sourceOnEight (i := 1284+i) (by omega)
    (fromFullIndex all (by omega) (by omega))
  simpa [smallEightRow,show ¬1284+i<1284 by omega,Array.getElem?_eq_getElem hi] using h

end ThreeProblems.FCBulk
