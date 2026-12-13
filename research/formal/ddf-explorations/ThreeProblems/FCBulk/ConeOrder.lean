import FCBulk.ConeIndex

namespace ThreeProblems.FCBulk
open ThreeProblems.FCDual
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny

theorem sortedSources {available wanted : List Nat} (h : goodSources available)
    (eq : available.mergeSort = wanted) : goodSources wanted := by
  intro i hi
  rw [←eq] at hi
  exact h i ((List.mergeSort_perm available _).mem_iff.mp hi)

theorem selectedSources {available wanted : List Nat} (h : goodSources available)
    (p : Nat → Bool) (eq : (available.filter p).mergeSort = wanted) : goodSources wanted := by
  apply sortedSources (available := available.filter p) _ eq
  intro i hi
  exact h i (List.mem_filter.mp hi).1

theorem selectedEight {available wanted : List Nat} (h : goodSources available)
    (inc : wanted.all (fun i => available.contains i) = true)
    (lo : wanted.all (fun i => decide (345 ≤ i)) = true) (i : Nat) (hi : i ∈ wanted) :
    ¬HasDeficientExtension (maskFamily 8 (smallEightRow i)) :=
  sourceOnEight (of_decide_eq_true (List.all_eq_true.mp lo i hi))
    (h i (List.contains_iff_mem.mp (List.all_eq_true.mp inc i hi)))

end ThreeProblems.FCBulk
