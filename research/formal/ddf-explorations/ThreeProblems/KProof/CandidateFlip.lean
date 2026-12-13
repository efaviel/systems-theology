import KProof.CandidateSets

/-! # Each of the set operations changes one mutable bit of the threshold code -/

namespace ThreeProblems.KProof.CertifiedPath

open DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyConjecture313CompleteProof
open ThreeProblems.KLocal

/-- Every interior bit string is represented by its set of one positions. -/
theorem all_interiors (xs : List Bool) :
    ∃ s ⊆ Finset.range xs.length, word xs.length s = false :: true :: (xs ++ [true]) := by
  let s := (Finset.range xs.length).filter (fun i => xs[i]? = some true)
  refine ⟨s,Finset.filter_subset _ _,?_⟩
  have hm : (List.range xs.length).map (fun i => decide (i ∈ s)) = xs := by
    apply List.ext_getElem (by simp)
    intro i hi hix
    simp only [List.getElem_map, List.getElem_range]
    have h : i < xs.length := hix
    simp only [s,Finset.mem_filter,Finset.mem_range,h,true_and,List.getElem?_eq_getElem h]
    cases xs[i] <;> decide
  rw [word,hm]

private theorem word_split (N i : ℕ) (s : Finset ℕ) (hi : i < N) :
    word N s = (false :: true :: ((List.range i).map fun z => decide (z ∈ s))) ++
      decide (i ∈ s) :: (((List.range' (i+1) (N-(i+1))).map fun z => decide (z ∈ s)) ++ [true]) := by
  have he : List.range N = List.range i ++ i :: List.range' (i+1) (N-(i+1)) := by
    rw [List.range_eq_range',List.range_eq_range']
    rw [show N = i + ((N-(i+1))+1) by omega, ← List.range'_append_1, List.range'_succ]
    congr 3 <;> omega
  rw [word,he]
  simp only [List.map_append,List.map_cons,List.append_assoc,List.cons_append]

private theorem flip_shape (N i : ℕ) (s t : Finset ℕ) (hi : i < N)
    (changed : decide (i ∈ t) = !decide (i ∈ s))
    (same : ∀ z, z ≠ i → (z ∈ t ↔ z ∈ s)) :
    word N t = flipBitAt (word N s) (i+2) := by
  have hpre : (List.range i).map (fun z => decide (z ∈ t)) =
      (List.range i).map (fun z => decide (z ∈ s)) := by
    apply List.map_congr_left
    intro z hz
    simp only [same z (ne_of_lt (List.mem_range.mp hz))]
  have hsuf : (List.range' (i+1) (N-(i+1))).map (fun z => decide (z ∈ t)) =
      (List.range' (i+1) (N-(i+1))).map (fun z => decide (z ∈ s)) := by
    apply List.map_congr_left
    intro z hz
    have h := List.left_le_of_mem_range' hz
    simp only [same z (by omega)]
  rw [word_split N i s hi, word_split N i t hi, hpre, hsuf, changed]
  symm
  convert flip_split _ _ _ using 2
  simp

theorem candidate_flip (N : ℕ) (s t : Finset ℕ) (hs : s ⊆ Finset.range N)
    (h : Candidate N s t) :
    ∃ i, 2 ≤ i ∧ i+1 < (word N s).length ∧ word N t = flipBitAt (word N s) i := by
  have hlen : (word N s).length = N+3 := by simp [word]
  cases h with
  | fill hi =>
    refine ⟨firstGap N s+2,by omega,by omega,?_⟩
    apply flip_shape _ _ _ _ hi
    · simp [at_gap N s hs]
    · intro z hz
      simp [hz]
  | trim i h =>
    have hh := gap_le N s
    have hi : i < N := by omega
    refine ⟨i+2,by omega,by omega,?_⟩
    apply flip_shape _ _ _ _ hi
    · simp [mem_before N s (show i < firstGap N s by omega)]
    · intro z hz
      simp [hz]
  | drop i _ hm =>
    have hi := Finset.mem_range.mp (hs hm)
    refine ⟨i+2,by omega,by omega,?_⟩
    apply flip_shape _ _ _ _ hi
    · simp [hm]
    · intro z hz
      simp [hz]

end ThreeProblems.KProof.CertifiedPath
