import KLocal.Pair

/-!
# One positions after the first zero on a certified path

The N mutable bits sit between the prefix 01 and the terminal 1. The
first missing position is N for the complete code. Each permitted move
can only remove positions from the set of ones beyond this first zero.
-/

namespace ThreeProblems.KProof.CertifiedPath

open DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyTheorem38AndAllRunsElimination
open DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyConjecture313CompleteProof

def word (N : ℕ) (s : Finset ℕ) : List Bool :=
  false :: true :: ((List.range N).map (fun i => decide (i ∈ s)) ++ [true])

private theorem exists_gap (N : ℕ) (s : Finset ℕ) : ∃ i : ℕ, N ≤ i ∨ i ∉ s :=
  ⟨N,Or.inl le_rfl⟩

def firstGap (N : ℕ) (s : Finset ℕ) := Nat.find (exists_gap N s)

def later (N : ℕ) (s : Finset ℕ) : Finset ℕ := s.filter (firstGap N s < ·)

theorem gap_le (N : ℕ) (s : Finset ℕ) : firstGap N s ≤ N :=
  Nat.find_min' (exists_gap N s) (Or.inl le_rfl)

theorem mem_before (N : ℕ) (s : Finset ℕ) {i : ℕ} (hi : i < firstGap N s) :
    i ∈ s := by
  by_contra hn
  exact (Nat.find_min (exists_gap N s) hi) (Or.inr hn)

theorem at_gap (N : ℕ) (s : Finset ℕ) (hs : s ⊆ Finset.range N) :
    firstGap N s ∉ s := by
  intro hm
  have hl := Finset.mem_range.mp (hs hm)
  rcases Nat.find_spec (exists_gap N s) with h|h
  · exact (not_le.mpr hl) h
  · exact h hm

private theorem gap_of_prefix (N : ℕ) (s : Finset ℕ) (a : ℕ) (ha : a ≤ N)
    (hmiss : a ∉ s) (hpre : ∀ i < a, i ∈ s) : firstGap N s = a := by
  apply le_antisymm (Nat.find_min' (exists_gap N s) (Or.inr hmiss))
  by_contra! hh
  change firstGap N s < a at hh
  rcases Nat.find_spec (exists_gap N s) with h | h
  · change N ≤ firstGap N s at h
    omega
  · exact h (hpre _ hh)

private theorem equal_of_head_later {N : ℕ} {s t : Finset ℕ}
    (hs : s ⊆ Finset.range N) (ht : t ⊆ Finset.range N)
    (ha : firstGap N s = firstGap N t) (hb : later N s = later N t) : s = t := by
  ext i
  rcases lt_trichotomy i (firstGap N s) with h | h | h
  · exact ⟨fun _ => mem_before _ _ (ha ▸ h), fun _ => mem_before _ _ h⟩
  · subst i
    exact ⟨fun hm => False.elim (at_gap _ _ hs hm),
      fun hm => False.elim (at_gap _ _ ht (ha ▸ hm))⟩
  · have hh := Finset.ext_iff.mp hb i
    simpa only [later, Finset.mem_filter, ha, ha ▸ h, and_true] using hh

/-- Insert at the first gap, delete the last initial one, or delete a
later one. The latter never includes the terminal hub in this indexing. -/
inductive Candidate (N : ℕ) (s : Finset ℕ) : Finset ℕ → Prop
  | fill (hi : firstGap N s < N) : Candidate N s (insert (firstGap N s) s)
  | trim (i : ℕ) (hi : i+1 = firstGap N s) : Candidate N s (s.erase i)
  | drop (i : ℕ) (hi : firstGap N s < i) (hm : i ∈ s) : Candidate N s (s.erase i)

theorem later_subset {N : ℕ} {s t : Finset ℕ}
    (hs : s ⊆ Finset.range N) (hm : Candidate N s t) : later N t ⊆ later N s := by
  intro z hz
  cases hm with
  | fill hi =>
    obtain ⟨hz,hlt⟩ := Finset.mem_filter.mp hz
    have ht : insert (firstGap N s) s ⊆ Finset.range N :=
      Finset.insert_subset (Finset.mem_range.mpr hi) hs
    have hl : firstGap N s ≤ firstGap N (insert (firstGap N s) s) := by
      by_contra! h
      exact at_gap _ _ ht (Finset.mem_insert_of_mem (mem_before _ _ h))
    have h := hl.trans_lt hlt
    exact Finset.mem_filter.mpr ⟨(Finset.mem_insert.mp hz).resolve_left (ne_of_gt h),h⟩
  | trim i hi =>
    have head : firstGap N (s.erase i) = i := by
      apply gap_of_prefix _ _ _ (by have := gap_le N s; omega) (Finset.notMem_erase _ _)
      intro k hk
      exact Finset.mem_erase.mpr ⟨ne_of_lt hk,mem_before N s (by omega)⟩
    obtain ⟨hz,hlt⟩ := Finset.mem_filter.mp hz
    rw [head] at hlt
    have hz' := Finset.mem_of_mem_erase hz
    have hne : z ≠ firstGap N s := fun he => at_gap N s hs (he ▸ hz')
    exact Finset.mem_filter.mpr ⟨hz',by omega⟩
  | drop i hi _ =>
    have head : firstGap N (s.erase i) = firstGap N s := by
      apply gap_of_prefix _ _ _ (gap_le N s) (fun h => at_gap N s hs (Finset.mem_of_mem_erase h))
      intro k hk
      exact Finset.mem_erase.mpr ⟨ne_of_lt (hk.trans hi), mem_before _ _ hk⟩
    obtain ⟨hz,hlt⟩ := Finset.mem_filter.mp hz
    exact Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase hz,head ▸ hlt⟩

private theorem tail_size {N : ℕ} {s : Finset ℕ} (hs : s ⊆ Finset.range N) :
    (later N s).card ≤ N - (firstGap N s + 1) := by
  have hsub : later N s ⊆ Finset.Ico (firstGap N s + 1) N := by
    intro z hz
    obtain ⟨hz,hl⟩ := Finset.mem_filter.mp hz
    exact Finset.mem_Ico.mpr ⟨hl,Finset.mem_range.mp (hs hz)⟩
  simpa only [Nat.card_Ico] using Finset.card_le_card hsub

/-- States with the same two cardinalities along a decreasing sequence
of later-one sets must have the same mutable bits. -/
theorem path_classes_inj {N steps : ℕ} (s : Fin (steps+1) → Finset ℕ)
    (valid : ∀ i, s i ⊆ Finset.range N)
    (moves : ∀ i : Fin steps, Candidate N (s i.castSucc) (s i.succ))
    (inc : ∀ i : Fin steps, graphK (thresholdGraph (word N (s i.castSucc))) <
        graphK (thresholdGraph (word N (s i.succ)))) :
    Function.Injective (fun i => (firstGap N (s i), (later N (s i)).card)) := by
  have mono : Antitone (fun i => later N (s i)) :=
    Fin.antitone_iff_succ_le.mpr (fun i => later_subset (valid _) (moves i))
  have strict : StrictMono (fun i => graphK (thresholdGraph (word N (s i)))) :=
    Fin.strictMono_iff_lt_succ.mpr inc
  intro i j hij
  have ha := (Prod.mk.inj hij).1
  have hb := (Prod.mk.inj hij).2
  apply strict.injective
  rcases le_total i j with h|h
  · exact congrArg (fun t => graphK (thresholdGraph (word N t)))
      (equal_of_head_later (valid i) (valid j) ha (Finset.eq_of_subset_of_card_le (mono h) hb.le).symm)
  · exact congrArg (fun t => graphK (thresholdGraph (word N t)))
      (equal_of_head_later (valid i) (valid j) ha (Finset.eq_of_subset_of_card_le (mono h) hb.ge))

theorem class_size {N : ℕ} {s : Finset ℕ} (hs : s ⊆ Finset.range N) :
    firstGap N s + (later N s).card < N ∨ (firstGap N s = N ∧ (later N s).card = 0) := by
  have h := tail_size hs
  have h' := gap_le N s
  omega

end ThreeProblems.KProof.CertifiedPath
