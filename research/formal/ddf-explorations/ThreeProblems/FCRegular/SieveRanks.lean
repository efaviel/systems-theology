import FCRegular.Sieve

/-! A projected color chart certifies an upper bound on the number of actual sieve rounds. -/

namespace ThreeProblems.FCRegular.Sieve

open ThreeProblems.FCSearch

private theorem hasTriangle_mono {g h : Pairs} (sub : g ⊆ h) {p : Edge} (hp : hasTriangle g p) :
    hasTriangle h p := by
  obtain ⟨q,hq,eq,hr⟩ := hp
  exact ⟨q,sub hq,eq,sub hr⟩

private theorem step_mono (ch : TriangleChart) {s t : Candidates} (h : s ⊆ t) :
    step ch s ⊆ step ch t := by
  have inc : graph ch s ⊆ graph ch t := by
    intro e he
    obtain ⟨u,hu,he⟩ := Finset.mem_biUnion.mp he
    exact Finset.mem_biUnion.mpr ⟨u,h hu,he⟩
  intro u hu
  obtain ⟨hs,ht⟩ := Finset.mem_filter.mp hu
  exact Finset.mem_filter.mpr ⟨h hs,fun p hp => hasTriangle_mono inc (ht p hp)⟩

theorem layers_mono (ch : TriangleChart) {s t : Candidates} (h : s ⊆ t) (k : ℕ) :
    layer ch s k ⊆ layer ch t k := by
  induction k with
  | zero => exact h
  | succ k ih => exact step_mono ch ih

theorem layer_add (ch : TriangleChart) (s : Candidates) (a b : ℕ) :
    layer ch s (a+b) = layer ch (layer ch s a) b := by
  induction b with
  | zero => rfl
  | succ b ih => exact congrArg (step ch) ih

theorem empty_of_projected (ch projected : TriangleChart) (f : ℕ → ℕ)
    (roots : ∀ B i j, projected.rooted B i j = f (ch.rooted B i j))
    (s : Candidates) (N : ℕ) (rows : ∀ B ∈ s, ∃ k < N, projected.Admitted B k) :
    layer ch s N = ∅ := by
  have active (k : ℕ) : ∀ B ∈ layer ch s k, ∃ m, k ≤ m ∧ m < N ∧ projected.Admitted B m := by
    induction k with
    | zero =>
      intro B hB
      obtain ⟨m,hm,ha⟩ := rows B hB
      exact ⟨m,Nat.zero_le _,hm,ha⟩
    | succ k ih =>
      have arc {p : Edge} (he : p ∈ graph ch (layer ch s k)) :
          projected.arc k (f p.1) (f p.2) := by
        obtain ⟨U,hu,hp⟩ := Finset.mem_biUnion.mp he
        obtain ⟨⟨i,j⟩,hij,rfl⟩ := Finset.mem_image.mp hp
        obtain ⟨m,hl,_,ha⟩ := ih U hu
        simpa only [roots] using ha.1 k hl i j (Finset.mem_filter.mp hij).2
      intro B hb
      obtain ⟨hin,htri⟩ := Finset.mem_filter.mp hb
      obtain ⟨m,hm,hr,ha⟩ := ih B hin
      refine ⟨m,?_,hr,ha⟩
      by_contra! lo
      have eq : m=k := by omega
      obtain ⟨i,j,hij,hsep⟩ := ha.2
      have pair : (ch.rooted B i j,ch.rooted B j i) ∈ rowEdges ch B :=
        Finset.mem_image.mpr ⟨(i,j),by simp [hij],rfl⟩
      obtain ⟨p,hp,hleft,hright⟩ := htri _ pair
      have a := arc hp
      have b := arc hright
      rw [hleft] at a
      apply hsep (f p.2)
      · simpa only [roots,eq] using a
      · simpa only [roots,eq] using b
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro B hB
  obtain ⟨m,hl,hr,_⟩ := active N B hB
  omega

#print axioms empty_of_projected

end ThreeProblems.FCRegular.Sieve
