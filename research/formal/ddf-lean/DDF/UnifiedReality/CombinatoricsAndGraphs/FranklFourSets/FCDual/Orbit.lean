import DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCDual.Flow

/-!
# Symmetry reduction for omitted rooted intervals

Changing labels must preserve the generators, point weights and both sets of
branch decisions. Every omitted member of an orbit can then be moved to its
representative. A second change of labels fixing this representative suffices
to reduce the possible roots.
-/

namespace DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCDual

open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny

variable {α : Type} [Fintype α] [DecidableEq α]

def rename (e : Equiv.Perm α) (B : Family α) : Family α :=
  B.map e.finsetCongr.toEmbedding

structure Preserves (e : Equiv.Perm α) (G yes no : Family α) (w : α → ℝ) : Prop where
  generators : rename e G = G
  included : rename e yes = yes
  omitted : rename e no = no
  weights : ∀ i, w (e i) = w i

omit [Fintype α] [DecidableEq α] in
@[simp] theorem mem_rename (e : Equiv.Perm α) (B : Family α) (s : Finset α) :
    e.finsetCongr s ∈ rename e B ↔ s ∈ B :=
  Finset.mem_map' e.finsetCongr.toEmbedding

omit [Fintype α] in
theorem rename_rooted (e : Equiv.Perm α) (s : Finset α) (i : α) :
    rename e (rootedInterval s i) = rootedInterval (e.finsetCongr s) (e i) := by
  ext t
  obtain ⟨u, rfl⟩ := e.finsetCongr.surjective t
  rw [mem_rename]
  simp [rootedInterval]

omit [Fintype α] in
theorem rename_stable (e : Equiv.Perm α) {G B : Family α} (h : StableTest G B) :
    StableTest (rename e G) (rename e B) := by
  have step {H : Family α} (k : ∀ s ∈ B, ∀ t ∈ H, s ∪ t ∈ B)
      (s) (hs : s ∈ rename e B) (t) (ht : t ∈ rename e H) : s ∪ t ∈ rename e B := by
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hs
    obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp ht
    exact Finset.mem_map.mpr ⟨a ∪ b, k a ha b hb, Finset.map_union ..⟩
  exact ⟨step h.1, step h.2⟩

variable {G yes no : Family α} {w : α → ℝ}

theorem transport_node {e : Equiv.Perm α} (he : Preserves e G yes no w)
    (extra : Family α) (bound : NodeBound G yes (no ∪ rename e extra) w) :
    NodeBound G yes (no ∪ extra) w := by
  intro B hb hy hn
  have hstable := rename_stable e hb
  rw [he.generators] at hstable
  have hp : yes ⊆ rename e B := by
    intro s hs
    obtain ⟨u, rfl⟩ := e.finsetCongr.surjective s
    rw [← he.included, mem_rename] at hs
    exact (mem_rename _ _ _).mpr (hy hs)
  have hm : Disjoint (no ∪ rename e extra) (rename e B) := by
    rw [Finset.disjoint_left]
    intro s hs hs'
    obtain ⟨u, rfl⟩ := e.finsetCongr.surjective s
    rw [← he.omitted, Finset.mem_union, mem_rename, mem_rename] at hs
    exact Finset.disjoint_left.mp hn (Finset.mem_union.mpr hs) ((mem_rename _ _ _).mp hs')
  have h := bound (rename e B) hstable hp hm
  rw [← share_exchange, rename, Finset.sum_map] at h
  rw [← share_exchange]
  have cost (s : Finset α) : share w (e.finsetCongr s) = share w s := by
    unfold share
    rw [← Equiv.sum_comp e (fun i => w i * (if i ∈ e.finsetCongr s then (1 : ℝ) else -1))]
    simp [he.weights]
  simpa only [Equiv.coe_toEmbedding, cost] using h

/-- Whole-orbit inclusion and representative omission are exhaustive. -/
theorem branch_orbit (orbit : Family α) (s : Finset α)
    (move : ∀ t ∈ orbit, ∃ e, Preserves e G yes no w ∧ e.finsetCongr t = s)
    (pos : NodeBound G (yes ∪ orbit) no w)
    (neg : NodeBound G yes (no ∪ {s}) w) :
    NodeBound G yes no w := by
  intro B hb hy hn
  by_cases h : orbit ⊆ B
  · exact pos B hb (Finset.union_subset hy h) hn
  · obtain ⟨t, ht, hmiss⟩ := Finset.not_subset.mp h
    obtain ⟨e, he, het⟩ := move t ht
    have p : NodeBound G yes (no ∪ {t}) w := by
      apply transport_node he
      have ht' : rename e {t} = {s} := by simp [rename, het]
      rwa [ht']
    exact p B hb hy (Finset.disjoint_union_left.mpr ⟨hn, by simpa⟩)

/-- The second reduction uses only label changes fixing the omitted set. -/
theorem branch_root_orbits (orbit : Family α) (s : Finset α) (roots : Finset α)
    (eligible : ∃ i ∈ s, ∀ a ∈ G, a ⊆ s → i ∉ a)
    (move : ∀ t ∈ orbit, ∃ e, Preserves e G yes no w ∧ e.finsetCongr t = s)
    (fix : ∀ i ∈ s, (∀ a ∈ G, a ⊆ s → i ∉ a) →
      ∃ e, Preserves e G yes no w ∧ e.finsetCongr s = s ∧ e i ∈ roots)
    (pos : NodeBound G (yes ∪ orbit) no w)
    (neg : ∀ i ∈ roots, NodeBound G yes (no ∪ rootedInterval s i) w) :
    NodeBound G yes no w := by
  apply branch_orbit orbit s move pos
  apply branch_on_root s eligible
  · intro B _ hy hn
    exact (Finset.disjoint_left.mp hn (Finset.mem_union_right _ (Finset.mem_singleton_self s))
      (hy (Finset.mem_insert_self ..))).elim
  · intro i hi hgi B hb hy hn
    obtain ⟨e, he, hs, hroot⟩ := fix i hi hgi
    have hh : NodeBound G yes (no ∪ rootedInterval s i) w := by
      apply transport_node he
      rw [rename_rooted, hs]
      exact neg _ hroot
    apply hh B hb hy
    exact Disjoint.mono_left (Finset.union_subset_union Finset.subset_union_left
      (Finset.Subset.refl _)) hn

end DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCDual

