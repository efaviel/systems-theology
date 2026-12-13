import DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny

/-!
# Transporting a certificate through a point injection

The larger family may contain extra generators. All original points outside
the selected image become auxiliary points of the smaller extension.
-/

namespace DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCDual

open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny

variable {m n : ℕ} {G : Family (Fin m)} {H : Family (Fin n)}

/-- Pull a deficient extension back along an arbitrary injection of supports. -/
theorem pullback_deficient (e : Fin m ↪ Fin n)
    (contains : ∀ a ∈ G, a.map e ∈ H) (bad : HasDeficientExtension H) :
    HasDeficientExtension G := by
  obtain ⟨T, _, _, A, blocks, closed, rare⟩ := bad
  let f : T ⊕ Fin n → (T ⊕ Fin n) ⊕ Fin m := fun z =>
    if h : ∃ j, Sum.inr (e j) = z then .inr h.choose else .inl z
  let back : (T ⊕ Fin n) ⊕ Fin m → T ⊕ Fin n := Sum.elim id (fun j => .inr (e j))
  have inv : Function.LeftInverse back f := by
    intro z
    unfold f
    split
    · rename_i h
      exact h.choose_spec
    · rfl
  let p : T ⊕ Fin n ↪ (T ⊕ Fin n) ⊕ Fin m := ⟨f, inv.injective⟩
  have orig (j : Fin m) : p (.inr (e j)) = .inr j := by
    have h : ∃ k, (Sum.inr (e k) : T ⊕ Fin n) = .inr (e j) := ⟨j, rfl⟩
    change f _ = _
    rw [show f (.inr (e j)) = .inr h.choose from dite_eq_left h]
    exact congrArg Sum.inr (e.injective (Sum.inr.inj h.choose_spec))
  let lift : Finset (T ⊕ Fin n) ↪ Finset ((T ⊕ Fin n) ⊕ Fin m) :=
    ⟨Finset.map p, Finset.map_injective p⟩
  refine ⟨T ⊕ Fin n, inferInstance, inferInstance, A.map lift, ?_, ?_, ?_⟩
  · intro a ha
    refine Finset.mem_map.mpr ⟨_, blocks _ (contains a ha), ?_⟩
    change ((∅ : Finset T).disjSum (a.map e)).map p = _
    rw [Finset.empty_disjSum, Finset.empty_disjSum, Finset.map_map, Finset.map_map]
    congr 1
    ext j
    exact orig j
  · intro u hu v hv
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hu
    obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hv
    exact Finset.mem_map.mpr ⟨a ∪ b, closed a ha b hb, Finset.map_union ..⟩
  · intro j
    rw [Finset.filter_map, Finset.card_map, Finset.card_map]
    have h : ∀ s : Finset (T ⊕ Fin n), (.inr j : (T ⊕ Fin n) ⊕ Fin m) ∈ lift s ↔
        .inr (e j) ∈ s := by
      intro s
      change Sum.inr j ∈ s.map p ↔ _
      rw [← orig j, Finset.mem_map']
    simpa only [Function.comp_apply, h] using rare (e j)

/-- One verified weight vector rules out every deficient extension of any
larger family in which all generator images occur. -/
theorem embedding_forces (e : Fin m ↪ Fin n) (contains : ∀ a ∈ G, a.map e ∈ H)
    (w : Fin m → ℝ) (nonneg : ∀ i, 0 ≤ w i) (positive : ∃ i, 0 < w i)
    (ok : TestsNonnegative G w) : ¬HasDeficientExtension H := by
  intro bad
  have h := pullback_deficient e contains bad
  rw [deficient_extension_iff_strict_separator, ← poonen_nonFC_iff_strict_separator] at h
  exact h ⟨w, nonneg, positive, ok⟩

end DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCDual

