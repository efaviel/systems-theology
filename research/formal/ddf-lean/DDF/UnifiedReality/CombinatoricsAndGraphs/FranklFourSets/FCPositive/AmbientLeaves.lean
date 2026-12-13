import DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCStructure.CommonLift
import DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCAsym.SingletonOrdering

/-! Extract distinct common satellite coordinates disjoint from a spanning old model. -/

namespace FCPositive.Ambient

open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCStructure.CommonLift
open Finset

variable {α : Type} [Fintype α] [DecidableEq α]

def common {v : ℕ} (G : Family α) (H : Family (Fin v)) (e : Fin v ↪ α) : Finset α :=
  univ.filter fun x => ∀ T ∈ H, x ∈ FCAsym.leafSet G (T.map e)

theorem common_lt {v t : ℕ} {G : Family α} (nf : PoonenNonFC G) (e : Fin v ↪ α)
    {H : Family (Fin v)} {w : Fin v → ℕ} (hne : H.Nonempty)
    (span : ∀ i, ∃ E ∈ H, i ∈ E) (positive : 0 < ∑ i, w i) (root : RootPoint H w)
    (large : 2 ^ (v+1) * (∑ i, w i) ≤ t) : (common G H e).card < t := by
  classical
  apply Nat.lt_of_not_ge
  intro many
  let C := common G H e
  have hc : t ≤ Fintype.card ↥C := by simpa [C] using many
  let g : Fin t ↪ ↥C := (Fin.castLEEmb hc).trans (Fintype.equivFin ↥C).symm.toEmbedding
  have leaf (j : Fin t) (E : Finset (Fin v)) (hE : E ∈ H) :
      (g j : α) ∈ FCAsym.leafSet G (E.map e) :=
    (mem_filter.mp (g j).property).2 E hE
  have separate (j : Fin t) (i : Fin v) : (g j : α) ≠ e i := by
    obtain ⟨E,hE,hi⟩ := span i
    have absent := (mem_filter.mp (leaf j E hE)).2.1
    exact fun eq => absent (eq ▸ mem_map.mpr ⟨i,hi,rfl⟩)
  let join : Fin v ⊕ Fin t ↪ α := ⟨Sum.elim e (fun j => (g j : α)),by
    rintro (i|j) (k|l) eq
    · exact congrArg Sum.inl (e.injective eq)
    · exact (separate l i eq.symm).elim
    · exact (separate j k eq).elim
    · exact congrArg Sum.inr (g.injective (Subtype.ext eq))⟩
  have mapped (E : Finset (Fin v)) (j : Fin t) :
      (E.disjSum {j}).map join = insert (g j : α) (E.map e) := by
    ext x
    constructor
    · intro hit
      obtain ⟨z,hz,rfl⟩ := mem_map.mp hit
      cases z with
      | inl i => exact mem_insert_of_mem (mem_map.mpr ⟨i,inl_mem_disjSum.mp hz,rfl⟩)
      | inr l =>
        obtain rfl := mem_singleton.mp (inr_mem_disjSum.mp hz)
        exact mem_insert_self _ _
    · intro hit
      rcases mem_insert.mp hit with eq | old
      · subst x
        exact mem_map.mpr ⟨Sum.inr j,inr_mem_disjSum.mpr (mem_singleton_self j),rfl⟩
      · obtain ⟨i,hi,rfl⟩ := mem_map.mp old
        exact mem_map.mpr ⟨Sum.inl i,inl_mem_disjSum.mpr hi,rfl⟩
  apply (from_rootPoint hne positive root (by simpa only [Fintype.card_fin] using large) join G ?_) nf
  intro E hE j
  rw [mapped]
  exact (mem_filter.mp (leaf j E hE)).2.2


end FCPositive.Ambient
