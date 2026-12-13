import DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCProjection.Profiles
import DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCProjection.TripleGraph
import DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCProjection.RowRealization

/-!
# From forbidden intersection profiles to actual source embeddings

On a degree-two triple system the numbers of private points and pairwise
intersection points determine the embedded family up to relabelling.
-/

namespace FCProjection

open Finset
open FCAsym (deg)

def SourceModel.indexRow (M : SourceModel) (i : Fin M.masks.length) : Finset (Fin M.width) :=
  M.row M.masks[i]

def SourceModel.Occurs {α : Type*} [DecidableEq α] (M : SourceModel)
    (F : Finset (Finset α)) : Prop :=
  ∃ e : Fin M.width ↪ α, ∀ i : Fin M.masks.length, (M.indexRow i).map e ∈ F

def SourceModel.family (M : SourceModel) : Finset (Finset (Fin M.width)) :=
  M.masks.toFinset.image M.row

theorem SourceModel.occurs_mono {α : Type*} [DecidableEq α] {M : SourceModel}
    {F H : Finset (Finset α)} (sub : F ⊆ H) : M.Occurs F → M.Occurs H := by
  rintro ⟨e,h⟩
  exact ⟨e,fun i => sub (h i)⟩

theorem SourceModel.occurs_iff_family {α : Type*} [DecidableEq α] (M : SourceModel)
    (F : Finset (Finset α)) :
    M.Occurs F ↔ ∃ e : Fin M.width ↪ α, ∀ T ∈ M.family, T.map e ∈ F := by
  constructor
  · rintro ⟨e,h⟩
    refine ⟨e,?_⟩
    intro T hT
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hT
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hb)
    exact h ⟨i,hi⟩
  · rintro ⟨e,h⟩
    refine ⟨e,fun i => h _ ?_⟩
    exact mem_image.mpr ⟨_,List.mem_toFinset.mpr (List.getElem_mem _),rfl⟩

private theorem metadata (M : SourceModel) (mem : M ∈ sourceModels) :
    (∀ i, (M.indexRow i).card = 3) ∧
    (∀ x, (RowRealization.support M.indexRow x).card ≤ 2) ∧
    (∀ x, ∃ i, x ∈ M.indexRow i) := by
  simp [sourceModels] at mem
  rcases mem with h | h | h | h | h | h | h | h | h | h | h | h <;> subst M <;> decide +kernel

private theorem pair_at {α β : Type*} (w : α → α → ℕ) (v : β → β → ℕ)
    (l : List α) (r : List β) (len : l.length = r.length)
    (eq : pairProfile w l = pairProfile v r) (i j : ℕ)
    (hij : i < j) (hj : j < l.length) :
    w (l[i]'(by omega)) (l[j]'hj) = v (r[i]'(by omega)) (r[j]'(by omega)) := by
  induction l generalizing r i j with
  | nil => simp at hj
  | cons a l ih =>
    cases r with
    | nil => simp at len
    | cons b r =>
      have size : l.length = r.length := by simpa using len
      have aeq : l.map (w a) ++ pairProfile w l = r.map (v b) ++ pairProfile v r := eq
      have ml : (l.map (w a)).length = (r.map (v b)).length := by simpa using size
      cases i with
      | zero =>
        cases j with
        | zero => omega
        | succ j =>
          have old := List.append_inj_left aeq ml
          have e := congrArg (fun s : List ℕ => s[j]?) old
          simpa [List.getElem?_eq_getElem (by simpa using hj : j < l.length),
            List.getElem?_eq_getElem (by simpa [← size] using hj : j < r.length)] using e
      | succ i =>
        cases j with
        | zero => omega
        | succ j =>
          exact ih r size (List.append_inj_right aeq ml) i j (by omega) (by simpa using hj)

/-- Excluding the point embeddings of the recorded source lists excludes
their intersection profiles in the degree-two hypergraph. -/
theorem avoids_of_no_sources {α : Type} [Fintype α] [DecidableEq α] {F : Finset (Finset α)}
    (triples : ∀ T ∈ F, T.card = 3) (degree : ∀ x, deg F x ≤ 2)
    (exclude : ∀ M ∈ sourceModels, ¬M.Occurs F) : AvoidsProfiles (TripleGraph.val (F := F)) := by
  classical
  intro M hM l nd len eq
  obtain ⟨sizes,degA,covered⟩ := metadata M hM
  let vertex (i : Fin M.masks.length) : ↥F := l[i.val]'(by rw [len]; exact i.isLt)
  let B := fun i : Fin M.masks.length => (vertex i).val
  have inj : Function.Injective vertex := by
    intro i j h
    apply Fin.ext
    exact nd.getElem_inj.mp h
  have Binj : Function.Injective B := Subtype.val_injective.comp inj
  have dB (x : α) : (RowRealization.support B x).card ≤ 2 := by
    have sub : (RowRealization.support B x).image B ⊆ F.filter (x ∈ ·) := by
      intro T ht
      obtain ⟨i,hi,rfl⟩ := mem_image.mp ht
      exact mem_filter.mpr ⟨(vertex i).property,(mem_filter.mp hi).2⟩
    have cnt := card_le_card sub
    rw [card_image_of_injective _ Binj] at cnt
    exact cnt.trans (degree x)
  have pair (i j : Fin M.masks.length) (hij : i < j) :
      (B i ∩ B j).card = (M.indexRow i ∩ M.indexRow j).card := by
    have h := pair_at (TripleGraph.val (F := F)) (fun i j => (M.row i ∩ M.row j).card)
      l M.masks len eq i.val j.val hij (by rw [len]; exact j.isLt)
    have ne : vertex i ≠ vertex j := fun eq => (ne_of_lt hij) (inj eq)
    change TripleGraph.val (vertex i) (vertex j) = _ at h
    rw [TripleGraph.val_of_ne ne] at h
    exact h
  have paired (i j : Fin M.masks.length) (ne : i ≠ j) :
      (M.indexRow i ∩ M.indexRow j).card = (B i ∩ B j).card := by
    rcases lt_or_gt_of_ne ne with h | h
    · exact (pair i j h).symm
    · simpa only [inter_comm (B i),inter_comm (M.indexRow i)] using (pair j i h).symm
  obtain ⟨e,sets⟩ := RowRealization.exists_embedding M.indexRow B
    (fun i => (sizes i).trans (triples _ (vertex i).property).symm)
    degA dB covered paired
  apply exclude M hM
  refine ⟨e,fun i => ?_⟩
  rw [sets i]
  exact (vertex i).property


end FCProjection
