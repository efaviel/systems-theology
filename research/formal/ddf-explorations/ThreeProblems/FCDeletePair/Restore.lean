import FCDeletePair.Pair
import FCSearch.IndexPool
import FCExact.Catalogue

/-! Sizes, uniformities and both labeled delete-one families of the restored family. -/

namespace ThreeProblems.FCDeletePair

open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyCaptureAndSingleBitConvexity
open ThreeProblems.FCExact.Catalogue ThreeProblems.FCSearch.Augment

private theorem last_old {n : ℕ} (b : Finset (Fin n)) : Fin.last n ∉ oldBlock b := by
  simp [oldBlock,Fin.castSucc_ne_last]

private theorem cast_old {n : ℕ} (i : Fin n) (b : Finset (Fin n)) :
    i.castSucc ∈ oldBlock b ↔ i ∈ b := by simp [oldBlock]

private theorem cast_mark {n : ℕ} (i : Fin n) (b : Finset (Fin n)) :
    i.castSucc ∈ markedBlock b ↔ i ∈ b := by
  rw [markedBlock,Finset.mem_insert,or_iff_right (Fin.castSucc_ne_last i),cast_old]

private theorem mem_pull {n : ℕ} (v : Fin (n+1)) (i : Fin n) (b : Finset (Fin (n+1))) :
    i ∈ pullbackSet v b ↔ v.succAbove i ∈ b := by
  simp only [pullbackSet,Finset.mem_filter,Finset.mem_univ,true_and]

theorem restore_card {n : ℕ} (B T : Family (Fin n)) : (restore B T).card = B.card+T.card := by
  have dis : Disjoint (B.image oldBlock) (T.image markedBlock) := by
    apply Finset.disjoint_left.mpr
    intro b h₁ h₂
    obtain ⟨s,_,rfl⟩ := Finset.mem_image.mp h₁
    obtain ⟨v,_,he⟩ := Finset.mem_image.mp h₂
    exact last_old s (he ▸ (show Fin.last n ∈ markedBlock v by simp [markedBlock]))
  change (B.image oldBlock ∪ T.image markedBlock).card=_
  have injectiveOld : Function.Injective (@oldBlock n) := Finset.map_injective Fin.castSuccEmb
  rw [Finset.card_union_of_disjoint dis,Finset.card_image_of_injective _ (marked_injective n),
    Finset.card_image_of_injective _ injectiveOld]

private theorem left_mem {n} (B T : Family (Fin n)) {b} (hb : b ∈ B) :
    oldBlock b ∈ restore B T := Finset.mem_union_left _ (Finset.mem_image_of_mem _ hb)

private theorem right_mem {n} (B T : Family (Fin n)) {b} (hb : b ∈ T) :
    markedBlock b ∈ restore B T := Finset.mem_union_right _ (Finset.mem_image_of_mem _ hb)

theorem uniform_pieces (C Y X W : Family (Fin 7)) (h : FourUniform (pairFamily C Y X W)) :
    (∀ b ∈ C, b.card = 4) ∧ (∀ b ∈ Y, b.card = 3) ∧
    (∀ b ∈ X, b.card = 3) ∧ (∀ b ∈ W, b.card = 2) := by
  have co {n} (b : Finset (Fin n)) : (oldBlock b).card = b.card := by simp [oldBlock]
  have cm {n} (b : Finset (Fin n)) : (markedBlock b).card = b.card+1 := by
    rw [markedBlock,Finset.card_insert_of_notMem (last_old b),co]
  refine ⟨fun b hb => ?_,fun b hb => ?_,fun b hb => ?_,fun b hb => ?_⟩
  · simpa only [co] using h _ (left_mem _ _ (left_mem C Y hb))
  · have e := h _ (left_mem _ _ (right_mem C Y hb))
    simp only [co,cm] at e
    omega
  · have e := h _ (right_mem _ _ (left_mem X W hb))
    simp only [co,cm] at e
    omega
  · have e := h _ (right_mem _ _ (right_mem X W hb))
    simp only [cm] at e
    omega

private theorem del_union {n : ℕ} (v : Fin (n+1)) (B T : Family (Fin (n+1))) :
    deleteVertexFamily v (B ∪ T) = deleteVertexFamily v B ∪ deleteVertexFamily v T := by
  simp [deleteVertexFamily,Finset.filter_union,Finset.image_union]

private theorem keep_image {α : Type*} [DecidableEq α] {n : ℕ}
    (v : Fin (n+1)) (A : Finset α) (f : α → Finset (Fin (n+1))) (g : α → Finset (Fin n))
    (outside : ∀ a, v ∉ f a) (pull : ∀ a, pullbackSet v (f a) = g a) :
    deleteVertexFamily v (A.image f) = A.image g := by
  unfold deleteVertexFamily
  rw [Finset.filter_eq_self.mpr (by
    intro b hb
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hb
    exact outside a),Finset.image_image]
  congr 1
  exact funext pull

private theorem drop_image {α : Type*} [DecidableEq α] {n : ℕ}
    (v : Fin (n+1)) (A : Finset α) (f : α → Finset (Fin (n+1)))
    (hit : ∀ a, v ∈ f a) : deleteVertexFamily v (A.image f) = ∅ := by
  unfold deleteVertexFamily
  rw [Finset.filter_eq_empty_iff.mpr (by
    intro b hb no
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hb
    exact no (hit a))]
  simp

theorem delete_last_restore {n : ℕ} (B T : Family (Fin n)) :
    deleteVertexFamily (Fin.last n) (restore B T) = B := by
  unfold restore
  rw [del_union,keep_image _ B oldBlock id last_old (by
    intro b
    ext i
    change i ∈ pullbackSet (Fin.last n) (oldBlock b) ↔ i ∈ b
    rw [mem_pull,Fin.succAbove_last_apply,cast_old]),
    drop_image _ T markedBlock (by intro b; simp [markedBlock])]
  simp

private abbrev seven : Fin 9 := (Fin.last 7).castSucc

private theorem skip_old (j : Fin 7) : seven.succAbove j.castSucc = j.castSucc.castSucc :=
  (by decide : ∀ i : Fin 7, seven.succAbove i.castSucc=i.castSucc.castSucc) j

private theorem skip_last : seven.succAbove (Fin.last 7) = Fin.last 8 := by decide

theorem delete_seven_pair (C Y X W : Family (Fin 7)) :
    deleteVertexFamily (Fin.last 7).castSucc (pairFamily C Y X W) = restore C X := by
  have oo (b : Finset (Fin 7)) : seven ∉ oldBlock (oldBlock b) := by
    exact (cast_old (Fin.last 7) (oldBlock b)).not.mpr (last_old b)
  have xo (b : Finset (Fin 7)) : seven ∉ markedBlock (oldBlock b) := by
    exact (cast_mark (Fin.last 7) (oldBlock b)).not.mpr (last_old b)
  have oy (b : Finset (Fin 7)) : seven ∈ oldBlock (markedBlock b) := by
    exact (cast_old (Fin.last 7) (markedBlock b)).mpr (Finset.mem_insert_self _ _)
  have xy (b : Finset (Fin 7)) : seven ∈ markedBlock (markedBlock b) := Finset.mem_insert_of_mem (oy b)
  have pull₀ (b : Finset (Fin 7)) : pullbackSet seven (oldBlock (oldBlock b)) = oldBlock b := by
    ext i
    induction i using Fin.lastCases with
    | last =>
      rw [mem_pull,skip_last]
      exact iff_of_false (last_old _) (last_old _)
    | cast i => rw [mem_pull,skip_old,cast_old]
  have pull₁ (b : Finset (Fin 7)) : pullbackSet seven (markedBlock (oldBlock b)) = markedBlock b := by
    ext i
    induction i using Fin.lastCases with
    | last =>
      rw [mem_pull,skip_last]
      exact iff_of_true (Finset.mem_insert_self _ _) (Finset.mem_insert_self _ _)
    | cast i => rw [mem_pull,skip_old,cast_mark,cast_old,cast_mark]
  unfold pairFamily restore
  simp only [Finset.image_union,Finset.image_image,del_union]
  rw [keep_image seven C (oldBlock ∘ oldBlock) oldBlock oo pull₀,
    drop_image seven Y (oldBlock ∘ markedBlock) oy,
    keep_image seven X (markedBlock ∘ oldBlock) markedBlock xo pull₁,
    drop_image seven W (markedBlock ∘ markedBlock) xy]
  simp

end ThreeProblems.FCDeletePair
