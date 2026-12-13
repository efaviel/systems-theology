import DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCProjection.ExceptionalModels

/-! Counting the four exceptional families by a list of adjacent triples. -/

namespace FCProjection

open Finset
open FCAsym (deg)

def SourceModel.realized {α : Type*} [DecidableEq α] (M : SourceModel)
    (e : Fin M.width ↪ α) : Finset (Finset α) :=
  M.family.image (Finset.map e)

theorem SourceModel.occurs_iff_realized {α : Type*} [DecidableEq α] (M : SourceModel)
    (H : Finset (Finset α)) : M.Occurs H ↔ ∃ e, M.realized e ⊆ H := by
  rw [M.occurs_iff_family]
  simp [SourceModel.realized, image_subset_iff]

def step {α : Type*} [DecidableEq α] (H A : Finset (Finset α)) : Finset (Finset α) :=
  A.biUnion fun T => T.biUnion fun x => H.filter (x ∈ ·)

private theorem mem_step {α : Type*} [DecidableEq α] {H A : Finset (Finset α)} {T : Finset α} :
    T ∈ step H A ↔ ∃ U ∈ A, ∃ x ∈ U, T ∈ H ∧ x ∈ T := by
  simp [step]

private theorem step_sub {α : Type*} [DecidableEq α] (H A : Finset (Finset α)) :
    step H A ⊆ H := by
  intro U h
  obtain ⟨_,_,_,_,hU,_⟩ := mem_step.mp h
  exact hU

private theorem root_exists (M : SourceModel) (hM : M ∈ exceptionalModels) :
    ∃ T ∈ M.family, M.family ⊆ step M.family (step M.family {T}) := by
  simp [exceptionalModels] at hM
  rcases hM with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem map_step {α β : Type*} [DecidableEq α] [DecidableEq β] (e : α ↪ β)
    {H A : Finset (Finset α)} {K B : Finset (Finset β)}
    (hH : ∀ T ∈ H, T.map e ∈ K) (hA : ∀ T ∈ A, T.map e ∈ B) :
    ∀ T ∈ step H A, T.map e ∈ step K B := by
  intro T ht
  obtain ⟨U,hU,x,hx,hT,hxT⟩ := mem_step.mp ht
  exact mem_step.mpr ⟨U.map e,hA U hU,e x,mem_map.mpr ⟨x,hx,rfl⟩,hH T hT,mem_map.mpr ⟨x,hxT,rfl⟩⟩

noncomputable def exceptionShapes {α : Type*} [DecidableEq α]
    (H : Finset (Finset α)) : Finset (Finset (Finset α)) := by
  classical
  exact H.powerset.filter fun A =>
    ∃ M ∈ exceptionalModels, ∃ e : Fin M.width ↪ α, M.realized e = A

theorem mem_exceptionShapes {α : Type*} [DecidableEq α] {H : Finset (Finset α)}
    {A : Finset (Finset α)} : A ∈ exceptionShapes H ↔
    A ⊆ H ∧ ∃ M ∈ exceptionalModels, ∃ e : Fin M.width ↪ α, M.realized e = A := by
  classical
  simp [exceptionShapes]

theorem exception_nonempty {α : Type*} [DecidableEq α] {H : Finset (Finset α)}
    {A : Finset (Finset α)} (hA : A ∈ exceptionShapes H) : A.Nonempty := by
  obtain ⟨_,M,hM,e,rfl⟩ := mem_exceptionShapes.mp hA
  obtain ⟨T,hT,_⟩ := root_exists M hM
  exact ⟨_,mem_image_of_mem _ hT⟩

/-- Other triples through any of the three points of T. -/
def neighbors {α : Type} [DecidableEq α] (H : Finset (Finset α)) (T : Finset α) :=
  (step H {T}).erase T

private theorem neighbor_bound {α : Type} [DecidableEq α] {H : Finset (Finset α)}
    (tri : ∀ T ∈ H, T.card = 3) (degree : ∀ x, deg H x ≤ 3)
    {T : Finset α} (hT : T ∈ H) : (neighbors H T).card ≤ 6 := by
  have sub : neighbors H T ⊆ T.biUnion (fun x => (H.filter (x ∈ ·)).erase T) := by
    intro S hs
    obtain ⟨ne,m⟩ := mem_erase.mp hs
    obtain ⟨U,u,x,hx,i,j⟩ := mem_step.mp m
    rw [mem_singleton.mp u] at hx
    exact mem_biUnion.mpr ⟨x,hx,mem_erase.mpr ⟨ne,mem_filter.mpr ⟨i,j⟩⟩⟩
  refine (card_le_card sub).trans (card_biUnion_le.trans ?_)
  calc
    _ ≤ ∑ _x ∈ T, 2 := by
      apply sum_le_sum
      intro x hx
      rw [card_erase_of_mem (mem_filter.mpr ⟨hT,hx⟩)]
      exact Nat.sub_le_sub_right (degree x) 1
    _ = 6 := by simp [tri T hT]

private theorem shape_template (M : SourceModel) (h : M ∈ exceptionalModels) :
    ∃ T ∈ M.family, ∃ U ∈ neighbors M.family T, ∃ V ∈ neighbors M.family T,
      ∃ W ∈ neighbors M.family T ∪ neighbors M.family U, M.family = {T,U,V,W} := by
  simp [exceptionalModels] at h
  rcases h with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem map_neighbor {α β : Type} [DecidableEq α] [DecidableEq β] (e : α ↪ β)
    {H : Finset (Finset α)} {K : Finset (Finset β)}
    (sub : ∀ T ∈ H, T.map e ∈ K) {T U : Finset α}
    (m : U ∈ neighbors H T) : U.map e ∈ neighbors K (T.map e) :=
  mem_erase.mpr ⟨(map_injective e).ne (mem_erase.mp m).1,
    map_step e sub (by simp) U (mem_erase.mp m).2⟩

/-- An exceptional family has a generating list T,U,V,W. Two slots meet T,
and the last meets T or U. Repetition handles both three-triple models.
Each fixed root therefore gives at most 6 × 6 × 12 lists. -/
theorem exceptionShapes_card {α : Type} [DecidableEq α] (H : Finset (Finset α))
    (tri : ∀ T ∈ H, T.card = 3) (degree : ∀ x, deg H x ≤ 3) :
    (exceptionShapes H).card ≤ H.card * 432 := by
  classical
  let N := neighbors H
  have sub : exceptionShapes H ⊆ H.biUnion (fun T => (N T).biUnion (fun U =>
      (N T).biUnion (fun V => (N T ∪ N U).image (fun W => ({T,U,V,W} : Finset (Finset α)))))) := by
    intro A hA
    obtain ⟨s,M,hM,e,rfl⟩ := mem_exceptionShapes.mp hA
    obtain ⟨T,t,U,u,V,v,W,w,eq⟩ := shape_template M hM
    have inc (B) (hb : B ∈ M.family) : B.map e ∈ H := s (mem_image_of_mem _ hb)
    refine mem_biUnion.mpr ⟨T.map e,inc T t,mem_biUnion.mpr
      ⟨U.map e,map_neighbor e inc u,mem_biUnion.mpr ⟨V.map e,map_neighbor e inc v,
        mem_image.mpr ⟨W.map e,?_,?_⟩⟩⟩⟩
    · exact mem_union.mpr ((mem_union.mp w).imp (map_neighbor e inc) (map_neighbor e inc))
    · simp [SourceModel.realized,eq]
  refine (card_le_card sub).trans (card_biUnion_le.trans ?_)
  calc
    _ ≤ ∑ _T ∈ H, 432 := by
      apply sum_le_sum
      intro T ht
      have t : (N T).card ≤ 6 := neighbor_bound tri degree ht
      apply card_biUnion_le.trans
      calc
        _ ≤ ∑ _U ∈ N T, 72 := by
          apply sum_le_sum
          intro U hu
          have u : (N U).card ≤ 6 :=
            neighbor_bound tri degree (step_sub H _ (mem_erase.mp hu).2)
          apply card_biUnion_le.trans
          calc
            _ ≤ ∑ _V ∈ N T, 12 := sum_le_sum fun _ _ =>
              card_image_le.trans ((card_union_le _ _).trans (Nat.add_le_add t u))
            _ ≤ 72 := by simp; omega
        _ ≤ 432 := by simp; omega
    _ = _ := by simp

end FCProjection
