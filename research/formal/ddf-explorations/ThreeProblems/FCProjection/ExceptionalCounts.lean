import FCProjection.ExceptionalModels

/-! The four common-satellite obstructions each lie within two triple
intersections of one of their source triples. High triple degree controls
the number of possible source families uniformly in the ambient size. -/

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

private theorem step_bound {α : Type} [DecidableEq α] (H A : Finset (Finset α))
    (tri : ∀ T ∈ A, T.card = 3) (degree : ∀ x, deg H x ≤ 3) :
    (step H A).card ≤ A.card*9 := by
  apply card_biUnion_le.trans
  calc
    _ ≤ ∑ _T ∈ A, 9 := by
      apply sum_le_sum
      intro T hT
      apply card_biUnion_le.trans
      calc
        _ ≤ ∑ _x ∈ T, 3 := sum_le_sum fun x _ => degree x
        _ = _ := by simp [tri T hT]
    _ = _ := by simp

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

private theorem realized_near {α : Type*} [DecidableEq α] {H : Finset (Finset α)}
    (M : SourceModel) (hM : M ∈ exceptionalModels) (e : Fin M.width ↪ α)
    (sub : M.realized e ⊆ H) :
    ∃ R ∈ H, M.realized e ⊆ step H (step H {R}) := by
  obtain ⟨T,hT,ball⟩ := root_exists M hM
  have inc (U : Finset (Fin M.width)) (hU : U ∈ M.family) : U.map e ∈ H :=
    sub (mem_image_of_mem _ hU)
  refine ⟨T.map e,inc T hT,?_⟩
  intro U hU
  obtain ⟨V,hV,rfl⟩ := mem_image.mp hU
  apply map_step e inc _ V (ball hV)
  apply map_step e inc
  simp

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

theorem exceptionShapes_card {α : Type} [DecidableEq α] (H : Finset (Finset α))
    (tri : ∀ T ∈ H, T.card = 3) (degree : ∀ x, deg H x ≤ 3) :
    (exceptionShapes H).card ≤ H.card * 2^81 := by
  classical
  have sub : exceptionShapes H ⊆ H.biUnion fun T => (step H (step H {T})).powerset := by
    intro A hA
    obtain ⟨s,M,hM,e,rfl⟩ := mem_exceptionShapes.mp hA
    obtain ⟨T,hT,close⟩ := realized_near M hM e s
    exact mem_biUnion.mpr ⟨T,hT,mem_powerset.mpr close⟩
  refine (card_le_card sub).trans (card_biUnion_le.trans ?_)
  calc
    _ ≤ ∑ _T ∈ H, 2^81 := by
      apply sum_le_sum
      intro T hT
      have a := step_bound H {T} (by simpa using tri T hT) degree
      have b := step_bound H (step H {T}) (fun U hU => tri U (step_sub H _ hU)) degree
      rw [card_powerset]
      apply Nat.pow_le_pow_right (by decide : 0 < 2)
      simp only [card_singleton,one_mul] at a
      omega
    _ = _ := by simp

#print axioms exceptionShapes_card

end FCProjection

