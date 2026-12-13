import DeckLocal.FiberSplit

/-! The first distinguishing test for the exchange of two upper ordinal summands. -/
namespace DeckLocal.Fiber

open scoped Classical

theorem count_iso_source {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]
    {p : Rel α} {q : Rel β} (r : Rel γ) (e : p ≃r q) : count p r = count q r := by
  let ee : (p ↪r r) ≃ (q ↪r r) := {
    toFun := fun f => e.symm.toRelEmbedding.trans f
    invFun := fun f => e.toRelEmbedding.trans f
    left_inv := by intro f; ext x; exact congrArg f (e.symm_apply_apply x)
    right_inv := by intro f; ext x; exact congrArg f (e.apply_symm_apply x) }
  exact congrArg (fun a : ℕ => (a : ℤ)) (Nat.card_congr ee)

theorem count_iso_target {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]
    (r : Rel α) {p : Rel β} {q : Rel γ} (e : p ≃r q) : count r p = count r q := by
  let ee : (r ↪r p) ≃ (r ↪r q) := {
    toFun := fun f => f.trans e.toRelEmbedding
    invFun := fun f => f.trans e.symm.toRelEmbedding
    left_inv := by intro f; ext x; exact e.symm_apply_apply (f x)
    right_inv := by intro f; ext x; exact e.apply_symm_apply (f x) }
  exact congrArg (fun a : ℕ => (a : ℤ)) (Nat.card_congr ee)

theorem count_all {α β : Type} [Fintype α] [Fintype β] (P : α → Prop)
    (hp : ∀ x, P x) (r : Rel α) (s : Rel β) :
    count (fun a b : Subtype P => r a.val b.val) s = count r s := by
  let e : Subtype P ≃ α := {
    toFun := Subtype.val
    invFun := fun a => ⟨a,hp a⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  exact count_iso_source s { toEquiv := e, map_rel_iff' := Iff.rfl }

theorem count_none {α β : Type} [Fintype α] [Fintype β] (P : α → Prop)
    (hp : ∀ x, ¬P x) (r : Rel α) (s : Rel β) :
    count (fun a b : Subtype P => r a.val b.val) s = 1 := by
  let : IsEmpty (Subtype P) := ⟨fun x => hp x.val x.property⟩
  let : Unique ((fun a b : Subtype P => r a.val b.val) ↪r s) := {
    default := {
      toFun := isEmptyElim
      inj' := fun x => isEmptyElim x
      map_rel_iff' := fun {x _} => isEmptyElim x }
    uniq := fun f => RelEmbedding.ext fun x => isEmptyElim x }
  simp [count,Nat.card_eq_fintype_card]

def Connected {α : Type} [Fintype α] (r : Rel α) : Prop :=
  ∀ U : Finset α, Cut r False U → U = ∅ ∨ U = Finset.univ

theorem ordinal_connected {α β : Type} [Fintype α] [Fintype β] [Nonempty α] [Nonempty β]
    (r : Rel α) (s : Rel β) : Connected (join True r s) := by
  intro U hu
  have across (x : α) (y : β) : Sum.inl x ∈ U ↔ Sum.inr y ∈ U := by
    constructor
    · intro hx
      by_contra hy
      exact (hu _ hx _ hy).1.mp trivial
    · intro hy
      by_contra hx
      exact (hu _ hy _ hx).2 trivial
  let x₀ := Classical.choice (inferInstance : Nonempty α)
  let y₀ := Classical.choice (inferInstance : Nonempty β)
  by_cases h : Sum.inl x₀ ∈ U
  · right
    apply Finset.eq_univ_of_forall
    rintro (x | y)
    · exact (across x y₀).mpr ((across x₀ y₀).mp h)
    · exact (across x₀ y).mp h
  · left
    apply Finset.eq_empty_iff_forall_notMem.mpr
    rintro (x | y) hx
    · exact h ((across x₀ y₀).mpr ((across x y₀).mp hx))
    · exact h ((across x₀ y).mpr hx)

theorem count_disjoint {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ] [Nonempty α]
    (r : Rel α) (s : Rel β) (t : Rel γ) (h : Connected r) :
    count r (join False s t) = count r s + count r t := by
  let u : {U : Finset α // Cut r False U} := ⟨Finset.univ,fun _ _ y hy => (hy (Finset.mem_univ y)).elim⟩
  let e : {U : Finset α // Cut r False U} := ⟨∅,fun x hx => (Finset.notMem_empty x hx).elim⟩
  have hdiff : u ≠ e := by
    intro he
    exact Finset.univ_nonempty.ne_empty (congrArg Subtype.val he)
  have hset : (Finset.univ : Finset {U : Finset α // Cut r False U}) = {u,e} := by
    ext c
    obtain hc | hc := h c.val c.property
    · have he : c = e := Subtype.ext hc
      simp [he]
    · have he : c = u := Subtype.ext hc
      simp [he]
  rw [count_join, hset, Finset.sum_pair hdiff]
  change count (InRel r Finset.univ) s * count (OutRel r Finset.univ) t +
    count (InRel r ∅) s * count (OutRel r ∅) t = _
  rw [count_all _ (fun x => Finset.mem_univ x), count_none _ (fun x h => h (Finset.mem_univ x)),
    count_none _ (fun x => Finset.notMem_empty x), count_all _ (fun x => Finset.notMem_empty x)]
  ring

/-- At every order below the first discrepancy all labelled pattern counts agree. -/
def AgreeBelow {α β : Type} [Fintype α] [Fintype β] (p : Rel α) (q : Rel β) (d : ℕ) : Prop :=
  ∀ (θ : Type) [Fintype θ], Fintype.card θ < d → ∀ h : Rel θ, count h p = count h q

private noncomputable def leftSet (α β : Type) [Fintype α] : Finset (α ⊕ β) :=
  Finset.univ.map (Function.Embedding.inl : α ↪ α ⊕ β)

private theorem left_mem {α β : Type} [Fintype α] (x : α) :
    (Sum.inl x : α ⊕ β) ∈ leftSet α β := Finset.mem_map.mpr ⟨x,Finset.mem_univ _,rfl⟩

private theorem right_out {α β : Type} [Fintype α] (x : β) :
    (Sum.inr x : α ⊕ β) ∉ leftSet α β := by
  rintro hx
  obtain ⟨v,_,h⟩ := Finset.mem_map.mp hx
  cases h

private theorem left_cut {α β : Type} [Fintype α] (p : Rel α) (q : Rel β) :
    Cut (join True p q) True (leftSet α β) := by
  rintro (x | x) hx (y | y) hy
  · exact (hy (left_mem y)).elim
  · exact ⟨Iff.rfl,id⟩
  · exact (right_out x hx).elim
  · exact (right_out x hx).elim

private theorem left_count {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]
    (p : Rel α) (q : Rel β) (r : Rel γ) :
    count (InRel (join True p q) (leftSet α β)) r = count p r := by
  let e := Equiv.ofBijective (fun x : α => (⟨Sum.inl x,left_mem x⟩ : leftSet α β)) (by
    constructor
    · intro x y h
      exact Sum.inl.inj (congrArg Subtype.val h)
    · rintro ⟨x,hx⟩
      obtain ⟨a,_,rfl⟩ := Finset.mem_map.mp hx
      exact ⟨a,rfl⟩)
  exact (count_iso_source r { toEquiv := e, map_rel_iff' := fun {_ _} => Iff.rfl }).symm

private theorem right_count {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]
    (p : Rel α) (q : Rel β) (r : Rel γ) :
    count (OutRel (join True p q) (leftSet α β)) r = count q r := by
  let e := Equiv.ofBijective (fun x : β => (⟨Sum.inr x,right_out x⟩ : {x // x ∉ leftSet α β})) (by
    constructor
    · intro x y h
      exact Sum.inr.inj (congrArg Subtype.val h)
    · rintro ⟨(x | x),hx⟩
      · exact (hx (left_mem x)).elim
      · exact ⟨x,rfl⟩)
  exact (count_iso_source r { toEquiv := e, map_rel_iff' := fun {_ _} => Iff.rfl }).symm

/-- A four-block exchange has a nonzero product at the sum of the two first
distinguishing orders. The test is the ordinal sum of the distinguishing patterns. -/
theorem rectangle_difference {α β γ δ ι κ : Type}
    [Fintype α] [Fintype β] [Fintype γ] [Fintype δ] [Fintype ι] [Fintype κ]
    [Nonempty ι] [Nonempty κ] (a : Rel α) (b : Rel β) (c : Rel γ) (d : Rel δ)
    (x : Rel ι) (y : Rel κ) (hx : AgreeBelow a c (Fintype.card ι))
    (hy : AgreeBelow b d (Fintype.card κ)) :
    count (join True x y) (join False (join True a b) (join True c d)) -
      count (join True x y) (join False (join True a d) (join True c b)) =
      (count x a - count x c) * (count y b - count y d) := by
  let R := join True x y
  let L := leftSet ι κ
  let z : {U : Finset (ι ⊕ κ) // Cut R True U} := ⟨L,left_cut x y⟩
  rw [count_disjoint _ _ _ (ordinal_connected x y), count_disjoint _ _ _ (ordinal_connected x y)]
  change count R (join True a b) + count R (join True c d) -
    (count R (join True a d) + count R (join True c b)) = _
  rw [count_join, count_join, count_join, count_join, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Finset.sum_eq_single z]
  · dsimp only [z,R,L]
    simp only [left_count x y, right_count x y]
    ring
  · intro w _ hw
    have hc : w.val.card ≠ Fintype.card ι := by
      intro h
      apply hw
      apply Subtype.ext
      apply cut_eq_of_card R w.property z.property
      simpa [z,L,leftSet] using h
    by_cases hc' : w.val.card < Fintype.card ι
    · rw [hx _ (by simpa using hc') _]
      ring
    · have hcard : Fintype.card {u // u ∉ w.val} < Fintype.card κ := by
        rw [Fintype.card_subtype_compl, Fintype.card_coe, Fintype.card_sum]
        have hsub := Finset.card_le_univ w.val
        rw [Fintype.card_sum] at hsub
        omega
      rw [hy _ hcard (OutRel R w.val)]
      ring
  · simp

#print axioms count_disjoint
#print axioms rectangle_difference

end DeckLocal.Fiber

