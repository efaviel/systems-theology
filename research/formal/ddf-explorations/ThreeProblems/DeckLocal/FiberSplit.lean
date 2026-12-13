import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic

/-! Splitting induced embeddings over the two parts of a disjoint or ordinal sum. -/
namespace DeckLocal.Fiber

open scoped Classical

abbrev Rel (α : Type) := α → α → Prop

/-- For a true crossing relation every vertex of the first part precedes the second. -/
def join {α β : Type} (cross : Prop) (r : Rel α) (s : Rel β) : Rel (α ⊕ β)
  | .inl x, .inl y => r x y
  | .inr x, .inr y => s x y
  | .inl _, .inr _ => cross
  | .inr _, .inl _ => False

/-- Number of labelled induced copies of a finite relation. -/
noncomputable def count {α β : Type} (r : Rel α) (s : Rel β) : ℤ := Nat.card (r ↪r s)

def Cut {α : Type} (r : Rel α) (cross : Prop) (U : Finset α) : Prop :=
  ∀ x ∈ U, ∀ y ∉ U, (r x y ↔ cross) ∧ ¬r y x

abbrev InRel {α : Type} (r : Rel α) (U : Finset α) : Rel U :=
  fun x y => r x.val y.val

abbrev OutRel {α : Type} (r : Rel α) (U : Finset α) : Rel {x // x ∉ U} :=
  fun x y => r x.val y.val

abbrev Choice {α β γ : Type} (r : Rel α) (s : Rel β) (t : Rel γ) (cross : Prop) :=
  (U : {U : Finset α // Cut r cross U}) ×
    (InRel r U.val ↪r s) × (OutRel r U.val ↪r t)

private noncomputable def glue {α β γ : Type} {r : Rel α} {s : Rel β} {t : Rel γ} {cross : Prop}
    (d : Choice r s t cross) : r ↪r join cross s t where
  toFun x := if hx : x ∈ d.1.val then .inl (d.2.1 ⟨x,hx⟩) else .inr (d.2.2 ⟨x,hx⟩)
  inj' := by
    intro x y h
    dsimp only at h
    split_ifs at h with hx hy hy
    · exact congrArg Subtype.val (d.2.1.injective (Sum.inl.inj h))
    · exact congrArg Subtype.val (d.2.2.injective (Sum.inr.inj h))
  map_rel_iff' := by
    intro x y
    change join cross s t (if hx : x ∈ d.1.val then _ else _)
      (if hy : y ∈ d.1.val then _ else _) ↔ _
    split_ifs with hx hy hy
    · exact d.2.1.map_rel_iff
    · exact (d.1.property x hx y hy).1.symm
    · exact iff_of_false id (d.1.property y hy x hx).2
    · exact d.2.2.map_rel_iff

private theorem glue_tag {α β γ : Type} {r : Rel α} {s : Rel β} {t : Rel γ}
    {cross : Prop} (d : Choice r s t cross) (x : α) :
    (glue d x).isLeft = true ↔ x ∈ d.1.val := by
  change (if hx : x ∈ d.1.val then Sum.inl _ else Sum.inr _).isLeft = true ↔ _
  split_ifs <;> simp_all

private theorem glue_bijective {α β γ : Type} [Fintype α]
    (r : Rel α) (s : Rel β) (t : Rel γ) (cross : Prop) :
    Function.Bijective (@glue α β γ r s t cross) := by
  constructor
  · rintro ⟨⟨U,hu⟩, e, f⟩ ⟨⟨V,hv⟩, g, h⟩ eq
    have eq' (x : α) := DFunLike.congr_fun eq x
    have huv : U = V := by
      ext x
      change x ∈ (⟨⟨U,hu⟩, e, f⟩ : Choice r s t cross).1.val ↔
        x ∈ (⟨⟨V,hv⟩, g, h⟩ : Choice r s t cross).1.val
      rw [← glue_tag, ← glue_tag, eq' x]
    subst V
    have he : e = g := by
      ext x
      have hx := eq' x.val
      change (if hm : x.val ∈ U then Sum.inl (e ⟨_,hm⟩) else Sum.inr (f ⟨_,hm⟩)) =
        (if hm : x.val ∈ U then Sum.inl (g ⟨_,hm⟩) else Sum.inr (h ⟨_,hm⟩)) at hx
      simpa only [dite_eq_left x.property, Sum.inl.injEq] using hx
    have hf : f = h := by
      ext x
      have hx := eq' x.val
      change (if hm : x.val ∈ U then Sum.inl (e ⟨_,hm⟩) else Sum.inr (f ⟨_,hm⟩)) =
        (if hm : x.val ∈ U then Sum.inl (g ⟨_,hm⟩) else Sum.inr (h ⟨_,hm⟩)) at hx
      simpa only [dite_eq_right x.property, Sum.inr.injEq] using hx
    cases he
    cases hf
    rfl
  · intro e
    let U := Finset.univ.filter fun x => (e x).isLeft
    have hu (x : α) : x ∈ U ↔ (e x).isLeft = true := by simp [U]
    have hl (x : U) : ∃ a : β, e x.val = Sum.inl a := by
      have hx := (hu x).mp x.property
      cases he : e x.val with
      | inl a => exact ⟨a,rfl⟩
      | inr b => simp [he] at hx
    have hr (x : {x // x ∉ U}) : ∃ a : γ, e x.val = Sum.inr a := by
      have hx := (hu x).not.mp x.property
      cases he : e x.val with
      | inl a => simp [he] at hx
      | inr b => exact ⟨b,rfl⟩
    choose left hleft using hl
    choose right hright using hr
    let f : InRel r U ↪r s := {
      toFun := left
      inj' := fun x y h => Subtype.ext (e.injective
        ((hleft x).trans ((congrArg Sum.inl h).trans (hleft y).symm)))
      map_rel_iff' := by
        intro x y
        change s (left x) (left y) ↔ r x.val y.val
        simpa only [hleft x,hleft y,join] using (e.map_rel_iff (a := x.val) (b := y.val)) }
    let g : OutRel r U ↪r t := {
      toFun := right
      inj' := fun x y h => Subtype.ext (e.injective
        ((hright x).trans ((congrArg Sum.inr h).trans (hright y).symm)))
      map_rel_iff' := by
        intro x y
        change t (right x) (right y) ↔ r x.val y.val
        simpa only [hright x,hright y,join] using (e.map_rel_iff (a := x.val) (b := y.val)) }
    have hc : Cut r cross U := by
      intro x hx y hy
      constructor
      · simpa only [hleft ⟨x,hx⟩, hright ⟨y,hy⟩, join] using
          (e.map_rel_iff (a := x) (b := y)).symm
      · intro h
        have h' := e.map_rel_iff.mpr h
        simp only [hright ⟨y,hy⟩, hleft ⟨x,hx⟩, join] at h'
    refine ⟨⟨⟨U,hc⟩,f,g⟩, ?_⟩
    ext x
    change (if hx : x ∈ U then Sum.inl (left ⟨x,hx⟩) else Sum.inr (right ⟨x,hx⟩)) = e x
    split_ifs with hx
    · exact (hleft ⟨x,hx⟩).symm
    · exact (hright ⟨x,hx⟩).symm

/-- Every induced embedding has a unique source cut and independent embeddings of its sides. -/
theorem count_join {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]
    (r : Rel α) (s : Rel β) (t : Rel γ) (cross : Prop) :
    count r (join cross s t) =
      ∑ u : {U : Finset α // Cut r cross U}, count (InRel r u.val) s * count (OutRel r u.val) t := by
  have h := Fintype.card_congr (Equiv.ofBijective _ (glue_bijective r s t cross))
  simpa only [count, Nat.card_eq_fintype_card, Choice, Fintype.card_sigma, Fintype.card_prod, Nat.cast_sum,
    Nat.cast_mul] using congrArg (fun k : ℕ => (k : ℤ)) h.symm

/-- The lower sides of any two ordinal cuts are nested. -/
theorem cuts_nested {α : Type} (r : Rel α) {U V : Finset α}
    (hu : Cut r True U) (hv : Cut r True V) : U ⊆ V ∨ V ⊆ U := by
  by_contra! hn
  obtain ⟨x,hx,hx'⟩ := Finset.not_subset.mp hn.1
  obtain ⟨y,hy,hy'⟩ := Finset.not_subset.mp hn.2
  exact (hu x hx y hy').2 ((hv y hy x hx').1.mpr trivial)

theorem cut_eq_of_card {α : Type} (r : Rel α) {U V : Finset α}
    (hu : Cut r True U) (hv : Cut r True V) (hc : U.card = V.card) : U = V := by
  rcases cuts_nested r hu hv with h | h
  · exact Finset.eq_of_subset_of_card_le h hc.ge
  · exact (Finset.eq_of_subset_of_card_le h hc.le).symm

#print axioms count_join

end DeckLocal.Fiber

