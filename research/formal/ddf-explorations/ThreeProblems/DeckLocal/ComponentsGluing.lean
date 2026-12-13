import DeckLocal.ComponentsCancel
import Mathlib.Data.Set.Card

/-! Removing and replacing a recognized factor of a directed relation. -/

namespace DeckLocal.Components

open scoped Classical

variable {A B C D : Type}

noncomputable def cutIso {r : A → A → Prop} {S : Set A} {lr rl : Prop}
    (h : matchesCut lr rl r S) : join lr rl (restrict r S) (restrict r Sᶜ) ≃r r where
  toEquiv := Equiv.Set.sumCompl S
  map_rel_iff' := by
    rintro (x|x) (y|y)
    · rfl
    · exact (h x.val x.property y.val y.property).1
    · exact (h y.val y.property x.val x.property).2
    · rfl

def joinCongr {a : A → A → Prop} {b : B → B → Prop} {c : C → C → Prop}
    {d : D → D → Prop} (lr rl : Prop) (e : a ≃r c) (f : b ≃r d) :
    join lr rl a b ≃r join lr rl c d where
  toEquiv := Equiv.sumCongr e.toEquiv f.toEquiv
  map_rel_iff' := by
    rintro (x|x) (y|y)
    · exact e.map_rel_iff
    · rfl
    · rfl
    · exact f.map_rel_iff

theorem counts_congr {r : A → A → Prop} {s : B → B → Prop} {t : C → C → Prop}
    {u : D → D → Prop} {k : ℕ} (e : r ≃r t) (f : s ≃r u)
    (counts : CountsThrough k r s) : CountsThrough k t u := by
  intro I inst p cap
  exact (Nat.card_congr ((RelIso.refl p).relEmbeddingCongr e)).symm.trans
    ((counts I p cap).trans (Nat.card_congr ((RelIso.refl p).relEmbeddingCongr f)))

theorem compare_occurrences {I : Type} [Fintype I] [Finite A] [Finite B]
    {r : A → A → Prop} {s : B → B → Prop} {k : ℕ} (h : CountsThrough k r s)
    (p : I → I → Prop) (cap : Fintype.card I ≤ k) :
    Nonempty (p ↪r r) ↔ Nonempty (p ↪r s) := by
  have ct := h I p cap
  constructor
  · intro ne
    exact (Nat.card_pos_iff.mp (ct ▸ (Nat.card_pos_iff.mpr ⟨ne,inferInstance⟩ : 0 < Nat.card (p ↪r r)))).1
  · intro ne
    exact (Nat.card_pos_iff.mp (ct.symm ▸ (Nat.card_pos_iff.mpr ⟨ne,inferInstance⟩ : 0 < Nat.card (p ↪r s)))).1

theorem strip_common [Finite A] [Finite B] {r : A → A → Prop} {s : B → B → Prop}
    {S : Set A} {T : Set B} {lr rl : Prop} {k : ℕ}
    (hs : matchesCut lr rl r S) (ht : matchesCut lr rl s T)
    (shared : restrict r S ≃r restrict s T) (h : CountsThrough k r s) :
    CountsThrough k (restrict r Sᶜ) (restrict s Tᶜ) := by
  apply cancel_left (a:=restrict r S) (lr:=lr) (rl:=rl)
  exact counts_congr (cutIso hs).symm
    ((cutIso ht).symm.trans (joinCongr lr rl shared.symm (RelIso.refl _))) h

theorem glue_iso {r : A → A → Prop} {s : B → B → Prop} {S : Set A} {T : Set B}
    {lr rl : Prop} (hs : matchesCut lr rl r S) (ht : matchesCut lr rl s T)
    (left : restrict r S ≃r restrict s T) (right : restrict r Sᶜ ≃r restrict s Tᶜ) :
    Nonempty (r ≃r s) :=
  ⟨(cutIso hs).symm.trans ((joinCongr lr rl left right).trans (cutIso ht))⟩

/-- A shared factor can be larger than the card budget. If its complement
fits on one card, the entire directed order is recovered. -/
theorem reconstruct_with_common [Finite A] [Finite B]
    {r : A → A → Prop} {s : B → B → Prop} {S : Set A} {T : Set B}
    {lr rl : Prop} {k : ℕ} (hs : matchesCut lr rl r S) (ht : matchesCut lr rl s T)
    (left : restrict r S ≃r restrict s T) (h : CountsThrough k r s)
    (size : Nat.card A = Nat.card B) (budget : Sᶜ.ncard ≤ k) :
    Nonempty (r ≃r s) := by
  classical
  let := Fintype.ofFinite A
  let := Fintype.ofFinite B
  have eq : S.ncard=T.ncard := Nat.card_congr left.toEquiv
  have rem : Sᶜ.ncard=Tᶜ.ncard := by rw [Set.ncard_compl,Set.ncard_compl,size,eq]
  obtain ⟨right⟩ := reconstruct_full (strip_common hs ht left h)
    (by simpa only [Set.fintypeCard_eq_ncard] using budget)
    (by simpa only [Set.fintypeCard_eq_ncard] using rem)
  exact glue_iso hs ht left right

end DeckLocal.Components
