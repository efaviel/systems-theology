import DeckLocal.Components
import Mathlib.Basic.Finite.Sum

/-! Cancellation of a common factor in bounded-size induced pattern counts. -/

namespace DeckLocal.Components

open scoped Classical

variable {I A B C : Type}

instance (priority := 100) finiteEmb [Finite I] [Finite A] (p : I → I → Prop) (a : A → A → Prop) :
    Finite (p ↪r a) := Finite.of_injective _ RelEmbedding.coe_fn_injective

/-- All labeled induced pattern counts up to the specified card budget. -/
def CountsThrough (k : ℕ) (b : B → B → Prop) (c : C → C → Prop) : Prop :=
  ∀ (I : Type) [Fintype I] (p : I → I → Prop), Fintype.card I ≤ k →
    Nat.card (p ↪r b) = Nat.card (p ↪r c)

noncomputable def coefficient (lr rl : Prop) (p : I → I → Prop) (a : A → A → Prop)
    (S : Set I) : ℕ := Nat.card {_l : restrict p S ↪r a // matchesCut lr rl p S}

theorem card_join [Fintype I] [Finite A] [Finite B] (lr rl : Prop)
    (p : I → I → Prop) (a : A → A → Prop) (b : B → B → Prop) :
    Nat.card (p ↪r join lr rl a b) =
      ∑ S : Set I, coefficient lr rl p a S * Nat.card (restrict p Sᶜ ↪r b) := by
  classical
  let f := @leftSet I A B lr rl p a b
  let : ∀ S : Set I, Finite {x // f x = S} := fun _ => inferInstance
  rw [Nat.card_congr (Equiv.sigmaFiberEquiv f).symm,Nat.card_sigma]
  apply Finset.sum_congr rfl
  intro S _
  exact (Nat.card_congr (fiberEquiv (lr:=lr) (rl:=rl) (p:=p) (a:=a) (b:=b) S)).trans
    (Nat.card_prod _ _)

private theorem coefficient_empty (lr rl : Prop) (p : I → I → Prop) (a : A → A → Prop) :
    coefficient lr rl p a ∅ = 1 := by
  apply Nat.card_eq_one_iff_exists.mpr
  refine ⟨⟨RelEmbedding.ofIsEmpty _ _,fun _ hx => hx.elim⟩,?_⟩
  intro u
  apply Subtype.ext
  ext x
  exact isEmptyElim x

private theorem full_term (p : I → I → Prop) (b : B → B → Prop) :
    Nat.card (restrict p (∅ : Set I)ᶜ ↪r b) = Nat.card (p ↪r b) := by
  let e : restrict p (∅ : Set I)ᶜ ≃r p :=
    ⟨Equiv.subtypeUnivEquiv (fun i => Set.notMem_empty i),Iff.rfl⟩
  exact Nat.card_congr (e.relEmbeddingCongr (RelIso.refl b))

/-- Equal truncated decks cancel any common parallel factor or either
orientation of a common ordinal factor, preserving the original budget. -/
theorem cancel_left [Finite A] [Finite B] [Finite C] {k : ℕ}
    {lr rl : Prop} {a : A → A → Prop} {b : B → B → Prop} {c : C → C → Prop}
    (whole : CountsThrough k (join lr rl a b) (join lr rl a c)) : CountsThrough k b c := by
  classical
  have go (n : ℕ) : ∀ (I : Type) [Fintype I] (p : I → I → Prop), Fintype.card I = n →
      n ≤ k → Nat.card (p ↪r b) = Nat.card (p ↪r c) := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro I inst p hI hk
      let wb (S : Set I) := coefficient lr rl p a S * Nat.card (restrict p Sᶜ ↪r b)
      let wc (S : Set I) := coefficient lr rl p a S * Nat.card (restrict p Sᶜ ↪r c)
      have eqs := whole I p (hI.le.trans hk)
      rw [card_join,card_join] at eqs
      change (∑ S, wb S) = ∑ S, wc S at eqs
      have smaller : ∑ S ∈ Finset.univ.erase (∅ : Set I), wb S =
          ∑ S ∈ Finset.univ.erase (∅ : Set I), wc S := by
        apply Finset.sum_congr rfl
        intro S hs
        have hn : S.Nonempty := Set.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hs).1
        have lt : Fintype.card ↥(Sᶜ : Set I) < Fintype.card I := by
          apply Fintype.card_lt_of_injective_not_surjective Subtype.val Subtype.val_injective
          intro surj
          obtain ⟨x,hx⟩ := hn
          obtain ⟨z,ez⟩ := surj x
          exact z.property (ez.symm ▸ hx)
        exact congrArg (coefficient lr rl p a S * ·) (ih _ (lt.trans_eq hI) ↥(Sᶜ : Set I)
          (restrict p Sᶜ) rfl (lt.le.trans (hI.le.trans hk)))
      rw [←Finset.sum_erase_add _ wb (Finset.mem_univ (∅ : Set I)),
        ←Finset.sum_erase_add _ wc (Finset.mem_univ (∅ : Set I)),smaller] at eqs
      have last := Nat.add_left_cancel eqs
      simpa only [wb,wc,coefficient_empty,one_mul,full_term] using last
  intro I inst p hk
  exact go _ I p rfl hk

theorem counts_embed [Fintype B] [Finite C] {b : B → B → Prop} {c : C → C → Prop}
    {k : ℕ} (h : CountsThrough k b c) (size : Fintype.card B ≤ k) : Nonempty (b ↪r c) := by
  have pos : 0 < Nat.card (b ↪r b) := Nat.card_pos
  rw [h B b size] at pos
  exact (Nat.card_pos_iff.mp pos).1

theorem reconstruct_full [Fintype B] [Fintype C] {b : B → B → Prop} {c : C → C → Prop}
    {k : ℕ} (h : CountsThrough k b c) (size : Fintype.card B ≤ k)
    (sameSize : Fintype.card B = Fintype.card C) : Nonempty (b ≃r c) := by
  obtain ⟨e⟩ := counts_embed h size
  exact ⟨RelIso.ofSurjective e ((Fintype.bijective_iff_injective_and_card e).mpr
    ⟨e.injective,sameSize⟩).2⟩

end DeckLocal.Components
