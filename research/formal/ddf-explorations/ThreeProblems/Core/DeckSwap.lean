import DeckLocal.ComponentsOrdinalData

/-! Ordinal block interchange raises the size of the indistinguishable
cards by one. This holds for all four choices of the two cross-relations;
the ordinal choice can preserve a genuine distinction between the hosts. -/

namespace ThreeProblems.Core.DeckSwap

open DeckLocal.Components Finset
open scoped BigOperators Classical
noncomputable section

variable {I A B : Type}

theorem coefficient_formula (lr rl : Prop) (p : I → I → Prop) (a : A → A → Prop) (S : Set I) :
    coefficient lr rl p a S = if matchesCut lr rl p S then Nat.card (restrict p S ↪r a) else 0 := by
  classical
  by_cases ok : matchesCut lr rl p S
  · rw [ite_eq_left ok]
    exact Nat.card_congr (Equiv.subtypeUnivEquiv fun _ => ok)
  · rw [ite_eq_right ok]
    have empty : IsEmpty {_l : restrict p S ↪r a // matchesCut lr rl p S} := ⟨fun u => ok u.2⟩
    exact Nat.card_eq_zero.mpr (Or.inl empty)

private theorem emptyEmb (p : I → I → Prop) (a : A → A → Prop) :
    Nat.card (restrict p (∅ : Set I) ↪r a)=1 := by
  apply Nat.card_eq_one_iff_exists.mpr
  refine ⟨RelEmbedding.ofIsEmpty _ _,?_⟩
  intro u
  ext x
  exact isEmptyElim x

private def embs (p : I → I → Prop) (a : A → A → Prop) (S : Set I) := Nat.card (restrict p S ↪r a)

private def summand (lr rl : Prop) (p : I → I → Prop) (a : A → A → Prop) (b : B → B → Prop) (S : Set I) :=
  (if matchesCut lr rl p S then embs p a S else 0) * embs p b Sᶜ

private theorem sum_join [Fintype I] [Finite A] [Finite B] (lr rl : Prop) (p : I → I → Prop)
    (a : A → A → Prop) (b : B → B → Prop) :
    Nat.card (p ↪r join lr rl a b) = ∑ S,summand lr rl p a b S := by
  rw [card_join]
  exact sum_congr rfl (fun S _ => by rw [coefficient_formula]; rfl)

/-- If two blocks have the same induced-pattern counts through k,
interchanging the blocks in any directed join preserves counts through
k+1. Only the empty and full splits need exchanging. -/
theorem next_deck [Finite A] [Finite B] {k : ℕ} {a : A → A → Prop} {b : B → B → Prop}
    (lr rl : Prop) (agree : CountsThrough k a b) :
    CountsThrough (k+1) (join lr rl a b) (join lr rl b a) := by
  classical
  intro I inst p cap
  have emptyCut : matchesCut lr rl p (∅ : Set I) := fun _ h => h.elim
  have fullCut : matchesCut lr rl p (Set.univ : Set I) := fun _ _ y hy => (hy (Set.mem_univ y)).elim
  have small (S : Set I) (proper : S≠Set.univ) : Fintype.card S ≤ k := by
    have lt : Fintype.card S<Fintype.card I := by
      apply Fintype.card_lt_of_injective_not_surjective Subtype.val Subtype.val_injective
      intro sur
      apply proper
      apply Set.eq_univ_of_forall
      intro i
      obtain ⟨z,eqn⟩ := sur i
      exact eqn ▸ z.property
    omega
  have atEmpty {V W : Type} (v : V → V → Prop) (w : W → W → Prop) :
      summand lr rl p v w ∅ = embs p w Set.univ := by
    rw [summand,ite_eq_left emptyCut,Set.compl_empty,show embs p v ∅=1 from emptyEmb p v,one_mul]
  have atFull {V W : Type} (v : V → V → Prop) (w : W → W → Prop) :
      summand lr rl p v w Set.univ = embs p v Set.univ := by
    rw [summand,ite_eq_left fullCut,Set.compl_univ,show embs p w ∅=1 from emptyEmb p w,mul_one]
  have same (S : Set I) (proper : S≠Set.univ) : embs p a S=embs p b S :=
    agree S (restrict p S) (small S proper)
  rw [sum_join,sum_join]
  apply Fintype.sum_equiv (Equiv.swap (∅ : Set I) Set.univ)
  intro S
  by_cases empty : S=∅
  · subst S
    exact (atEmpty a b).trans (by rw [Equiv.swap_apply_left,atFull])
  by_cases full : S=Set.univ
  · subst S
    exact (atFull a b).trans (by rw [Equiv.swap_apply_right,atEmpty])
  have proper : (Sᶜ : Set I)≠Set.univ := by simpa using empty
  rw [Equiv.swap_apply_of_ne_of_ne empty full,summand,summand,same S full,same Sᶜ proper]

#print axioms next_deck

end
end ThreeProblems.Core.DeckSwap
