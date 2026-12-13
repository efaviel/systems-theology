import DeckLocal.RigidCoreActions
import DeckLocal.RigidCorePairedRelation

/-! Labelled complete bipartite patterns count positive mixed powers of the
two class sizes in each component of an arbitrarily weighted matching. -/

namespace DeckLocal.RigidCore

open Finset

variable {A J P Q : Type*}

def rectRel : P ⊕ Q → P ⊕ Q → Prop
  | .inl _, .inr _ => True
  | _, _ => False

private theorem matched_colors (u v : J ⊕ J) (h : pairedRelation false u v) :
    ∃ j, u = Sum.inl j ∧ v = Sum.inr j := by
  cases u <;> cases v <;> simp_all [pairedRelation]

theorem matching_rectangle [Fintype A] [Fintype J] [Fintype P] [Fintype Q] (p : P) (q : Q)
    (r : A → A → Prop) (c : A → J ⊕ J) (pr : ∀ x y, r x y ↔ pairedRelation false (c x) (c y)) :
    strongCount (@rectRel P Q) r =
      ∑ j, fiberSize c (.inl j) ^ Fintype.card P * fiberSize c (.inr j) ^ Fintype.card Q := by
  classical
  let D := fun j : J => (P → {x // c x = .inl j}) × (Q → {x // c x = .inr j})
  let assemble : (Σ j, D j) → Strong (@rectRel P Q) r := fun ⟨j,u,v⟩ =>
    ⟨Sum.elim (fun l => (u l).val) (fun m => (v m).val),by
      rintro (x|x) (y|y) <;> rw [pr] <;> dsimp only [Sum.elim]
      · rw [(u x).property,(u y).property]; rfl
      · rw [(u x).property,(v y).property]; simp [rectRel,pairedRelation]
      · rw [(v x).property,(u y).property]; rfl
      · rw [(v x).property,(v y).property]; rfl⟩
  have inj : Function.Injective assemble := by
    rintro ⟨i,u,v⟩ ⟨j,s,t⟩ he
    have atPoint (z : P ⊕ Q) : (assemble ⟨i,u,v⟩).val z = (assemble ⟨j,s,t⟩).val z :=
      congrFun (congrArg Subtype.val he) z
    have ij : i = j := Sum.inl.inj (((u p).property).symm.trans ((congrArg c (atPoint (.inl p))).trans (s p).property))
    subst j
    have us : u = s := funext fun z => Subtype.ext (atPoint (.inl z))
    have vt : v = t := funext fun z => Subtype.ext (atPoint (.inr z))
    rw [us,vt]
  have onto : Function.Surjective assemble := by
    intro f
    have edge (l : P) (h : Q) := (pr _ _).mp ((f.property (.inl l) (.inr h)).mpr trivial)
    obtain ⟨j,first,last⟩ := matched_colors _ _ (edge p q)
    have left (l : P) : c (f.val (.inl l)) = .inl j := by
      obtain ⟨i,h,eq⟩ := matched_colors _ _ (edge l q)
      exact h.trans (congrArg Sum.inl (Sum.inr.inj (eq.symm.trans last)))
    have right (h : Q) : c (f.val (.inr h)) = .inr j := by
      obtain ⟨i,eq,hh⟩ := matched_colors _ _ (edge p h)
      exact hh.trans (congrArg Sum.inr (Sum.inl.inj (eq.symm.trans first)))
    refine ⟨⟨j,(fun l => ⟨_,left l⟩),(fun h => ⟨_,right h⟩)⟩,?_⟩
    apply Subtype.ext
    funext z
    cases z <;> rfl
  have count := Nat.card_congr (Equiv.ofBijective assemble ⟨inj,onto⟩).symm
  change Nat.card (Strong (@rectRel P Q) r) = _
  rw [count,Nat.card_sigma]
  apply sum_congr rfl
  intro j _
  change Nat.card ((_ → _) × (_ → _)) = _
  rw [Nat.card_prod,Nat.card_fun,Nat.card_fun,Nat.card_eq_fintype_card (α := P),Nat.card_eq_fintype_card (α := Q)]
  rfl

#print axioms matching_rectangle

end DeckLocal.RigidCore

