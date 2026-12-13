import DeckLocal.EightAtSeventeenSeparateComponents

/-! The components of a finite order form fibers of the equivalence closure.
An automorphism carries each fiber to a fiber of equal cardinality. -/

namespace DeckLocal.EightAtSeventeen.Separate

open Finset Relation DeckLocal.RigidCore DeckLocal.Components
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open scoped Classical

variable {I : Type} {H : I → I → Prop}

abbrev ComponentId (H : I → I → Prop) := Quotient (EqvGen.setoid H)

def componentId (H : I → I → Prop) (x : I) : ComponentId H := Quotient.mk _ x

theorem component_surj : Function.Surjective (componentId H) := fun q => Quotient.inductionOn q fun x => ⟨x,rfl⟩

noncomputable instance [Fintype I] : Fintype (ComponentId H) := Fintype.ofSurjective _ component_surj

def block {H : I → I → Prop} (q : ComponentId H) : Set I := {x | componentId H x = q}

theorem edge_id {x y : I} (e : H x y) : componentId H x = componentId H y :=
  Quotient.sound (show EqvGen H x y from .rel _ _ e)

theorem block_cut (q : ComponentId H) : matchesCut False False H (block q) := by
  intro x hx y hy
  exact ⟨iff_false_intro (fun e => hy ((edge_id e).symm.trans hx)),iff_false_intro (fun e => hy ((edge_id e).trans hx))⟩

theorem block_conn (q : ComponentId H) : Connected (restrict H (block q)) := by
  obtain ⟨x,hx⟩ := component_surj q
  refine ⟨⟨⟨x,hx⟩⟩,?_⟩
  have walk {x y : I} (w : EqvGen H x y) :
      ∀ hx : componentId H x=q, ∀ hy : componentId H y=q,
        EqvGen (restrict H (block q)) ⟨x,hx⟩ ⟨y,hy⟩ := by
    induction w with
    | rel i j h => intro a b; exact .rel _ _ h
    | refl => intro _ _; exact .refl _
    | symm _ _ _ ih => intro _ _; exact .symm _ _ (ih _ _)
    | trans i j k ij _ lh rh =>
      intro hi hk
      have hj : componentId H j=q := (Quotient.sound ij).symm.trans hi
      exact .trans _ _ _ (lh hi hj) (rh hj hk)
  intro a b
  exact walk (Quotient.exact (a.property.trans b.property.symm)) a.property b.property

private theorem map_walk (g : H ≃r H) {x y : I} (w : EqvGen H x y) : EqvGen H (g x) (g y) := by
  induction w with
  | rel x y h => exact .rel _ _ (g.map_rel_iff.mpr h)
  | refl => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ p q => exact .trans _ _ _ p q

private def action (g : H ≃r H) : ComponentId H → ComponentId H :=
  Quotient.map g fun _ _ h => map_walk g h

private def perm (g : H ≃r H) : ComponentId H ≃ ComponentId H where
  toFun := action g
  invFun := action g.symm
  left_inv q := Quotient.inductionOn q fun x => congrArg (componentId H) (g.symm_apply_apply x)
  right_inv q := Quotient.inductionOn q fun x => congrArg (componentId H) (g.apply_symm_apply x)

private def blockIso (g : H ≃r H) (q : ComponentId H) : restrict H (block q) ≃r restrict H (block (perm g q)) :=
  ⟨g.toEquiv.subtypeEquiv (fun x => (show componentId H x = q ↔ perm g (componentId H x) = perm g q from
    (perm g).injective.eq_iff.symm)),fun {_ _} => g.map_rel_iff⟩

noncomputable def blockSize [Fintype I] (q : ComponentId H) := Fintype.card (block q)

theorem total_size [Fintype I] : ∑ q : ComponentId H, blockSize q = Fintype.card I := by
  rw [← Fintype.card_congr (Equiv.sigmaFiberEquiv (componentId H)),Fintype.card_sigma]
  apply Fintype.sum_equiv (Equiv.refl _) _ _
  intro q
  exact Fintype.card_congr (Equiv.refl _)

theorem unique_block_fixed [Fintype I] (q : ComponentId H) (rigid : Rigid (restrict H (block q)))
    (unique : ∀ u, blockSize u = blockSize q → u=q) :
    ∀ i ∈ block q, ∀ g : H ≃r H, g i=i := by
  intro i hi g
  have invariance := unique (perm g q) (Fintype.card_congr (blockIso g q).toEquiv).symm
  have mem (x : I) : x∈block q ↔ g x∈block q := by
    change componentId H x=q ↔ perm g (componentId H x)=q
    conv_rhs => rw [←invariance]
    exact (perm g).injective.eq_iff.symm
  let f : restrict H (block q) ≃r restrict H (block q) := ⟨g.toEquiv.subtypeEquiv mem,fun {_ _} => g.map_rel_iff⟩
  exact congrArg Subtype.val (rigid f ⟨i,hi⟩)

theorem unique_small_recovers {n : ℕ} {r s : Fin n → Fin n → Prop} [DecidableRel r] [DecidableRel s]
    (deck : SameDeck r s 9) (budget : 9≤n) (irr : ∀x, ¬r x x) (tr : ∀{x y z}, r x y → r y z → r x z)
    [Fintype I] (free : TwinFree H) (c : Fin n → I) (onto : Function.Surjective c) (pull : ∀x y, r x y ↔ H (c x) (c y))
    (cap : Fintype.card I ≤ 8) (hi : ∀x, ¬H x x) (ht : ∀{x y z}, H x y → H y z → H x z)
    (q : ComponentId H) (bound : blockSize q ≤ 4) (unique : ∀u, blockSize u=blockSize q → u=q) : Nonempty (r ≃r s) := by
  have conn := block_conn q
  have cut := block_cut q
  have rg := rigid_of_four (H:=restrict H (block q)) (fun x => hi x.val) (fun a b => ht a b) conn (cut_free free cut) bound
  apply fixed_cut deck budget irr tr free c onto pull cap (block q) cut _ (unique_block_fixed q rg unique)
  rw [Fintype.card_compl_set]
  have pos := Fintype.card_pos_iff.mpr conn.1
  omega

#print axioms unique_small_recovers

end DeckLocal.EightAtSeventeen.Separate
