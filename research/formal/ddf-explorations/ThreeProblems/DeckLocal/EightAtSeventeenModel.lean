import DeckLocal.EightAtSeventeenPackets
import DeckLocal.RigidCoreCrownExact

namespace DeckLocal.EightAtSeventeen

open Finset Evidence DeckLocal.RigidCore
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny

def Reconstructs (i : ℕ) : Prop :=
  ∀ {r s : Fin 15 → Fin 15 → Prop} [DecidableRel r] [DecidableRel s], SameDeck r s 9 →
  TwinFree (Rel (FiveRows.get8 i)) → ∀ cr : Fin 15 → V, Function.Surjective cr →
  (∀ x y, r x y ↔ Rel (FiveRows.get8 i) (cr x) (cr y)) → Nonempty (r ≃r s)

theorem model_criterion {n k : ℕ} {r s : Fin n → Fin n → Prop} [DecidableRel r] [DecidableRel s]
    (deck : SameDeck r s k) (hkn : k ≤ n) {I : Type*} [Fintype I] {H : I → I → Prop}
    (free : TwinFree H) (cr : Fin n → I) (onto : Function.Surjective cr)
    (pr : ∀ x y, r x y ↔ H (cr x) (cr y)) (small : Fintype.card I < k)
    (recover : ∀ cs : Fin n → I, Function.Surjective cs → (∀ x y, s x y ↔ H (cs x) (cs y)) →
      ∃ g : H ≃r H, ∀ i, fiberSize cr i = fiberSize cs (g i)) : Nonempty (r ≃r s) := by
  classical
  let e := quotient_model free cr onto pr
  obtain ⟨f⟩ := quotient_of_small deck hkn (by rw [Fintype.card_congr e.toEquiv]; exact small)
  let cs := e.toEquiv ∘ f.toEquiv.symm ∘ classOf s
  have ps (x y : Fin n) : s x y ↔ H (cs x) (cs y) :=
    ((quotient_pull s x y).symm.trans f.symm.map_rel_iff.symm).trans e.map_rel_iff.symm
  have sur : Function.Surjective cs := e.toEquiv.surjective.comp (f.toEquiv.symm.surjective.comp (class_onto s))
  obtain ⟨g,hg⟩ := recover cs sur ps
  let adjusted := g.toEquiv.symm ∘ cs
  have ps' (x y : Fin n) : s x y ↔ H (adjusted x) (adjusted y) := (ps x y).trans g.symm.map_rel_iff.symm
  apply isomorphic_of_fibers cr adjusted pr ps'
  intro i
  have c : Nat.card {x // adjusted x = i} = fiberSize cs (g i) :=
    Nat.card_congr (Equiv.subtypeEquivRight fun x => g.toEquiv.symm_apply_eq)
  exact (hg i).trans c.symm

theorem rigid_recovers {i : ℕ} (rig : Rigid (Rel (FiveRows.get8 i))) : Reconstructs i := by
  intro r s _ _ deck free cr onto pull
  apply model_criterion deck (by decide) free cr onto pull (by decide)
  intro cs _ ps
  exact ⟨RelIso.refl _,fiber_counts deck (by decide) free rig (by decide) cr cs onto pull ps⟩

private def crownMap (x : V) : Fin 4 ⊕ Fin 4 :=
  if h : x.val < 4 then .inl ⟨x.val,h⟩ else .inr ⟨7-x.val,by omega⟩

private theorem crown_surj : Function.Surjective crownMap := by decide +kernel

private instance : DecidableRel (@pairedRelation (Fin 4) true) := fun x y => by
  cases x <;> cases y <;> dsimp only [pairedRelation,ite_true] <;> infer_instance

private theorem crown_rel : ∀ x y : V, Rel (FiveRows.get8 1312) x y ↔ pairedRelation true (crownMap x) (crownMap y) := by
  decide +kernel

theorem crown_recovers : Reconstructs 1312 := by
  intro r s _ _ deck _ cr onto pull
  exact crown_reconstruct deck (by decide) (crownMap ∘ cr) (crown_surj.comp onto)
    (fun x y => (pull _ _).trans (crown_rel _ _)) (by decide)

#print axioms crown_recovers

end DeckLocal.EightAtSeventeen
