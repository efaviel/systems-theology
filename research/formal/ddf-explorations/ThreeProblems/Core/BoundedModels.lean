import DeckLocal.RigidCoreCrownExact
import DeckLocal.ComponentsBound

/-! Transport any raw-deck reconstruction theorem for a weighted
quotient model to the actual interior of a bounded causal set. -/

namespace ThreeProblems.Core.BoundedModels

open DeckLocal.Components DeckLocal.RigidCore
open DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open DDF.UnifiedReality.CombinatoricsAndGraphs.ConnectedFiveInvariantCausalDecks
open scoped Classical
noncomputable section

def Model {V I : Type} (r : V → V → Prop) (H : I → I → Prop) : Prop :=
  ∃ c : V → I,Function.Surjective c ∧ ∀ x y,r x y ↔ H (c x) (c y)

def Reconstructs {I : Type} (H : I → I → Prop) (k : ℕ) : Prop :=
  ∀ {m} {p q : Fin m → Fin m → Prop} [DecidableRel p] [DecidableRel q],
    SameDeck p q k → k ≤ m → Model p H → Nonempty (p ≃r q)

private theorem transfer {V W I : Type} {r : V → V → Prop} {s : W → W → Prop} {H : I → I → Prop}
    (e : r ≃r s) (model : Model r H) : Model s H := by
  obtain ⟨c,onto,eqn⟩ := model
  refine ⟨c ∘ e.symm,onto.comp e.symm.surjective,?_⟩
  intro x y
  exact e.symm.map_rel_iff.symm.trans (eqn (e.symm x) (e.symm y))

theorem interior {n m k : ℕ} {I : Type} {H : I → I → Prop} (solve : Reconstructs H k)
    (A B : BoundedCausalSet (Fin n)) [DecidableRel A.before] [DecidableRel B.before]
    (size : n=m+2) (cap : k ≤ m) (deck : SameDeck A.before B.before k) (model : Model (inner A) H) :
    Nonempty (A.before ≃r B.before) := by
  classical
  obtain ⟨P,Q,dp,dq,⟨f⟩,⟨g⟩,ds⟩ := DeckLocal.Deletion.remove_bounds (k:=k) A B size
    (fun j hj => DeckLocal.sameDeck_down deck (by omega) hj)
  obtain ⟨e⟩ := solve (ds k (le_refl _)) cap (transfer (innerIso A f) model)
  exact ⟨f.trans ((addBoundsRel_congr e).trans g.symm)⟩

/-- Four disjoint complete bipartite components can have arbitrary
positive side sizes and still reconstruct from the nine-deck alone. -/
theorem four_matching : Reconstructs (@pairedRelation (Fin 4) false) 9 := by
  intro m p q dp dq deck cap model
  obtain ⟨c,onto,pr⟩ := model
  exact matching_reconstruct deck cap c onto pr (by decide)

/-- The opposite rectangular pattern, with all four diagonal blocks
missing and all other lower-to-upper blocks present, has the same cutoff. -/
theorem four_crown : Reconstructs (@pairedRelation (Fin 4) true) 9 := by
  intro m p q dp dq deck cap model
  obtain ⟨c,onto,pr⟩ := model
  exact crown_reconstruct deck cap c onto pr (by decide)

#print axioms four_crown
#print axioms interior
#print axioms four_matching

end
end ThreeProblems.Core.BoundedModels
