import DeckFork.SeventeenAnchorPentagonNine
import DeckFork.SeventeenAnchorModules
import DeckFork.SeventeenAnchorFew
import DeckLocal.ComponentsBound

/-! Directed anchor reconstructions on a labelled raw model apply to the
actual interior of a bounded DDF causal set with its ordinary deck. -/

namespace DeckFork.SeventeenAnchor
open DeckLocal.Components DeckLocal.Overlaps
open DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open DDF.UnifiedReality.CombinatoricsAndGraphs.ConnectedFiveInvariantCausalDecks
open scoped Classical
noncomputable section

def Certified {m : ℕ} (p : Fin m → Fin m → Prop) [DecidableRel p] (k : ℕ) : Prop :=
  ∀ {q : Fin m → Fin m → Prop} [DecidableRel q],SameDeck p q k → Nonempty (p ≃r q)

theorem bounded_from_interior {n m k : ℕ} (A B : BoundedCausalSet (Fin n)) [DecidableRel A.before]
    [DecidableRel B.before] (size : n = m+2) (cap : k ≤ m) (deck : SameDeck A.before B.before k)
    (p : Fin m → Fin m → Prop) [DecidableRel p] (model : Nonempty (inner A ≃r p))
    (solve : Certified p k) : Nonempty (A.before ≃r B.before) := by
  classical
  obtain ⟨X,Y,dx,dy,⟨f⟩,⟨g⟩,decks⟩ := DeckLocal.Deletion.remove_bounds (k:=k) A B size
    (fun j hj => DeckLocal.sameDeck_down deck (by omega) hj)
  let named := (innerIso A f).symm.trans model.some
  have raw : SameDeck p Y.before k := raw_deck_of_counts
    (counts_congr named (RelIso.refl _) (counts_of_raw_deck (decks k (le_refl _)) cap)) (le_refl _)
  obtain ⟨e⟩ := solve raw
  exact ⟨f.trans ((addBoundsRel_congr (named.trans e)).trans g.symm)⟩

theorem bounded_pentagon (A B : BoundedCausalSet (Fin 17)) [DecidableRel A.before] [DecidableRel B.before]
    (deck : SameDeck A.before B.before 9) (model : Nonempty (inner A ≃r Pentagon.R)) :
    Nonempty (A.before ≃r B.before) := by
  apply bounded_from_interior A B rfl (by decide) deck Pentagon.R model
  exact fun {_} _ h => Pentagon.reconstruct h

theorem bounded_orbit_basis {M V : Type} [Fintype M] [Fintype V] (A B : BoundedCausalSet (Fin 17))
    [DecidableRel A.before] [DecidableRel B.before] (deck : SameDeck A.before B.before 9)
    (p : Fin 15 → Fin 15 → Prop) [DecidableRel p] (model : Nonempty (inner A ≃r p))
    (H : M → M → Bool) (a : M→Fin 15) (ha : IsCopy H p a) (orbit : oneOrbit H p a)
    (F : Fin 15 → Probe ((M ⊕ Unit) ⊕ V))
    (delta : ∀ i x,value p (F i) a x=if x=i then 1 else 0)
    (budget : Fintype.card M+2*(1+Fintype.card V)≤9) : Nonempty (A.before ≃r B.before) := by
  apply bounded_from_interior A B rfl (by decide) deck p model
  exact fun {_} _ h => orbit_basis_iso h (by decide) H a ha orbit F delta budget

theorem bounded_few {M : Type} [Fintype M] (A B : BoundedCausalSet (Fin 17)) [DecidableRel A.before]
    [DecidableRel B.before] (deck : SameDeck A.before B.before 9) (p : Fin 15 → Fin 15 → Prop)
    [DecidableRel p] (model : Nonempty (inner A ≃r p)) (H : M → M → Bool) (a : M→Fin 15)
    (ha : IsCopy H p a) (budget : Fintype.card M+(copies H p).card≤9) (two : Fintype.card M+2≤9)
    (T : Tag M → Tag M → Bool) (rule : Coherent H p T) : Nonempty (A.before ≃r B.before) := by
  apply bounded_from_interior A B rfl (by decide) deck p model
  exact fun {_} _ h => few_coherent_iso h (by decide) H a ha budget two T rule

#print axioms bounded_pentagon
#print axioms bounded_orbit_basis
#print axioms bounded_few
end
end DeckFork.SeventeenAnchor

