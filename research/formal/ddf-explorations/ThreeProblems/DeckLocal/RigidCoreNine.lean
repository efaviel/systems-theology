import DeckLocal.RigidCoreSix
import DeckLocal.RigidCoreBalanced
import DeckLocal.RigidCoreOrbitSize

/-! Collision conditions visible on each strict-poset member of an
ordinary directed nine-deck pair. -/

namespace DeckLocal.RigidCore

open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny

theorem nine_collision_constraints {n : ℕ} {r s : Fin n → Fin n → Prop} [DecidableRel r] [DecidableRel s]
    (deck : SameDeck r s 9) (large : 9 ≤ n) (irr : ∀ x, ¬ r x x)
    (tr : ∀ {x y z}, r x y → r y z → r x z) (different : ¬ Nonempty (r ≃r s)) :
    7 ≤ Fintype.card (Classes r) ∧
    10 ≤ Fintype.card (Classes r) + placementCount (quotientRel r) (fiberSize (classOf r)) ∧
    ((n = 14 ∨ n = 15) → (Fintype.card (Classes r) ≤ 7 ∨ (Fintype.card (Classes r) = 8 ∧ n = 15)) →
      ∀ a : ℕ, 0 < a → ∃ i, fiberSize (classOf r) i ≠ a ∧ fiberSize (classOf r) i ≠ a+1) := by
  refine ⟨?_,?_,?_⟩
  · by_contra! small
    exact different (six_class_nine deck large irr tr (by omega))
  · by_contra! bound
    exact different (placement_reconstruct deck large (by omega))
  · intro frontier classes a apos
    by_contra! balanced
    have levels (i : Classes r) : fiberSize (classOf r) i = a ∨ fiberSize (classOf r) i = a+1 :=
      or_iff_not_imp_left.mpr (balanced i)
    exact different (balanced_nine deck apos levels frontier classes)

#print axioms nine_collision_constraints

end DeckLocal.RigidCore

