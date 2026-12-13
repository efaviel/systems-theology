import DeckLocal.RigidCoreLevels
import DeckLocal.RigidCoreSymmetry

/-! The ordinary directed deck reconstructs every strict poset with at most
five two-sided twin classes from two vertices beyond its quotient. -/

namespace DeckLocal.RigidCore

open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny

variable {n k : ℕ} {r s : Fin n → Fin n → Prop} [DecidableRel r] [DecidableRel s]

theorem reconstruct_pred_level (deck : SameDeck r s k) (hkn : k ≤ n)
    (irr : ∀ x, ¬ r x x) (tr : ∀ {x y z}, r x y → r y z → r x z) (a : ℕ)
    (budget : Fintype.card (Classes r) +
      (activeOutside (predNumber (quotientRel r)) a).card.factorial ≤ k) :
    Nonempty (r ≃r s) := by
  have bounds := poset_autos_bound (quotientRel r) (quotient_twinFree r)
    (fun x => irr (representative r x)) (fun h h' => tr h h') a
  exact symmetry_reconstruct deck hkn ((Nat.add_le_add_left bounds _).trans budget)

theorem five_class_reconstruct (deck : SameDeck r s k) (hkn : k ≤ n)
    (irr : ∀ x, ¬ r x x) (tr : ∀ {x y z}, r x y → r y z → r x z)
    (few : Fintype.card (Classes r) ≤ 5) (budget : Fintype.card (Classes r) + 2 ≤ k) :
    Nonempty (r ≃r s) := by
  have bounds := five_autos (quotientRel r) (quotient_twinFree r)
    (fun x => irr (representative r x)) (fun h h' => tr h h') few
  exact symmetry_reconstruct deck hkn ((Nat.add_le_add_left bounds _).trans budget)

theorem five_class_seven {n : ℕ} {r s : Fin n → Fin n → Prop} [DecidableRel r] [DecidableRel s]
    (deck : SameDeck r s 7) (large : 7 ≤ n)
    (irr : ∀ x, ¬ r x x) (tr : ∀ {x y z}, r x y → r y z → r x z)
    (few : Fintype.card (Classes r) ≤ 5) : Nonempty (r ≃r s) :=
  five_class_reconstruct deck large irr tr few (by omega)

#print axioms reconstruct_pred_level
#print axioms five_class_reconstruct
#print axioms five_class_seven

end DeckLocal.RigidCore

