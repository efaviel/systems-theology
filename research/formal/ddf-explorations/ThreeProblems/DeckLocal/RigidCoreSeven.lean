import DeckLocal.RigidCorePairedSymmetry
import DeckLocal.RigidCoreSymmetry

namespace DeckLocal.RigidCore

open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny

theorem seven_binary_reconstruct {n k : ℕ} {r s : Fin n → Fin n → Prop} [DecidableRel r] [DecidableRel s]
    (deck : SameDeck r s k) (large : k ≤ n) (irr : ∀ x, ¬ r x x) (tr : ∀ {x y z}, r x y → r y z → r x z)
    (few : Fintype.card (Classes r) ≤ 7)
    (thin : ∀ z : ℕ, Fintype.card {i // predNumber (quotientRel r) i = z} ≤ 2)
    (budget : Fintype.card (Classes r) + 2 ≤ k) : Nonempty (r ≃r s) := by
  let H := quotientRel r
  have flat (i j : Classes r) (eq : predNumber H i = predNumber H j) : ¬ H i j := fun h =>
    (pred_strict H (fun x => irr (representative r x)) (fun d d' => tr d d') h).ne eq
  have bound := binary_seven_autos H (quotient_twinFree r) (predNumber H) thin (pred_invariant H) flat few
  exact symmetry_reconstruct deck large ((Nat.add_le_add_left bound _).trans budget)

theorem seven_binary_nine {n : ℕ} {r s : Fin n → Fin n → Prop} [DecidableRel r] [DecidableRel s]
    (deck : SameDeck r s 9) (large : 9 ≤ n) (irr : ∀ x, ¬ r x x) (tr : ∀ {x y z}, r x y → r y z → r x z)
    (few : Fintype.card (Classes r) ≤ 7)
    (thin : ∀ z : ℕ, Fintype.card {i // predNumber (quotientRel r) i = z} ≤ 2) : Nonempty (r ≃r s) :=
  seven_binary_reconstruct deck large irr tr few thin (by omega)

#print axioms seven_binary_reconstruct
#print axioms seven_binary_nine

end DeckLocal.RigidCore

