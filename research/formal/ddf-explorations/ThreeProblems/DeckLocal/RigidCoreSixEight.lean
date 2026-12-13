import DeckLocal.RigidCoreCrownExact
import DeckLocal.RigidCoreSix
import DeckLocal.RigidCoreSeven

namespace DeckLocal.RigidCore

open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny

theorem six_class_eight {n : ℕ} {r s : Fin n → Fin n → Prop} [DecidableRel r] [DecidableRel s]
    (deck : SameDeck r s 8) (large : 8 ≤ n) (irr : ∀ x, ¬ r x x)
    (tr : ∀ {x y z}, r x y → r y z → r x z) (few : Fintype.card (Classes r) ≤ 6) :
    Nonempty (r ≃r s) := by
  classical
  let H := quotientRel r
  rcases six_level_options (predNumber H) few with thin|⟨a,small⟩|⟨a,b,lt,ca,cb,cover⟩
  · exact seven_binary_reconstruct deck large irr tr (by omega) thin (by omega)
  · apply reconstruct_pred_level deck large irr tr a
    have bound := Nat.factorial_le small
    change (activeOutside (predNumber H) a).card.factorial ≤ 2 at bound
    change Fintype.card (Classes r) + (activeOutside (predNumber H) a).card.factorial ≤ 8
    omega
  · obtain ⟨off,⟨q⟩⟩ := two_triples_shape H (quotient_twinFree r)
      (fun x => irr (representative r x)) (fun h h' => tr h h') lt ca cb cover
    let L := {i // predNumber H i = a}
    let : Nontrivial L := Fintype.one_lt_card_iff_nontrivial.mp (by change 1 < Fintype.card {i // predNumber H i = a}; omega)
    let color := q.toEquiv.symm ∘ classOf r
    have on := q.toEquiv.symm.surjective.comp (class_onto r)
    have pr (x y : Fin n) : r x y ↔ pairedRelation off (color x) (color y) :=
      (quotient_pull r x y).symm.trans q.symm.map_rel_iff.symm
    have size : 2 * Fintype.card L < 8 := by change 2 * Fintype.card {i // predNumber H i = a} < 8; rw [ca]; decide
    cases off with
    | false => exact matching_reconstruct deck large color on pr size
    | true => exact crown_reconstruct deck large color on pr size

#print axioms six_class_eight

end DeckLocal.RigidCore

