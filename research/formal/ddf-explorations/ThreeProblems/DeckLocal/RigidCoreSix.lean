import DeckLocal.RigidCoreTripleLevels
import DeckLocal.RigidCoreCrown
import DeckLocal.RigidCorePairLevels
import DeckLocal.RigidCoreSmallPosets

namespace DeckLocal.RigidCore

open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny


theorem six_class_nine {n : ℕ} {r s : Fin n → Fin n → Prop} [DecidableRel r] [DecidableRel s]
    (deck : SameDeck r s 9) (large : 9 ≤ n) (irr : ∀ x, ¬ r x x)
    (tr : ∀ {x y z}, r x y → r y z → r x z) (few : Fintype.card (Classes r) ≤ 6) :
    Nonempty (r ≃r s) := by
  classical
  let H := quotientRel r
  rcases six_level_options (predNumber H) few with thin|⟨a,small⟩|⟨a,b,lt,ca,cb,cover⟩
  · exact pair_level_nine deck large few thin
  · apply reconstruct_pred_level deck large irr tr a
    have bound := Nat.factorial_le small
    change (activeOutside (predNumber H) a).card.factorial ≤ 2 at bound
    change Fintype.card (Classes r) + (activeOutside (predNumber H) a).card.factorial ≤ 9
    omega
  · obtain ⟨off,⟨q⟩⟩ := two_triples_shape H (quotient_twinFree r)
      (fun x => irr (representative r x)) (fun h h' => tr h h') lt ca cb cover
    let L := {i // predNumber H i = a}
    let : Nontrivial L := Fintype.one_lt_card_iff_nontrivial.mp (by change 1 < Fintype.card {i // predNumber H i = a}; omega)
    let color := q.toEquiv.symm ∘ classOf r
    exact paired_reconstruct deck large off color (q.toEquiv.symm.surjective.comp (class_onto r))
      (fun x y => (quotient_pull r x y).symm.trans q.symm.map_rel_iff.symm) (by rw [ca])

theorem six_class_reconstruct {n k : ℕ} {r s : Fin n → Fin n → Prop} [DecidableRel r] [DecidableRel s]
    (deck : SameDeck r s k) (large : k ≤ n) (irr : ∀ x, ¬ r x x)
    (tr : ∀ {x y z}, r x y → r y z → r x z) (few : Fintype.card (Classes r) ≤ 6)
    (budget : Fintype.card (Classes r) + 3 ≤ k) : Nonempty (r ≃r s) := by
  by_cases five : Fintype.card (Classes r) ≤ 5
  · exact five_class_reconstruct deck large irr tr five (by omega)
  · have enough : 9 ≤ k := by omega
    exact six_class_nine (DeckLocal.sameDeck_down deck large enough) (enough.trans large) irr tr few

#print axioms six_class_reconstruct

#print axioms six_class_nine

end DeckLocal.RigidCore

