import DeckLocal.RigidCore
import DeckLocal.EightAtSeventeenWeights

/-! The ordinary k-deck at the exact size of the source twin quotient. -/

namespace FastQuotient
open DeckLocal.RigidCore
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open scoped Classical

variable {n k : ℕ} {r s : Fin n → Fin n → Prop} [DecidableRel r] [DecidableRel s]

/-- Every twin-free full-size card in the competitor has the source quotient's
type. The competitor may have arbitrarily many twin classes. -/
theorem fullCardIso (deck : SameDeck r s k) (hn : k ≤ n)
    (size : Fintype.card (Classes r) = k) {I : Type*} [Fintype I]
    (H : I → I → Prop) (card : Fintype.card I = k) (free : TwinFree H) (e : H ↪r s) :
    Nonempty (H ≃r quotientRel r) := by
  obtain ⟨f,hf⟩ := (DeckLocal.local_transfer_iff deck hn card.le H).mpr
    ⟨e.toEmbedding,fun _ _ => e.map_rel_iff⟩
  let c := classOf r ∘ f
  have bi : Function.Bijective c := (Fintype.bijective_iff_injective_and_card c).mpr
    ⟨class_copy_injective free hf,card.trans size.symm⟩
  exact ⟨{ toEquiv := Equiv.ofBijective c bi,
           map_rel_iff' := @fun x y => (quotient_pull r (f x) (f y)).trans (hf x y) }⟩

/-- A competitor with too many neighborhoods already supplies a one-point
extension whose every twin-free deletion gives back the prescribed quotient. -/
theorem onePointObstruction (deck : SameDeck r s k) (hn : k ≤ n)
    (size : Fintype.card (Classes r) = k) (excess : k < Fintype.card (Classes s)) :
    ∃ K : Fin (k+1) → Fin (k+1) → Prop, TwinFree K ∧ Nonempty (K ↪r quotientRel s) ∧
      ∀ a : Fin k ↪ Fin (k+1), TwinFree (fun i j => K (a i) (a j)) →
        Nonempty ((fun i j => K (a i) (a j)) ≃r quotientRel r) := by
  obtain ⟨u,h⟩ := free_subcopy (quotientRel s) (quotient_twinFree s) (k+1) excess
  let K := fun i j => quotientRel s (u i) (u j)
  let g : K ↪r quotientRel s := ⟨u,Iff.rfl⟩
  refine ⟨K,h,⟨g⟩,?_⟩
  intro a free
  let f : (fun i j => K (a i) (a j)) ↪r K := ⟨a,Iff.rfl⟩
  exact fullCardIso deck hn size _ (Fintype.card_fin k) free ((f.trans g).trans (representatives s))

/-- Equal numbers of classes at the exact budget already force the quotients
to be isomorphic. A spare position is unnecessary once the rank is known. -/
theorem equalRankIso (deck : SameDeck r s k) (hn : k ≤ n)
    (left : Fintype.card (Classes r) = k) (right : Fintype.card (Classes s) = k) :
    Nonempty (quotientRel s ≃r quotientRel r) :=
  fullCardIso deck hn left _ right (quotient_twinFree s) (representatives s)

#print axioms onePointObstruction

end FastQuotient

