import Core.OrdinalHalfDeck
import Core.FivePointOrdinalEnd
import DeckLocal.ComponentsFlanks

/-! At a minimum near the ninth threshold, at most one event of the
interior lies outside a single incomparability component. -/

namespace ThreeProblems.Core.OrdinalBlocks

open DeckLocal.Components
open DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants
open DDF.FrontierDiscovery.SpacetimeCausalSetReconstructionAndDiscreteness
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open DDF.UnifiedReality.CombinatoricsAndGraphs.ConnectedFiveInvariantCausalDecks
open scoped Classical
noncomputable section

/-- For host and card sizes in this range, the largest ordinal block of
a minimum witness occupies the entire interior or all but one point. -/
theorem minimum_block {n m k : ℕ} (A B : BoundedCausalSet (Fin n))
    [DecidableRel A.before] [DecidableRel B.before] (size : n=m+2) (hk : 3 ≤ k)
    (kn : k ≤ m) (half : m<2*k) (near : m ≤ k+6) (minimum : n=sInf (CollisionSizes k))
    (five : SameFiveInvariants A B) (deck : SameDeck A.before B.before k) (apart : ¬IsoOrDual A.before B.before) :
    ∃ S,IsComponent (incomparable (inner A)) S ∧ k<S.ncard ∧ Sᶜ.ncard ≤ 1 := by
  classical
  have decks (j : ℕ) (hj : j ≤ k) := DeckLocal.sameDeck_down deck (by omega) hj
  let c := level (inner A)
  obtain ⟨j,big⟩ := large_level A B size kn half five deck apart
  have ord : Ordered (inner A) c := level_ordered (inner A) (fun x => A.irrefl x.1) (fun u v => A.trans u v)
  let L := {x | c x < j}
  let U := {x | j < c x}
  let S := {x | c x = j}
  have left : matchesCut True False (inner A) L := by
    intro x hx y hy
    have h := ord x y (lt_of_lt_of_le hx (le_of_not_gt hy))
    exact ⟨iff_true_intro h.1,iff_false_intro h.2⟩
  have right : matchesCut False True (inner A) U := by
    intro x hx y hy
    have h := ord y x (lt_of_le_of_lt (le_of_not_gt hy) hx)
    exact ⟨iff_false_intro h.2,iff_true_intro h.1⟩
  have ds : Disjoint L U := Set.disjoint_left.mpr (fun x hx hy => (not_lt_of_gt (show c x<j from hx)) (show j<c x from hy))
  have comp : Sᶜ=L∪U := by
    ext x
    change (c x ≠ j) ↔ c x<j ∨ j<c x
    exact ne_iff_lt_or_gt
  have sz : S.ncard = Fintype.card (Cell c j) := Nat.card_eq_fintype_card
  have large : k < S.ncard := sz.symm ▸ big
  have card : Nat.card {x | IsInterior A x} = m := by
    obtain ⟨_,_,_,⟨e⟩⟩ := BoundedCausalSet.exists_iso_addBounds ((Fintype.card_fin _).trans size) A
    exact (Nat.card_congr (innerIso A e).toEquiv).trans (Nat.card_fin _)
  have total := S.ncard_add_ncard_compl
  rw [card,comp,Set.ncard_union_eq ds] at total
  obtain ⟨u⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card (Cell c j) from by omega)
  refine ⟨S,level_component (inner A) (fun x => A.irrefl x.1) (fun h g => A.trans h g) j u,large,?_⟩
  rw [comp,Set.ncard_union_eq ds]
  rcases small_ordinal_complement hk A B minimum five decks apart left right (by omega) with small|lo|hi
  · exact small
  · exact (no_five_end hk A B minimum five decks apart (Or.inl left) lo.1).elim
  · exact (no_five_end hk A B minimum five decks apart (Or.inr right) hi.2).elim

theorem seventeen_minimum {A B : BoundedCausalSet (Fin 17)} [DecidableRel A.before] [DecidableRel B.before]
    (minimum : 17=sInf (CollisionSizes 9)) (five : SameFiveInvariants A B)
    (deck : SameDeck A.before B.before 9) (apart : ¬IsoOrDual A.before B.before) :
    ∃ S,IsComponent (incomparable (inner A)) S ∧ 14 ≤ S.ncard ∧ S.ncard ≤ 15 := by
  obtain ⟨S,conn,_,outside⟩ := minimum_block (m:=15) A B rfl (by decide) (by decide) (by decide) (by decide)
    minimum five deck apart
  have card : Nat.card {x | IsInterior A x}=15 := by
    obtain ⟨_,_,_,⟨e⟩⟩ := BoundedCausalSet.exists_iso_addBounds (by decide : Fintype.card (Fin 17)=15+2) A
    exact (Nat.card_congr (innerIso A e).toEquiv).trans (Nat.card_fin _)
  have total := S.ncard_add_ncard_compl
  exact ⟨S,conn,by omega,by omega⟩

#print axioms minimum_block
#print axioms seventeen_minimum

end
end ThreeProblems.Core.OrdinalBlocks
