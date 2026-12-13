import Core.OrdinalBlockComponents
import Core.OrdinalBlockRecovery
import DeckLocal.ComponentsMinimum

/-! Above the half-deck threshold, every collision has an
incomparability component that exceeds the card size. -/

namespace ThreeProblems.Core.OrdinalBlocks

open Finset DeckLocal.Components
open DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants
open DDF.FrontierDiscovery.SpacetimeCausalSetReconstructionAndDiscreteness
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open DDF.UnifiedReality.CombinatoricsAndGraphs.ConnectedFiveInvariantCausalDecks
open scoped Classical
noncomputable section

variable {V W : Type} [Fintype V] [Fintype W]

private def cellEquiv {J : Type} (c : V → J) (e : W ≃ V) (i : J) :
    {x // c (e x)=i} ≃ {y // c y=i} :=
  e.subtypeEquiv (fun _ => Iff.rfl)

/-- The component partition is obtained from the source order alone. -/
theorem half_reconstruct {k : ℕ} (P : CausalSet V) (Q : CausalSet W)
    [DecidableRel P.before] [DecidableRel Q.before]
    (decks : CountsThrough k P.before Q.before) (profile : degreeProfile P.before=degreeProfile Q.before)
    (size : Fintype.card V=Fintype.card W) (kn : k ≤ Fintype.card V) (half : Fintype.card V<2*k)
    (cap : ∀ j,Fintype.card (Cell (level P.before) j) ≤ k) : Nonempty (P.before ≃r Q.before) := by
  classical
  let n := Fintype.card V
  let e : Fin n ≃ V := (Fintype.equivFin V).symm
  let f : Fin n ≃ W := (Fintype.equivFinOfCardEq size.symm).symm
  let r x y := P.before (e x) (e y)
  let s x y := Q.before (f x) (f y)
  let g : r ≃r P.before := ⟨e,Iff.rfl⟩
  let h : s ≃r Q.before := ⟨f,Iff.rfl⟩
  let c := level P.before
  let d (x : Fin n) := c (e x)
  let conv (j) : Cell d j ≃ Cell c j := cellEquiv c e j
  have sized (j) : blockSize d j=Fintype.card (Cell c j) := Fintype.card_congr (conv j)
  have a : Ordered r d := fun x y lt => level_ordered P.before P.irrefl P.trans (e x) (e y) lt
  have blocks (j) (two : 2 ≤ blockSize d j) : Connected (incomparable (localRel r d j)) := by
    have sz : 0 < Fintype.card (Cell c j) := by rw [←sized]; omega
    obtain ⟨u⟩ := Fintype.card_pos_iff.mp sz
    have conn := (level_component P.before P.irrefl P.trans j u).1
    let eqv : incomparable (localRel r d j) ≃r incomparable (localRel P.before c j) := ⟨conv j,Iff.rfl⟩
    exact connected_iso eqv.symm conn
  obtain ⟨z⟩ := reconstruct (raw_deck_of_counts (counts_congr g.symm h.symm decks) le_rfl) kn
    ((degreeProfile_congr g).trans (profile.trans (degreeProfile_congr h).symm))
    (fun x => P.irrefl (e x)) (fun x => Q.irrefl (f x)) a blocks
    (fun j two => half_budget d half j two ((sized j).trans_le (cap j)))
  exact ⟨g.symm.trans (z.trans h)⟩

/-- A source bound on its actual incomparability components suffices
against an arbitrary competitor. -/
theorem half_components {k : ℕ} (P : CausalSet V) (Q : CausalSet W)
    [DecidableRel P.before] [DecidableRel Q.before]
    (decks : CountsThrough k P.before Q.before) (profile : degreeProfile P.before=degreeProfile Q.before)
    (size : Fintype.card V=Fintype.card W) (kn : k ≤ Fintype.card V) (half : Fintype.card V<2*k)
    (cap : ∀ S, IsComponent (incomparable P.before) S → S.ncard ≤ k) : Nonempty (P.before ≃r Q.before) := by
  classical
  apply half_reconstruct P Q decks profile size kn half
  intro j
  by_contra! high
  have pos : 0<Fintype.card (Cell (level P.before) j) := by omega
  obtain ⟨u⟩ := Fintype.card_pos_iff.mp pos
  exact (not_le_of_gt high) ((Nat.card_eq_fintype_card (α:=Cell (level P.before) j)).symm.trans_le
    (cap _ (level_component P.before P.irrefl P.trans j u)))

/-- The level names are intrinsic to the actual bounded-set interior. -/
theorem large_level {n m k : ℕ} (A B : BoundedCausalSet (Fin n)) [DecidableRel A.before] [DecidableRel B.before]
    (size : n=m+2) (kn : k ≤ m) (half : m<2*k)
    (five : SameFiveInvariants A B) (deck : SameDeck A.before B.before k) (apart : ¬IsoOrDual A.before B.before) :
    ∃ j,k < Fintype.card (Cell (level (inner A)) j) := by
  classical
  obtain ⟨counts,prof,finish⟩ := bounded_interior_data A B size kn deck five.2.2.2.1
  have card (X : BoundedCausalSet (Fin n)) : Fintype.card {x | IsInterior X x}=m := by
    obtain ⟨_,_,_,⟨f⟩⟩ := BoundedCausalSet.exists_iso_addBounds ((Fintype.card_fin _).trans size) X
    exact (Fintype.card_congr (innerIso X f).toEquiv).trans (Fintype.card_fin _)
  by_contra! small
  exact apart (Or.inl (finish (half_reconstruct (k:=k) (onInterior A) (onInterior B) counts prof
    ((card A).trans (card B).symm) ((card A).symm ▸ kn) ((card A).symm ▸ half) small)))

theorem large_incomparable_component {n m k : ℕ} (A B : BoundedCausalSet (Fin n))
    [DecidableRel A.before] [DecidableRel B.before] (size : n=m+2) (kn : k ≤ m) (half : m<2*k)
    (five : SameFiveInvariants A B) (deck : SameDeck A.before B.before k) (apart : ¬IsoOrDual A.before B.before) :
    ∃ S,IsComponent (incomparable (inner A)) S ∧ k<S.ncard := by
  classical
  obtain ⟨j,big⟩ := large_level A B size kn half five deck apart
  have pos : 0<Fintype.card (Cell (level (inner A)) j) := by omega
  obtain ⟨v⟩ := Fintype.card_pos_iff.mp pos
  exact ⟨_,level_component (inner A) (fun x => A.irrefl x.1) (fun u v => A.trans u v) j v,
    big.trans_eq (Nat.card_eq_fintype_card (α:=Cell (level (inner A)) j)).symm⟩

#print axioms half_components
#print axioms large_incomparable_component

end
end ThreeProblems.Core.OrdinalBlocks
