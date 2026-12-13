import Core.DeckSwapData

/-! A genuine connected collision one card higher for every input pair.
The possible extra event records the orientation if both blocks are
self-dual. -/

namespace ThreeProblems.Core.DeckSwap

open DeckLocal DeckLocal.Components Finset Relation
open DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants
open DDF.FrontierDiscovery.SpacetimeCausalSetReconstructionAndDiscreteness
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open DDF.UnifiedReality.CombinatoricsAndGraphs.ConnectedFiveInvariantCausalDecks
open scoped Classical
noncomputable section

variable {m k : ℕ}

private theorem cap_connected {n : ℕ} (P : CausalSet (Fin n)) (h : Connected P.before) :
    InteriorConnected (Deletion.capped P) :=
  interiorConnected_of_inner _ (connected_iso
    (innerIso _ (RelIso.refl (Deletion.capped P).before)).symm h)

private theorem ordinal_connected (P Q : CausalSet (Fin m)) (pos : 0 < m) :
    Connected (ordinalOrder P Q).before := by
  apply connected_iso (ordinalIso P Q).symm
  let w : Fin m := ⟨0,pos⟩
  let o : Fin m⊕Fin m := .inl w
  have edge (i j : Fin m) : EqvGen (J P.before Q.before) (.inl i) (.inr j) := .rel _ _ trivial
  have star (v) : EqvGen (J P.before Q.before) o v := by
    cases v with
    | inr j => exact edge w j
    | inl i => exact .trans _ _ _ (edge w w) (.symm _ _ (edge i w))
  exact ⟨⟨o⟩,fun x y => .trans _ _ _ (.symm _ _ (star x)) (star y)⟩

private theorem lower_connected {n : ℕ} (P : CausalSet (Fin n)) : Connected (Deletion.lower P).before := by
  apply connected_iso (Deletion.lowerIso P).symm
  let o : Unit⊕Fin n := .inl ()
  have star (x) : EqvGen (Deletion.lowerRaw P.before) o x := by
    rcases x with u|i
    · exact .refl _
    · exact .rel _ _ trivial
  exact ⟨⟨o⟩,fun x y => .trans _ _ _ (.symm _ _ (star x)) (star y)⟩

/-- Every ordinary pair with the indicated data supplies a connected
pair at the next deck level. Its size is 2m+2 if at least one block is
chiral, and the construction uses 2m+3 if both blocks are self-dual. -/
theorem next_connected (P Q : CausalSet (Fin m)) [DecidableRel P.before] [DecidableRel Q.before]
    (enough : 2 ≤ k) (room : k ≤ m) (ordinary : ¬Nonempty (P.before ≃r Q.before))
    (agree : CountsThrough k P.before Q.before) (hom : Deletion.HomogeneousCounts P.before Q.before)
    (deg : degreeProfile P.before=degreeProfile Q.before) :
    let both := Nonempty (P.before ≃r flipRel P.before) ∧ Nonempty (Q.before ≃r flipRel Q.before)
    (if both then 2*m+3 else 2*m+2)∈ConnectedCollisionSizes (k+1) := by
  classical
  let X := ordinalOrder P Q
  let Y := ordinalOrder Q P
  let a := ordinalIso P Q
  let b := ordinalIso Q P
  obtain ⟨hh,dd,ii⟩ := swapped_data P.before Q.before hom deg
  have counts : CountsThrough (k+1) X.before Y.before := counts_congr a.symm b.symm (next_deck True False agree)
  have degrees : degreeProfile X.before=degreeProfile Y.before :=
    (degreeProfile_congr a).trans (dd.trans (degreeProfile_congr b).symm)
  have bins (j) : intervalAbundance X.before j=intervalAbundance Y.before j :=
    (intervalAbundance_congr a j).trans ((ii j).trans (intervalAbundance_congr b j).symm)
  have hsame := Deletion.homogeneous_congr a.symm b.symm hh
  have direct : ¬Nonempty (X.before ≃r Y.before) := fun ⟨u⟩ =>
    ordinary ((decide_swap P.before Q.before P.irrefl Q.irrefl).1.mp ⟨a.symm.trans (u.trans b)⟩)
  dsimp only
  split
  · rename_i selfdual
    have dual : Nonempty (X.before ≃r flipRel Y.before) := by
      obtain ⟨f⟩ := (decide_swap P.before Q.before P.irrefl Q.irrefl).2.mpr selfdual
      exact ⟨a.trans (f.trans (relIsoFlip b).symm)⟩
    have ds := Deletion.lower_decks (raw_deck_of_counts counts (le_refl _)) (by omega)
    obtain ⟨five,ds'⟩ := Deletion.capped_full_data (k:=k+1) (by omega) (Deletion.lower X) (Deletion.lower Y)
      ds (Deletion.lower_homogeneous hsame) (Deletion.lower_degree degrees) (Deletion.lower_intervals degrees bins)
    obtain ⟨orientation⟩ := dual
    have apart := Deletion.lower_separates_noniso_duals X Y direct orientation
    exact ⟨_,_,inferInstance,inferInstance,five,fun j => ds' j (by omega),
      fun eqn => apart (Deletion.isoOrDual_addBounds_iff.mp eqn),
      cap_connected _ (lower_connected X),cap_connected _ (lower_connected Y)⟩
  · rename_i chiral
    have apart : ¬IsoOrDual X.before Y.before := by
      intro collision
      rcases collision with bad|bad
      · exact direct bad
      · obtain ⟨u⟩ := bad
        exact chiral ((decide_swap P.before Q.before P.irrefl Q.irrefl).2.mp
          ⟨a.symm.trans (u.trans (relIsoFlip b))⟩)
    obtain ⟨five,ds'⟩ := Deletion.capped_full_data (k:=k+1) (by omega) X Y
      (fun j hj => raw_deck_of_counts counts hj) hsame degrees bins
    exact ⟨_,_,inferInstance,inferInstance,five,fun j => ds' j (by omega),
      fun eqn => apart (Deletion.isoOrDual_addBounds_iff.mp eqn),
      cap_connected _ (ordinal_connected P Q (by omega)),cap_connected _ (ordinal_connected Q P (by omega))⟩

#print axioms next_connected

end
end ThreeProblems.Core.DeckSwap
