import DeckLocal.DeletionCone
import DeckLocal.ComponentsMinimum
import DeckLocal.ComponentsOrdinalData
import DeckLocal.SeparationDual

/-! At every fixed budget of at least three cards, a collision extends
by one event to a pair with connected interiors. -/

namespace ThreeProblems.Core.CollisionExtension

open DeckLocal DeckLocal.Components Relation
open DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants
open DDF.FrontierDiscovery.SpacetimeCausalSetReconstructionAndDiscreteness
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open DDF.UnifiedReality.CombinatoricsAndGraphs.ConnectedFiveInvariantCausalDecks
open scoped Classical
noncomputable section

private def reverse {m : ℕ} (P : CausalSet (Fin m)) : CausalSet (Fin m) :=
  ⟨flipRel P.before,P.irrefl,fun h g => P.trans g h,fun _ _ => Set.toFinite _⟩

private instance {m : ℕ} (P : CausalSet (Fin m)) [DecidableRel P.before] : DecidableRel (reverse P).before :=
  fun x y => inferInstanceAs (Decidable (P.before y x))

private theorem has_hub {m : ℕ} (P : CausalSet (Fin m)) : InteriorConnected (Deletion.capped (Deletion.lower P)) := by
  apply interiorConnected_of_inner _ (connected_iso (innerIso _ (RelIso.refl _)).symm _)
  apply connected_iso (Deletion.lowerIso P).symm
  let o : Unit ⊕ Fin m := .inl ()
  have path (x) : EqvGen (Deletion.lowerRaw P.before) o x := by
    rcases x with u|i
    · exact .refl _
    · exact .rel _ _ trivial
  exact ⟨⟨o⟩,fun x y => .trans _ _ _ (.symm _ _ (path x)) (path y)⟩

private theorem with_minimum {m k : ℕ} (P Q : CausalSet (Fin m)) [DecidableRel P.before] [DecidableRel Q.before]
    (hk : 3 ≤ k) (room : k ≤ m) (deck : SameDeck P.before Q.before k)
    (hom : Deletion.HomogeneousCounts P.before Q.before) (deg : degreeProfile P.before=degreeProfile Q.before)
    (bins : ∀ t,intervalAbundance P.before t=intervalAbundance Q.before t)
    (apart : ¬Nonempty (P.before ≃r Q.before))
    (orientation : ¬Nonempty (Deletion.lowerRaw P.before ≃r flipRel (Deletion.lowerRaw Q.before))) :
    m+3∈ConnectedCollisionSizes k := by
  classical
  have ds := Deletion.lower_decks deck room
  obtain ⟨five,decks⟩ := Deletion.capped_full_data hk (Deletion.lower P) (Deletion.lower Q) ds
    (Deletion.lower_homogeneous hom) (Deletion.lower_degree deg) (Deletion.lower_intervals deg bins)
  refine ⟨_,_,inferInstance,inferInstance,five,fun j => decks j (by omega),?_,has_hub P,has_hub Q⟩
  intro same
  rcases Deletion.isoOrDual_addBounds_iff.mp same with direct|dual
  · obtain ⟨e⟩ := direct
    let f := (Deletion.lowerIso P).symm.trans (e.trans (Deletion.lowerIso Q))
    have full : CountsThrough m (Deletion.lowerRaw P.before) (Deletion.lowerRaw Q.before) :=
      fun _ _ p _ => Nat.card_congr ((RelIso.refl p).relEmbeddingCongr f)
    exact apart (reconstruct_full (cancel_left full) (by simp) rfl)
  · obtain ⟨e⟩ := dual
    exact orientation ⟨(Deletion.lowerIso P).symm.trans (e.trans (relIsoFlip (Deletion.lowerIso Q)))⟩

/-- The deck budget stays fixed. The original interiors may be disconnected. -/
theorem successor_connected {k n : ℕ} (hk : 3 ≤ k) (collision : n∈CollisionSizes k) :
    n+1∈ConnectedCollisionSizes k := by
  classical
  let m := n-2
  have lb := collisionSizes_ge_k_add_three k n collision
  have total : n=m+2 := by dsimp [m]; omega
  have room : k ≤ m := by dsimp [m]; omega
  obtain ⟨A,B,da,db,five,ds,apart⟩ := collision
  have allDecks (j : ℕ) (hj : j ≤ k) : SameDeck A.before B.before j := ds ⟨j,by omega⟩
  obtain ⟨P,Q,dp,dq,⟨f⟩,⟨g⟩,decks⟩ := Deletion.remove_bounds A B total allDecks
  let a := innerIso A f
  let b := innerIso B g
  obtain ⟨hh,dd,ii,_,ne,_,_⟩ := actual_interior_full A B total room five allDecks apart
  have hom := Deletion.homogeneous_congr a b hh
  have deg := (degreeProfile_congr a).symm.trans (dd.trans (degreeProfile_congr b))
  have bins (t) := (intervalAbundance_congr a t).symm.trans ((ii t).trans (intervalAbundance_congr b t))
  have no : ¬Nonempty (P.before ≃r Q.before) := fun ⟨e⟩ => ne (Or.inl ⟨a.trans (e.trans b.symm)⟩)
  have raw := decks k (le_refl _)
  have p : ¬Deletion.Dense P.before := fun h => no (Deletion.iso_of_homogeneous_source P Q raw (by omega) room (.inl h))
  have q : ¬Deletion.Dense Q.before := by
    intro h
    obtain ⟨e⟩ := Deletion.iso_of_homogeneous_source Q P (DeckLocal.sameDeck_symm raw) (by omega) room (.inl h)
    exact no ⟨e.symm⟩
  rw [total]
  rcases Deletion.choose_cone_orientation P.before Q.before p q with forward|backward
  · exact with_minimum P Q hk room raw hom deg bins no forward
  · have revDeg : degreeProfile (reverse Q).before=degreeProfile (reverse P).before := by
      change degreeProfile (flipRel Q.before)=degreeProfile (flipRel P.before)
      rw [degreeProfile_flip,degreeProfile_flip,deg]
    have revBins (t) : intervalAbundance (reverse Q).before t=intervalAbundance (reverse P).before t := by
      change intervalAbundance (flipRel Q.before) t=intervalAbundance (flipRel P.before) t
      rw [intervalAbundance_flip,intervalAbundance_flip,bins]
    have revHom : Deletion.HomogeneousCounts Q.before P.before := fun I _ t h => (hom I t h).symm
    apply with_minimum (reverse Q) (reverse P) hk room
      (Separation.sameDeck_flip (DeckLocal.sameDeck_symm raw)) (homogeneous_flip revHom) revDeg revBins _ backward
    rintro ⟨e⟩
    exact no ⟨relIsoFlip e.symm⟩

private theorem forget_connected {k n : ℕ} (h : n∈ConnectedCollisionSizes k) : n∈CollisionSizes k := by
  obtain ⟨A,B,da,db,five,decks,apart,_,_⟩ := h
  exact ⟨A,B,da,db,five,decks,apart⟩

theorem extend_to {k n t : ℕ} (hk : 3 ≤ k) (at_n : n∈CollisionSizes k) (le : n ≤ t) :
    t∈CollisionSizes k := by
  induction t,le using Nat.le_induction with
  | base => exact at_n
  | succ t _ ih => exact forget_connected (successor_connected hk ih)

#print axioms successor_connected
#print axioms extend_to

end
end ThreeProblems.Core.CollisionExtension
