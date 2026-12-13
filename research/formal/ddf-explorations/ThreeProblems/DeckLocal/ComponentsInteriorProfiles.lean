import DeckLocal.ComponentsBound
import DeckLocal.ComponentsOrdinal
import DeckLocal.DeletionMargins

/-! Component and ordinal-factor reconstruction on the actual interior carriers. -/

namespace DeckLocal.Components

open DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open scoped Classical

/-- Removing the two bounding points preserves exact induced counts and
the joint degree profile. Any isomorphism of the two interiors lifts back. -/
theorem bounded_interior_data {n m k : ℕ} (A B : BoundedCausalSet (Fin n))
    [DecidableRel A.before] [DecidableRel B.before] (size : n=m+2) (cap : k ≤ m)
    (decks : SameDeck A.before B.before k) (degree : degreeProfile A.before=degreeProfile B.before) :
    CountsThrough k (inner A) (inner B) ∧ degreeProfile (inner A)=degreeProfile (inner B) ∧
    (Nonempty (inner A ≃r inner B) → Nonempty (A.before ≃r B.before)) := by
  classical
  obtain ⟨P,Q,dP,dQ,⟨a⟩,⟨b⟩,ds⟩ := Deletion.remove_bounds (k:=k) A B size
    (fun _ hj => DeckLocal.sameDeck_down decks (by omega) hj)
  let f := innerIso A a
  let g := innerIso B b
  have deg := Deletion.degree_capped_iff.mp ((degreeProfile_congr a).symm.trans (degree.trans (degreeProfile_congr b)))
  refine ⟨counts_congr f.symm g.symm (counts_of_raw_deck (ds k (le_refl _)) cap),
    (degreeProfile_congr f).trans (deg.trans (degreeProfile_congr g).symm),?_⟩
  rintro ⟨e⟩
  exact ⟨a.trans ((addBoundsRel_congr (f.symm.trans (e.trans g))).trans b.symm)⟩

theorem bounded_ferrers_lower {n m k : ℕ} (A B : BoundedCausalSet (Fin n))
    [DecidableRel A.before] [DecidableRel B.before] (size : n=m+2) (cap : k ≤ m)
    (deck : SameDeck A.before B.before k) (degree : degreeProfile A.before=degreeProfile B.before)
    {S : Set {x | DDF.UnifiedReality.CombinatoricsAndGraphs.ConnectedFiveInvariantCausalDecks.IsInterior A x}}
    (cut : matchesCut True False (inner A) S)
    (nested : ∀ y : S,Separation.ComparablePast (restrict (inner A) S) y) (rest : Sᶜ.ncard ≤ k) :
    Nonempty (A.before ≃r B.before) := by
  obtain ⟨count,profile,finish⟩ := bounded_interior_data A B size cap deck degree
  exact finish (reconstruct_ferrers_lower_counts count profile cut nested rest)

theorem bounded_ferrers_upper {n m k : ℕ} (A B : BoundedCausalSet (Fin n))
    [DecidableRel A.before] [DecidableRel B.before] (size : n=m+2) (cap : k ≤ m)
    (deck : SameDeck A.before B.before k) (degree : degreeProfile A.before=degreeProfile B.before)
    {S : Set {x | DDF.UnifiedReality.CombinatoricsAndGraphs.ConnectedFiveInvariantCausalDecks.IsInterior A x}}
    (cut : matchesCut False True (inner A) S)
    (nested : ∀ y : S,Separation.ComparableFuture (restrict (inner A) S) y) (rest : Sᶜ.ncard ≤ k) :
    Nonempty (A.before ≃r B.before) := by
  obtain ⟨count,profile,finish⟩ := bounded_interior_data A B size cap deck degree
  have other : matchesCut True False (flipRel (inner A)) S := fun x hx y hy =>
    ⟨(cut x hx y hy).2,(cut x hx y hy).1⟩
  have rev := (degreeProfile_flip (inner A)).trans
    ((congrArg dualDegreeProfile profile).trans (degreeProfile_flip (inner B)).symm)
  obtain ⟨e⟩ := reconstruct_ferrers_lower_counts (counts_flip count) rev other nested rest
  exact finish ⟨relIsoFlip e⟩

#print axioms bounded_ferrers_lower
#print axioms bounded_ferrers_upper

end DeckLocal.Components
