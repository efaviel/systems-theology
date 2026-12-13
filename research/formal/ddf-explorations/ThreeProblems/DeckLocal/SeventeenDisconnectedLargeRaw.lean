import DeckLocal.SeventeenDisconnectedLarge

/-! Raw bounded order consequence for the 12+3 split at seventeen events. -/

namespace DeckLocal.Seventeen

open DeckLocal.CoreBound DeckLocal.Components
open DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants
open DDF.FrontierDiscovery.SpacetimeCausalSetReconstructionAndDiscreteness
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open DDF.UnifiedReality.CombinatoricsAndGraphs.ConnectedFiveInvariantCausalDecks
open ThreeProblems.Core.CollisionExtension
open scoped Classical

theorem bounded_large_extreme {n m : ℕ} (A B : BoundedCausalSet (Fin n)) [DecidableRel A.before] [DecidableRel B.before]
    (size : n=m+2) (fit : 9 ≤ m) (upper : m≤15) (deck : SameDeck A.before B.before 9)
    (degree : degreeProfile A.before=degreeProfile B.before) {S} (cut : matchesCut False False (inner A) S)
    (sm : IsComponent (inner A) Sᶜ) (three : Sᶜ.ncard=3) (x : S)
    (extreme : (∀y : S,y≠x → inner A x.val y.val) ∨ (∀y : S,y≠x → inner A y.val x.val)) :
    Common (inner A) (inner B) := by
  classical
  obtain ⟨P,Q,dp,dq,⟨a⟩,⟨b⟩,decks⟩ := Deletion.remove_bounds A B size
    (fun _ hj => DeckLocal.sameDeck_down deck (by omega) hj)
  let f := innerIso A a
  let g := innerIso B b
  let j := imageChart f S
  have deg := Deletion.degree_capped_iff.mp ((degreeProfile_congr a).symm.trans (degree.trans (degreeProfile_congr b)))
  have cmp : f '' Sᶜ=(f '' S)ᶜ := by
    ext w
    obtain ⟨z,rfl⟩ := f.surjective w
    simp
  have cs : IsComponent P.before (f '' S)ᶜ := by
    rw [←cmp]
    exact ⟨connected_iso (imageChart f Sᶜ) sm.1,chart_cut f sm.2⟩
  have ct : (f '' S)ᶜ.ncard=3 := by rw [←cmp,Set.ncard_image_of_injective _ f.injective,three]
  apply common_chart f.symm g.symm
  rcases extreme with lo|hi
  · apply large_minimum_triple P Q fit upper (decks 9 (le_refl _)) deg (chart_cut f cut) cs ct (j x)
    intro y ne
    obtain ⟨v,rfl⟩ := j.surjective y
    exact j.map_rel_iff.mpr (lo v (fun eq => ne (congrArg j eq)))
  · apply large_maximum_triple P Q fit upper (decks 9 (le_refl _)) deg (chart_cut f cut) cs ct (j x)
    intro y ne
    obtain ⟨v,rfl⟩ := j.surjective y
    exact j.map_rel_iff.mpr (hi v (fun eq => ne (congrArg j eq)))

/-- In the surviving 12+3 case, every event of the large component fails
to be a least event and fails to be a greatest event of that component. -/
theorem no_extreme_in_twelve (noConnected : 17∉ConnectedCollisionSizes 9)
    (A B : BoundedCausalSet (Fin 17)) [DecidableRel A.before] [DecidableRel B.before]
    (five : SameFiveInvariants A B) (nine : SameDeck A.before B.before 9)
    (apart : ¬IsoOrDual A.before B.before) {S} (cut : matchesCut False False (inner A) S)
    (sm : IsComponent (inner A) Sᶜ) (three : Sᶜ.ncard=3) (x : S) :
    (∃ y : S,y≠x ∧ ¬inner A x.val y.val) ∧ (∃ y : S,y≠x ∧ ¬inner A y.val x.val) := by
  classical
  have decks (j : ℕ) (hj : j≤9) := DeckLocal.sameDeck_down nine (by decide) hj
  have pair : 17∈CollisionSizes 9 := ⟨A,B,inferInstance,inferInstance,five,fun j => decks j (by omega),apart⟩
  have min := (minimal_after_connected_exclusion noConnected pair).symm
  have nope : ¬((∀y : S,y≠x → inner A x.val y.val) ∨ (∀y : S,y≠x → inner A y.val x.val)) := by
    intro h
    obtain ⟨U,V,non,uc,vc,eq⟩ := bounded_large_extreme A B (m:=15) rfl (by decide) (by decide) nine
      five.2.2.2.1 cut sm three x h
    exact no_common_parallel_at_minimum (by decide) A B min five decks apart non uc vc eq
  push Not at nope
  exact nope

#print axioms bounded_large_extreme
#print axioms no_extreme_in_twelve

end DeckLocal.Seventeen
