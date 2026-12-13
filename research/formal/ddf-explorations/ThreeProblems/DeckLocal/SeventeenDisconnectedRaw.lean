import DeckLocal.SeventeenDisconnectedUniversal
import DeckLocal.SeventeenDisconnected

/-! Degree-marked factor recovery and its obstruction in a minimum raw collision. -/

namespace DeckLocal.Seventeen

open DeckLocal.Components DeckLocal.CoreBound
open DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants
open DDF.FrontierDiscovery.SpacetimeCausalSetReconstructionAndDiscreteness
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open DDF.UnifiedReality.CombinatoricsAndGraphs.ConnectedFiveInvariantCausalDecks
open scoped Classical

variable {I J : Type} {r : I → I → Prop} {s : J → J → Prop}

noncomputable def imageChart (e : r ≃r s) (S : Set I) : restrict r S ≃r restrict s (e '' S) :=
  ⟨e.toEquiv.subtypeEquiv (fun x => ⟨fun h => ⟨x,h,rfl⟩,fun ⟨_,h,eq⟩ => e.injective eq ▸ h⟩),
    fun {_ _} => e.map_rel_iff⟩

theorem chart_cut (e : r ≃r s) {S : Set I} (h : matchesCut False False r S) :
    matchesCut False False s (e '' S) := by
  rintro _ ⟨x,hx,rfl⟩ y hy
  obtain ⟨z,rfl⟩ := e.surjective y
  have c := h x hx z (fun hz => hy ⟨z,hz,rfl⟩)
  exact ⟨e.map_rel_iff.trans c.1,e.map_rel_iff.trans c.2⟩

theorem chart_color [Fintype I] [Fintype J] [DecidableRel r] [DecidableRel s] (e : r ≃r s) (x : I) :
    color s (e x)=color r x := Prod.ext (outDeg_congr e x).symm (inDeg_congr e x).symm

theorem raw_universal_transfer {n m k : ℕ} (A B : BoundedCausalSet (Fin n))
    [DecidableRel A.before] [DecidableRel B.before] (size : n=m+2) (fit : k ≤ m)
    (half : m/2+2≤k) (deck : SameDeck A.before B.before k) (degree : degreeProfile A.before=degreeProfile B.before)
    {S} (cut : matchesCut False False (inner A) S) (small : S.ncard+1≤k) (x : S)
    (universal : ∀ y : S,y≠x → inner A x.val y.val ∨ inner A y.val x.val)
    (unique : ∀ y,color (inner A) y=color (inner A) x.val → y=x.val) :
    ∃ T,matchesCut False False (inner B) T ∧ Nonempty (restrict (inner A) S ≃r restrict (inner B) T) := by
  classical
  obtain ⟨P,Q,dp,dq,⟨a⟩,⟨b⟩,ds⟩ := Deletion.remove_bounds A B size
    (fun j hj => DeckLocal.sameDeck_down deck (by omega) hj)
  let f := innerIso A a
  let g := innerIso B b
  let j := imageChart f S
  have deg := Deletion.degree_capped_iff.mp ((degreeProfile_congr a).symm.trans (degree.trans (degreeProfile_congr b)))
  have uc (v : f '' S) (ne : v≠j x) : P.before (j x).val v.val ∨ P.before v.val (j x).val := by
    obtain ⟨w,rfl⟩ := j.surjective v
    exact (universal w (fun e => ne (congrArg j e))).imp j.map_rel_iff.mpr j.map_rel_iff.mpr
  have un (v : Fin m) (eq : color P.before v=color P.before (j x).val) : v=(j x).val := by
    obtain ⟨w,rfl⟩ := f.surjective v
    change color P.before (f w)=color P.before (f x.val) at eq
    rw [chart_color,chart_color] at eq
    exact congrArg f (unique w eq)
  have sz : (f '' S).ncard+1≤k := by rwa [Set.ncard_image_of_injective _ f.injective]
  obtain ⟨T,ct,⟨v⟩⟩ := universal_factor P Q (ds k (le_refl _)) deg fit half (chart_cut f cut) sz (j x) uc un
  exact ⟨_,chart_cut g.symm ct,⟨j.trans (v.trans (imageChart g.symm T))⟩⟩

/-- Every universal point of a sufficiently small parallel factor of a
minimum collision has a second point with the same interior joint degree. -/
theorem repeated_universal_at_minimum {n m k : ℕ} (A B : BoundedCausalSet (Fin n))
    [DecidableRel A.before] [DecidableRel B.before] (size : n=m+2) (hk : 3≤k) (fit : k ≤ m)
    (half : m/2+2≤k) (minimum : n=sInf (CollisionSizes k))
    (five : SameFiveInvariants A B) (deck : SameDeck A.before B.before k) (apart : ¬IsoOrDual A.before B.before)
    {S} (cut : matchesCut False False (inner A) S) (small : S.ncard+1≤k) (x : S)
    (universal : ∀ y : S,y≠x → inner A x.val y.val ∨ inner A y.val x.val) :
    ∃ y,y≠x.val ∧ color (inner A) y=color (inner A) x.val := by
  classical
  by_contra! unique
  obtain ⟨T,other,iso⟩ := raw_universal_transfer A B size fit half deck five.2.2.2.1 cut small x universal
    (fun y eq => by_contradiction fun h => unique y h eq)
  exact no_common_parallel_at_minimum hk A B minimum five (fun _ hj => DeckLocal.sameDeck_down deck (by omega) hj)
    apart ⟨x.val,x.2⟩ cut other iso

#print axioms raw_universal_transfer
#print axioms repeated_universal_at_minimum

end DeckLocal.Seventeen
