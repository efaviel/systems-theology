import Core.BoundedDistinct
import Core.ClassMasses
import Core.DistinctBudget
import Core.BoundedModels
import Core.DeckSwapConnected
import Core.TaperedBounds
import Core.RootedDyadic
import Core.RootedHeavy
import Core.RootedExampleVerified
import DeckLocal.RigidCoreSevenAll
import DeckLocal.IdealCrossBudget
import DeckLocal.IdealSevenFloor
import DeckLocal.IdealThreeByThree
import DeckLocal.IdealThreeCollision
import DeckLocal.RigidCoreMatchingExact
import DeckLocal.ComponentsFlanks
import DeckLocal.ComponentsMinimumDegree
import DeckLocal.ComponentsNoCommon
import DeckLocal.ComponentsOrdinalMinimum
import DeckLocal.DeletionClassification
import DeckFork.ForkAllTables
import DeckFork.ForkGuardExample
import DeckLocal.ComponentsGap
import DeckLocal.DeletionEndpoint
import DeckGraphs.Collisions
import DeckPaths.FoldAsymptotic

/-! Necessary conditions on the actual interiors of a sixteen- or
seventeen-event nine-card collision. An eighteen-event witness is known.
The hypotheses below do not exhaust the two smaller candidate orders. -/

namespace ThreeProblems.Core.NineResults

open Finset DeckLocal.Components DeckLocal.RigidCore
open DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants
open DDF.FrontierDiscovery.SpacetimeCausalSetReconstructionAndDiscreteness
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open DDF.UnifiedReality.CombinatoricsAndGraphs.ConnectedFiveInvariantCausalDecks
open scoped Classical
noncomputable section

private theorem twin_mono {V W : Type} [Fintype V] [Fintype W] {r : V → V → Prop} {s : W → W → Prop}
    (e : r ≃r s) : Fintype.card (Classes r) ≤ Fintype.card (Classes s) := by
  let f (u : Classes r) := classOf s (e (representative r u))
  apply Fintype.card_le_of_injective f
  intro u v eq
  have rel (x y : V) : profile s (e x) (e y)=profile r x y :=
    Prod.ext (propext e.map_rel_iff) (propext e.map_rel_iff)
  apply (class_rep r u).symm.trans
  apply Eq.trans _ (class_rep r v)
  apply Subtype.ext
  funext z
  have h := congrFun (congrArg Subtype.val eq) (e z)
  change profile s (e (representative r u)) (e z)=profile s (e (representative r v)) (e z) at h
  exact (rel _ _).symm.trans (h.trans (rel _ _))

/-- At nine cards, six distinct two-sided neighborhoods anywhere in the
interior suffice, regardless of the number of repeated events per class. -/
theorem six_interior {n m : ℕ} (A B : BoundedCausalSet (Fin n)) [DecidableRel A.before] [DecidableRel B.before]
    (size : n=m+2) (enough : 9 ≤ m) (deck : SameDeck A.before B.before 9)
    (small : Fintype.card (Classes (inner A)) ≤ 6) : Nonempty (A.before ≃r B.before) := by
  classical
  obtain ⟨P,Q,dp,dq,⟨f⟩,⟨g⟩,h⟩ := DeckLocal.Deletion.remove_bounds (k:=9) A B size
    (fun j hj => DeckLocal.sameDeck_down deck (by omega) hj)
  have few := (twin_mono (innerIso A f).symm).trans small
  obtain ⟨e⟩ := six_class_nine (h 9 (le_refl _)) enough P.irrefl P.trans few
  exact ⟨f.trans ((addBoundsRel_congr e).trans g.symm)⟩

/-- Seven distinct two-sided neighborhoods suffice at nine, in the
actual interior of an arbitrarily large bounded order. -/
theorem seven_interior {n m : ℕ} (A B : BoundedCausalSet (Fin n)) [DecidableRel A.before] [DecidableRel B.before]
    (size : n=m+2) (enough : 9 ≤ m) (deck : SameDeck A.before B.before 9)
    (small : Fintype.card (Classes (inner A)) ≤ 7) : Nonempty (A.before ≃r B.before) := by
  classical
  obtain ⟨P,Q,dp,dq,⟨f⟩,⟨g⟩,h⟩ := DeckLocal.Deletion.remove_bounds (k:=9) A B size
    (fun j hj => DeckLocal.sameDeck_down deck (by omega) hj)
  have few := (twin_mono (innerIso A f).symm).trans small
  obtain ⟨e⟩ := seven_class_nine (h 9 (le_refl _)) enough P.irrefl P.trans few
  exact ⟨f.trans ((addBoundsRel_congr e).trans g.symm)⟩

/-- A joint necessary condition, on one member of a putative counterexample. -/
structure Candidate {n : ℕ} (A : BoundedCausalSet (Fin n)) [DecidableRel A.before] : Prop where
  largeComponent : ∃ S, IsComponent (inner A) S ∧ 9<S.ncard
  twinClasses : 8 ≤ Fintype.card (Classes (inner A))
  noMatching : ¬BoundedModels.Model (inner A) (@pairedRelation (Fin 4) false)
  noCrown : ¬BoundedModels.Model (inner A) (@pairedRelation (Fin 4) true)
  outgoing : 4 ≤ SmallSource.countRows (inner A)
  incoming : 4 ≤ SmallSource.countRows (flipRel (inner A))
  outgoingTies : ¬BoundedDistinct.FourNamed (inner A)
  incomingTies : ¬BoundedDistinct.FourNamed (flipRel (inner A))
  pasts : 3 ≤ (DeckLocal.Ideal.exceptionalIdeals A.before).card
  futures : 3 ≤ (DeckLocal.Ideal.exceptionalIdeals (flipRel A.before)).card
  pastTies : DeckLocal.Ideal.FourOrRepeated A.before
  futureTies : DeckLocal.Ideal.FourOrRepeated (flipRel A.before)
  exceptions : 7 ≤ (DeckLocal.Ideal.exceptionalIdeals A.before).card+
    (DeckLocal.Ideal.exceptionalIdeals (flipRel A.before)).card

theorem remaining_cases {n : ℕ} (A B : BoundedCausalSet (Fin n)) [DecidableRel A.before] [DecidableRel B.before]
    (size : n=16 ∨ n=17) (five : SameFiveInvariants A B)
    (deck : SameDeck A.before B.before 9) (apart : ¬IsoOrDual A.before B.before) :
    Candidate A ∧ Candidate B := by
  let m := n-2
  have total : n=m+2 := by dsimp [m]; omega
  have cap : 9 ≤ m := by dsimp [m]; omega
  have small : m<2*9 := by dsimp [m]; omega
  have twA : 8 ≤ Fintype.card (Classes (inner A)) := by
    by_contra! few
    exact apart (Or.inl (seven_interior A B total cap deck (by omega)))
  have twB : 8 ≤ Fintype.card (Classes (inner B)) := by
    by_contra! few
    obtain ⟨e⟩ := seven_interior B A total cap (DeckLocal.sameDeck_symm deck) (by omega)
    exact apart (Or.inl ⟨e.symm⟩)
  obtain ⟨p,q⟩ := large_components_necessary A B total cap small deck (fun x => apart (Or.inl x))
  obtain ⟨a,b⟩ := SmallSource.collision_floor A B total (by decide) cap deck five apart
  obtain ⟨i,j,u,v⟩ := DeckLocal.Ideal.nine_collision_floor_twenty_one A B (by omega) (by omega) five deck apart
  obtain ⟨w,x,y,z⟩ := DeckLocal.Ideal.nine_collision_four_or_repeat A B (by omega) (by omega) five deck apart
  have offA (h : BoundedDistinct.FourNamed (inner A) ∨ BoundedDistinct.FourNamed (flipRel (inner A))) : False :=
    apart (Or.inl (BoundedDistinct.bounded A B total cap deck five.2.2.2.1 h))
  have offB (h : BoundedDistinct.FourNamed (inner B) ∨ BoundedDistinct.FourNamed (flipRel (inner B))) : False := by
    obtain ⟨e⟩ := BoundedDistinct.bounded B A total cap (DeckLocal.sameDeck_symm deck) five.2.2.2.1.symm h
    exact apart (Or.inl ⟨e.symm⟩)
  obtain ⟨ea,eb⟩ := DeckLocal.Ideal.nine_collision_seven_exceptions A B (by omega) (by omega) five deck apart
  have noA {I : Type} {H : I → I → Prop} (sol : BoundedModels.Reconstructs H 9) :
      ¬BoundedModels.Model (inner A) H := fun h => apart (Or.inl (BoundedModels.interior sol A B total cap deck h))
  have noB {I : Type} {H : I → I → Prop} (sol : BoundedModels.Reconstructs H 9) :
      ¬BoundedModels.Model (inner B) H := by
    intro h
    obtain ⟨e⟩ := BoundedModels.interior sol B A total cap (DeckLocal.sameDeck_symm deck) h
    exact apart (Or.inl ⟨e.symm⟩)
  exact ⟨⟨p,twA,noA BoundedModels.four_matching,noA BoundedModels.four_crown,a.1,a.2,fun h => offA (Or.inl h),fun h => offA (Or.inr h),i,u,w,y,ea⟩,
    ⟨q,twB,noB BoundedModels.four_matching,noB BoundedModels.four_crown,b.1,b.2,fun h => offB (Or.inl h),fun h => offB (Or.inr h),j,v,x,z,eb⟩⟩

#print axioms seven_interior
#print axioms six_interior
#print axioms remaining_cases

end
end ThreeProblems.Core.NineResults
