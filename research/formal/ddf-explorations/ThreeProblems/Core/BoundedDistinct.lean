import Core.DistinctReconstruct
import Core.BoundedRows

/-! At nine cards, four interior events with successors can support a
collision only if two of those events have the same two degree counts.
The statement applies to either orientation of an actual bounded order. -/

namespace ThreeProblems.Core.BoundedDistinct

open SmallSource DeckLocal.Components
open DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants
open DDF.FrontierDiscovery.SpacetimeCausalSetReconstructionAndDiscreteness
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open DDF.UnifiedReality.CombinatoricsAndGraphs.ConnectedFiveInvariantCausalDecks
open scoped Classical
noncomputable section

def Unique {V : Type} [Fintype V] (r : V → V → Prop) [DecidableRel r] : Prop :=
  ∀ x y, (∃ z,r x z) → (∃ z,r y z) → outDeg r x=outDeg r y → inDeg r x=inDeg r y → x=y

private theorem pull_unique {V W : Type} [Fintype V] [Fintype W]
    {r : V → V → Prop} {s : W → W → Prop} [DecidableRel r] [DecidableRel s]
    (e : r ≃r s) (unique : Unique s) : Unique r := by
  rintro x y ⟨a,ha⟩ ⟨b,hb⟩ o i
  apply e.injective
  exact unique _ _ ⟨e a,e.map_rel_iff.mpr ha⟩ ⟨e b,e.map_rel_iff.mpr hb⟩
    ((outDeg_congr e x).symm.trans (o.trans (outDeg_congr e y)))
    ((inDeg_congr e x).symm.trans (i.trans (inDeg_congr e y)))

private theorem labeled {m : ℕ} {r s : Fin m → Fin m → Prop} [DecidableRel r] [DecidableRel s]
    (enough : 9 ≤ m) (deck : SameDeck r s 9) (profile : degreeProfile r=degreeProfile s)
    (few : countRows r ≤ 4) (unique : Unique r) : Nonempty (r ≃r s) := by
  have names : Function.Injective (fun i : ↥(active r) => DeckLocal.Separation.degreeCode r i.1) := by
    intro x y eqn
    obtain ⟨o,i⟩ := DeckLocal.Separation.degreeCode_inj eqn
    exact Subtype.ext (unique x y ((active_iff _ _).1 x.2) ((active_iff _ _).1 y.2) o i)
  obtain ⟨e,h⟩ := DistinctRows.nine_four deck enough profile names ((countRows_fin r) ▸ few)
  exact ⟨⟨e,fun {_ _} => (h _ _).symm⟩⟩

def FourNamed {V : Type} [Fintype V] (r : V → V → Prop) [DecidableRel r] : Prop :=
  countRows r ≤ 4 ∧ Unique r

private theorem pull_four {V W : Type} [Fintype V] [Fintype W]
    {r : V → V → Prop} {s : W → W → Prop} [DecidableRel r] [DecidableRel s]
    (e : r ≃r s) (known : FourNamed s) : FourNamed r :=
  ⟨(countRows_iso e).symm ▸ known.1,pull_unique e known.2⟩

theorem bounded {n m : ℕ} (A B : BoundedCausalSet (Fin n))
    [DecidableRel A.before] [DecidableRel B.before] (size : n=m+2) (enough : 9 ≤ m)
    (deck : SameDeck A.before B.before 9) (degree : degreeProfile A.before=degreeProfile B.before)
    (known : FourNamed (inner A) ∨ FourNamed (flipRel (inner A))) : Nonempty (A.before ≃r B.before) := by
  classical
  obtain ⟨P,Q,dp,dq,⟨f⟩,⟨g⟩,decks⟩ := DeckLocal.Deletion.remove_bounds (k:=9) A B size
    (fun j hj => DeckLocal.sameDeck_down deck (by omega) hj)
  have profile := DeckLocal.Deletion.degree_capped_iff.mp
    ((degreeProfile_congr f).symm.trans (degree.trans (degreeProfile_congr g)))
  let a := innerIso A f
  have plain := decks 9 (le_refl _)
  suffices found : Nonempty (P.before ≃r Q.before) by
    obtain ⟨e⟩ := found
    exact ⟨f.trans ((addBoundsRel_congr e).trans g.symm)⟩
  rcases known with h|h
  · have named := pull_four a.symm h
    exact labeled enough plain profile named.1 named.2
  · have named := pull_four (relIsoFlip a).symm h
    have rev : degreeProfile (flipRel P.before)=degreeProfile (flipRel Q.before) := by
      rw [degreeProfile_flip,degreeProfile_flip,profile]
    obtain ⟨e⟩ := labeled enough (DeckLocal.Separation.sameDeck_flip plain) rev named.1 named.2
    exact ⟨⟨e.toEquiv,fun {x y} => @e.map_rel_iff' y x⟩⟩

#print axioms bounded

end
end ThreeProblems.Core.BoundedDistinct
