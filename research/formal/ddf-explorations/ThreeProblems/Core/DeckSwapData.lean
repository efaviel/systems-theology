import Core.DeckSwapSeparation
import DeckLocal.ComponentsNoCommon
import DeckLocal.ComponentsOrdinalData

/-! The ordinal block interchange preserves all the additional causal
data when the input blocks agree on degree profiles and homogeneous
pattern counts. Their own interval bins need no agreement. -/

namespace ThreeProblems.Core.DeckSwap

open DeckLocal DeckLocal.Components Finset
open DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants
open DDF.FrontierDiscovery.SpacetimeCausalSetReconstructionAndDiscreteness
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open DDF.UnifiedReality.CombinatoricsAndGraphs.ConnectedFiveInvariantCausalDecks
open scoped Classical
noncomputable section

variable {m k : ℕ}

theorem swapped_data (a b : R m) [DecidableRel a] [DecidableRel b]
    (h : Deletion.HomogeneousCounts a b) (deg : degreeProfile a=degreeProfile b) :
    Deletion.HomogeneousCounts (J a b) (J b a) ∧ degreeProfile (J a b)=degreeProfile (J b a) ∧
    ∀ j,intervalAbundance (J a b) j=intervalAbundance (J b a) j := by
  classical
  obtain ⟨e,hits⟩ := Separation.degree_alignment a b deg
  have into (y) : inDeg a (e.symm y)=inDeg b y := by simpa using (hits (e.symm y)).2.symm
  refine ⟨?_,?_,?_⟩
  · intro I inst p hp
    rw [show J a b=join True False a b from rfl,show J b a=join True False b a from rfl,card_join,card_join]
    apply sum_congr rfl
    intro S _
    have same (U : Set I) : Nat.card (restrict p U ↪r a)=Nat.card (restrict p U ↪r b) :=
      h U _ (Deletion.homogeneous_restrict hp U)
    rw [coefficient_formula,coefficient_formula,same S,same Sᶜ]
  · simp only [J,degree_ordinal,deg]
  · intro j
    have mixed : crossBin a b j=crossBin b a j := by
      let f := Equiv.prodCongr e e.symm
      unfold crossBin
      apply card_bij (fun z _ => f z)
      · rintro ⟨x,y⟩ mem
        apply mem_filter.mpr
        refine ⟨mem_univ _,?_⟩
        change outDeg b (e x)+inDeg a (e.symm y)=j
        rw [(hits x).1,into y]
        exact (mem_filter.mp mem).2
      · exact fun _ _ _ _ same => f.injective same
      · intro p mem
        obtain ⟨⟨x,y⟩,rfl⟩ := f.surjective p
        refine ⟨(x,y),mem_filter.mpr ⟨mem_univ _,?_⟩,rfl⟩
        have known := (mem_filter.mp mem).2
        change outDeg b (e x)+inDeg a (e.symm y)=j at known
        rwa [(hits x).1,into y] at known
    simp only [J,bins_ordinal,mixed]
    omega

private def numbering (m : ℕ) : Fin (2*m) ≃ Fin m⊕Fin m :=
  (finCongr (show 2*m=m+m by omega)).trans finSumFinEquiv.symm

def ordinalOrder (P Q : CausalSet (Fin m)) : CausalSet (Fin (2*m)) where
  before x y := J P.before Q.before (numbering m x) (numbering m y)
  irrefl x := by cases h : numbering m x with
                 | inl z => exact P.irrefl z
                 | inr z => exact Q.irrefl z
  trans := by
    intro x y z
    cases hx : numbering m x <;> cases hy : numbering m y <;> cases hz : numbering m z <;>
      simp only [J,join] <;> first | exact P.trans | exact Q.trans | tauto
  finiteDiamond _ _ := Set.toFinite _

private instance (P Q : CausalSet (Fin m)) [DecidableRel P.before] [DecidableRel Q.before] :
    DecidableRel (ordinalOrder P Q).before := fun x y => inferInstanceAs
      (Decidable (J P.before Q.before (numbering m x) (numbering m y)))

def ordinalIso (P Q : CausalSet (Fin m)) : (ordinalOrder P Q).before ≃r J P.before Q.before :=
  ⟨numbering m,Iff.rfl⟩

/-- Two ordinary nonisomorphic mates generate a bounded collision one
card level higher, under just the two input profile equalities. -/
theorem higher_collision (P Q : CausalSet (Fin m)) [DecidableRel P.before] [DecidableRel Q.before]
    (enough : 2 ≤ k) (ordinary : ¬Nonempty (P.before ≃r Q.before)) (agree : CountsThrough k P.before Q.before)
    (hom : Deletion.HomogeneousCounts P.before Q.before) (deg : degreeProfile P.before=degreeProfile Q.before) :
    2*m+2∈CollisionSizes (k+1) ∨ 2*m+3∈ConnectedCollisionSizes (k+1) := by
  let a := ordinalIso P Q
  let b := ordinalIso Q P
  obtain ⟨hh,dd,ii⟩ := swapped_data P.before Q.before hom deg
  apply collision_from_distinct_data (by omega) (ordinalOrder P Q) (ordinalOrder Q P)
    (counts_congr a.symm b.symm (next_deck True False agree)) (Deletion.homogeneous_congr a.symm b.symm hh)
    ((degreeProfile_congr a).trans (dd.trans (degreeProfile_congr b).symm))
    (fun j => (intervalAbundance_congr a j).trans ((ii j).trans (intervalAbundance_congr b j).symm))
  rintro ⟨e⟩
  exact ordinary ((decide_swap P.before Q.before P.irrefl Q.irrefl).1.mp ⟨a.symm.trans (e.trans b)⟩)

#print axioms swapped_data
#print axioms higher_collision

end
end ThreeProblems.Core.DeckSwap
