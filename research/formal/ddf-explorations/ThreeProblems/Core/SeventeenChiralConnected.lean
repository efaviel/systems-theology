import Core.FourChiralEnds
import DeckLocal.SeventeenDisconnectedConeFour

/-! The remaining four-point parallel end cannot occur in a reduced
chiral obstruction. A minimal such obstruction is connected in both
its comparability graph and its incomparability graph. -/

namespace ThreeProblems.Core.OrdinalBlocks

open DeckLocal DeckLocal.Components DeckLocal.Seventeen
open DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants
open DDF.FrontierDiscovery.SpacetimeCausalSetReconstructionAndDiscreteness
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open DDF.UnifiedReality.CombinatoricsAndGraphs.ConnectedFiveInvariantCausalDecks
open scoped Classical

private theorem swapcut {V : Type} {r : V → V → Prop} {S : Set V} (h : matchesCut False False r S) :
    matchesCut False False (flipRel r) S := fun x hx y hy => ⟨(h x hx y hy).2,(h x hx y hy).1⟩

theorem unique_four_selfdual {m : ℕ} (P : CausalSet (Fin m)) [DecidableRel P.before]
    (lo : 9 ≤ m) (hi : m ≤ 15) (deck : SameDeck P.before (flipRel P.before) 9)
    {S : Set (Fin m)} (cs : IsComponent P.before S) (ct : IsComponent P.before Sᶜ)
    (greater : Sᶜ.ncard < S.ncard) (four : Sᶜ.ncard=4) :
    Nonempty (restrict P.before Sᶜ ≃r flipRel (restrict P.before Sᶜ)) := by
  classical
  by_contra no
  let Q := reversePoset P
  have deg := ThreeProblems.DeckDegrees.degreeProfile_of_nineDeck P Q deck lo hi
  have sides := four_chiral_ends (portion P Sᶜ) (by rwa [Set.fintypeCard_eq_ncard]) ct.1 no
  rcases sides with ⟨⟨x,h⟩,notop⟩|⟨⟨x,h⟩,nobottom⟩
  · obtain ⟨T,cutT,⟨g⟩⟩ := mirrored_four P deck lo hi deg ct.2 four x h notop
    exact no (unique_mirror_factor P cs.1 greater cutT g)
  · have hd : SameDeck Q.before (reversePoset Q).before 9 := DeckLocal.sameDeck_symm deck
    have de : degreeProfile Q.before=degreeProfile (reversePoset Q).before := deg.symm
    obtain ⟨T,cutT,⟨g⟩⟩ := mirrored_four Q hd lo hi de (swapcut ct.2) four x h nobottom
    exact no (unique_mirror_factor P cs.1 greater (swapcut cutT) (relIsoFlip g))

def TwoConnectedChiral (m : ℕ) : Prop := ∃ (P : CausalSet (Fin m)) (_ : DecidableRel P.before),
    SameDeck P.before (flipRel P.before) 9 ∧ ¬Nonempty (P.before ≃r flipRel P.before) ∧
    Connected (incomparable P.before) ∧ Connected P.before

theorem both_connected {m : ℕ} (lo : 9 ≤ m) (hi : m ≤ 14) (h : ReducedChiral m) : TwoConnectedChiral m := by
  obtain ⟨P,dp,deck,ne,ord,rest⟩ := chiral_components lo hi h
  refine ⟨P,dp,deck,ne,ord,?_⟩
  rcases rest with connected|⟨_,S,cs,ct,ten,four,no⟩
  · exact connected
  · exact (no (unique_four_selfdual P lo (by omega) deck cs ct (by omega) four)).elim

#print axioms unique_four_selfdual
#print axioms both_connected

end ThreeProblems.Core.OrdinalBlocks
