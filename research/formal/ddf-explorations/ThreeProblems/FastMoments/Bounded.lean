import FastMoments.Reconstruct
import Core.BoundedRows
import Core.ComparabilityGraphDeck

/-! A nine-card collision with height-two interior has at least five
interior points on each nonisolated shore. -/

namespace FastMoments.Bounded

open ThreeProblems.Core ThreeProblems.Core.SmallSource
open DeckLocal.Components
open DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants
open DDF.FrontierDiscovery.SpacetimeCausalSetReconstructionAndDiscreteness
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open DDF.UnifiedReality.CombinatoricsAndGraphs.ConnectedFiveInvariantCausalDecks
open scoped Classical
noncomputable section

private theorem two_congr {A B : Type} {r : A → A → Prop} {s : B → B → Prop} (e : r ≃r s)
    (two : ComparabilityDeck.TwoLevels r) : ComparabilityDeck.TwoLevels s := by
  intro x y z xy yz
  obtain ⟨a,rfl⟩ := e.surjective x
  obtain ⟨b,rfl⟩ := e.surjective y
  obtain ⟨c,rfl⟩ := e.surjective z
  exact two a b c (e.map_rel_iff.mp xy) (e.map_rel_iff.mp yz)

private theorem ordinary {m : ℕ} (P Q : CausalSet (Fin m)) [DecidableRel P.before] [DecidableRel Q.before]
    (deck : SameDeck P.before Q.before 9) (size : 9 ≤ m) (deg : degreeProfile P.before = degreeProfile Q.before)
    (two : ComparabilityDeck.TwoLevels P.before)
    (few : countRows P.before ≤ 4 ∨ countRows (flipRel P.before) ≤ 4) : Nonempty (P.before ≃r Q.before) := by
  classical
  by_cases easy : countRows P.before ≤ 3 ∨ countRows (flipRel P.before) ≤ 3
  · exact either_side P Q deg deck size (by decide) easy
  push Not at easy
  rcases few with left | right
  · have four : (active P.before).card = 4 := by rw [←countRows_fin]; omega
    have ht : HeightTwo P.before := by
      rintro x y xy live
      obtain ⟨z,yz⟩ := (active_iff _ _).1 live
      exact two _ _ _ xy yz
    obtain ⟨e,he⟩ := Reconstruct.height_two_degree_profile deck size deg four ht
    exact ⟨⟨e,fun {_ _} => (he _ _).symm⟩⟩
  · have four : (active (flipRel P.before)).card = 4 := by rw [←countRows_fin]; omega
    have ht : HeightTwo (flipRel P.before) := by
      intro x y yx live
      obtain ⟨z,zy⟩ := (active_iff _ _).1 live
      exact two z y x zy yx
    have hd : degreeProfile (flipRel P.before) = degreeProfile (flipRel Q.before) := by
      rw [degreeProfile_flip,degreeProfile_flip,deg]
    obtain ⟨e,he⟩ := Reconstruct.height_two_degree_profile (DeckLocal.Separation.sameDeck_flip deck) size hd four ht
    exact ⟨⟨e,fun {x y} => (he y x).symm⟩⟩

theorem bounded {n m : ℕ} (A B : BoundedCausalSet (Fin n)) [DecidableRel A.before] [DecidableRel B.before]
    (size : n = m+2) (room : 9 ≤ m) (deck : SameDeck A.before B.before 9)
    (deg : degreeProfile A.before = degreeProfile B.before) (height : ComparabilityDeck.TwoLevels (inner A))
    (few : countRows (inner A) ≤ 4 ∨ countRows (flipRel (inner A)) ≤ 4) : Nonempty (A.before ≃r B.before) := by
  classical
  obtain ⟨P,Q,dp,dq,⟨f⟩,⟨g⟩,decks⟩ := DeckLocal.Deletion.remove_bounds (k:=9) A B size
    (fun j hj => DeckLocal.sameDeck_down deck (by omega) hj)
  have profile := DeckLocal.Deletion.degree_capped_iff.mp
    ((degreeProfile_congr f).symm.trans (deg.trans (degreeProfile_congr g)))
  let a := innerIso A f
  have h : countRows P.before ≤ 4 ∨ countRows (flipRel P.before) ≤ 4 := by
    rcases few with h|h
    · exact .inl ((countRows_iso a).symm ▸ h)
    · exact .inr ((countRows_iso (relIsoFlip a)).symm ▸ h)
  obtain ⟨e⟩ := ordinary P Q (decks 9 (le_refl _)) room profile (two_congr a height) h
  exact ⟨f.trans ((addBoundsRel_congr e).trans g.symm)⟩

theorem seventeen (A B : BoundedCausalSet (Fin 17)) [DecidableRel A.before] [DecidableRel B.before]
    (five : SameFiveInvariants A B) (deck : SameDeck A.before B.before 9) (apart : ¬IsoOrDual A.before B.before)
    (height : ComparabilityDeck.TwoLevels (inner A)) :
    5 ≤ countRows (inner A) ∧ 5 ≤ countRows (flipRel (inner A)) := by
  have no (few : countRows (inner A) ≤ 4 ∨ countRows (flipRel (inner A)) ≤ 4) : False :=
    apart (.inl (bounded (m:=15) A B (by decide) (by decide) deck five.2.2.2.1 height few))
  exact ⟨Nat.lt_of_not_ge (fun h => no (.inl h)), Nat.lt_of_not_ge (fun h => no (.inr h))⟩

#print axioms bounded
#print axioms seventeen

end
end FastMoments.Bounded
