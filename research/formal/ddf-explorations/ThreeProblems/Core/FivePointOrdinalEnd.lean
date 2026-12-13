import DeckFour.Coverage
import DeckLocal.ComponentsEndMates
import Mathlib.Data.List.Nodup

/-! Directed degree profiles distinguish all sixty-three orders on five
points. Coverage is supplied by the checked one-point extension theorem. -/

namespace ThreeProblems.Core.OrdinalBlocks

open DeckLocal.Components
open DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants
open DDF.FrontierDiscovery.SpacetimeCausalSetReconstructionAndDiscreteness
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open DDF.UnifiedReality.CombinatoricsAndGraphs.ConnectedFiveInvariantCausalDecks

private def fingerprint (z : ℕ) :=
  ((degreeProfile (DeckFour.rel 5 (DeckFour.code z))).map (fun d => (6:ℕ)^(5*d.1+d.2))).sum

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
private theorem five_distinct : (DeckFour.table5.flatten.map fingerprint).Nodup := by decide +kernel

/-- The carriers can be arbitrary. No labeling or embedded four-point
configuration is a hypothesis. -/
theorem five_degrees {V W : Type} [Fintype V] [Fintype W]
    (P : CausalSet V) (Q : CausalSet W) [DecidableRel P.before] [DecidableRel Q.before]
    (v : Fintype.card V=5) (w : Fintype.card W=5) (profile : degreeProfile P.before=degreeProfile Q.before) :
    Nonempty (P.before ≃r Q.before) := by
  obtain ⟨p,hu,ht,⟨e⟩⟩ := exists_upperTriangular_iso v P
  obtain ⟨q,gu,gt,⟨f⟩⟩ := exists_upperTriangular_iso w Q
  obtain ⟨a,ha,⟨u⟩⟩ := DeckFour.cover5 p hu ht
  obtain ⟨b,hb,⟨z⟩⟩ := DeckFour.cover5 q gu gt
  have deg := (degreeProfile_congr (e.trans u)).symm.trans (profile.trans (degreeProfile_congr (f.trans z)))
  have eq : a=b := List.inj_on_of_nodup_map five_distinct ha hb
    (show fingerprint a=fingerprint b by unfold fingerprint; rw [deg])
  subst b
  exact ⟨(e.trans u).trans (f.trans z).symm⟩

private def restricted {V : Type} [Finite V] (P : CausalSet V) (S : Set V) : CausalSet S where
  before := restrict P.before S
  irrefl _ := P.irrefl _
  trans h g := P.trans h g
  finiteDiamond _ _ := Set.toFinite _

private instance {V : Type} [Finite V] (P : CausalSet V) [d : DecidableRel P.before] (S : Set V) :
    DecidableRel (restricted P S).before := fun x y => d x.1 y.1

/-- At any level at least three a minimum witness has no five-point
ordinal end in either orientation. -/
theorem no_five_end {n k : ℕ} (hk : 3 ≤ k) (A B : BoundedCausalSet (Fin n))
    [DecidableRel A.before] [DecidableRel B.before] (minimum : n=sInf (CollisionSizes k))
    (five : SameFiveInvariants A B) (decks : ∀ j ≤ k,SameDeck A.before B.before j) (apart : ¬IsoOrDual A.before B.before)
    {S : Set {x | IsInterior A x}} (cut : matchesCut True False (inner A) S ∨ matchesCut False True (inner A) S) :
    S.ncard ≠ 5 := by
  classical
  intro eq
  obtain ⟨T,_,card,profile,no⟩ := ordinal_end_degree_mates hk A B minimum five decks apart (by omega : 2 ≤ S.ncard) cut
  exact no (five_degrees (restricted (onInterior A) S) (restricted (onInterior B) T)
    (by rwa [Set.fintypeCard_eq_ncard]) (by rw [Set.fintypeCard_eq_ncard,←card,eq]) profile)

#print axioms five_degrees
#print axioms no_five_end

end ThreeProblems.Core.OrdinalBlocks
