import DeckDegrees.Histograms
import DeckDegrees.Recovery

/-! Recovery of the complete joint degree histogram of a strict finite order
from its single ordinary nine-deck when its order is at most fifteen. -/

namespace ThreeProblems.DeckDegrees

open DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants
open DDF.FrontierDiscovery.SpacetimeCausalSetReconstructionAndDiscreteness
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny

/-- Every directed nine-deck mate on nine through fifteen vertices has
the same multiplicity at every predecessor and successor degree pair. -/
theorem jointCount_of_nineDeck {n : ℕ} (P Q : CausalSet (Fin n))
    [DecidableRel P.before] [DecidableRel Q.before] (hd : SameDeck P.before Q.before 9)
    (h9 : 9 ≤ n) (h15 : n ≤ 15) (i j : ℕ) :
    jointCount P.before i j = jointCount Q.before i j :=
  jointCount_of_separating_moments hd h9 h15 (degrees_fit_triangle P h15)
    (degrees_fit_triangle Q h15) moments_separate i j

#print axioms jointCount_of_nineDeck

/-- The recovered joint counts give equality of the ordinary degree-profile multisets. -/
theorem degreeProfile_of_nineDeck {n : ℕ} (P Q : CausalSet (Fin n))
    [DecidableRel P.before] [DecidableRel Q.before] (hd : SameDeck P.before Q.before 9)
    (h9 : 9 ≤ n) (h15 : n ≤ 15) : degreeProfile P.before = degreeProfile Q.before := by
  have profile (r : Fin n → Fin n → Prop) [DecidableRel r] (a b : ℕ) :
      (degreeProfile r).count (b,a) = jointCount r a b := by
    rw [degreeProfile,Multiset.count,Multiset.countP_map,← Finset.filter_val,Finset.card_val]
    unfold jointCount
    apply congrArg Finset.card
    apply Finset.filter_congr
    intro x _
    simp [and_comm,eq_comm]
  apply Multiset.ext.mpr
  rintro ⟨b,a⟩
  rw [profile,profile,jointCount_of_nineDeck P Q hd h9 h15]

#print axioms degreeProfile_of_nineDeck

end ThreeProblems.DeckDegrees
