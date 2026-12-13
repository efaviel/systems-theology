import Core.McKayEndpoint
import Core.TwoByTwoBounds
import DeckLocal.EightAtSeventeenSeparate

/-! Exact seventeen-event reduction retaining source exclusions on both
competitors. Local hypotheses are checked on the orders themselves. -/

namespace ThreeProblems.Core.SeventeenFrontier

open DeckLocal DeckLocal.Components DeckLocal.RigidCore
open DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants
open DDF.FrontierDiscovery.SpacetimeCausalSetReconstructionAndDiscreteness
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open DDF.UnifiedReality.CombinatoricsAndGraphs.ConnectedFiveInvariantCausalDecks
open scoped Classical

def remainingPair (n : ℕ) : Prop :=
  ∃ (A B : BoundedCausalSet (Fin n)) (_ : DecidableRel A.before) (_ : DecidableRel B.before),
    SameFiveInvariants A B ∧ SameDeck A.before B.before 9 ∧ ¬IsoOrDual A.before B.before ∧
    Connected (incomparable (inner A)) ∧ ¬TwoByTwoAnchor.Boundary (inner A) ∧
    ¬TwoByTwoAnchor.Boundary (inner B) ∧ (n=17 →
      9 ≤ Fintype.card (Classes (inner A)) ∧ 9 ≤ Fintype.card (Classes (inner B)))

def remainingChiral (m : ℕ) : Prop :=
  ∃ (P : CausalSet (Fin m)) (_ : DecidableRel P.before), SameDeck P.before (flipRel P.before) 9 ∧
    ¬Nonempty (P.before ≃r flipRel P.before) ∧ Connected (incomparable P.before) ∧
    Connected P.before ∧ ¬TwoByTwoAnchor.Boundary P.before

theorem pair_iff {n : ℕ} (lo : 11 ≤ n) : HardPair n ↔ remainingPair n := by
  constructor
  · rintro ⟨A,B,da,db,h,d,apart,c,_⟩
    refine ⟨A,B,da,db,h,d,apart,c,?_,?_,?_⟩
    · exact fun b => apart (.inl (TwoByTwoAnchor.bounded (m:=n-2) A B (by omega) (by omega) d b))
    · intro b
      obtain ⟨e⟩ := TwoByTwoAnchor.bounded (m:=n-2) B A (by omega) (by omega) (sameDeck_symm d) b
      exact apart (.inl ⟨e.symm⟩)
    · rintro rfl
      exact EightAtSeventeen.Separate.nine_classes_of_nonisomorphism A B d (fun i => apart (.inl i))
  · rintro ⟨A,B,da,db,h,d,apart,c,_,_,cl⟩
    exact ⟨A,B,da,db,h,d,apart,c,fun eq _ => (cl eq).1⟩

theorem chiral_iff {m : ℕ} (lo : 9 ≤ m) : ChiralCore m ↔ remainingChiral m := by
  constructor
  · rintro ⟨P,dp,d,apart,i,c⟩
    exact ⟨P,dp,d,apart,i,c,fun b => apart (TwoByTwoAnchor.intrinsic d lo b)⟩
  · rintro ⟨P,dp,d,apart,i,c,_⟩
    exact ⟨P,dp,d,apart,i,c⟩

private theorem change_range {a b : ℕ} (ha : 11 ≤ a) (hb : 9 ≤ b) :
    ((∃ n,a ≤ n ∧ n ≤ 17 ∧ HardPair n) ∨ (∃ m,b ≤ m ∧ m ≤ 14 ∧ ChiralCore m)) ↔
    (∃ n,a ≤ n ∧ n ≤ 17 ∧ remainingPair n) ∨ (∃ m,b ≤ m ∧ m ≤ 14 ∧ remainingChiral m) := by
  apply or_congr
  · constructor <;> rintro ⟨n,lo,hi,p⟩
    · exact ⟨n,lo,hi,(pair_iff (ha.trans lo)).mp p⟩
    · exact ⟨n,lo,hi,(pair_iff (ha.trans lo)).mpr p⟩
  · constructor <;> rintro ⟨m,lo,hi,p⟩
    · exact ⟨m,lo,hi,(chiral_iff (hb.trans lo)).mp p⟩
    · exact ⟨m,lo,hi,(chiral_iff (hb.trans lo)).mpr p⟩

theorem remaining_iff : 17∈CollisionSizes 9 ↔
    (∃ n,12 ≤ n ∧ n ≤ 17 ∧ remainingPair n) ∨ (∃ m,10 ≤ m ∧ m ≤ 14 ∧ remainingChiral m) :=
  seventeen_iff.trans (change_range (by decide) (by decide))

theorem remaining_with_ten (mc : TenPointReducedReconstruction) : 17∈CollisionSizes 9 ↔
    (∃ n,13 ≤ n ∧ n ≤ 17 ∧ remainingPair n) ∨ (∃ m,11 ≤ m ∧ m ≤ 14 ∧ remainingChiral m) :=
  (seventeen_with_ten mc).trans (change_range (by decide) (by decide))

#print axioms remaining_iff
#print axioms remaining_with_ten

end ThreeProblems.Core.SeventeenFrontier
