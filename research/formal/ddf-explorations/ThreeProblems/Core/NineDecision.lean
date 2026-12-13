import Core.NineResults

/-! The exact finite obligations for a proof of equality at eighteen.
The previously census-supported lower cutoff is an explicit hypothesis. -/

namespace ThreeProblems.Core.NineResults

open DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open DDF.UnifiedReality.CombinatoricsAndGraphs.ConnectedFiveInvariantCausalDecks
open scoped Classical
noncomputable section

def SurvivingPair (n : ℕ) : Prop :=
  ∃ (A B : BoundedCausalSet (Fin n)) (_ : DecidableRel A.before) (_ : DecidableRel B.before),
    SameFiveInvariants A B ∧ SameDeck A.before B.before 9 ∧ ¬IsoOrDual A.before B.before ∧ Candidate A ∧ Candidate B

theorem surviving_iff {n : ℕ} (order : n=16 ∨ n=17) : SurvivingPair n ↔ n∈CollisionSizes 9 := by
  constructor
  · rintro ⟨A,B,da,db,five,deck,apart,_,_⟩
    exact ⟨A,B,da,db,five,fun j => DeckLocal.sameDeck_down deck (by omega) (Nat.le_of_lt_succ j.isLt),apart⟩
  · rintro ⟨A,B,da,db,five,decks,apart⟩
    have nine : SameDeck A.before B.before 9 := decks ⟨9,by decide⟩
    have pair := remaining_cases A B order five nine apart
    exact ⟨A,B,da,db,five,nine,apart,pair⟩

/-- Relative to the 16-event lower cutoff, the simultaneous exact value
for both minima is equivalent to excluding precisely these two classes. -/
theorem eighteen_iff (lower : 16 ≤ sInf (CollisionSizes 9)) :
    (sInf (CollisionSizes 9)=18 ∧ sInf (ConnectedCollisionSizes 9)=18) ↔
      ¬SurvivingPair 16 ∧ ¬SurvivingPair 17 := by
  have a := Nat.sInf_le DeckGraphs.unrestricted_eighteen
  have b := Nat.sInf_le DeckGraphs.connected_eighteen
  have middle := (connected_five_invariant_causal_deck_linear_bounds.1 9).2.1
  constructor
  · rintro ⟨eqn,_⟩
    constructor
    · intro pair
      have le := Nat.sInf_le ((surviving_iff (Or.inl rfl)).1 pair)
      omega
    · intro pair
      have le := Nat.sInf_le ((surviving_iff (Or.inr rfl)).1 pair)
      omega
  · rintro ⟨no16,no17⟩
    have member := Nat.sInf_mem (show (CollisionSizes 9).Nonempty from ⟨18,DeckGraphs.unrestricted_eighteen⟩)
    have h16 : sInf (CollisionSizes 9)≠16 := fun eqn => no16 ((surviving_iff (Or.inl rfl)).2 (eqn ▸ member))
    have h17 : sInf (CollisionSizes 9)≠17 := fun eqn => no17 ((surviving_iff (Or.inr rfl)).2 (eqn ▸ member))
    omega

#print axioms surviving_iff
#print axioms eighteen_iff

end
end ThreeProblems.Core.NineResults
