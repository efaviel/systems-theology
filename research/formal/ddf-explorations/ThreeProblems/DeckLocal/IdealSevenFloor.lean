import DeckLocal.IdealOppositeBudget

/-! Any bounded order with at most six exceptional directions in total
is reconstructible from seven-event cards and its joint degree profile. -/

namespace DeckLocal.Ideal

open DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny

theorem six_exception_reconstruct {n k : ℕ} (P Q : BoundedCausalSet (Fin n))
    [DecidableRel P.before] [DecidableRel Q.before] (lo : k≤n) (budget : 7≤k)
    (profile : degreeProfile P.before=degreeProfile Q.before) (deck : SameDeck P.before Q.before k)
    (few : (exceptionalIdeals P.before).card+(exceptionalIdeals (flipRel P.before)).card≤6) :
    Nonempty (P.before ≃r Q.before) := by
  by_cases past : (exceptionalIdeals P.before).card≤3
  · by_cases future : (exceptionalIdeals (flipRel P.before)).card≤3
    · exact three_by_three_reconstruct P Q lo budget profile deck past future
    · obtain ⟨c,d,h⟩ := named_pair_of_two P.bot (r := P.before) (by omega)
      exact two_ideals_by_opposite P Q profile deck lo (by omega) (Or.inl (by omega)) c d h
  · obtain ⟨c,d,h⟩ := named_pair_of_two P.top (r := flipRel P.before) (by omega)
    have flipped : degreeProfile (flipRel P.before)=degreeProfile (flipRel Q.before) := by
      rw [degreeProfile_flip,degreeProfile_flip,profile]
    obtain ⟨e⟩ := two_ideals_by_opposite (Separation.reverseOrder P) (Separation.reverseOrder Q)
      flipped (Separation.sameDeck_flip deck) lo (by omega)
      (Or.inl (show (exceptionalIdeals P.before).card+5≤2*k by omega)) c d h
    exact ⟨⟨e.toEquiv,fun {x y} => @e.map_rel_iff' y x⟩⟩

theorem collision_seven_without_upper_bound {n k : ℕ} (P Q : BoundedCausalSet (Fin n))
    [DecidableRel P.before] [DecidableRel Q.before] (lo : k≤n) (budget : 7≤k)
    (five : SameFiveInvariants P Q) (deck : SameDeck P.before Q.before k) (apart : ¬IsoOrDual P.before Q.before) :
    7≤(exceptionalIdeals P.before).card+(exceptionalIdeals (flipRel P.before)).card ∧
    7≤(exceptionalIdeals Q.before).card+(exceptionalIdeals (flipRel Q.before)).card := by
  constructor
  · by_contra! few
    exact apart (Or.inl (six_exception_reconstruct P Q lo budget five.2.2.2.1 deck (by omega)))
  · by_contra! few
    obtain ⟨e⟩ := six_exception_reconstruct Q P lo budget five.2.2.2.1.symm (DeckLocal.sameDeck_symm deck) (by omega)
    exact apart (Or.inl ⟨e.symm⟩)

theorem collision_minimal_exception_shape {n k : ℕ} (P Q : BoundedCausalSet (Fin n))
    [DecidableRel P.before] [DecidableRel Q.before] (lo : k≤n) (budget : 7≤k)
    (five : SameFiveInvariants P Q) (deck : SameDeck P.before Q.before k)
    (apart : ¬IsoOrDual P.before Q.before)
    (small : (exceptionalIdeals P.before).card+(exceptionalIdeals (flipRel P.before)).card≤7) :
    let a := (exceptionalIdeals P.before).card
    let b := (exceptionalIdeals (flipRel P.before)).card
    (a=3 ∧ b=4) ∨ (a=4 ∧ b=3) := by
  classical
  have lower := (collision_seven_without_upper_bound P Q lo budget five deck apart).1
  have left : 3≤(exceptionalIdeals P.before).card := by
    by_contra! two
    obtain ⟨c,d,h⟩ := named_pair_of_two P.bot (r := P.before) (by omega)
    exact apart (Or.inl (two_ideals_by_opposite P Q five.2.2.2.1 deck lo (by omega) (Or.inl (by omega)) c d h))
  have right : 3≤(exceptionalIdeals (flipRel P.before)).card := by
    by_contra! two
    obtain ⟨c,d,h⟩ := named_pair_of_two P.top (r := flipRel P.before) (by omega)
    have flipped : degreeProfile (flipRel P.before)=degreeProfile (flipRel Q.before) := by
      rw [degreeProfile_flip,degreeProfile_flip,five.2.2.2.1]
    obtain ⟨e⟩ := two_ideals_by_opposite (Separation.reverseOrder P) (Separation.reverseOrder Q)
      flipped (Separation.sameDeck_flip deck) lo (by omega)
      (Or.inl (show (exceptionalIdeals P.before).card+5≤2*k by omega)) c d h
    exact apart (Or.inl ⟨⟨e.toEquiv,fun {x y} => @e.map_rel_iff' y x⟩⟩)
  dsimp only
  omega

#print axioms collision_minimal_exception_shape
#print axioms six_exception_reconstruct
#print axioms collision_seven_without_upper_bound

end DeckLocal.Ideal

