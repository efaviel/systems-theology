import DeckLocal.IdealNine
import DeckLocal.SeparationDual

/-! The same two-ideal restriction holds for the principal futures of both
members of a bounded deck collision. -/

namespace DeckLocal.Ideal

open DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny

theorem two_future_reconstruct {n k : ℕ} (P Q : BoundedCausalSet (Fin n))
    [DecidableRel P.before] [DecidableRel Q.before]
    (profile : degreeProfile P.before=degreeProfile Q.before) (deck : SameDeck P.before Q.before k)
    (hkn : k≤n) (room : n+1≤2*k) (c d : Fin n) (comp : ComparableOutside (flipRel P.before) c d) :
    Nonempty (P.before ≃r Q.before) := by
  have flipped : degreeProfile (flipRel P.before)=degreeProfile (flipRel Q.before) := by
    rw [degreeProfile_flip,degreeProfile_flip,profile]
  obtain ⟨e⟩ := two_ideal_reconstruct (Separation.reverseOrder P) (Separation.reverseOrder Q)
    flipped (Separation.sameDeck_flip deck) hkn room c d comp
  exact ⟨⟨e.toEquiv,fun {x y} => @e.map_rel_iff' y x⟩⟩

theorem collision_future_floor {n k : ℕ} (P Q : BoundedCausalSet (Fin n))
    [DecidableRel P.before] [DecidableRel Q.before] (hkn : k≤n) (room : n+1≤2*k)
    (five : SameFiveInvariants P Q) (deck : SameDeck P.before Q.before k)
    (apart : ¬IsoOrDual P.before Q.before) (c d : Fin n) :
    (∃ y, y≠c ∧ y≠d ∧ ¬ComparableIdeal (flipRel P.before) y) ∧
    (∃ y, y≠c ∧ y≠d ∧ ¬ComparableIdeal (flipRel Q.before) y) := by
  classical
  constructor
  · by_contra! none
    exact apart (Or.inl (two_future_reconstruct P Q five.2.2.2.1 deck hkn room c d none))
  · by_contra! none
    obtain ⟨e⟩ := two_future_reconstruct Q P five.2.2.2.1.symm (DeckLocal.sameDeck_symm deck)
      hkn room c d none
    exact apart (Or.inl ⟨e.symm⟩)

noncomputable def exceptionalIdeals {α : Type*} [Fintype α] (r : α → α → Prop) : Finset α := by
  classical exact Finset.univ.filter fun y => ¬ComparableIdeal r y

theorem three_of_avoid {n : ℕ} (x : Fin n) (r : Fin n → Fin n → Prop)
    (avoid : ∀ c d,∃ y, y≠c ∧ y≠d ∧ ¬ComparableIdeal r y) :
    3≤(exceptionalIdeals r).card := by
  classical
  obtain ⟨a,_,_,ha⟩ := avoid x x
  obtain ⟨b,ba,_,hb⟩ := avoid a a
  obtain ⟨c,ca,cb,hc⟩ := avoid a b
  have size : ({a,b,c} : Finset (Fin n)).card = 3 := by simp [ba.symm,ca.symm,cb.symm]
  rw [← size]
  apply Finset.card_le_card
  intro z hz
  simp only [Finset.mem_insert,Finset.mem_singleton] at hz
  rcases hz with rfl|rfl|rfl <;> simp_all [exceptionalIdeals]

/-- At both unresolved smaller candidate orders for the nine-deck,
each member has three exceptional principal pasts and three exceptional
principal futures. -/
theorem nine_collision_three_each {n : ℕ} (P Q : BoundedCausalSet (Fin n))
    [DecidableRel P.before] [DecidableRel Q.before] (lo : 9≤n) (hi : n≤17)
    (five : SameFiveInvariants P Q) (deck : SameDeck P.before Q.before 9)
    (apart : ¬IsoOrDual P.before Q.before) :
    3≤(exceptionalIdeals P.before).card ∧ 3≤(exceptionalIdeals Q.before).card ∧
      3≤(exceptionalIdeals (flipRel P.before)).card ∧ 3≤(exceptionalIdeals (flipRel Q.before)).card := by
  have a := collision_ideal_floor P Q lo (by omega) five deck apart
  have b := collision_future_floor P Q lo (by omega) five deck apart
  exact ⟨three_of_avoid P.bot _ (fun c d => (a c d).1),
    three_of_avoid Q.bot _ (fun c d => (a c d).2),
    three_of_avoid P.bot _ (fun c d => (b c d).1),
    three_of_avoid Q.bot _ (fun c d => (b c d).2)⟩

#print axioms nine_collision_three_each
#print axioms two_future_reconstruct
#print axioms collision_future_floor

end DeckLocal.Ideal

