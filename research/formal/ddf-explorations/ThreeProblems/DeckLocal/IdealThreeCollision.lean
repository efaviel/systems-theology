import DeckLocal.IdealThreeColors
import DeckLocal.IdealThreeArrow
import DeckLocal.IdealThreeOpposite

/-! A bounded nine-deck collision through seventeen events needs at least
four exceptional principal pasts or at least four exceptional principal futures
in each member. -/

namespace DeckLocal.Ideal

open Finset
open DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny

theorem sparse_two_color_reconstruct {n k : ℕ} (P Q : BoundedCausalSet (Fin n))
    [DecidableRel P.before] [DecidableRel Q.before] (lo : k≤n) (budget : 7≤k)
    (profile : degreeProfile P.before=degreeProfile Q.before) (deck : SameDeck P.before Q.before k)
    (small : (exceptionalIdeals P.before).card≤3)
    (two : ((partialRows P.before (exceptionalIdeals P.before)).image (rowCode P.before)).card≤2) :
    Nonempty (P.before ≃r Q.before) :=
  seven_deck_three_two_colors P Q lo budget profile deck small
    (fun _ hc _ hd => two_colors_exclude_arrow P small two hc hd) two

theorem nine_collision_four_one_direction {n : ℕ} (P Q : BoundedCausalSet (Fin n))
    [DecidableRel P.before] [DecidableRel Q.before] (lo : 9≤n) (hi : n≤17)
    (five : SameFiveInvariants P Q) (deck : SameDeck P.before Q.before 9)
    (apart : ¬IsoOrDual P.before Q.before) :
    (4≤(exceptionalIdeals P.before).card ∨ 4≤(exceptionalIdeals (flipRel P.before)).card) ∧
    (4≤(exceptionalIdeals Q.before).card ∨ 4≤(exceptionalIdeals (flipRel Q.before)).card) := by
  obtain ⟨_,_,pc,qc⟩ := nine_collision_four_or_repeat P Q lo hi five deck apart
  constructor
  · by_contra! both
    have two := collision_partial_colors (r := P.before) (by omega) (by omega) pc
    exact apart (Or.inl (sparse_two_color_reconstruct P Q lo (by decide) five.2.2.2.1 deck (by omega) two))
  · by_contra! both
    have two := collision_partial_colors (r := Q.before) (by omega) (by omega) qc
    obtain ⟨f⟩ := sparse_two_color_reconstruct Q P lo (by decide) five.2.2.2.1.symm
      (DeckLocal.sameDeck_symm deck) (by omega) two
    exact apart (Or.inl ⟨f.symm⟩)

theorem nine_collision_seven_exceptions {n : ℕ} (P Q : BoundedCausalSet (Fin n))
    [DecidableRel P.before] [DecidableRel Q.before] (lo : 9≤n) (hi : n≤17)
    (five : SameFiveInvariants P Q) (deck : SameDeck P.before Q.before 9)
    (apart : ¬IsoOrDual P.before Q.before) :
    7≤(exceptionalIdeals P.before).card+(exceptionalIdeals (flipRel P.before)).card ∧
    7≤(exceptionalIdeals Q.before).card+(exceptionalIdeals (flipRel Q.before)).card := by
  have floors := nine_collision_floor_twenty_one P Q lo (by omega) five deck apart
  have either := nine_collision_four_one_direction P Q lo hi five deck apart
  omega

#print axioms sparse_two_color_reconstruct
#print axioms nine_collision_four_one_direction
#print axioms nine_collision_seven_exceptions

end DeckLocal.Ideal

