import DeckLocal.IdealThreeByThree

/-! The smaller side of a sparse ambiguous incidence block forces both a
point count and a degree-color count on the opposite side. -/

namespace DeckLocal.Ideal

open Finset
open DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny

theorem collision_opposite_complexity {n k : ℕ} (P Q : BoundedCausalSet (Fin n))
    [DecidableRel P.before] [DecidableRel Q.before] (lo : k≤n) (budget : 7≤k)
    (five : SameFiveInvariants P Q) (deck : SameDeck P.before Q.before k)
    (apart : ¬IsoOrDual P.before Q.before) (small : (exceptionalIdeals P.before).card≤3) :
    let C := exceptionalIdeals P.before
    let F := exceptionalIdeals (flipRel P.before)
    4≤F.card ∧ 3≤(F.image (Height.label P.before)).card ∧
      (Set.InjOn (Height.label P.before) ↑C → 2*k < F.card+2*C.card+1) := by
  classical
  let C := exceptionalIdeals P.before
  let F := exceptionalIdeals (flipRel P.before)
  let E := partialRows P.before C
  have four : 4≤F.card := by
    by_contra! few
    exact apart (Or.inl (three_by_three_reconstruct P Q lo budget five.2.2.2.1 deck small (show F.card≤3 by omega)))
  have cmp : (E.image (rowCode P.before)).card≤(F.image (Height.label P.before)).card := by
    calc
      _ ≤ (F.image (rowCode P.before)).card :=
        card_le_card (image_subset_image (f := rowCode P.before) (partial_is_opposite small))
      _ = ((F.image (Height.label P.before)).image (tagCode n)).card := by rw [image_image]; rfl
      _ ≤ _ := card_image_le
  refine ⟨four,?_,?_⟩
  · by_contra! few
    apply apart
    apply Or.inl
    apply sparse_two_color_reconstruct P Q lo budget five.2.2.2.1 deck small
    change (E.image (rowCode P.before)).card≤2
    change (F.image (Height.label P.before)).card<3 at few
    omega
  · intro names
    by_contra! enough
    exact apart (Or.inl (named_fiber_reconstruct P Q lo (by omega) five.2.2.2.1 deck small enough names))

theorem nine_three_requires_four_opposite {n : ℕ} (P Q : BoundedCausalSet (Fin n))
    [DecidableRel P.before] [DecidableRel Q.before] (lo : 9≤n)
    (five : SameFiveInvariants P Q) (deck : SameDeck P.before Q.before 9)
    (apart : ¬IsoOrDual P.before Q.before) (small : (exceptionalIdeals P.before).card≤3) :
    let C := exceptionalIdeals P.before
    let F := exceptionalIdeals (flipRel P.before)
    4≤F.card ∧ 3≤(F.image (Height.label P.before)).card ∧
      (Set.InjOn (Height.label P.before) ↑C → 12≤F.card) := by
  obtain ⟨four,colors,limit⟩ := collision_opposite_complexity P Q lo (by decide) five deck apart small
  refine ⟨four,colors,fun named => ?_⟩
  have larger := limit named
  omega

#print axioms collision_opposite_complexity
#print axioms nine_three_requires_four_opposite

end DeckLocal.Ideal

