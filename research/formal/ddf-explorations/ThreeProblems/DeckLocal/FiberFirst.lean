import DeckLocal.FiberBounds

/-! All smaller tests agree in the four-block exchange. -/
namespace DeckLocal.Fiber

open scoped Classical

private theorem joint_small {α β γ D θ : Type}
    [Fintype α] [Fintype β] [Fintype γ] [Fintype D] [Fintype θ]
    (h : Rel θ) (a : Rel α) (b : Rel β) (c : Rel γ) (d : Rel D)
    (l m : ℕ) (hx : AgreeBelow a c l) (hy : AgreeBelow b d m)
    (small : Fintype.card θ < l+m) :
    count h (join True a b) - count h (join True c b) =
      count h (join True a d) - count h (join True c d) := by
  rw [count_join, count_join, ← Finset.sum_sub_distrib, count_join, count_join, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro u _
  by_cases hs : u.val.card < l
  · rw [hx _ (by simpa using hs) (InRel h u.val)]
    ring
  · have ho : Fintype.card {x // x ∉ u.val} < m := by
      rw [Fintype.card_subtype_compl, Fintype.card_coe]
      have := Finset.card_le_univ u.val
      omega
    rw [hy _ ho (OutRel h u.val)]

/-- Below the sum of the first discrepancies, replacing both lower blocks
by the same order leaves the signed difference unchanged. Swapping the two
disjoint components then cancels the difference. -/
theorem rectangle_below {α β γ D : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype D]
    (a : Rel α) (b : Rel β) (c : Rel γ) (d : Rel D)
    (l m : ℕ) (hx : AgreeBelow a c l) (hy : AgreeBelow b d m) :
    AgreeBelow (rectangle a b c d) (rectangle a d c b) (l+m) := by
  intro θ _ small h
  have same := count_iso_target h (disjointComm (join True c b) (join True c d))
  have step : count h (rectangle a b c d) - count h (rectangle c b c d) =
      count h (rectangle a d c b) - count h (rectangle c d c b) := by
    unfold rectangle
    rw [count_join _ _ _ False,count_join _ _ _ False,← Finset.sum_sub_distrib,
      count_join _ _ _ False,count_join _ _ _ False,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro u _
    let H := InRel h u.val
    let K := OutRel h u.val
    change count H (join True a b) * count K (join True c d) -
        count H (join True c b) * count K (join True c d) =
      count H (join True a d) * count K (join True c b) -
        count H (join True c d) * count K (join True c b)
    rw [← sub_mul,← sub_mul]
    by_cases hsmall : u.val.card < l
    · have g : Through a c u.val.card := fun η _ hη p => hx η (hη.trans_lt hsmall) p
      have h₁ := (through_common_right True a c b _).mpr g _ (by simp) H
      have h₂ := (through_common_right True a c d _).mpr g _ (by simp) H
      rw [h₁,h₂,sub_self,sub_self,zero_mul,zero_mul]
    · have hU : Fintype.card u.val < l+m :=
        (by simpa using Finset.card_le_univ u.val : Fintype.card u.val ≤ Fintype.card θ).trans_lt small
      have hV : Fintype.card {x // x ∉ u.val} < m := by
        rw [Fintype.card_subtype_compl, Fintype.card_coe]
        have := Finset.card_le_univ u.val
        omega
      have hb : Through b d (Fintype.card {x // x ∉ u.val}) :=
        fun η _ hη p => hy η (hη.trans_lt hV) p
      rw [joint_small H a b c d l m hx hy hU,
        (through_common_left True b d c _).mpr hb _ le_rfl K]
  change count h (rectangle c b c d) = count h (rectangle c d c b) at same
  omega

/-- The least order of a distinguishing labelled pattern is the sum of the two
individual orders. The hypothesis records a distinguishing test on either side. -/
theorem rectangle_exact {α β γ D ι κ : Type}
    [Fintype α] [Fintype β] [Fintype γ] [Fintype D] [Fintype ι] [Fintype κ]
    [Nonempty ι] [Nonempty κ] (a : Rel α) (b : Rel β) (c : Rel γ) (d : Rel D)
    (x : Rel ι) (y : Rel κ) (hx : AgreeBelow a c (Fintype.card ι))
    (hy : AgreeBelow b d (Fintype.card κ))
    (sx : count x a ≠ count x c) (sy : count y b ≠ count y d) :
    AgreeBelow (rectangle a b c d) (rectangle a d c b) (Fintype.card ι + Fintype.card κ) ∧
      count (join True x y) (rectangle a b c d) ≠ count (join True x y) (rectangle a d c b) := by
  refine ⟨rectangle_below a b c d _ _ hx hy,?_⟩
  apply sub_ne_zero.mp
  rw [rectangle, rectangle, rectangle_difference a b c d x y hx hy]
  exact mul_ne_zero (sub_ne_zero.mpr sx) (sub_ne_zero.mpr sy)

#print axioms rectangle_exact

end DeckLocal.Fiber

