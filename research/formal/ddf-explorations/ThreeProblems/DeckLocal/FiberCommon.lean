import DeckLocal.FiberThreshold

/-! Cancellation of a common disjoint or ordinal factor through any deck order. -/
namespace DeckLocal.Fiber

open scoped Classical

theorem common_right_difference {α β γ θ : Type} [Fintype α] [Fintype β] [Fintype γ]
    [Fintype θ] (cross : Prop) (a : Rel α) (b : Rel β) (c : Rel γ) (t : Rel θ)
    (h : AgreeBelow a b (Fintype.card θ)) :
    count t (join cross a c) - count t (join cross b c) = count t a - count t b := by
  let u : {U : Finset θ // Cut t cross U} :=
    ⟨Finset.univ,fun _ _ y hy => (hy (Finset.mem_univ y)).elim⟩
  rw [count_join, count_join, ← Finset.sum_sub_distrib, Finset.sum_eq_single u]
  · change count (InRel t Finset.univ) a * count (OutRel t Finset.univ) c -
      count (InRel t Finset.univ) b * count (OutRel t Finset.univ) c = _
    rw [count_all _ (fun x => Finset.mem_univ x),count_all _ (fun x => Finset.mem_univ x),
      count_none _ (fun x h => h (Finset.mem_univ x))]
    ring
  · intro w _ hw
    have ne : w.val ≠ Finset.univ := fun he => hw (Subtype.ext he)
    have small : w.val.card < Fintype.card θ := by
      simpa using Finset.card_lt_card (Finset.ssubset_univ_iff.mpr ne)
    rw [h _ (by simpa using small) (InRel t w.val)]
    ring
  · simp

theorem common_left_difference {α β γ θ : Type} [Fintype α] [Fintype β] [Fintype γ]
    [Fintype θ] (cross : Prop) (a : Rel α) (b : Rel β) (c : Rel γ) (t : Rel θ)
    (h : AgreeBelow a b (Fintype.card θ)) :
    count t (join cross c a) - count t (join cross c b) = count t a - count t b := by
  let e : {U : Finset θ // Cut t cross U} := ⟨∅,fun x hx => (Finset.notMem_empty x hx).elim⟩
  rw [count_join, count_join, ← Finset.sum_sub_distrib, Finset.sum_eq_single e]
  · change count (InRel t ∅) c * count (OutRel t ∅) a -
      count (InRel t ∅) c * count (OutRel t ∅) b = _
    rw [count_none _ (fun x => Finset.notMem_empty x),count_all _ (fun x => Finset.notMem_empty x),
      count_all _ (fun x => Finset.notMem_empty x)]
    ring
  · intro w _ hw
    have ne : w.val ≠ ∅ := fun he => hw (Subtype.ext he)
    have small : Fintype.card {x // x ∉ w.val} < Fintype.card θ := by
      rw [Fintype.card_subtype_compl, Fintype.card_coe]
      have := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr ne)
      have := Finset.card_le_univ w.val
      omega
    rw [h _ small (OutRel t w.val)]
    ring
  · simp

private theorem through_iff_of_difference {α β γ δ : Type}
    [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    (a : Rel α) (b : Rel β) (p : Rel γ) (q : Rel δ) (k : ℕ)
    (rule : ∀ (θ : Type) [Fintype θ] (t : Rel θ), AgreeBelow a b (Fintype.card θ) →
      count t p - count t q = count t a - count t b) :
    Through p q k ↔ Through a b k := by
  constructor
  · intro hp
    suffices step : ∀ j ≤ k, ∀ (θ : Type) [Fintype θ], Fintype.card θ = j →
        ∀ t : Rel θ, count t a = count t b from
      fun θ _ hk t => step _ hk θ rfl t
    intro j
    induction j using Nat.strong_induction_on with
    | ind j ih =>
      intro hj θ _ he t
      have smaller : AgreeBelow a b (Fintype.card θ) :=
        fun η _ hη u => ih _ (hη.trans_eq he) ((hη.trans_eq he).le.trans hj) η rfl u
      have h := rule θ t smaller
      rw [hp _ (he.le.trans hj) t,sub_self] at h
      exact sub_eq_zero.mp h.symm
  · intro ha θ _ hθ t
    have h := rule θ t (fun η _ hη u => ha η (hη.le.trans hθ) u)
    rw [ha θ hθ t, sub_self] at h
    exact sub_eq_zero.mp h

theorem through_common_right {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]
    (cross : Prop) (a : Rel α) (b : Rel β) (c : Rel γ) (k : ℕ) :
    Through (join cross a c) (join cross b c) k ↔ Through a b k :=
  through_iff_of_difference _ _ _ _ _ (fun _ _ t => common_right_difference cross a b c t)

theorem through_common_left {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]
    (cross : Prop) (a : Rel α) (b : Rel β) (c : Rel γ) (k : ℕ) :
    Through (join cross c a) (join cross c b) k ↔ Through a b k :=
  through_iff_of_difference _ _ _ _ _ (fun _ _ t => common_left_difference cross a b c t)

#print axioms through_common_left
#print axioms through_common_right

end DeckLocal.Fiber

