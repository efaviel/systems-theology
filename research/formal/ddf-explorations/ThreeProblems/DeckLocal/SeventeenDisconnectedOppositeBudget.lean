import DeckLocal.SeventeenDisconnectedMirror

/-! One of two opposite fork centers fits the nine-card budget on at
most fifteen vertices. -/

namespace DeckLocal.Seventeen

open Finset DeckLocal.CoreBound

theorem opposite_budget {a b v l u p q : ℕ} (total : a+b+v+l+u≤11) (hl : 0<l) (hu : 0<u)
    (pl : p≤v) (ql : q≤v) (intersection : p+q≤v+1) :
    max (max a p) ((a+v+1)/2)+min l (2*(b+1))≤6 ∨
    max (max b q) ((b+v+1)/2)+min u (2*(a+1))≤6 := by omega

structure ForkPlan (D : Finset Color) (population : ℕ) where
  lines : List Line
  size : lines.length+min population (2*((otherAt 2 (transposeColors D)).card+1))≤6
  live : value lines (2,0)≠0
  clear : ∀ x∈D,0<x.1 → x≠(2,0) → value lines x=0

theorem opposite_plan (D : Finset Color) (base : ∀ x∈internal D,x.1+x.2≠2) {l u : ℕ}
    (hl : 0<l) (hu : 0<u)
    (total : (otherAt 2 D).card+(otherAt 2 (transposeColors D)).card+(internal D).card+l+u≤11) :
    Nonempty (ForkPlan D l) ∨ Nonempty (ForkPlan (transposeColors D) u) := by
  let V := internal D
  let f := direction 2
  let g := fun x : Color => direction 2 x.swap
  obtain ⟨a,ha⟩ := max_group V f
  obtain ⟨b,hb⟩ := max_group V g
  let X := group V f a
  let Y := group V g b
  have xs : X⊆V := filter_subset ..
  have ys : Y⊆V := filter_subset ..
  have overlap : (X∩Y).card≤1 := by
    apply card_le_one.mpr
    intro x hx y hy
    obtain ⟨xf,xg⟩ := mem_inter.mp hx
    obtain ⟨yf,yg⟩ := mem_inter.mp hy
    obtain ⟨_,xp,xq⟩ := mem_filter.mp (xs xf)
    obtain ⟨_,yp,yq⟩ := mem_filter.mp (xs yf)
    exact direction_pair_injective (by decide : 0<2) xp xq yp yq (base x (xs xf))
      ((mem_filter.mp xf).2.trans (mem_filter.mp yf).2.symm)
      ((mem_filter.mp xg).2.trans (mem_filter.mp yg).2.symm)
  have cross : X.card+Y.card≤V.card+1 := by
    have := card_union_add_card_inter X Y
    have := card_le_card (union_subset xs ys)
    omega
  rcases opposite_budget total hl hu (card_le_card xs) (card_le_card ys) cross with ca|cb
  · obtain ⟨L,le,live,clear⟩ := extremal_lines 2 D a ha
    exact Or.inl ⟨⟨L,(Nat.add_le_add_right le _).trans ca,live,clear⟩⟩
  · have sg (z : Option ℚ) :
        (group (internal (transposeColors D)) f z).card=(group V g z).card := by
      rw [internal_transpose]
      dsimp [V,g,f]
      rw [group_swap,transposeColors,card_map]
    obtain ⟨L,le,live,clear⟩ := extremal_lines 2 (transposeColors D) b (fun z => (sg z).le.trans ((hb z).trans (sg b).symm.le))
    have vsize : (internal (transposeColors D)).card=V.card := by rw [internal_transpose,transposeColors,card_map]
    change L.length ≤ max (max (otherAt 2 (transposeColors D)).card (group (internal (transposeColors D)) f b).card)
      (((otherAt 2 (transposeColors D)).card+(internal (transposeColors D)).card+1)/2) at le
    rw [sg,vsize] at le
    refine Or.inr ⟨⟨L,?_,live,clear⟩⟩
    rw [transpose_twice]
    exact (Nat.add_le_add_right le _).trans cb

#print axioms opposite_plan

end DeckLocal.Seventeen
