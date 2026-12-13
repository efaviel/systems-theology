import DeckLocal.SeventeenDisconnectedLeaf

/-! The endpoint budget on the vertices eligible to terminate a long chain. -/

namespace DeckLocal.Seventeen

open Finset DeckLocal.CoreBound

def active (t : ℕ) (z : Color) := t≤z.1 ∨ t≤z.2
instance (t : ℕ) (z : Color) : Decidable (active t z) := inferInstanceAs (Decidable (_ ∨ _))

def activePoints {n : ℕ} (f : Fin n → Color) (t : ℕ) := univ.filter fun x => active t (f x)

def activeColors (D : Finset Color) (t : ℕ) := D.filter (active t)

def frequency {n : ℕ} (f : Fin n → Color) (o : Color) := (univ.filter fun x => f x=o).card

theorem active_image {n : ℕ} (f : Fin n → Color) (t : ℕ) :
    activeColors (univ.image f) t=(activePoints f t).image f := by
  ext z
  simp only [activeColors,activePoints,mem_filter,mem_image,mem_univ,true_and]
  constructor
  · rintro ⟨⟨x,rfl⟩,h⟩
    exact ⟨x,h,rfl⟩
  · rintro ⟨x,h,rfl⟩
    exact ⟨⟨x,rfl⟩,h⟩

theorem active_swap (D : Finset Color) (t : ℕ) :
    activeColors (transposeColors D) t=transposeColors (activeColors D t) := by
  ext z
  simp [activeColors,active,or_comm]

theorem active_allocation {n : ℕ} (f : Fin n → Color) (t : ℕ) (pos : 0<t) :
    let D := activeColors (univ.image f) t
    (otherAt t D).card+(otherAt t (transposeColors D)).card+(internal D).card+
      frequency f (t,0)+frequency f (0,t)≤(activePoints f t).card := by
  classical
  let X := activePoints f t
  let D := X.image f
  dsimp only
  rw [active_image]
  let low (z : Color) := 0<z.1 ∧ z.2=0 ∧ z.1≠t
  let mid (z : Color) := 0<z.1 ∧ 0<z.2
  have bound (g : Fin n → Color) (p : Color → Prop) :
      ((X.image g).filter p).card≤(X.filter fun x => p (g x)).card := by
    apply (card_le_card (show (X.image g).filter p ⊆ (X.filter (fun x => p (g x))).image g from ?_)).trans card_image_le
    intro z hz
    obtain ⟨im,h⟩ := mem_filter.mp hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp im
    exact mem_image.mpr ⟨x,mem_filter.mpr ⟨hx,h⟩,rfl⟩
  have D' : transposeColors D=X.image (fun x => (f x).swap) := by
    ext z
    simp only [D,mem_transpose,mem_image]
    constructor <;> rintro ⟨x,hx,h⟩ <;> exact ⟨x,hx,by simpa using congrArg Prod.swap h⟩
  have a : (otherAt t D).card≤(X.filter fun x => low (f x)).card := by
    simpa [otherAt,low,D] using bound f low
  have b : (otherAt t (transposeColors D)).card≤(X.filter fun x => low (f x).swap).card := by
    rw [D']
    simpa [otherAt,low] using bound (fun x => (f x).swap) low
  have m : (internal D).card≤(X.filter fun x => mid (f x)).card := by
    simpa [internal,mid,D] using bound f mid
  have same (c : Color) (h : active t c) : frequency f c=(X.filter fun x => f x=c).card := by
    unfold frequency
    apply congrArg Finset.card
    ext x
    simp [X,activePoints]
    exact fun eq => eq ▸ h
  rw [same _ (Or.inl (le_refl _)),same _ (Or.inr (le_refl _))]
  refine (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add a b) m) _) _).trans ?_
  rw [show X.card=∑ _∈X,(1:ℕ) by simp]
  simp only [card_filter,←sum_add_distrib]
  apply sum_le_sum
  intro x _
  obtain ⟨p,q⟩ := f x
  simp only [low,mid,Prod.swap,Prod.mk.injEq]
  split_ifs <;> omega

theorem active_plan {n : ℕ} (f : Fin n → Color) (t : ℕ) (pos : 0<t)
    (hl : 0<frequency f (t,0)) (hu : 0<frequency f (0,t)) :
    Nonempty (PlanAt t (activeColors (univ.image f) t) (frequency f (t,0)) ((activePoints f t).card/2)) ∨
    Nonempty (PlanAt t (transposeColors (activeColors (univ.image f) t)) (frequency f (0,t)) ((activePoints f t).card/2)) := by
  classical
  let X := activePoints f t
  let D := X.image f
  rw [active_image]
  change Nonempty (PlanAt t D _ _) ∨ Nonempty (PlanAt t (transposeColors D) _ _)
  refine choose_plan_at t pos D ?_ hl hu ?_
  · intro z hz
    obtain ⟨im,x,y⟩ := mem_filter.mp hz
    obtain ⟨v,hv,rfl⟩ := mem_image.mp im
    obtain ⟨_,a|b⟩ := mem_filter.mp hv <;> omega
  simpa only [active_image] using active_allocation f t pos

#print axioms active_plan

end DeckLocal.Seventeen
