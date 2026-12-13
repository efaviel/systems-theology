import DeckParity.ExactDeck

/-!
# Swapping two arms up to a common position

A swap can use the position immediately after a shorter arm ends.
The sole length hypothesis is that both prefixes of length g exist.
-/

namespace DeckLocal.ParityLower
open DeckParity

variable {t L : ℕ} {ε : Bit}

structure Cut (t L : ℕ) where
  pos : ℕ
  left : Fin t
  right : Fin t
  distinct : left ≠ right
  left_long : pos ≤ L + left.val
  right_long : pos ≤ L + right.val

namespace Cut
variable (c : Cut t L)

abbrev switch : Equiv.Perm (Fin t) := Equiv.swap c.left c.right

/-- Only actual events at the boundary of a moved prefix are exceptional. -/
def SafeTail (p : Tail t L) : Prop :=
  p.val.1 = c.pos → p.val.2 ≠ c.left ∧ p.val.2 ≠ c.right

private def tailMap (p : Tail t L) : Tail t L :=
  ⟨(p.val.1, if p.val.1 < c.pos then c.switch p.val.2 else p.val.2), by
    dsimp only
    split
    · rename_i hp
      by_cases h : p.val.2 = c.left
      · rw [h, switch, Equiv.swap_apply_left]
        exact hp.trans_le c.right_long
      by_cases h' : p.val.2 = c.right
      · rw [h', switch, Equiv.swap_apply_right]
        exact hp.trans_le c.left_long
      rw [switch, Equiv.swap_apply_of_ne_of_ne h h']
      exact p.property
    · exact p.property⟩

private theorem tailMap_twice (p : Tail t L) : c.tailMap (c.tailMap p) = p := by
  apply Subtype.ext
  apply Prod.ext
  · rfl
  · by_cases h : p.val.1 < c.pos <;> simp [tailMap, h, switch]

def onTail : Equiv.Perm (Tail t L) where
  toFun := c.tailMap
  invFun := c.tailMap
  left_inv := c.tailMap_twice
  right_inv := c.tailMap_twice

@[simp] theorem position (p : Tail t L) : (c.onTail p).val.1 = p.val.1 := rfl

theorem label (p : Tail t L) :
    (c.onTail p).val.2 = if p.val.1 < c.pos then c.switch p.val.2 else p.val.2 := rfl

private theorem label_le (p : Tail t L) (hp : c.SafeTail p) (hle : p.val.1 ≤ c.pos) :
    (c.onTail p).val.2 = c.switch p.val.2 := by
  rcases hle.eq_or_lt with he | hlt
  · obtain ⟨ha, hb⟩ := hp he
    simp [label, he, switch, Equiv.swap_apply_of_ne_of_ne ha hb]
  · simp [label, hlt]

private theorem label_ge (p : Tail t L) (hp : c.pos ≤ p.val.1) :
    (c.onTail p).val.2 = p.val.2 := by simp [label, hp.not_gt]

private theorem consecutive (p q : Tail t L) (hp : c.SafeTail p) (hq : c.SafeTail q) :
    Consecutive (c.onTail p) (c.onTail q) ↔ Consecutive p q := by
  simp only [Consecutive, position]
  apply and_congr_right
  intro h
  have sides : (p.val.1 ≤ c.pos ∧ q.val.1 ≤ c.pos) ∨
      (c.pos ≤ p.val.1 ∧ c.pos ≤ q.val.1) := by omega
  rcases sides with ⟨hp',hq'⟩ | ⟨hp',hq'⟩
  · rw [c.label_le p hp hp', c.label_le q hq hq']
    exact c.switch.injective.eq_iff
  · rw [c.label_ge p hp', c.label_ge q hq']

def onInterior (ε : Bit) : Interior t L ε ≃ Interior t L (ε+1) :=
  Equiv.sumCongr (swapCenter ε c.distinct) c.onTail

def across (ε : Bit) : Carrier t L ε ≃ Carrier t L (ε+1) :=
  Equiv.sumCongr (Equiv.refl _) (c.onInterior ε)

private def safeInterior : Interior t L ε → Prop
  | .inl _ => True
  | .inr p => c.SafeTail p

def Safe : Carrier t L ε → Prop
  | .inl _ => True
  | .inr x => c.safeInterior x

private theorem lower (x : Interior t L ε) : Lower (c.onInterior ε x) ↔ Lower x := by
  rcases x with (x | y) | p <;> exact Iff.rfl

private theorem omitted (x y : Interior t L ε) (hx : c.safeInterior x)
    (hy : c.safeInterior y) : Omitted (c.onInterior ε x) (c.onInterior ε y) ↔ Omitted x y := by
  rcases x with (x | x) | p <;> rcases y with (y | y) | q
  · exact Iff.rfl
  · exact swap_missing ε c.distinct x y
  · change ((c.onTail q).val.1 = 0 ∧ Port (swapLeft ε c.distinct x) (c.onTail q).val.2) ↔
      q.val.1 = 0 ∧ Port x q.val.2
    rw [position]
    apply and_congr_right
    intro h
    rw [c.label_le q hy (h.trans_le (Nat.zero_le _))]
    exact swapLeft_port ε c.distinct x q.val.2
  · exact Iff.rfl
  · exact Iff.rfl
  · exact Iff.rfl
  · exact Iff.rfl
  · exact Iff.rfl
  · exact c.consecutive p q hx hy

/-- The bounded causal relation is preserved on all selected events at a tapered cut. -/
theorem before (x y : Carrier t L ε) (hx : c.Safe x) (hy : c.Safe y) :
    Before (c.across ε x) (c.across ε y) ↔ Before x y := by
  rcases x with u | x <;> rcases y with v | y
  · exact Iff.rfl
  · exact Iff.rfl
  · exact Iff.rfl
  · exact and_congr (c.lower x) (and_congr (not_congr (c.lower y)) (not_congr (c.omitted x y hx hy)))

end Cut
end DeckLocal.ParityLower
