import DDF.UnifiedReality.CombinatoricsAndGraphs.CausalDeckLimits.DeckParity.Subdivided
import DDF.UnifiedReality.CombinatoricsAndGraphs.CausalDeckLimits.DeckParity.Tails

/-!
# Local transport for the bounded bipartite complement

The two bounds and the subdivision vertices are included in the carrier.
The only exclusions for each swap are its two vacant slots of a common row.
The map gives an equivalence of the whole carriers. Preservation of the
strict order is asserted only away from the two excluded slots.
-/

namespace DeckParity

variable {t L : ℕ} {ε : Bit}

abbrev Center (t : ℕ) (ε : Bit) := Left (Fin t) ε ⊕ Right (Fin t) ε
abbrev Interior (t L : ℕ) (ε : Bit) := Center t ε ⊕ Tail t L
abbrev Carrier (t L : ℕ) (ε : Bit) := Bool ⊕ Interior t L ε

/-- Position zero on a tail is one step from the left-hand port. -/
def Lower : Interior t L ε → Prop
  | .inl (.inl _) => True
  | .inl (.inr _) => False
  | .inr p => p.val.1 % 2 = 1

/-- Only queried with the lower vertex first and the upper vertex second. -/
def Omitted : Interior t L ε → Interior t L ε → Prop
  | .inl (.inl x), .inl (.inr y) => Missing x y
  | .inl (.inl x), .inr q => q.val.1 = 0 ∧ Port x q.val.2
  | .inr p, .inr q => Consecutive p q
  | _, _ => False

/-- The lower and upper interiors are related across the bipartite complement.
The two Booleans are the bottom and top, in that order. -/
def Before : Carrier t L ε → Carrier t L ε → Prop
  | .inl a, .inl b => a = false ∧ b = true
  | .inl a, .inr _ => a = false
  | .inr _, .inl b => b = true
  | .inr x, .inr y => Lower x ∧ ¬Lower y ∧ ¬Omitted x y

theorem before_irrefl (x : Carrier t L ε) : ¬Before x x := by
  rcases x with u | x
  · simp [Before]
  · exact fun h => h.2.1 h.1

theorem before_trans {x y z : Carrier t L ε} (hxy : Before x y) (hyz : Before y z) :
    Before x z := by
  rcases x with u | x <;> rcases y with v | y <;> rcases z with w | z <;>
    simp only [Before] at * <;> grind

theorem before_bot {x : Carrier t L ε} (hx : x ≠ .inl false) : Before (.inl false) x := by
  rcases x with u | x
  · cases u <;> simp_all [Before]
  · exact rfl

theorem before_top {x : Carrier t L ε} (hx : x ≠ .inl true) : Before x (.inl true) := by
  rcases x with u | x
  · cases u <;> simp_all [Before]
  · exact rfl

def slot (ε : Bit) : Fin L × Fin t ↪ Carrier t L ε where
  toFun p := .inr (.inr (tailSlot p))
  inj' := fun _ _ h => tailSlot.injective (Sum.inr.inj (Sum.inr.inj h))

variable (ε) {a b : Fin t} (hab : a ≠ b)

def swapCenter : Center t ε ≃ Center t (ε + 1) :=
  Equiv.sumCongr (swapLeft ε hab) (swapRight ε hab)

/-- A fixed alignment of the carriers, leaving all tail labels unchanged. -/
def align (L : ℕ) : Carrier t L ε ≃ Carrier t L (ε + 1) :=
  Equiv.sumCongr (Equiv.refl _) (Equiv.sumCongr (swapCenter ε hab) (Equiv.refl _))

@[simp] theorem align_slot (p : Fin L × Fin t) :
    align ε hab L (slot ε p) = slot (ε + 1) p := rfl

variable (g : Fin L)

def swapInterior : Interior t L ε ≃ Interior t L (ε + 1) :=
  Equiv.sumCongr (swapCenter ε hab) (tailSwap g a b)

def across : Carrier t L ε ≃ Carrier t L (ε + 1) :=
  Equiv.sumCongr (Equiv.refl _) (swapInterior ε hab g)

theorem across_slot (i : Fin L) (u : Fin t) :
    across ε hab g (slot ε (i, u)) =
      slot (ε + 1) (i, if i < g then Equiv.swap a b u else u) := by
  exact congrArg (fun p => Sum.inr (Sum.inr p)) (tailSwap_slot g a b i u)

theorem lower_swap (x : Interior t L ε) :
    Lower (swapInterior ε hab g x) ↔ Lower x := by
  rcases x with (x | y) | p <;> exact Iff.rfl

private def Safe (a b : Fin t) (g : Fin L) : Interior t L ε → Prop
  | .inl _ => True
  | .inr p => Avoid g a b p

private theorem safe_of_ne {x : Interior t L ε}
    (ha : Sum.inr x ≠ slot ε (g, a)) (hb : Sum.inr x ≠ slot ε (g, b)) :
    Safe ε a b g x := by
  rcases x with x | p
  · trivial
  · exact avoid_of_ne g a b (fun h => ha (congrArg (fun y => Sum.inr (Sum.inr y)) h))
      (fun h => hb (congrArg (fun y => Sum.inr (Sum.inr y)) h))

private theorem omitted_swap (x y : Interior t L ε)
    (hx : Safe ε a b g x) (hy : Safe ε a b g y) :
    Omitted (swapInterior ε hab g x) (swapInterior ε hab g y) ↔ Omitted x y := by
  rcases x with (x | x) | p <;> rcases y with (y | y) | q
  · exact Iff.rfl
  · exact swap_missing ε hab x y
  · change ((tailSwap g a b q).val.1 = 0 ∧
      Port (swapLeft ε hab x) (tailSwap g a b q).val.2) ↔ q.val.1 = 0 ∧ Port x q.val.2
    rw [tailSwap_position]
    apply and_congr_right
    intro hq
    rw [tailSwap_label_le g a b hy (hq.trans_le (Nat.zero_le _))]
    exact swapLeft_port ε hab x q.val.2
  · exact Iff.rfl
  · exact Iff.rfl
  · exact Iff.rfl
  · exact Iff.rfl
  · exact Iff.rfl
  · exact tailSwap_consecutive g a b hx hy

/-- All selected directed relations survive the swap, including nonedges. -/
theorem across_before (x y : Carrier t L ε)
    (hxa : x ≠ slot ε (g, a)) (hxb : x ≠ slot ε (g, b))
    (hya : y ≠ slot ε (g, a)) (hyb : y ≠ slot ε (g, b)) :
    Before (across ε hab g x) (across ε hab g y) ↔ Before x y := by
  rcases x with u | x <;> rcases y with v | y
  · exact Iff.rfl
  · exact Iff.rfl
  · exact Iff.rfl
  · exact and_congr (lower_swap ε hab g x) (and_congr (not_congr (lower_swap ε hab g y))
      (not_congr (omitted_swap ε hab g x y (safe_of_ne ε g hxa hxb) (safe_of_ne ε g hya hyb))))

end DeckParity
