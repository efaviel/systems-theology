import Mathlib.Data.Finset.BooleanAlgebra

/-!
# Prefix swaps on tails of distinct lengths

Arm i has length L+i, with labels and positions starting at zero. All arms have
a common initial grid of L rows. At a row g missing labels a and b, applying
their swap before g preserves every selected consecutive pair of tail slots
and agrees with the swap of core ports at position zero.
-/

namespace DeckParity

variable {t L : ℕ}

abbrev Tail (t L : ℕ) := {p : ℕ × Fin t // p.1 < L + p.2.val}

def tailSlot : Fin L × Fin t ↪ Tail t L where
  toFun p := ⟨(p.1.val, p.2), by dsimp; omega⟩
  inj' := by
    rintro ⟨i, a⟩ ⟨j, b⟩ he
    have he' : (i.val, a) = (j.val, b) := congrArg Subtype.val he
    exact Prod.ext (Fin.ext (Prod.mk.inj he').1) (Prod.mk.inj he').2

def Avoid (g : Fin L) (a b : Fin t) (p : Tail t L) : Prop :=
  p.val.1 = g.val → p.val.2 ≠ a ∧ p.val.2 ≠ b

def Consecutive (p q : Tail t L) : Prop :=
  (p.val.1 + 1 = q.val.1 ∨ q.val.1 + 1 = p.val.1) ∧ p.val.2 = q.val.2

variable (g : Fin L) (a b : Fin t)

theorem avoid_of_ne {p : Tail t L} (ha : p ≠ tailSlot (g, a)) (hb : p ≠ tailSlot (g, b)) :
    Avoid g a b p := by
  intro h
  exact ⟨fun he => ha (Subtype.ext (Prod.ext h he)), fun he => hb (Subtype.ext (Prod.ext h he))⟩

private def prefixMap (p : Tail t L) : Tail t L :=
  ⟨(p.val.1, if p.val.1 < g.val then Equiv.swap a b p.val.2 else p.val.2), by
    dsimp only
    split
    · omega
    · exact p.property⟩

private theorem prefixMap_twice (p : Tail t L) :
    prefixMap g a b (prefixMap g a b p) = p := by
  apply Subtype.ext
  apply Prod.ext
  · rfl
  · by_cases h : p.val.1 < g.val <;> simp [prefixMap, h]

def tailSwap : Equiv.Perm (Tail t L) where
  toFun := prefixMap g a b
  invFun := prefixMap g a b
  left_inv := prefixMap_twice g a b
  right_inv := prefixMap_twice g a b

@[simp] theorem tailSwap_position (p : Tail t L) :
    (tailSwap g a b p).val.1 = p.val.1 := rfl

theorem tailSwap_slot (i : Fin L) (u : Fin t) :
    tailSwap g a b (tailSlot (i, u)) =
      tailSlot (i, if i < g then Equiv.swap a b u else u) := by
  apply Subtype.ext
  apply Prod.ext
  · rfl
  · change (if i.val < g.val then Equiv.swap a b u else u) =
      (if i < g then Equiv.swap a b u else u)
    rfl

theorem tailSwap_label_le {p : Tail t L} (hp : Avoid g a b p) (hle : p.val.1 ≤ g.val) :
    (tailSwap g a b p).val.2 = Equiv.swap a b p.val.2 := by
  rcases hle.eq_or_lt with he | hlt
  · obtain ⟨ha, hb⟩ := hp he
    simp [tailSwap, prefixMap, he, Equiv.swap_apply_of_ne_of_ne ha hb]
  · simp [tailSwap, prefixMap, hlt]

theorem tailSwap_label_ge {p : Tail t L} (hge : g.val ≤ p.val.1) :
    (tailSwap g a b p).val.2 = p.val.2 := by
  simp [tailSwap, prefixMap, hge.not_gt]

theorem tailSwap_consecutive {p q : Tail t L} (hp : Avoid g a b p) (hq : Avoid g a b q) :
    Consecutive (tailSwap g a b p) (tailSwap g a b q) ↔ Consecutive p q := by
  simp only [Consecutive, tailSwap_position]
  apply and_congr_right
  intro h
  have split : (p.val.1 ≤ g.val ∧ q.val.1 ≤ g.val) ∨
      (g.val ≤ p.val.1 ∧ g.val ≤ q.val.1) := by omega
  rcases split with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · rw [tailSwap_label_le g a b hp h₁, tailSwap_label_le g a b hq h₂]
    exact (Equiv.swap a b).injective.eq_iff
  · rw [tailSwap_label_ge g a b h₁, tailSwap_label_ge g a b h₂]

end DeckParity
