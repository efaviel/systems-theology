import DDF.UnifiedReality.CombinatoricsAndGraphs.CausalDeckLimits.DeckPaths.FoldStars
import DDF.UnifiedReality.CombinatoricsAndGraphs.CausalDeckLimits.DeckParity.ExactDeck

/-! Local comparisons at a branch use the first two rows. At a tail they use a swap
fixing that tail's label. The bijections agree on both global bounds. -/

namespace DeckPaths.Fold

open DeckParity
open DDF.FrontierDiscovery.SpacetimeCausalSetReconstructionAndDiscreteness
open DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants

variable {n t L : ℕ} {ε : Bit}

private theorem slot_value (g : Fin L) (i : Fin t) :
    slot ε (g,i) = .inr (.inr (tailSlot (g,i))) := rfl

private theorem slot_position (g : Fin L) (i : Fin t) : (tailSlot (g,i)).val.1 = g.val := rfl

private theorem tail_comparisons (p : Tail t L) {a b : Fin t} (hab : a ≠ b)
    (hfix : Equiv.swap a b p.val.2 = p.val.2) (y : Carrier t L ε) :
    (Before (.inr (.inr p)) (align ε hab L y) ↔ Before (.inr (.inr p)) y) ∧
    (Before (align ε hab L y) (.inr (.inr p)) ↔ Before y (.inr (.inr p))) := by
  have hp (x : Left (Fin t) ε) : Port (swapLeft ε hab x) p.val.2 ↔ Port x p.val.2 := by
    simpa only [hfix] using swapLeft_port ε hab x p.val.2
  rcases y with u | ((x | x) | q)
  · exact ⟨Iff.rfl,Iff.rfl⟩
  · simp [align, swapCenter, Before, Lower, Omitted, hp]
  · exact ⟨Iff.rfl,Iff.rfl⟩
  · exact ⟨Iff.rfl,Iff.rfl⟩

private theorem center_comparisons (x : Center t ε) {a b : Fin t} (hab : a ≠ b)
    (o : Fin L) (ho : o.val = 1) (y : Carrier t L ε) :
    (Before (align ε hab L (.inr (.inl x))) (across ε hab o y) ↔ Before (.inr (.inl x)) y) ∧
    (Before (across ε hab o y) (align ε hab L (.inr (.inl x))) ↔ Before y (.inr (.inl x))) := by
  have hs (i : Fin t) : (.inr (.inl x) : Carrier t L ε) ≠ slot ε (o,i) := by simp [slot_value]
  have hrow (i : Fin t) :
      (Before (align ε hab L (.inr (.inl x))) (across ε hab o (slot ε (o,i))) ↔
        Before (.inr (.inl x)) (slot ε (o,i))) ∧
      (Before (across ε hab o (slot ε (o,i))) (align ε hab L (.inr (.inl x))) ↔
        Before (slot ε (o,i)) (.inr (.inl x))) := by
    rw [across_slot, ite_eq_right (lt_irrefl _)]
    cases x <;> simp [align, swapCenter, Before, Lower, Omitted, slot_value, slot_position, ho]
  by_cases ha : y = slot ε (o,a)
  · exact ha ▸ hrow a
  by_cases hb : y = slot ε (o,b)
  · exact hb ▸ hrow b
  exact ⟨across_before ε hab o _ _ (hs a) (hs b) ha hb,
    across_before ε hab o _ _ ha hb (hs a) (hs b)⟩

private def localMap {a b c d : Fin t} (hab : a ≠ b) (hcd : c ≠ d) (o : Fin L) :
    Carrier t L ε → (Carrier t L ε ≃ Carrier t L (ε+1))
  | .inl _ => align ε hab L
  | .inr (.inl _) => across ε hab o
  | .inr (.inr p) => if p.val.2 = a ∨ p.val.2 = b then align ε hcd L else align ε hab L

private theorem local_bound {a b c d : Fin t} (hab : a ≠ b) (hcd : c ≠ d) (o : Fin L)
    (x : Carrier t L ε) (v : Bool) : localMap hab hcd o x (.inl v) = .inl v := by
  rcases x with u | (x | p)
  · rfl
  · rfl
  · simp only [localMap]
    split <;> rfl

private theorem local_comparisons {a b c d : Fin t} (hab : a ≠ b) (hcd : c ≠ d)
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d)
    (o : Fin L) (ho : o.val = 1) (x y : Carrier t L ε) :
    (Before (align ε hab L x) (localMap hab hcd o x y) ↔ Before x y) ∧
    (Before (localMap hab hcd o x y) (align ε hab L x) ↔ Before y x) := by
  rcases x with u | (x | p)
  · cases y <;> exact ⟨Iff.rfl,Iff.rfl⟩
  · exact center_comparisons x hab o ho y
  · by_cases h : p.val.2 = a ∨ p.val.2 = b
    · simp only [localMap, ite_eq_left h]
      apply tail_comparisons
      apply Equiv.swap_apply_of_ne_of_ne
      · exact h.elim (fun e => e ▸ hac) (fun e => e ▸ hbc)
      · exact h.elim (fun e => e ▸ had) (fun e => e ▸ hbd)
    · simp only [localMap, ite_eq_right h]
      exact tail_comparisons p hab (Equiv.swap_apply_of_ne_of_ne
        (fun e => h (Or.inl e)) (fun e => h (Or.inr e))) y

private def numberedStars (e : Carrier t L ε ≃ Fin n) {a b c d : Fin t}
    (hab : a ≠ b) (hcd : c ≠ d) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d)
    (o : Fin L) (ho : o.val = 1) :
    Stars (bounded e) (bounded ((align ε hab L).symm.trans e)) where
  atVertex x := (e.symm.trans (localMap hab hcd o (e.symm x))).trans ((align ε hab L).symm.trans e)
  bot_eq := rfl
  top_eq := rfl
  fix_bot x := by
    change e ((align ε hab L).symm (localMap hab hcd o (e.symm x) (e.symm (e (.inl false))))) = _
    rw [Equiv.symm_apply_apply, local_bound]
    rfl
  fix_top x := by
    change e ((align ε hab L).symm (localMap hab hcd o (e.symm x) (e.symm (e (.inl true))))) = _
    rw [Equiv.symm_apply_apply, local_bound]
    rfl
  bottom_map y := by
    change e ((align ε hab L).symm (localMap hab hcd o (e.symm (e (.inl false))) (e.symm y))) = y
    rw [Equiv.symm_apply_apply]
    change e ((align ε hab L).symm ((align ε hab L) (e.symm y))) = y
    simp only [Equiv.symm_apply_apply, Equiv.apply_symm_apply]
  forward x y := by
    change Before (align ε hab L (e.symm x))
      (((align ε hab L).symm.trans e).symm (((align ε hab L).symm.trans e)
        (localMap hab hcd o (e.symm x) (e.symm y)))) ↔ _
    rw [Equiv.symm_apply_apply]
    exact (local_comparisons hab hcd hac had hbc hbd o ho _ _).1
  backward x y := by
    change Before (((align ε hab L).symm.trans e).symm (((align ε hab L).symm.trans e)
      (localMap hab hcd o (e.symm x) (e.symm y)))) (align ε hab L (e.symm x)) ↔ _
    rw [Equiv.symm_apply_apply]
    exact (local_comparisons hab hcd hac had hbc hbd o ho _ _).2

private theorem raw_thin (x z y : Carrier t L ε) :
    Before x z → Before z y → x = .inl false ∨ y = .inl true := by
  rcases x with b | x <;> rcases z with c | z <;> rcases y with d | y <;>
    simp [Before] <;> grind

private theorem thin (e : Carrier t L ε ≃ Fin n) (x z y : Fin n)
    (hx : (bounded e).before x z) (hy : (bounded e).before z y) :
    x = (bounded e).bot ∨ y = (bounded e).top :=
  (raw_thin (e.symm x) (e.symm z) (e.symm y) hx hy).imp e.symm_apply_eq.mp e.symm_apply_eq.mp

theorem exact_degrees_intervals (ht : 4 ≤ t) (hL : 2 ≤ L) :
    degreeProfile (positiveOrder (by omega : 2 ≤ t) L).before =
      degreeProfile (negativeOrder (by omega : 2 ≤ t) L).before ∧
    ∀ j, intervalAbundance (positiveOrder (by omega : 2 ≤ t) L).before j =
      intervalAbundance (negativeOrder (by omega : 2 ≤ t) L).before j := by
  let H := numberedStars (enumerate 0 (by omega : 2 ≤ t) L) (first_ne_second (by omega))
    (c := ⟨2,by omega⟩) (d := ⟨3,by omega⟩) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
    (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) ⟨1,by omega⟩ rfl
  exact ⟨H.degrees, H.intervals (thin _) (thin _)⟩

end DeckPaths.Fold
