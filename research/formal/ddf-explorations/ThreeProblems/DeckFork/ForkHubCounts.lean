import DeckFork.ForkTables

/-! A unique attachment class identifies a single row. Two-point observations
give the number of successors in each attachment class. -/

namespace DeckFork
open Finset
open scoped BigOperators Classical
noncomputable section

def hubProbe (a t : ForkTag) : Probe (ForkRoot ⊕ Fin 2) :=
  testPair fun x y edge => decide (x = a ∧ y = t ∧ edge = true)

theorem rooted_hub_count {n : ℕ} (r : Fin n → Fin n → Prop) [DecidableRel r]
    (z : ForkRoot → Fin n) (a : Fin n) (t : ForkTag)
    (unique : ∀ x, attachTag r z x = attachTag r z a ↔ x = a) :
    rooted r (hubProbe (attachTag r z a) t) z =
      ((univ.filter fun y => attachTag r z y = t ∧ r a y).card : ℤ) := by
  let _ : DecidableEq (Fin 2) := fun x y => Classical.propDecidable (x=y)
  unfold rooted
  calc
    _ = ∑ p : Fin n × Fin n, if p.1 = a then
        (if attachTag r z p.2 = t ∧ r a p.2 then (1 : ℤ) else 0) else 0 := by
      apply Fintype.sum_equiv (finTwoArrowEquiv (Fin n)) _ _
      intro f
      change (if decide (attachTag r z (f 0) = attachTag r z a ∧ attachTag r z (f 1) = t ∧
        decide (r (f 0) (f 1)) = true) then (1 : ℤ) else 0) =
        if f 0 = a then (if attachTag r z (f 1) = t ∧ r a (f 1) then 1 else 0) else 0
      by_cases hx : f 0 = a
      · rw [hx,ite_eq_left rfl]
        by_cases q : attachTag r z (f 1) = t ∧ r a (f 1)
        · simp [q.1,q.2]
        · simp only [decide_eq_true_eq,true_and,ite_eq_right q]
      · have nt := (unique _).not.mpr hx
        simp [hx,nt]
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp only [Finset.sum_ite_irrel,Finset.sum_const_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
      rw [← Finset.sum_filter]
      simp

theorem match_tagged_bit {α β γ : Type*} [Fintype α] [Fintype β] [DecidableEq γ]
    (p : α → γ) (q : β → γ) (A : α → Prop) (B : β → Prop) [DecidablePred A] [DecidablePred B]
    (e : α ≃ β) (tags : ∀ x, q (e x) = p x)
    (yes : ∀ t, (univ.filter fun x => p x = t ∧ A x).card = (univ.filter fun y => q y = t ∧ B y).card) :
    ∃ d : α ≃ β, ∀ x, (q (d x),decide (B (d x))) = (p x,decide (A x)) := by
  classical
  have totals (t : γ) : (univ.filter fun x => p x = t).card = (univ.filter fun y => q y = t).card := by
    simpa only [Fintype.card_subtype] using Fintype.card_congr
      (e.subtypeEquiv (p := fun x => p x = t) (q := fun y => q y = t) (fun x => by rw [tags]))
  have no (t : γ) : (univ.filter fun x => p x = t ∧ ¬ A x).card =
      (univ.filter fun y => q y = t ∧ ¬ B y).card := by
    have l := card_filter_add_card_filter_not (s := univ.filter fun x => p x = t) (p := A)
    have r := card_filter_add_card_filter_not (s := univ.filter fun y => q y = t) (p := B)
    simp only [filter_filter] at l r
    apply Nat.add_left_cancel (n := (univ.filter fun x => p x = t ∧ A x).card)
    calc
      _ = (univ.filter fun x => p x = t).card := l
      _ = (univ.filter fun y => q y = t).card := totals t
      _ = _ := r.symm.trans (congrArg (fun z => z + _) (yes t).symm)
  let U x := (p x,decide (A x))
  let V y := (q y,decide (B y))
  have cc (c : γ × Bool) : Fintype.card {x // U x = c} = Fintype.card {y // V y = c} := by
    obtain ⟨t,b⟩ := c
    rw [Fintype.card_subtype,Fintype.card_subtype]
    cases b
    · simpa [U,V] using no t
    · simpa [U,V] using yes t
  let fiber t := Fintype.equivOfCardEq (cc t)
  exact ⟨Equiv.ofFiberEquiv fiber,Equiv.ofFiberEquiv_map fiber⟩

#print axioms rooted_hub_count
#print axioms match_tagged_bit
end
end DeckFork
