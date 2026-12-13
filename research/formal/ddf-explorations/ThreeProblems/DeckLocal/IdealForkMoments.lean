import DeckLocal.CardCount
import DeckLocal.CoreBoundMoments

/-! Forks with independently repeated lower leaves recover products
of two power sums inside the same principal ideal. -/

namespace DeckLocal.Ideal

open Finset
open DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny

def downPower {α : Type*} [Fintype α] (q : α → α → Prop) [DecidableRel q]
    (i : ℕ) (y : α) : ℕ := ∑ x, if q x y then inDeg q x ^ i else 0

private abbrev Arm (i : ℕ) := Fin (i+1)
private abbrev Fork (i j : ℕ) := Option (Arm i ⊕ Arm j)

private def flag (b : Bool) : ℕ := if b then 1 else 0

private def armValue {α : Type*} (A : α → α → Bool) (y : α) {i : ℕ}
    (g : Arm i → α) : ℕ := flag (A (g 0) y) * ∏ z : Fin i, flag (A (g z.succ) (g 0))

private def forkValue (i j : ℕ) (A : Fork i j → Fork i j → Bool) : ℕ :=
  armValue A none (fun a => some (Sum.inl a)) * armValue A none (fun b => some (Sum.inr b))

private theorem arm_sum {α : Type} [Fintype α] (q : α → α → Prop) [DecidableRel q]
    (y : α) (i : ℕ) : (∑ g : Arm i → α, armValue (fun x z => decide (q x z)) y g) =
      downPower q i y := by
  let e := (Fin.consEquiv (fun _ : Fin (i+1) => α)).symm
  let term (p : α × (Fin i → α)) :=
    flag (decide (q p.1 y)) * ∏ z, flag (decide (q (p.2 z) p.1))
  calc
    _ = ∑ p, term p := Fintype.sum_equiv e _ term (fun _ => rfl)
    _ = _ := by
      simp only [Fintype.sum_prod_type,term,downPower]
      apply sum_congr rfl
      intro x _
      by_cases xy : q x y
      · simp only [flag,decide_eq_true_eq,xy,ite_true,one_mul]
        have g := (Fintype.sum_pow (fun z : α => if q z x then (1:ℕ) else 0) i).symm
        simpa only [sum_boole,Nat.cast_id,inDeg] using g
      · simp [flag,xy]

private theorem fork_sum {n : ℕ} (q : Fin n → Fin n → Prop) [DecidableRel q] (i j : ℕ) :
    (∑ g : Fork i j → Fin n, forkValue i j (fun x y => decide (q (g x) (g y)))) =
      ∑ y, downPower q i y * downPower q j y := by
  let e : (Fork i j → Fin n) ≃ Fin n × (Arm i → Fin n) × (Arm j → Fin n) :=
    Equiv.piOptionEquivProd.trans
      (Equiv.prodCongr (Equiv.refl _) (Equiv.sumArrowEquivProdArrow _ _ _))
  let term (p : Fin n × (Arm i → Fin n) × (Arm j → Fin n)) :=
    armValue (fun x y => decide (q x y)) p.1 p.2.1 * armValue (fun x y => decide (q x y)) p.1 p.2.2
  calc
    _ = ∑ p, term p := Fintype.sum_equiv e _ term (fun _ => rfl)
    _ = _ := by simp only [Fintype.sum_prod_type,term,← mul_sum,← sum_mul,arm_sum]

/-- Both roots below the common upper event may coincide. -/
theorem fork_power_eq {n k : ℕ} {r s : Fin n → Fin n → Prop} [DecidableRel r] [DecidableRel s]
    (h : SameDeck r s k) (hn : k≤n) (i j : ℕ) (budget : i+j+3≤k) :
    (∑ y, downPower r i y * downPower r j y) = ∑ y, downPower s i y * downPower s j y := by
  have card : Fintype.card (Fork i j) ≤ k := by simpa [Fork,Arm] using (show i+1+(j+1)+1≤k by omega)
  rw [← fork_sum r i j,← fork_sum s i j]
  convert! DeckLocal.allMapWeight_eq h hn (fun _ A => forkValue i j A) card using 2 <;>
    exact congrArg (@Fintype.elems (Fork i j → Fin n)) (Subsingleton.elim _ _)

theorem downPower_congr {α β : Type*} [Fintype α] [Fintype β]
    {r : α → α → Prop} {s : β → β → Prop} [DecidableRel r] [DecidableRel s]
    (e : r ≃r s) (i : ℕ) (y : α) : downPower r i y = downPower s i (e y) := by
  apply Fintype.sum_equiv e.toEquiv
  intro x
  have entry : s (e x) (e y) ↔ r x y := e.map_rel_iff
  change (if r x y then inDeg r x ^ i else 0) = (if s (e x) (e y) then inDeg s (e x) ^ i else 0)
  simp only [entry,← inDeg_congr e x]

theorem fork_congr {α β : Type*} [Fintype α] [Fintype β]
    {r : α → α → Prop} {s : β → β → Prop} [DecidableRel r] [DecidableRel s]
    (e : r ≃r s) (i j : ℕ) : (∑ y, downPower r i y * downPower r j y) =
      ∑ y, downPower s i y * downPower s j y := by
  exact Fintype.sum_equiv e.toEquiv _ _ fun y => congrArg₂ (·*·)
    (downPower_congr e i y) (downPower_congr e j y)

#print axioms fork_power_eq
#print axioms fork_congr

end DeckLocal.Ideal

