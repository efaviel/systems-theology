import DeckLocal.CardCount

/-! An eight-step weighted walk is an ordinary directed nine-card invariant.
The dynamic recurrence sums its values without enumerating vertex tuples. -/

namespace DeckLocal.SeventeenCoverage

open Finset
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny

def factor (d : ℕ) (forward back : Bool) : ℕ := (if forward then 1 else 0)+(if back then d+2 else 0)

def walkTest : (d : ℕ) → (Fin (d+1) → Fin (d+1) → Bool) → ℕ
  | 0,_ => 1
  | d+1,A => factor d (A 0 1) (A 1 0) * walkTest d (fun i j => A i.succ j.succ)

def walkWeight {α : Type} [Fintype α] (r : α → α → Prop) [DecidableRel r] : ℕ → α → ℕ
  | 0,_ => 1
  | d+1,x => ∑ y,factor d (decide (r x y)) (decide (r y x)) * walkWeight r d y

def walkMoment {α : Type} [Fintype α] (r : α → α → Prop) [DecidableRel r] (d : ℕ) := ∑ x,walkWeight r d x

private def value {α : Type} (r : α → α → Prop) [DecidableRel r] (d : ℕ) (f : Fin (d+1) → α) :=
  walkTest d (fun i j => decide (r (f i) (f j)))

private theorem tail_sum {α : Type} [Fintype α] (r : α → α → Prop) [DecidableRel r] (d : ℕ) (x : α) :
    (∑ g : Fin d → α,value r d (Fin.cons x g))=walkWeight r d x := by
  induction d generalizing x with
  | zero => simp [value,walkTest,walkWeight]
  | succ d ih =>
    let e := (Fin.consEquiv (fun _ : Fin (d+1) => α)).symm
    let W (t : α × (Fin d → α)) := factor d (decide (r x t.1)) (decide (r t.1 x))*value r d (Fin.cons t.1 t.2)
    calc
      _ = ∑ t,W t := Fintype.sum_equiv e _ _ (fun g => by
        simp [W,value,walkTest,e,Fin.consEquiv,Fin.cons_self_tail])
      _ = _ := by
        simp only [W,Fintype.sum_prod_type,walkWeight]
        apply sum_congr rfl
        intro y _
        rw [←ih y,mul_sum]

private theorem tuple_sum {α : Type} [Fintype α] (r : α → α → Prop) [DecidableRel r] (d : ℕ) :
    (∑ f : Fin (d+1) → α,value r d f)=walkMoment r d := by
  let e := (Fin.consEquiv (fun _ : Fin (d+1) => α)).symm
  calc
    _ = ∑ p : α × (Fin d → α),value r d (Fin.cons p.1 p.2) :=
      Fintype.sum_equiv e _ _ (fun f => by simp [e,Fin.consEquiv,Fin.cons_self_tail])
    _ = _ := by simp only [Fintype.sum_prod_type,tail_sum,walkMoment]

theorem walkMoment_of_deck {n k : ℕ} {r s : Fin n → Fin n → Prop} [DecidableRel r] [DecidableRel s]
    (deck : SameDeck r s k) (room : k≤n) (d : ℕ) (small : d+1≤k) : walkMoment r d=walkMoment s d := by
  rw [←tuple_sum r d,←tuple_sum s d]
  convert! DeckLocal.allMapWeight_eq deck room (fun _ A => walkTest d A) (by simpa using small) using 2 <;>
    exact congrArg (@Fintype.elems (Fin (d+1) → Fin n)) (Subsingleton.elim _ _)

theorem walkWeight_congr {α β : Type} [Fintype α] [Fintype β]
    {r : α → α → Prop} {s : β → β → Prop} [DecidableRel r] [DecidableRel s] (e : r ≃r s) (d : ℕ) (x : α) :
    walkWeight r d x=walkWeight s d (e x) := by
  induction d generalizing x with
  | zero => rfl
  | succ d ih =>
    apply Fintype.sum_equiv e.toEquiv
    intro y
    change factor d (decide (r x y)) (decide (r y x)) * walkWeight r d y=
      factor d (decide (s (e x) (e y))) (decide (s (e y) (e x))) * walkWeight s d (e y)
    simp [e.map_rel_iff,ih]

theorem walkMoment_congr {α β : Type} [Fintype α] [Fintype β]
    {r : α → α → Prop} {s : β → β → Prop} [DecidableRel r] [DecidableRel s] (e : r ≃r s) (d : ℕ) :
    walkMoment r d=walkMoment s d := Fintype.sum_equiv e.toEquiv _ _ (walkWeight_congr e d)

#print axioms walkMoment_of_deck
#print axioms walkMoment_congr

end DeckLocal.SeventeenCoverage

