import DeckLocal.SeventeenCoverageWalk
import Mathlib.Algebra.BigOperators.Fin

/-! A finite adjacency-list evaluator for the ordinary-deck walk invariant. -/

namespace DeckLocal.SeventeenCoverage

open Finset
variable {n : ℕ}

private theorem sum_filtered {α : Type} (l : List α) (p : α → Bool) (f : α → ℕ) :
    ((l.filter p).map f).sum=(l.map (fun i => if p i then f i else 0)).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => cases h : p a <;> simp [h,ih]

def rows (n : ℕ) (B : Fin n → Fin n → Bool) :
    Vector (List (Fin n) × List (Fin n)) n :=
  Vector.ofFn fun x => ((List.finRange n).filter (B x),(List.finRange n).filter (B · x))

def weights (G : Vector (List (Fin n) × List (Fin n)) n) : ℕ → Vector ℕ n
  | 0 => Vector.replicate n 1
  | d+1 =>
    let v := weights G d
    Vector.ofFn fun x => ((G.get x).1.map v.get).sum+(d+2)*((G.get x).2.map v.get).sum

def computed (G : Vector (List (Fin n) × List (Fin n)) n) (d : ℕ) := ((List.finRange n).map (weights G d).get).sum

private theorem sum_mapped (f : Fin n → ℕ) : ((List.finRange n).map f).sum=∑ x,f x := by
  simpa only [List.ofFn_eq_map] using (List.sum_ofFn (f := f))

theorem weights_correct (B : Fin n → Fin n → Bool) (d : ℕ) (x : Fin n) :
    (weights (rows n B) d).get x=walkWeight (fun i j => B i j=true) d x := by
  induction d generalizing x with
  | zero => simp [weights,walkWeight]
  | succ d ih =>
    simp only [weights,rows,Vector.get_ofFn,sum_filtered,sum_mapped,walkWeight]
    rw [mul_sum,←sum_add_distrib]
    apply sum_congr rfl
    intro y _
    have good := ih y
    change (weights (Vector.ofFn fun x : Fin n => ((List.finRange n).filter (B x),(List.finRange n).filter (B · x))) d).get y=_ at good
    by_cases xy : B x y=true <;> by_cases yx : B y x=true <;> simp [xy,yx,factor,good,add_mul]

theorem computed_correct (B : Fin n → Fin n → Bool) (d : ℕ) :
    computed (rows n B) d=walkMoment (fun i j => B i j=true) d := by
  rw [computed,sum_mapped]
  simp only [weights_correct,walkMoment]

#print axioms computed_correct

end DeckLocal.SeventeenCoverage

