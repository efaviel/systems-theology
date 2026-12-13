import DeckGraphs.EdgeMoments

/-! Directed two-root moments from a fixed local score, with the state
compressed to a pair of labels. -/

namespace DeckLocal.Twist

open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open Finset

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1800000

abbrev PairRule := Bool → Bool → Nat
abbrev ThirdRule := Bool → Bool → Bool → Bool → Nat

def localValue {α : Type*} (H : ThirdRule) (r : α → α → Prop) [DecidableRel r] (x y z : α) : Nat :=
  H (decide (r x z)) (decide (r z x)) (decide (r y z)) (decide (r z y))

def pairScore {α : Type*} [Fintype α] (A : PairRule) (H : ThirdRule) (k : Nat)
    (r : α → α → Prop) [DecidableRel r] : Nat :=
  ∑ x, ∑ y, A (decide (r x y)) (decide (r y x)) * (∑ z, localValue H r x y z)^k

private def split (α : Type*) (k : Nat) : (Fin (k+2) → α) ≃ α × α × (Fin k → α) where
  toFun f := (f 0,f 1,fun i => f i.succ.succ)
  invFun p := Fin.cons p.1 (Fin.cons p.2.1 p.2.2)
  left_inv f := funext (Fin.cases rfl (Fin.cases rfl (fun _ => rfl)))
  right_inv p := by rcases p with ⟨_,_,_⟩; rfl

private def pattern (A : PairRule) (H : ThirdRule) (k : Nat) (M : Fin (k+2) → Fin (k+2) → Bool) : Nat :=
  A (M 0 1) (M 1 0) * ∏ i : Fin k, H (M 0 i.succ.succ) (M i.succ.succ 0) (M 1 i.succ.succ) (M i.succ.succ 1)

private theorem score_maps {n : Nat} (A : PairRule) (H : ThirdRule) (k : Nat)
    (r : Fin n → Fin n → Prop) [DecidableRel r] :
    (∑ f : Fin (k+2) → Fin n, pattern A H k (fun i j => decide (r (f i) (f j)))) = pairScore A H k r := by
  let term (h : Fin n × Fin n × (Fin k → Fin n)) :=
    A (decide (r h.1 h.2.1)) (decide (r h.2.1 h.1)) * ∏ i, localValue H r h.1 h.2.1 (h.2.2 i)
  calc
    _ = ∑ p, term p := Fintype.sum_equiv (split (Fin n) k) _ term (fun p => by
      simp [term,pattern,split,localValue])
    _ = _ := by
      simp only [Fintype.sum_prod_type,term,pairScore,← Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro y _
      let c := A (decide (r x y)) (decide (r y x))
      let f (i : Fin k → Fin n) := ∏ j : Fin k, localValue H r x y (i j)
      change (∑ i, c*f i) = c*(∑ z, localValue H r x y z)^k
      exact (Finset.mul_sum (s := Finset.univ) (f := f) c).symm.trans
        (congrArg (c * ·) (Fintype.sum_pow (localValue H r x y) k).symm)

theorem pairScore_eq {n k : Nat} (A : PairRule) (H : ThirdRule)
    {r s : Fin n → Fin n → Prop} [DecidableRel r] [DecidableRel s] (h : ∀ j ≤ k+2, SameDeck r s j) :
    pairScore A H k r = pairScore A H k s :=
  (score_maps A H k r).symm.trans ((DeckGraphs.tupleWeight_of_sameDeck (pattern A H k) h).trans (score_maps A H k s))

end DeckLocal.Twist
