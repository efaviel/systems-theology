import Core.RootedExampleTrees
import DeckFork.Observations

/-! Each rooted tree count is the evaluation of an ordinary marked tuple
test with one free coordinate per edge. -/

namespace ThreeProblems.Core.RootedExample

open scoped BigOperators Classical
open DeckFork

private def shift {d : ℕ} : Unit ⊕ Fin d → Unit ⊕ Fin (d+1) :=
  Sum.elim (fun _ => Sum.inr 0) (fun i => Sum.inr i.succ)

/-- Move the old root to the first free coordinate and attach a new root. -/
def attach {d : ℕ} (forward : Bool) (P : RootProbe d) : RootProbe (d+1) :=
  fun E A =>
    if (if forward then A (Sum.inl ()) (Sum.inr 0) else A (Sum.inr 0) (Sum.inl ())) then
      restrictProbe shift P E A
    else 0

private theorem split_free {n d : ℕ} (f : (Fin (d+1) → Fin n) → ℤ) :
    ∑ z, f z = ∑ y, ∑ x, f (Fin.cons y x) := by
  calc
    _ = ∑ p : Fin n × (Fin d → Fin n), f (Fin.cons p.1 p.2) :=
      ((Fin.consEquiv (fun _ : Fin (d+1) => Fin n)).sum_comp f).symm
    _ = _ := Fintype.sum_prod_type _

private theorem eval_attach {n d : ℕ} (r : Fin n → Fin n → Prop) [DecidableRel r]
    (forward : Bool) (P : RootProbe d) (x y : Fin n) (z : Fin d → Fin n) :
    evalProbe r (attach forward P) (Sum.elim (fun _ => x) (Fin.cons y z)) =
      if (if forward then decide (r x y) else decide (r y x)) then
        evalProbe r P (Sum.elim (fun _ => y) z) else 0 := by
  have entries : Sum.elim (fun _ : Unit => x) (Fin.cons y z) ∘ shift =
      Sum.elim (fun _ : Unit => y) z := by
    funext i
    cases i with
    | inl v => simp [shift]
    | inr i => simp [shift]
  change (if _ then evalProbe r (restrictProbe shift P) _ else 0) = _
  rw [eval_restrict, entries]
  cases forward <;> simp

private theorem atRoot_sum {n d : ℕ} (r : Fin n → Fin n → Prop) [DecidableRel r]
    (P : RootProbe d) (x : Fin n) :
    atRoot r P x = ∑ z : Fin d → Fin n, evalProbe r P (Sum.elim (fun _ => x) z) := by
  unfold atRoot rooted
  have h : (fun a b : Fin d => Classical.propDecidable (a=b)) = instDecidableEqFin d :=
    Subsingleton.elim _ _
  rw [h]

theorem atRoot_attach {n d : ℕ} (r : Fin n → Fin n → Prop) [DecidableRel r]
    (forward : Bool) (P : RootProbe d) (x : Fin n) :
    atRoot r (attach forward P) x =
      ∑ y, if (if forward then decide (r x y) else decide (r y x)) then atRoot r P y else 0 := by
  rw [atRoot_sum]
  rw [split_free (fun z : Fin (d+1) → Fin n =>
    evalProbe r (attach forward P) (Sum.elim (fun _ => x) z))]
  apply Finset.sum_congr rfl
  intro y _
  rw [atRoot_sum]
  simp only [eval_attach]
  by_cases h : (if forward then decide (r x y) else decide (r y x)) = true
  · simp [h]
  · simp [h]

noncomputable def Tree.probe : (t : Tree) → RootProbe t.free
  | .one => fun _ _ => 1
  | .pred t => attach false t.probe
  | .succ t => attach true t.probe
  | .fork t u => mulProbe t.probe u.probe

theorem Tree.atRoot_probe {n : ℕ} (r : Fin n → Fin n → Prop) [DecidableRel r]
    (t : Tree) (x : Fin n) : atRoot r t.probe x = t.value r x := by
  induction t generalizing x with
  | one =>
    change atRoot r (fun _ _ => 1 : RootProbe 0) x = 1
    unfold atRoot rooted
    simp [evalProbe]
  | pred t ih =>
    change atRoot r (attach false t.probe) x = ∑ y, if r y x then t.value r y else 0
    rw [atRoot_attach]
    simp [ih]
  | succ t ih =>
    change atRoot r (attach true t.probe) x = ∑ y, if r x y then t.value r y else 0
    rw [atRoot_attach]
    simp [ih]
  | fork t u iht ihu =>
    change atRoot r (mulProbe t.probe u.probe) x = t.value r x * u.value r x
    rw [atRoot_mulProbe, iht, ihu]

#print axioms Tree.atRoot_probe

end ThreeProblems.Core.RootedExample
