import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic

namespace ThreeProblems.FCRectangles

set_option linter.unusedSimpArgs false

abbrev Atom := Nat × Int

def eval (v : Nat → Int) (terms : List Atom) : Int :=
  (terms.map (fun t => t.2 * v t.1)).sum

def cancelRuns (key : Nat) (amount : Int) : List Atom → Bool
  | [] => amount == 0
  | t :: ts => if key == t.1 then cancelRuns key (amount + t.2) ts
    else amount == 0 && cancelRuns t.1 t.2 ts

def cancelBy : Nat → List Atom → Bool
  | 0, ts => cancelRuns 0 0 ts
  | k+1, ts =>
    match ts with
    | [] => true
    | _ :: _ => cancelBy k (ts.filter (fun a => a.1.testBit k)) &&
      cancelBy k (ts.filter (fun a => !(a.1.testBit k)))

def cancels (terms : List Atom) : Bool := cancelBy 26 terms

theorem cancelRuns_sound {terms : List Atom} {key : Nat} {amount : Int} (v : Nat → Int)
    (ok : cancelRuns key amount terms = true) : amount * v key + eval v terms = 0 := by
  induction terms generalizing key amount with
  | nil =>
    obtain rfl : amount = 0 := by simpa [cancelRuns] using ok
    simp [eval]
  | cons t ts ih =>
    rw [cancelRuns] at ok
    split at ok
    next eq =>
      have e : key = t.1 := beq_iff_eq.mp eq
      subst key
      have h := ih ok
      simp only [eval,List.map_cons,List.sum_cons] at h ⊢
      linear_combination h
    next =>
      obtain ⟨h,ok⟩ := Bool.and_eq_true_iff.mp ok
      have z : amount = 0 := beq_iff_eq.mp h
      simpa [z,eval] using ih ok

private theorem filter_value (v : Nat → Int) (p : Atom → Bool) (ts : List Atom) :
    eval v ts = eval v (ts.filter p) + eval v (ts.filter (fun a => !(p a))) := by
  induction ts with
  | nil => simp [eval]
  | cons a ts ih =>
    cases h : p a <;> simp only [List.filter_cons,h,Bool.not_true,Bool.not_false,
      Bool.true_eq,Bool.false_eq_true,ite_true,ite_false,eval,List.map_cons,List.sum_cons] at ih ⊢ <;> omega

theorem cancelBy_sound (k) {ts : List Atom} (v : Nat → Int)
    (h : cancelBy k ts = true) : eval v ts = 0 := by
  induction k generalizing ts with
  | zero => simpa using cancelRuns_sound v h
  | succ k ih =>
    cases ts with
    | nil => simp [eval]
    | cons a ts =>
      obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp h
      rw [filter_value v (fun p => p.1.testBit k) (a::ts), ih l, ih r]
      rfl

theorem cancels_sound {ts : List Atom} (v : Nat → Int) (h : cancels ts = true) : eval v ts = 0 :=
  cancelBy_sound 26 v h

example : cancels [(1,3),(2,2),(1,-3),(2,-2)] = true := by decide +kernel

theorem eval_append (v : Nat → Int) (xs ys : List Atom) : eval v (xs++ys) = eval v xs + eval v ys := by
  simp [eval]

end ThreeProblems.FCRectangles

