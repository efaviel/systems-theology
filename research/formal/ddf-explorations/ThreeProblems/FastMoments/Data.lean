import FastMoments.Chart
import FastMoments.Four

namespace FastMoments.Data

open Finset Chart Four
open scoped Classical BigOperators
noncomputable section

variable {n : ℕ}
abbrev Rel (n : ℕ) := Fin n → Fin n → Prop
def atom (T U : Finset V) : ℕ := if U = T then 1 else 0
def binary (i j : V) (U : Finset V) : ℕ := if i = j then 0 else atom {i,j} U
def total (r : Rel n) [DecidableRel r] (l : Labels r V) (F : Finset V → ℕ) := ∑ y, F (mask r l y)
abbrev mass (r : Rel n) [DecidableRel r] (l : Labels r V) (T : Finset V) := total r l (atom T)
abbrev edge (r : Rel n) [DecidableRel r] (l : Labels r V) (i j : V) := total r l (binary i j)
def strength (r : Rel n) [DecidableRel r] (l : Labels r V) (i : V) := ∑ j, edge r l i j
def radix (n : ℕ) := 4*n+1
def code (r : Rel n) [DecidableRel r] (l : Labels r V) (i : V) :=
  (mass r l {i} * radix n + mass r l (univ.erase i)) * radix n + strength r l i
def colorWeight (n : ℕ) (i : V) (U : Finset V) :=
  (atom {i} U * radix n + atom (univ.erase i) U) * radix n + ∑ j, binary i j U

theorem code_total (r : Rel n) [DecidableRel r] (l : Labels r V) (i : V) :
    total r l (colorWeight n i) = code r l i := by
  simp only [total, colorWeight, sum_add_distrib, ← sum_mul, code, strength]
  congr 1
  rw [sum_comm]

theorem cast_total (r : Rel n) [DecidableRel r] (l : Labels r V) (F : Finset V → ℕ) :
    value r l (fun T => (F T : ℤ)) = (total r l F : ℤ) := by simp [value,total]
theorem cast_code (r : Rel n) [DecidableRel r] (l : Labels r V) (i : V) :
    value r l (fun T => (colorWeight n i T : ℤ)) = (code r l i : ℤ) :=
  (cast_total _ _ _).trans (congrArg _ (code_total r l i))

theorem edge_eq (r : Rel n) [DecidableRel r] (l : Labels r V) (i j : V) :
    edge r l i j = if i = j then 0 else mass r l {i,j} := by
  by_cases hj : i = j <;> simp [total,binary,hj]

theorem edge_symm (r : Rel n) [DecidableRel r] (l : Labels r V) (i j : V) : edge r l i j = edge r l j i := by
  by_cases h : i=j
  · subst j; rfl
  · simp only [edge_eq, h, Ne.symm h, ite_false, Finset.pair_comm (a := i) (b := j)]

theorem edge_zero (r : Rel n) [DecidableRel r] (l : Labels r V) (i : V) : edge r l i i = 0 := by simp [edge_eq]

private theorem mass_bound (r : Rel n) [DecidableRel r] (l : Labels r V) (T : Finset V) : mass r l T ≤ n := by
  unfold mass total
  calc
    _ ≤ ∑ _y : Fin n, 1 := sum_le_sum fun _ _ => by unfold atom; split <;> omega
    _ = n := by simp

private theorem strength_bound (r : Rel n) [DecidableRel r] (l : Labels r V) (i : V) :
    strength r l i ≤ 4*n := by
  unfold strength
  have est (j : V) : edge r l i j ≤ n := by
    rw [edge_eq]
    split
    · omega
    · exact mass_bound _ _ _
  simpa [nsmul_eq_mul] using sum_le_sum (s:=univ) (fun j _ => est j)

private theorem digit {a b c d B : ℕ} (pos : B>0) (small : b<B) (small' : d<B)
    (eq : a*B+b=c*B+d) : a=c ∧ b=d := by
  have h := congrArg (·%B) eq
  simp only [Nat.mul_add_mod_self_right,Nat.mod_eq_of_lt small,Nat.mod_eq_of_lt small'] at h
  rw [h] at eq
  exact ⟨Nat.eq_of_mul_eq_mul_right pos (Nat.add_right_cancel eq), h⟩

theorem decode {r s : Rel n} [DecidableRel r] [DecidableRel s] {l : Labels r V} {m : Labels s V}
    {i j : V} (eq : code r l i = code s m j) :
    mass r l {i} = mass s m {j} ∧ mass r l (univ.erase i) = mass s m (univ.erase j) ∧
      strength r l i = strength s m j := by
  have pos : 0 < radix n := by unfold radix; omega
  have nlt : n < radix n := by unfold radix; omega
  obtain ⟨h,st⟩ := digit pos (Nat.lt_succ_of_le (strength_bound r l i)) (Nat.lt_succ_of_le (strength_bound s m j)) eq
  obtain ⟨a,b⟩ := digit pos ((mass_bound _ _ _).trans_lt nlt) ((mass_bound _ _ _).trans_lt nlt) h
  exact ⟨a,b,st⟩

theorem mask_map (r : Rel n) [DecidableRel r] (l : Labels r V) (p : Equiv.Perm V) (y : Fin n) :
    (mask r (p.trans l) y).map p.toEmbedding = mask r l y := by
  ext j
  rw [mem_map_equiv]
  change (p.symm j ∈ univ.filter (fun i : V => r (l (p i)).val y)) ↔ j ∈ univ.filter (fun i => r (l i).val y)
  simp only [mem_filter, mem_univ, true_and, Equiv.apply_symm_apply]

theorem mass_move (r : Rel n) [DecidableRel r] (l : Labels r V) (p : Equiv.Perm V) (T : Finset V) :
    mass r (p.trans l) T = mass r l (T.map p.toEmbedding) := by
  unfold mass total
  apply sum_congr rfl
  intro y _
  have same : mask r (p.trans l) y = T ↔ mask r l y = T.map p.toEmbedding := by
    rw [← mask_map r l p y, Finset.map_inj]
  simp only [atom, same]

theorem edge_move (r : Rel n) [DecidableRel r] (l : Labels r V) (p : Equiv.Perm V) (i j : V) :
    edge r (p.trans l) i j = edge r l (p i) (p j) := by
  simp [edge_eq,mass_move]

theorem strength_move (r : Rel n) [DecidableRel r] (l : Labels r V) (p : Equiv.Perm V) (i : V) :
    strength r (p.trans l) i = strength r l (p i) := by
  simp only [strength,edge_move]
  exact Equiv.sum_comp p (fun j => edge r l (p i) j)

theorem code_move (r : Rel n) [DecidableRel r] (l : Labels r V) (p : Equiv.Perm V) (i : V) :
    code r (p.trans l) i = code r l (p i) := by
  simp [code,mass_move,strength_move,map_erase]

theorem label_change {r : Rel n} [DecidableRel r] (l l' : Labels r V) : ∃ p : Equiv.Perm V, l' = p.trans l := by
  refine ⟨l'.trans l.symm,?_⟩
  ext i; simp

theorem pack_row (f : Matrix4) (symm : ∀ i j, f i j = f j i) (zero : ∀ i, f i i = 0)
    (p : Equiv.Perm V) (i : V) : (pack f p).row i = ∑ j, f (p i) j := by
  rw [← Equiv.sum_comp p (f (p i))]
  fin_cases i <;> simp [Edges.row,pack,Fin.sum_univ_succ,zero,
    symm (p 1) (p 0), symm (p 2) (p 0), symm (p 2) (p 1), symm (p 3) (p 0),
    symm (p 3) (p 1), symm (p 3) (p 2)] <;> omega

def orderedMoment (d : ℕ) (f : Matrix4) : ℤ := ∑ i, ∑ j, if i = j then 0 else (f i j : ℤ)^d

theorem ordered_move (d : ℕ) (f : Matrix4) (p : Equiv.Perm V) :
    orderedMoment d (fun i j => f (p i) (p j)) = orderedMoment d f := by
  unfold orderedMoment
  apply Fintype.sum_equiv p
  intro i
  apply Fintype.sum_equiv p
  intro j
  simp

theorem pack_moment (f : Matrix4) (symm : ∀ i j, f i j = f j i) (p : Equiv.Perm V) (d : ℕ) :
    2*(pack f p).moment d = orderedMoment d f := by
  rw [← ordered_move d f p]
  simp [Edges.moment,pack,orderedMoment,Fin.sum_univ_succ,
    symm (p 1) (p 0), symm (p 2) (p 0), symm (p 2) (p 1), symm (p 3) (p 0),
    symm (p 3) (p 1), symm (p 3) (p 2)]
  ring

end
end FastMoments.Data
