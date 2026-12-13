import DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCAsym.Quadratic
import Mathlib.Algebra.BigOperators.Intervals

/-!
# Counting satellite completions by the second source position

A source triple is available at a prefix once two of its vertices have
appeared. With maximum source degree D a prefix of p points activates
at most Dp/2 triples, and the entire source pool has at most Dn/3.
Their summed minimum gives the finite coefficient 2D/9.
-/

namespace FCDesign.SatelliteOrder

open Finset
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open FCAsym (deg degree_sum)

private theorem twice_sum_range (p : ℕ) : 2*(∑ i ∈ range p, i)+p=p^2 := by
  induction p with
  | zero => simp
  | succ k ih => rw [sum_range_succ]; nlinarith

theorem area {n D : ℕ} (f : ℕ → ℕ)
    (front : ∀ p < n, 2*f p ≤ D*p) (all : ∀ p < n, 3*f p ≤ D*n) :
    9*(∑ p ∈ range n, f p) ≤ 2*D*n^2 := by
  let q := (2*n+2)/3
  let k := n-q
  have qn : q ≤ n := by dsimp [q]; omega
  have eq : q+k = n := by dsimp [k]; omega
  have split : (∑ p ∈ range n, f p) =
      (∑ p ∈ range q, f p) + ∑ i ∈ range k, f (q+i) := by
    rw [← sum_range_add,eq]
  let A := ∑ p ∈ range q, f p
  let B := ∑ i ∈ range k, f (q+i)
  let U := ∑ p ∈ range q, p
  have a : 2*A ≤ D*U := by
    simp only [A,U,mul_sum]
    apply sum_le_sum
    exact fun p hp => front p (lt_of_lt_of_le (mem_range.mp hp) qn)
  have b : 3*B ≤ k*(D*n) := by
    calc
      _ = ∑ i ∈ range k, 3*f (q+i) := by rw [← mul_sum]
      _ ≤ ∑ _i ∈ range k, D*n := by
        apply sum_le_sum
        intro i hi
        exact all _ (by have := mem_range.mp hi; omega)
      _ = _ := by simp
  have gu : 2*U+q=q^2 := twice_sum_range q
  have ap : 4*A+D*q ≤ D*q^2 := by
    have h := congrArg (D*·) gu
    nlinarith only [a,h]
  have options : q = 2*k ∨ q = 2*k+1 ∨ q = 2*k+2 := by dsimp [q,k]; omega
  have p : 9*q*q+12*k*n ≤ 8*n*n+9*q := by
    rw [← eq]
    rcases options with h | h | h <;> rw [h] <;> nlinarith
  have last := Nat.mul_le_mul_left D p
  rw [split]
  change 9*(A+B) ≤ _
  nlinarith only [ap,b,last]

variable {n D : ℕ}
abbrev Blocks (n : ℕ) := Family (Fin n)

def active (H : Blocks n) (S : Finset (Fin n)) : Blocks n :=
  H.filter fun t => 2 ≤ (t ∩ S).card

theorem prefix_bound {H : Blocks n} (degree : ∀ x, deg H x ≤ D) (S : Finset (Fin n)) :
    2*(active H S).card ≤ D*S.card := by
  have z : (∑ t ∈ H, (t ∩ S).card) = ∑ x ∈ S, deg H x := by
    calc
      _ = ∑ t ∈ H, ∑ x ∈ S, if x ∈ t then 1 else 0 := by
        apply sum_congr rfl
        intro t _
        simp [inter_comm]
      _ = ∑ x ∈ S, ∑ t ∈ H, if x ∈ t then 1 else 0 := sum_comm
      _ = _ := by simp [deg]
  calc
    _ = ∑ _t ∈ active H S, 2 := by simp [mul_comm]
    _ ≤ ∑ t ∈ active H S, (t ∩ S).card := sum_le_sum fun _ ht => (mem_filter.mp ht).2
    _ ≤ ∑ t ∈ H, (t ∩ S).card := sum_le_sum_of_subset (filter_subset _ _)
    _ = _ := z
    _ ≤ ∑ _x ∈ S, D := sum_le_sum fun x _ => degree x
    _ = _ := by simp [mul_comm]

private theorem total_bound {H : Blocks n} (triples : ∀ t ∈ H, t.card = 3)
    (degree : ∀ x, deg H x ≤ D) : 3*H.card ≤ D*n := by
  have b : (∑ x : Fin n, deg H x) ≤ ∑ _x : Fin n, D := sum_le_sum fun x _ => degree x
  rw [degree_sum triples (fun _ _ => subset_univ _)] at b
  simpa [mul_comm] using b

theorem rank_sum {H : Blocks n} (triples : ∀ t ∈ H, t.card = 3) (degree : ∀ x, deg H x ≤ D)
    (S : ℕ → Finset (Fin n)) (size : ∀ p < n, (S p).card ≤ p) :
    9*(∑ p ∈ range n, (active H (S p)).card) ≤ 2*D*n^2 := by
  apply area
  · intro p hp
    exact (prefix_bound degree _).trans (Nat.mul_le_mul_left D (size p hp))
  · intro p _
    exact (Nat.mul_le_mul_left 3 (card_le_card (filter_subset _ _))).trans (total_bound triples degree)

def completions (H : Blocks n) (S : ℕ → Finset (Fin n)) (v : ℕ → Fin n) : Blocks n :=
  (range n).biUnion fun p => (active H (S p)).image (insert (v p))

private theorem complete_bound (H : Blocks n) (S : ℕ → Finset (Fin n)) (v : ℕ → Fin n) :
    (completions H S v).card ≤ ∑ p ∈ range n, (active H (S p)).card :=
  card_biUnion_le.trans (sum_le_sum fun _ _ => card_image_le)

/-- The exceptional family can include uncovered blocks and all early satellites. -/
theorem satellite_bound {G H E : Blocks n} (triples : ∀ t ∈ H, t.card = 3)
    (degree : ∀ x, deg H x ≤ D) (S : ℕ → Finset (Fin n)) (v : ℕ → Fin n)
    (size : ∀ p < n, (S p).card ≤ p) (cover : G ⊆ E ∪ completions H S v) :
    9*G.card ≤ 2*D*n^2 + 9*E.card := by
  have b := (card_le_card cover).trans (card_union_le _ _)
  have a := rank_sum triples degree S size
  have c := complete_bound H S v
  omega

/-- A half-density bound at the actual sequence of prefixes is sufficient for
the sharp asymptotic coefficient. The other subsets of vertices need no bounds. -/
theorem quarter_of_prefix {G H E : Blocks n} {r : ℕ}
    (S : ℕ → Finset (Fin n)) (v : ℕ → Fin n)
    (profile : ∀ p < n, 2*(active H (S p)).card ≤ p+r)
    (cover : G ⊆ E ∪ completions H S v) :
    4*G.card + n ≤ n^2 + 2*n*r + 4*E.card := by
  have b := (card_le_card cover).trans (card_union_le _ _)
  have c := complete_bound H S v
  have a : 2*(∑ p ∈ range n, (active H (S p)).card) ≤ (∑ p ∈ range n, p) + n*r := by
    calc
      _ = ∑ p ∈ range n, 2*(active H (S p)).card := by rw [mul_sum]
      _ ≤ ∑ p ∈ range n, (p+r) := sum_le_sum fun p hp => profile p (mem_range.mp hp)
      _ = _ := by simp [sum_add_distrib]
  have s := twice_sum_range n
  nlinarith only [a,b,c,s]

end FCDesign.SatelliteOrder
