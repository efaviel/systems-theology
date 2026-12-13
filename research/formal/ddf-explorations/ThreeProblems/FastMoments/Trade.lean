import Mathlib

/-! An interior of size fifteen showing that all named one- and two-row
intersections and both degree distributions can agree across different
attachment orbits. The differing triple is visible to the full deck. -/

namespace FastMoments.Trade

/-- Bit i records adjacency from the ith of the four lower points. -/
def left : List ℕ := [2,5,9,14,15,2,4,4,8,8,8]
def right : List ℕ := [1,6,10,13,15,2,4,4,8,8,8]

def common (xs : List ℕ) (t : ℕ) : ℕ := (xs.filter (fun a => a &&& t == t)).length
def degreeBins (xs : List ℕ) : List ℕ :=
  (List.range 5).map fun j => xs.countP fun a => ((List.range 4).countP fun i => a.testBit i) == j
def imageMask (p : Equiv.Perm (Fin 4)) (a : ℕ) : ℕ :=
  ∑ i : Fin 4, if a.testBit i.val then 2^(p i).val else 0

theorem lower_moments :
    left.length + 4 = 15 ∧ right.length + 4 = 15 ∧ degreeBins left = degreeBins right ∧
    (∀ i : Fin 4, common left (2^i.val) = common right (2^i.val)) ∧
    (∀ i j : Fin 4, common left (2^i.val ||| 2^j.val) = common right (2^i.val ||| 2^j.val)) := by
  decide +kernel

theorem distinct_lower_degrees : (List.range 4).map (fun i => common left (2^i)) = [3,4,5,6] := by
  decide +kernel

theorem third_order_witness : common left 14 = 2 ∧ common right 14 = 1 := by decide +kernel

set_option maxRecDepth 4096 in
theorem inequivalent : ¬ ∃ p : Equiv.Perm (Fin 4),
    ∀ t : Fin 16, common left t.val = common right (imageMask p t.val) := by
  decide +kernel

#print axioms lower_moments
#print axioms third_order_witness
#print axioms inequivalent

/-- Two eight-point occurrences with one prescribed common root can
have the entire fifteen-point interior as their union. -/
theorem rooted_cover_support :
    ∃ A B : Finset (Fin 15), A.card = 8 ∧ B.card = 8 ∧ A ∩ B = {0} ∧
      A ∪ B = Finset.univ ∧ 9 < (A ∪ B).card := by
  refine ⟨Finset.univ.filter (fun i : Fin 15 => i.val < 8),
    Finset.univ.filter (fun i : Fin 15 => i.val = 0 ∨ 8 ≤ i.val), ?_⟩
  decide +kernel

#print axioms rooted_cover_support

end FastMoments.Trade
