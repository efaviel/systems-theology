import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Tactic

/-! A maximum matching in a triple link yields a small cover of its blocks. -/

namespace DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCStructure.LinkAudit

open Finset

variable {α : Type*} [DecidableEq α]

/-- Count incidences with the vertices of a maximal matching. Each selected
triple contributes two incidences beyond the one credited to every edge. -/
theorem matching_degree_bound (L M : Finset (Finset α)) (D : ℕ)
    (sub : M ⊆ L) (size3 : ∀ t ∈ M, t.card = 3)
    (dis : ∀ t ∈ M, ∀ u ∈ M, t ≠ u → Disjoint t u)
    (hit : ∀ t ∈ L, ∃ p ∈ M, (t ∩ p).Nonempty)
    (degree : ∀ x, (L.filter fun t => x ∈ t).card ≤ D) :
    L.card + 2*M.card ≤ 3*M.card*D := by
  let W := M.biUnion id
  have covered {p} (hp : p ∈ M) : p ⊆ W := by
    intro x hx
    exact mem_biUnion.mpr ⟨p,hp,hx⟩
  have hc : W.card = 3 * M.card := by
    rw [show W.card = ∑ p ∈ M, p.card from card_biUnion (fun i hi j hj ne => dis i hi j hj ne)]
    rw [sum_congr rfl (fun t ht => size3 t ht)]
    simp [Nat.mul_comm]
  have local_bound (t) (ht : t ∈ L) :
      1 + (if t ∈ M then 2 else 0) ≤ (W.bipartiteAbove (fun t x => x ∈ t) t).card := by
    by_cases hm : t ∈ M
    · have eq : W.bipartiteAbove (fun t x => x ∈ t) t = t := by
        ext x
        simp only [bipartiteAbove,mem_filter]
        exact ⟨And.right,fun hx => ⟨covered hm hx,hx⟩⟩
      simp [eq,hm,size3 t hm]
    · obtain ⟨p,hp,x,hx⟩ := hit t ht
      have ne : (W.bipartiteAbove (fun t x => x ∈ t) t).Nonempty :=
        ⟨x,mem_filter.mpr ⟨covered hp (mem_inter.mp hx).2,(mem_inter.mp hx).1⟩⟩
      simpa only [hm, ite_false, add_zero] using (show 1 ≤ _ from card_pos.mpr ne)
  have root := sum_le_sum (s := L) local_bound
  have eqfilter : L.filter (· ∈ M) = M := by
    ext t
    simp only [mem_filter]
    exact ⟨And.right,fun h => ⟨sub h,h⟩⟩
  rw [sum_add_distrib,← sum_filter,eqfilter] at root
  rw [sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow] at root
  have cap := sum_le_sum (s := W) fun x _ => degree x
  change (∑ x ∈ W, (L.bipartiteBelow (fun t x => x ∈ t) x).card) ≤ ∑ _x ∈ W, D at cap
  have final := root.trans cap
  simpa [hc, Nat.mul_comm] using final

end DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCStructure.LinkAudit

