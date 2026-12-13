import FCAsym.DensityBand

/-!
# Leaves whose singleton weight reaches the median of a triple

A block cannot have one point weighing seven times each of its three
neighbours. Applied at the heaviest core point, this converts a bound on
two of the core weights into a bound on their full sum.
-/

namespace FCAsym
open Finset
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny

variable {α : Type} [Fintype α] [DecidableEq α] {G : Family α} {l : α → ℕ}

/-- All but twenty leaves have at least two strictly heavier core points.
The bound holds simultaneously for every triple satisfying the common
singleton price inequalities. -/
theorem at_most_twenty_median_leaves (pos : ∀ x, 0 < l x)
    (order : ∀ T : Finset α, T.card = 3 →
      3 * (∑ x ∈ leafSet G T, l x) < 7 * ∑ x ∈ T, l x)
    (T : Finset α) (hT : T.card = 3) :
    ((leafSet G T).filter fun x => (T.filter fun y => l x < l y).card ≤ 1).card ≤ 20 := by
  let D := (leafSet G T).filter fun x => (T.filter fun y => l x < l y).card ≤ 1
  change D.card ≤ 20
  by_contra! big
  obtain ⟨x,hx,xmin⟩ := exists_min_image D l (card_pos.mp (by omega))
  obtain ⟨xLeaf,one⟩ := mem_filter.mp hx
  obtain ⟨xnot,block⟩ := (mem_filter.mp xLeaf).2
  have gcard : (insert x T).card = 4 := by rw [card_insert_of_notMem xnot,hT]
  have small : (∑ y ∈ T, l y) < 9 * l x := by
    by_cases ex : ∃ a ∈ T, l x < l a
    · obtain ⟨a,ha,hax⟩ := ex
      have rest (z : α) (hz : z ∈ T.erase a) : l z ≤ l x := by
        by_contra! hzx
        have eq := card_le_one.mp one _ (mem_filter.mpr ⟨(mem_erase.mp hz).2,hzx⟩)
          _ (mem_filter.mpr ⟨ha,hax⟩)
        exact (mem_erase.mp hz).1 eq
      obtain ⟨z,hz,zbig⟩ := block_neighbour order block gcard (mem_insert_of_mem ha)
      have hzx : l z ≤ l x := by
        obtain ⟨hza,hzg⟩ := mem_erase.mp hz
        obtain rfl | hzt := mem_insert.mp hzg
        · exact le_rfl
        · exact rest _ (mem_erase.mpr ⟨hza,hzt⟩)
      have other := sum_le_sum (g := fun _ => l x) rest
      rw [sum_const,nsmul_eq_mul,card_erase_of_mem ha,hT] at other
      rw [← sum_erase_add T l ha]
      omega
    · push Not at ex
      have oth := sum_le_sum (g := fun _ => l x) ex
      rw [sum_const,nsmul_eq_mul,hT] at oth
      have := pos x
      omega
  have bound : D.card * l x ≤ ∑ y ∈ leafSet G T, l y := by
    calc
      _ = ∑ _y ∈ D, l x := by simp
      _ ≤ ∑ y ∈ D, l y := sum_le_sum xmin
      _ ≤ _ := sum_le_sum_of_subset (filter_subset _ _)
  have hab : 21 * l x ≤ D.card * l x := Nat.mul_le_mul_right _ big
  have total := order T hT
  omega

#print axioms at_most_twenty_median_leaves

end FCAsym
