import FCProjection.Packing

/-! The same estimate for all triple degrees, absorbing degrees zero, one and two. -/

namespace FCProjection

open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open FCAsym Finset

variable {n : ℕ} {G : Family (Fin n)}

/-- For six or more points, a unit-capacity weighted collection of arbitrary
triple centers accounts for at most W(n-W) quadruple incidences. -/
theorem all_weighted_extensions (bad : HasDeficientExtension G) (hn : 6 ≤ n)
    (C : Family (Fin n)) (w : Finset (Fin n) → ℝ) (nonneg : ∀ T ∈ C, 0 ≤ w T)
    (triples : ∀ T ∈ C, T.card = 3) (cap : ∀ x, pointLoad C w x ≤ 1) :
    (∑ T ∈ C, w T * ((leafSet G T).card : ℝ)) ≤
      (∑ T ∈ C, w T) * (n - ∑ T ∈ C, w T) := by
  let large (T : Finset (Fin n)) := 3 ≤ (leafSet G T).card
  let H := C.filter large
  let D := C.filter fun T => ¬large T
  let total := ∑ T ∈ C, w T
  let high := ∑ T ∈ H, w T
  let low := ∑ T ∈ D, w T
  have sumW : high + low = total := sum_filter_add_sum_filter_not C large w
  have nonnegD : 0 ≤ low := sum_nonneg fun T hT => nonneg T (mem_filter.mp hT).1
  have capH (x : Fin n) : pointLoad H w x ≤ 1 := by
    apply le_trans _ (cap x)
    unfold pointLoad
    apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    intro T hT _
    split <;> first | exact nonneg T hT | rfl
  have main := weighted_extensions bad H w (fun T h => nonneg T (mem_filter.mp h).1)
    (fun T h => triples T (mem_filter.mp h).1) (fun _ h => (mem_filter.mp h).2) capH
  have base := mass_bound C w triples cap
  have small : (∑ T ∈ D,w T * ((leafSet G T).card : ℝ)) ≤ low * 2 := by
    unfold low
    rw [sum_mul]
    apply sum_le_sum
    intro T hT
    have lt := (mem_filter.mp hT).2
    change ¬3 ≤ (leafSet G T).card at lt
    apply mul_le_mul_of_nonneg_left _ (nonneg T (mem_filter.mp hT).1)
    exact_mod_cast (show (leafSet G T).card ≤ 2 by omega)
  have split := sum_filter_add_sum_filter_not C large
    (fun T : Finset (Fin n) => w T*((leafSet G T).card : ℝ))
  change (∑ T ∈ H, _) + (∑ T ∈ D, _) = _ at split
  rw [← split]
  change _ ≤ high*((n:ℝ)-high) at main
  change 3*total ≤ n at base
  change _ ≤ total*((n:ℝ)-total)
  have six : (6:ℝ) ≤ n := by exact_mod_cast hn
  have aux := mul_nonneg nonnegD (show 0 ≤ (n : ℝ)-total-high-2 by linarith)
  nlinarith [congrArg (fun x : ℝ => x * (total+high)) sumW]

theorem all_two_ninths (bad : HasDeficientExtension G) (hn : 6 ≤ n)
    (C : Family (Fin n)) (w : Finset (Fin n) → ℝ) (nonneg : ∀ T ∈ C, 0 ≤ w T)
    (triples : ∀ T ∈ C, T.card = 3) (cap : ∀ x, pointLoad C w x ≤ 1) :
    9 * (∑ T ∈ C, w T * ((leafSet G T).card : ℝ)) ≤ 2*(n : ℝ)^2 := by
  have bound := all_weighted_extensions bad hn C w nonneg triples cap
  have base := mass_bound C w triples cap
  let W := ∑ T ∈ C, w T
  change _ ≤ W*(n-W) at bound
  change 3*W ≤ n at base
  have hn' : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
  have product := mul_nonneg (sub_nonneg.mpr base) (show 0 ≤ 2*(n : ℝ)-3*W by linarith)
  nlinarith

/-- The blocks extending at least one member of the indicated center family. -/
def centered (G C : Family (Fin n)) : Family (Fin n) :=
  C.biUnion fun T => (leafSet G T).image (fun x => insert x T)

/-- A matching of triples covers at most two ninths of the square of the
ground-set size in any family admitting a deficient extension. -/
theorem matching_bound (bad : HasDeficientExtension G) (hn : 6 ≤ n)
    (C : Family (Fin n)) (triples : ∀ T ∈ C, T.card = 3)
    (apart : ∀ T ∈ C, ∀ S ∈ C, T ≠ S → Disjoint T S) :
    9*(centered G C).card ≤ 2*n^2 := by
  have cap (x : Fin n) : pointLoad C (fun _ => 1) x ≤ 1 := by
    unfold pointLoad
    simp only [sum_boole]
    exact_mod_cast card_le_one.mpr (by
      intro T hT S hS
      obtain ⟨ht,hxt⟩ := mem_filter.mp hT
      obtain ⟨hs,hxs⟩ := mem_filter.mp hS
      by_contra ne
      exact (disjoint_left.mp (apart T ht S hs ne)) hxt hxs)
  have bound := all_two_ninths bad hn C (fun _ => 1) (fun _ _ => by norm_num) triples cap
  simp only [one_mul] at bound
  have h : 9 * (∑ T ∈ C, (leafSet G T).card) ≤ 2*n^2 := by exact_mod_cast bound
  apply le_trans _ h
  apply Nat.mul_le_mul_left
  exact card_biUnion_le.trans (sum_le_sum fun _ _ => card_image_le)

#print axioms matching_bound
#print axioms all_weighted_extensions
#print axioms all_two_ninths

end FCProjection

