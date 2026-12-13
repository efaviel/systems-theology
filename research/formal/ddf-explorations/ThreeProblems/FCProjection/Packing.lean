import FCProjection.Reciprocal

/-!
# Fractional packing of triple centers

The packing has a unit capacity at each ground point. Its objective counts
all extensions of its triples, with multiplicity given by the triple weights.
-/

namespace FCProjection

open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open FCAsym Finset

variable {n : ℕ} {G : Family (Fin n)}

private def inc (s : Finset (Fin n)) (x : Fin n) : ℝ := if x ∈ s then 1 else 0

private theorem sum_inc (s : Finset (Fin n)) : (∑ x, inc s x) = s.card := by
  simp [inc]

private theorem sum_inc_mul (s t : Finset (Fin n)) :
    (∑ x, inc s x * inc t x) = (s ∩ t).card := by
  rw [← sum_inc]
  apply sum_congr rfl
  intro x _
  by_cases hs : x ∈ s <;> by_cases ht : x ∈ t <;> simp [inc,hs,ht]

private theorem dot (C : Family (Fin n)) (w : Finset (Fin n) → ℝ)
    (L K : Finset (Fin n) → Finset (Fin n)) :
    (∑ x, (∑ T ∈ C, w T * inc (L T) x) * (∑ T ∈ C, w T * inc (K T) x)) =
      ∑ T ∈ C, ∑ S ∈ C, w T * w S * ((L T ∩ K S).card : ℝ) := by
  simp_rw [sum_mul, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro T _
  rw [sum_comm]
  apply sum_congr rfl
  intro S _
  rw [← sum_inc_mul, mul_sum]
  exact sum_congr rfl (fun _ _ => by ring)

private theorem swap (C : Family (Fin n)) (w : Finset (Fin n) → ℝ)
    (e : Finset (Fin n) → Finset (Fin n) → ℝ) :
    (∑ T ∈ C, ∑ S ∈ C, w T*w S*e T S) =
      ∑ T ∈ C, ∑ S ∈ C, w T*w S*e S T := by
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

def pointLoad (C : Family (Fin n)) (w : Finset (Fin n) → ℝ) (x : Fin n) : ℝ :=
  ∑ T ∈ C, if x ∈ T then w T else 0

/-- An upper bound in terms of total center mass. No disjointness
or orientation hypothesis is required for the center triples. -/
theorem weighted_extensions (bad : HasDeficientExtension G) (C : Family (Fin n))
    (w : Finset (Fin n) → ℝ) (nonneg : ∀ T ∈ C, 0 ≤ w T)
    (triples : ∀ T ∈ C, T.card = 3)
    (pop : ∀ T ∈ C, 3 ≤ (leafSet G T).card)
    (cap : ∀ x, pointLoad C w x ≤ 1) :
    (∑ T ∈ C, w T * ((leafSet G T).card : ℝ)) ≤
      (∑ T ∈ C, w T) * (n - ∑ T ∈ C, w T) := by
  let W := ∑ T ∈ C, w T
  let f (x : Fin n) := ∑ T ∈ C, w T * inc T x
  let d (x : Fin n) := ∑ T ∈ C, w T * inc (leafSet G T) x
  have unit (x : Fin n) : f x ≤ 1 := by
    simpa [f, pointLoad, inc, mul_ite] using cap x
  have total : (∑ x, f x) = 3*W := by
    unfold f
    rw [sum_comm]
    simp_rw [← mul_sum, sum_inc]
    unfold W
    rw [mul_comm 3, sum_mul]
    apply sum_congr rfl
    intro T hT
    rw [triples T hT]
    norm_num
  have send : (∑ x, d x) = ∑ T ∈ C, w T * ((leafSet G T).card : ℝ) := by
    unfold d
    rw [sum_comm]
    simp_rw [← mul_sum, sum_inc]
  have small (x : Fin n) : d x ≤ W := by
    apply sum_le_sum
    intro T hT
    by_cases hx : x ∈ leafSet G T <;> simp [inc, hx, nonneg T hT]
  have exposed : (∑ x, (1-f x)*d x) ≤ (n-3*W)*W := by
    calc
      _ ≤ ∑ x, (1-f x)*W := sum_le_sum fun x _ =>
        mul_le_mul_of_nonneg_left (small x) (sub_nonneg.mpr (unit x))
      _ = _ := by rw [← sum_mul, sum_sub_distrib, total]; simp
  let e (T S : Finset (Fin n)) : ℝ := ((leafSet G T ∩ S).card : ℝ)
  have one : (∑ x, d x * f x) = ∑ T ∈ C, ∑ S ∈ C, w T*w S*e T S :=
    dot C w (leafSet G) id
  have two := one.trans (swap C w e)
  have mixed : 2 * (∑ x, d x * f x) ≤ 4 * W^2 := by
    calc
      _ = ∑ T ∈ C, ∑ S ∈ C, w T*w S*(e T S+e S T) := by
        simp_rw [mul_add, sum_add_distrib]
        rw [← one, ← two]
        ring
      _ ≤ ∑ T ∈ C, ∑ S ∈ C, w T*w S*4 := by
        apply sum_le_sum
        intro T hT
        apply sum_le_sum
        intro S hS
        apply mul_le_mul_of_nonneg_left _ (mul_nonneg (nonneg T hT) (nonneg S hS))
        unfold e
        exact_mod_cast reciprocal_bound bad (triples T hT) (triples S hS) (pop T hT) (pop S hS)
      _ = _ := by
        simp_rw [← sum_mul, ← mul_sum]
        change (∑ T ∈ C, w T * W)*4 = _
        rw [← sum_mul]
        change (W*W)*4 = _
        ring
  have split : (∑ x, (1-f x)*d x) + (∑ x, d x*f x) = ∑ x, d x := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by ring
  change _ ≤ W * (n - W)
  rw [← send, ← split]
  nlinarith

theorem load_total (C : Family (Fin n)) (w : Finset (Fin n) → ℝ)
    (triples : ∀ T ∈ C, T.card = 3) :
    (∑ x, pointLoad C w x) = 3*(∑ T ∈ C, w T) := by
  unfold pointLoad
  rw [sum_comm, mul_comm 3, sum_mul]
  apply sum_congr rfl
  intro T hT
  rw [← show ((T.card : ℝ)) = 3 by rw [triples T hT]; norm_num, ← sum_inc, mul_sum]
  exact sum_congr rfl fun x _ => by simp [inc, mul_ite]

theorem mass_bound (C : Family (Fin n)) (w : Finset (Fin n) → ℝ)
    (triples : ∀ T ∈ C, T.card = 3) (cap : ∀ x, pointLoad C w x ≤ 1) :
    3*(∑ T ∈ C, w T) ≤ n := by
  rw [← load_total C w triples]
  exact (sum_le_sum (s := (univ : Finset (Fin n))) (fun x _ => cap x)).trans_eq (by simp)

/-- The total weighted incidence of the center triples is at most 2n²/9. -/
theorem two_ninths (bad : HasDeficientExtension G) (C : Family (Fin n))
    (w : Finset (Fin n) → ℝ) (nonneg : ∀ T ∈ C, 0 ≤ w T)
    (triples : ∀ T ∈ C, T.card = 3) (pop : ∀ T ∈ C, 3 ≤ (leafSet G T).card)
    (cap : ∀ x, pointLoad C w x ≤ 1) :
    9 * (∑ T ∈ C, w T * ((leafSet G T).card : ℝ)) ≤ 2*(n : ℝ)^2 := by
  have bound := weighted_extensions bad C w nonneg triples pop cap
  have base := mass_bound C w triples cap
  let W := ∑ T ∈ C, w T
  change _ ≤ W*(n-W) at bound
  change 3*W ≤ n at base
  have hW : 0 ≤ W := sum_nonneg nonneg
  have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
  have product := mul_nonneg (sub_nonneg.mpr base) (show 0 ≤ 2*(n : ℝ)-3*W by linarith)
  nlinarith

#print axioms two_ninths
#print axioms weighted_extensions

end FCProjection

