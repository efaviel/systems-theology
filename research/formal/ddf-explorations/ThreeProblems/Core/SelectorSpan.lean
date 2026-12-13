import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Tactic

/-! Integer identities giving a nonzero multiple of each point indicator
are finite witnesses that the corresponding rational observations span. -/

namespace ThreeProblems.Core.SelectorSpan

open scoped BigOperators

theorem of_scaled_rows {I V : Type*} [Fintype I] [Fintype V] [DecidableEq V]
    (A : I → V → ℤ)
    (rows : ∀ x : V, ∃ (c : I → ℤ) (m : ℤ), m ≠ 0 ∧
      ∀ y, (∑ i, c i * A i y) = if y = x then m else 0) :
    Submodule.span ℚ (Set.range (fun i x => (A i x : ℚ))) = ⊤ := by
  classical
  let B (i : I) (x : V) : ℚ := (A i x : ℚ)
  let S := Submodule.span ℚ (Set.range B)
  have pts (x : V) : Pi.single x (1 : ℚ) ∈ S := by
    obtain ⟨c,m,hm,hc⟩ := rows x
    have hm' : (m : ℚ) ≠ 0 := by exact_mod_cast hm
    apply (Submodule.mem_span_range_iff_exists_fun ℚ).2
    refine ⟨fun i => (c i : ℚ)/(m : ℚ), funext fun y => ?_⟩
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    calc
      _ = (∑ i, (c i : ℚ) * B i y) / (m : ℚ) := by
        rw [Finset.sum_div]
        exact Finset.sum_congr rfl (fun _ _ => by ring)
      _ = (Pi.single x (1 : ℚ) : V → ℚ) y := by
        have hz : (∑ i, (c i : ℚ) * B i y) = if y=x then (m : ℚ) else 0 := by
          by_cases he : y=x
          · simpa [B, he] using congrArg (fun z : ℤ => (z : ℚ)) (hc y)
          · simpa [B, he] using congrArg (fun z : ℤ => (z : ℚ)) (hc y)
        rw [hz]
        by_cases hy : y=x
        · subst y; simp [hm']
        · have hy' : x ≠ y := Ne.symm hy
          simp_all
  change S = ⊤
  apply top_unique
  intro f _
  have decompose : ∑ x : V, f x • Pi.single x (1 : ℚ) = f := by
    funext v
    simp [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, mul_ite]
  rw [← decompose]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (pts i)

#print axioms of_scaled_rows

end ThreeProblems.Core.SelectorSpan
