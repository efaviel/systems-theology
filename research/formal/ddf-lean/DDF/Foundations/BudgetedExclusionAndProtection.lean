import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace DDF.Foundations.BudgetedExclusionAndProtection

open MeasureTheory
open scoped BigOperators

/-- Nonnegative allocations draw from a single finite budget. -/
structure BudgetedEnvelope (I : Type*) [Fintype I] where
  allocation : I → ℝ
  budget : ℝ
  nonneg : ∀ i, 0 ≤ allocation i
  bounded : ∑ i, allocation i ≤ budget

variable {I : Type*} [Fintype I]

theorem no_universal_escape (B : BudgetedEnvelope I) (demand : I → ℝ)
    (over : B.budget < ∑ i, demand i) : ∃ i, B.allocation i < demand i := by
  by_contra! all
  exact over.not_ge ((Finset.sum_le_sum fun i _ => all i).trans B.bounded)

/-- The all-coordinate lower envelope has no room for even one strict excess at contact. -/
theorem strict_exclusion (B : BudgetedEnvelope I) (demand : I → ℝ)
    (contact : B.budget ≤ ∑ i, demand i) {j : I} (excess : demand j < B.allocation j) :
    ∃ i, i ≠ j ∧ B.allocation i < demand i := by
  by_contra! other
  have weak (i : I) : demand i ≤ B.allocation i := by
    by_cases eq : i = j
    · exact eq ▸ excess.le
    · exact other i eq
  exact (Finset.sum_lt_sum (fun i _ => weak i) ⟨j, Finset.mem_univ _, excess⟩).not_ge
    (B.bounded.trans contact)

theorem saturation_kills_peers (B : BudgetedEnvelope I) {i : I}
    (full : B.budget ≤ B.allocation i) (j : I) (other : j ≠ i) : B.allocation j = 0 := by
  classical
  have sum : ∑ k ∈ ({i, j} : Finset I), B.allocation k ≤ ∑ k, B.allocation k :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun k _ _ => B.nonneg k)
  simp [Ne.symm other] at sum
  linarith [B.bounded, B.nonneg j]

/-- Equality in the quadratic budget bound forces every coordinate to equal the mean. -/
theorem l2_contact_forces_symmetry [Nonempty I] (x : I → ℝ)
    (contact : (∑ i, x i)^2 = (Fintype.card I : ℝ) * ∑ i, (x i)^2) :
    ∀ i, x i = (∑ j, x j) / Fintype.card I := by
  let m := (∑ i, x i) / (Fintype.card I : ℝ)
  have hc : (Fintype.card I : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have mean : m * Fintype.card I = ∑ i, x i := div_mul_cancel₀ _ hc
  have moment : ∑ i, (x i-m)^2 = 0 := by
    have expand (i) : (x i-m)^2 = (x i)^2 - (2*m)*x i + m^2 := by ring
    simp only [expand, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    apply (mul_right_cancel₀ hc)
    rw [zero_mul]
    nlinarith only [contact, mean, congrArg (fun z : ℝ => z^2) mean,
      congrArg (fun z : ℝ => z * ∑ i, x i) mean]
  intro i
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp
    ((Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (x j-m))).mp moment i (Finset.mem_univ i)))

/-- The protected event of each copy is measured on the same probability space. -/
structure MultiCopyProtection (I Ω : Type*) [MeasurableSpace Ω] where
  law : Measure Ω
  probability : IsProbabilityMeasure law
  protectedEvent : I → Set Ω
  measurable : ∀ i, MeasurableSet (protectedEvent i)

namespace MultiCopyProtection

variable {Ω : Type*} [MeasurableSpace Ω] {J : Type*} (P : MultiCopyProtection J Ω)

def anyProtected (s : Finset J) : Set Ω := ⋃ i ∈ s, P.protectedEvent i
def allProtected (s : Finset J) : Set Ω := ⋂ i ∈ s, P.protectedEvent i

end MultiCopyProtection

/-- Hedging asks for at least one success. Joint protection excludes the union of failures.
Both probabilities are exact for arbitrarily dependent copies, including an empty family. -/
theorem inclusion_exclusion_hedging_vs_covenant_duality {J Ω : Type*} [MeasurableSpace Ω]
    (P : MultiCopyProtection J Ω) (s : Finset J) :
    P.law.real (P.anyProtected s) =
      ∑ u ∈ s.powerset with u.Nonempty, (-1 : ℝ)^(u.card+1) * P.law.real (P.allProtected u) ∧
    P.law.real (P.allProtected s) = 1 -
      ∑ u ∈ s.powerset with u.Nonempty, (-1 : ℝ)^(u.card+1) *
        P.law.real (⋂ i ∈ u, (P.protectedEvent i)ᶜ) := by
  let := P.probability
  constructor
  · exact measureReal_biUnion_eq_sum_powerset (μ := P.law) (fun i _ => P.measurable i)
  · rw [← measureReal_biUnion_eq_sum_powerset (μ := P.law)
      (fun i (_ : i ∈ s) => (P.measurable i).compl)]
    have me : MeasurableSet (⋃ i ∈ s, (P.protectedEvent i)ᶜ) :=
      s.measurableSet_biUnion (fun i _ => (P.measurable i).compl)
    have eq : P.allProtected s = (⋃ i ∈ s, (P.protectedEvent i)ᶜ)ᶜ := by
      simp [MultiCopyProtection.allProtected]
    rw [eq, measureReal_compl me, probReal_univ]

end DDF.Foundations.BudgetedExclusionAndProtection
