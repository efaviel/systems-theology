import DDF.FrontierDiscovery.EpistemicLogicCommonKnowledgeAumannAgreement
import DDF.FrontierDiscovery.OptimalTransportKantorovichWassersteinDuality

/-!
# Disagreement on a common-knowledge component

A public tolerance for each private expectation also bounds its prior-weighted
average on the component. The two component averages can differ because the
priors differ. Finite Kantorovich-Rubinstein duality gives the sharp cost of
that difference for a 1-Lipschitz score.
-/

namespace DDF.FrontierDiscovery.AumannWassersteinDisagreementBound

open Finset
open DDF.FrontierDiscovery.EpistemicLogicCommonKnowledgeAumannAgreement
open DDF.FrontierDiscovery.OptimalTransportKantorovichWassersteinDuality
open scoped Classical

noncomputable section

variable {Ω : Type*} [Fintype Ω]

/-- The expected score after observing the private cell at a world. -/
def cellMean (μ : Prior Ω) (R : Setoid Ω) (h : Ω → ℝ) (w : Ω) : ℝ :=
  (∑ x ∈ cell R w, h x * μ.weight x) / mass μ (cell R w)

/-- The conditional law on the ambient metric space has zero mass outside the cell. -/
def conditionalLaw (μ : Prior Ω) (R : Setoid Ω) (w : Ω) : Probability Ω where
  mass x := if x ∈ cell R w then μ.weight x / mass μ (cell R w) else 0
  nonneg x := by
    split
    · exact div_nonneg (μ.positive x).le (cell_mass_pos μ R w).le
    · exact le_rfl
  total := by
    rw [sum_ite_mem, univ_inter, ← sum_div]
    exact div_self (cell_mass_pos μ R w).ne'

/-- The two public tolerances bound errors relative to the respective private observations. -/
def ReportsWithin (μ ν : Prior Ω) (P Q : Setoid Ω) (h : Ω → ℝ)
    (p q e₁ e₂ : ℝ) (w : Ω) : Prop :=
  |cellMean μ P h w - p| ≤ e₁ ∧ |cellMean ν Q h w - q| ≤ e₂

private theorem centered_sum (μ : Prior Ω) (R : Setoid Ω) (h : Ω → ℝ) (p : ℝ) (w : Ω) :
    ∑ x ∈ cell R w, (h x - p) * μ.weight x =
      (cellMean μ R h w - p) * mass μ (cell R w) := by
  rw [cellMean, sub_mul, div_mul_cancel₀ _ (cell_mass_pos μ R w).ne']
  simp only [sub_mul, sum_sub_distrib, mass, mul_sum]

/-- Disjoint private cells preserve a uniform error bound under conditional averaging. -/
theorem cellMean_error_le_of_refinement (μ : Prior Ω) {R S : Setoid Ω} (refines : R ≤ S)
    (h : Ω → ℝ) (w : Ω) (p e : ℝ)
    (localErrors : ∀ x, S.r w x → |cellMean μ R h x - p| ≤ e) :
    |cellMean μ S h w - p| ≤ e := by
  obtain ⟨cover, disj⟩ := cell_decomposition R S (fun _ _ r => refines r) w
  have sum_blocks (g : Ω → ℝ) :
      ∑ x ∈ cell S w, g x = ∑ b ∈ blocks R S w, ∑ x ∈ b, g x := by
    conv_lhs => rw [← cover]
    exact sum_biUnion disj
  apply (mul_le_mul_iff_left₀ (cell_mass_pos μ S w)).mp
  calc
    |cellMean μ S h w - p| * mass μ (cell S w) =
        |∑ x ∈ cell S w, (h x - p) * μ.weight x| := by
      rw [centered_sum, abs_mul, abs_of_pos (cell_mass_pos μ S w)]
    _ ≤ ∑ b ∈ blocks R S w, |∑ x ∈ b, (h x - p) * μ.weight x| := by
      rw [sum_blocks]
      exact abs_sum_le_sum_abs _ _
    _ ≤ ∑ b ∈ blocks R S w, e * mass μ b := by
      apply sum_le_sum
      intro b hb
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hb
      rw [centered_sum, abs_mul, abs_of_pos (cell_mass_pos μ R x)]
      exact mul_le_mul_of_nonneg_right (localErrors x (mem_cell.mp hx)) (cell_mass_pos μ R x).le
    _ = e * mass μ (cell S w) := by
      rw [← mul_sum]
      exact congrArg (e * ·) (sum_blocks μ.weight).symm

/-- Expectation under a finite transport law. -/
def expectation (ρ : Probability Ω) (h : Ω → ℝ) : ℝ := ∑ x, h x * ρ.mass x

theorem expectation_conditionalLaw (μ : Prior Ω) (R : Setoid Ω) (w : Ω) (h : Ω → ℝ) :
    expectation (conditionalLaw μ R w) h = cellMean μ R h w := by
  simp only [expectation, conditionalLaw, mul_ite, mul_zero, ← mul_div_assoc,
    sum_ite_mem, univ_inter, ← sum_div, cellMean]

private theorem expectation_sub (ρ σ : Probability Ω) (h : Ω → ℝ) :
    expectation ρ h - expectation σ h = dualValue ρ σ h := by
  simp only [expectation, dualValue, mul_sub, sum_sub_distrib]

/-- The whole-space transport law associated with a positive prior. -/
def priorLaw (μ : Prior Ω) : Probability Ω := ⟨μ.weight, fun x => (μ.positive x).le, μ.normalized⟩

@[simp] theorem conditionalLaw_top (μ : Prior Ω) (w : Ω) :
    conditionalLaw μ ⊤ w = priorLaw μ := by
  have full : cell (⊤ : Setoid Ω) w = univ := by ext; simp [cell]
  have total : mass μ univ = 1 := μ.normalized
  ext x
  simp [conditionalLaw, priorLaw, full, total]

section Metric

variable [MetricSpace Ω]

/-- Applying the dual bound in both orientations bounds the absolute expectation gap. -/
theorem expectation_gap_le_wasserstein (ρ σ : Probability Ω) (h : Ω → ℝ)
    (hh : IsOneLipschitz h) : |expectation ρ h - expectation σ h| ≤ wasserstein1 ρ σ := by
  have upper (a b : Probability Ω) : expectation a h - expectation b h ≤ wasserstein1 a b := by
    rw [expectation_sub]
    exact (wasserstein1_isGreatest_dual a b).2 ⟨h, hh, rfl⟩
  have lower := upper σ ρ
  rw [wasserstein1_symm σ ρ] at lower
  exact abs_le.mpr ⟨by linarith, upper ρ σ⟩

/-- Common knowledge of the private error bounds gives the exact component transport bound.
The observed cell contains its base world, so the error hypotheses already imply
that both tolerances are nonnegative. -/
theorem common_component_report_gap_le_wasserstein (μ ν : Prior Ω) (P Q : Setoid Ω)
    (w : Ω) (h : Ω → ℝ) (hh : IsOneLipschitz h) (p q e₁ e₂ : ℝ)
    (reports : CommonKnowledge P Q (ReportsWithin μ ν P Q h p q e₁ e₂) w) :
    |p - q| ≤ e₁ + wasserstein1 (conditionalLaw μ (meet P Q) w)
      (conditionalLaw ν (meet P Q) w) + e₂ := by
  let S := meet P Q
  have hp := cellMean_error_le_of_refinement μ (S := S)
    (fun _ _ r => Relation.TransGen.single (Or.inl r)) h w p e₁ (fun x hx => (reports x hx).1)
  have hq := cellMean_error_le_of_refinement ν (S := S)
    (fun _ _ r => Relation.TransGen.single (Or.inr r)) h w q e₂ (fun x hx => (reports x hx).2)
  have middle := expectation_gap_le_wasserstein (conditionalLaw μ S w) (conditionalLaw ν S w) h hh
  rw [expectation_conditionalLaw, expectation_conditionalLaw] at middle
  rw [abs_sub_comm] at hp
  calc
    |p - q| ≤ |p - cellMean ν S h w| + |cellMean ν S h w - q| := abs_sub_le _ _ _
    _ ≤ (|p - cellMean μ S h w| + |cellMean μ S h w - cellMean ν S h w|) + e₂ :=
      add_le_add (abs_sub_le _ _ _) hq
    _ ≤ _ := add_le_add (add_le_add hp middle) le_rfl

/-- Under a shared prior, exact private expectations force the two public reports to agree. -/
theorem exact_agreement_of_common_prior (μ : Prior Ω) (P Q : Setoid Ω) (w : Ω)
    (h : Ω → ℝ) (hh : IsOneLipschitz h) (p q : ℝ)
    (reports : CommonKnowledge P Q (fun x => cellMean μ P h x = p ∧ cellMean μ Q h x = q) w) :
    p = q := by
  have bound := common_component_report_gap_le_wasserstein μ μ P Q w h hh p q 0 0
    (fun x hx => by obtain ⟨hp, hq⟩ := reports x hx; simp [ReportsWithin, hp, hq])
  exact sub_eq_zero.mp (by simpa [wasserstein1_self] using bound)

/-- A maximizing potential gives exact, commonly known reports attaining the primal distance. -/
theorem uninformative_reports_attain_wasserstein (μ ν : Prior Ω) :
    ∃ (h : Ω → ℝ) (p q : ℝ), IsOneLipschitz h ∧
      (∀ w, CommonKnowledge ⊤ ⊤ (ReportsWithin μ ν ⊤ ⊤ h p q 0 0) w) ∧
      |p - q| = wasserstein1 (priorLaw μ) (priorLaw ν) := by
  obtain ⟨h, hh, attained⟩ := kantorovich_rubinstein_strong_duality (priorLaw μ) (priorLaw ν)
  refine ⟨h, expectation (priorLaw μ) h, expectation (priorLaw ν) h, hh, ?_, ?_⟩
  · intro w x _
    simp [ReportsWithin, ← expectation_conditionalLaw, conditionalLaw_top]
  · rw [expectation_sub, attained, abs_of_nonneg (wasserstein1_nonneg _ _)]

/-- For any distinct priors, a uniform multiplier valid for exact uninformative reports
must be at least one. The sampled component is the entire space. -/
theorem one_le_uniform_coefficient (μ ν : Prior Ω) (hne : μ ≠ ν) (w : Ω) (k : ℝ)
    (bound : ∀ (h : Ω → ℝ) (p q : ℝ), IsOneLipschitz h →
      CommonKnowledge ⊤ ⊤ (ReportsWithin μ ν ⊤ ⊤ h p q 0 0) w →
      |p - q| ≤ k * wasserstein1 (conditionalLaw μ (meet ⊤ ⊤) w)
        (conditionalLaw ν (meet ⊤ ⊤) w)) : 1 ≤ k := by
  have hneLaw : priorLaw μ ≠ priorLaw ν := by
    intro eq
    have weights := congrArg Probability.mass eq
    cases μ
    cases ν
    exact hne (by cases weights; rfl)
  have pos := lt_of_le_of_ne (wasserstein1_nonneg (priorLaw μ) (priorLaw ν))
    (Ne.symm (fun eq => hneLaw ((wasserstein1_eq_zero_iff _ _).mp eq)))
  obtain ⟨h, p, q, hh, reports, attained⟩ := uninformative_reports_attain_wasserstein μ ν
  have hk := bound h p q hh (reports w)
  rw [attained, meet_eq_sup, sup_idem, conditionalLaw_top, conditionalLaw_top] at hk
  exact (mul_le_mul_iff_left₀ pos).mp (by simpa only [one_mul] using hk)

end Metric

/-- For an event, equip the worlds with the discrete unit metric. Its indicator is then
1-Lipschitz, so the zero-error bound recovers agreement of ordinary posterior probabilities. -/
theorem aumann_agreement_for_event (μ : Prior Ω) (P Q : Setoid Ω) (A : Finset Ω)
    (w : Ω) (p q : ℝ) (known : CommonKnowledge P Q (reports μ μ P Q A p q) w) : p = q := by
  let : MetricSpace Ω :=
    { dist x y := if x = y then 0 else 1
      dist_self x := by simp
      dist_comm x y := by simp [eq_comm]
      dist_triangle x y z := by
        by_cases x = y <;> by_cases x = z <;> by_cases y = z <;> simp_all
      eq_of_dist_eq_zero := by simp }
  let h (x : Ω) : ℝ := if x ∈ A then 1 else 0
  have hh : IsOneLipschitz h := by
    intro x y
    by_cases eq : x = y
    · simp [eq]
    · change |h x - h y| ≤ if x = y then 0 else 1
      by_cases hx : x ∈ A <;> by_cases hy : y ∈ A <;> simp [h, hx, hy, eq]
  have mean (R : Setoid Ω) (x : Ω) : cellMean μ R h x = posterior μ R A x := by
    simp only [cellMean, h, ite_mul, one_mul, zero_mul, sum_ite_mem, posterior, mass, inter_comm A]
  apply exact_agreement_of_common_prior μ P Q w h hh p q
  intro x hx
  rw [mean, mean]
  exact known x hx

end

end DDF.FrontierDiscovery.AumannWassersteinDisagreementBound

/- Audit the transitive dependencies of every theorem declared in this module. -/
open Lean in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for (name, info) in (← getEnv).constants.map₂ do
    if info.isTheorem then
      for dep in ← collectAxioms name do
        unless allowed.contains dep do
          throwError "{name} depends on {dep}"
