import DDF.FrontierDiscovery.AumannWassersteinDisagreementBound
import DDF.FrontierDiscovery.EmergentDownwardCausationInformationMeasure
import DDF.FrontierDiscovery.QuantumChannelRedressAndPetzRecovery
import DDF.Foundations.FrechetCouplingAndCommonShock
import DDF.UnifiedReality.CrossLayerSpine.CrossGeneratorCouplings
import DDF.UnifiedReality.CrossLayerSpine.CrossLayerConstraintDiscovery
import DDF.Meta.KernelHygieneAndVacuityAudit

/-!
# Tail-Risk Aumann Disagreement, Multivariate Copula Cliff, Fisher-Pigou-BROJA Emergence, and Operator KMS Petz Recovery

This module develops four cross-layer mathematical collisions over Mathlib and DDF,
completely self-contained under the standard Lean foundational axioms
`{propext, Classical.choice, Quot.sound}`:

1. **Cell-localized Aumann-Wasserstein, finite Talagrand `T_1`, and sharp `1 / ε`-amplified
   CVaR tail-risk divergence**:
   Upgrades `AumannWassersteinDisagreementBound` by relaxing global `1`-Lipschitzness to
   component-localized `L`-Lipschitzness on `A = cell (meet P Q) w`, allowing zero-mass worlds
   outside `A`, bounding `W_1` on `A` by `D * sqrt (KL / 2)` via maximal TV coupling plus
   finite Pinsker, establishing `|CVaR_ε(p, X) - CVaR_ε(q, X)| ≤ ε⁻¹ * W_1(p, q)` for every
   `1`-Lipschitz loss `X` and `0 < ε ≤ 1`, and exhibiting an explicit `Fin 2` attainment
   witness for every `0 < ε < 1` and `0 < δ ≤ ε`.
2. **Exact `d ≤ 2` vs. `d ≥ 3` safeguard copula phase transition (McNeil-Neslehova) and
   binary atomic Sklar tail-dependence blindness**:
   Formalizes multivariate `d`-copulas and hyperrectangle volumes on `[0, 1]^d`, proves the
   exact half-hypercube volume formula `1 - d / 2` for `W_d` (`-1 / 2 < 0` at `d = 3`), proves
   `IsMultivariateCopula d (frechetLowerFun d) ↔ d ≤ 2`, constructs the modular circular-shift
   `d`-copula attaining `W_d` pointwise, proves `not_exists_least_of_three_le` for all `d ≥ 3`,
   and constructs two distinct symmetric `2`-copulas (comonotonic `M_2` with upper tail
   dependence `1` vs. a half-split ordinal-sum copula with upper tail dependence `0`) inducing
   the exact same `2 x 2` Bernoulli diagonal table `(1 / 2, 0; 0, 1 / 2)` and joint CDF.
3. **Exact Fisher-Pigou-Myerson identity, Dobrushin SDPI contraction, and `Preserves`-free
   noisy BROJA-Blackwell causal emergence**:
   Proves the exact algebraic identity tying Pigou quadratic routing surplus and twice the
   two-bidder uniform-rival quadratic Myerson auction payment excess (`pay R i q = q^2 / 2`)
   to `(μ * (1 - μ))^2 * fisherInfo π μ` at every interior prior `μ ∈ (0, 1)`
   (instantiated at `μ = 1 / 2` and `BSC(1 / 4)` with `fisherInfo = 1`, Pigou surplus `1 / 16`,
   and auction excess `1 / 32`), proves Dobrushin ergodicity contraction of `channelTV` and
   `posteriorMovement` under arbitrary stochastic garblings `K`, proves finite-alphabet
   Blackwell sufficiency implies vanishing BROJA unique information `brojaUI = 0`, and
   exhibits a `4 → 2` noisy non-`Preserves` separation between strict macro emergence at
   `UI = 0` and strict `UI > 0` blocking exact lumpability.
4. **True non-commutative operator KMS Petz recovery**:
   Works directly on complex Hermitian positive-definite density matrices `Matrix (Fin n) (Fin n) ℂ`
   and completely positive trace-preserving (CPTP) Kraus channels `Φ`. Constructs the canonical
   principal positive-semidefinite operator KMS Petz recovery map `S * Φ†(T_inv * Y * T_inv) * S`
   as a bundled `KrausChannel`, proves witness uniqueness (`kmsRootWitness_unique`), exact
   reference-state recovery `petzOp (Φ σ) = σ`, trace preservation, positivity, complete
   positivity across all Kronecker extensions, density-matrix preservation, canonical spectral
   existence whenever both `σ` and `Φ(σ)` are `PosDef`, and an explicit non-commuting `2 x 2`
   partial-dephasing qubit separation witness (`ρ * σ ≠ σ * ρ`) distinguishing coherent operator
   Petz recovery from classical diagonal Bayes transpose.

## Apache-2.0 Attribution

Parts of Sections 1, 2, 3, and 4 adapt and port self-contained formalization ideas from
Google DeepMind's Apache-2.0 `formal-papers` library (Copyright 2026 Google LLC / The PaperLib
contributors, Licensed under the Apache License, Version 2.0):
- `PaperLib.Probability.Copula.Multivariate.FrechetLower` (`hyperrectVol_frechetLowerFun_half_one`,
  `isMultivariateCopula_frechetLowerFun_iff`, `modularShift`, `not_exists_least_of_three_le`)
- `PaperLib.Probability.Copula.GeneralSklar` (`ordinalSumTwo`, `bernoulliDiagCoupling_nonunique_sklar`)
- `PaperLib.Optimization.DistributionallyRobust.WassersteinTailRisk` (Rockafellar-Uryasev CVaR
  Wasserstein sensitivity structure)
- `PaperLib.InformationTheory.KullbackLeibler.BlackwellUniqueInfo` (finite-alphabet BROJA unique
  information and Blackwell sufficiency vanishing)
- `PaperLib.LinearAlgebra.QuantumInformation.PetzRecovery` (operator KMS Petz recovery map,
  exact reference-state recovery, and CPTP density-operator preservation)
-/

namespace DDF.UnifiedReality.HingesAndCalibration.TailRiskAumannDisagreementAndFisherPersuasion

open Finset MeasureTheory Filter Set Matrix
open scoped BigOperators Classical Topology ComplexOrder Matrix Kronecker
open DDF.Reality.TypedBridgeConstitution
open DDF.Reality.CanonicalPurposeTower (CanonicalNode)
open DDF.UnifiedReality.CrossLayerSpine.CrossLayerConstraintDiscovery
open DDF.Meta.KernelHygieneAndVacuityAudit

noncomputable section

/-! ## Section 1: Cell-Localized Aumann-Wasserstein, Talagrand `T_1`, and Sharp `1/ε` CVaR Divergence -/

section LocalizedAumannAndCVaR

open DDF.FrontierDiscovery.EpistemicLogicCommonKnowledgeAumannAgreement
open DDF.FrontierDiscovery.OptimalTransportKantorovichWassersteinDuality
open DDF.FrontierDiscovery.AumannWassersteinDisagreementBound
open DDF.FrontierDiscovery.QuantumChannelRedressAndPetzRecovery (kl tv finite_pinsker)
open DDF.Foundations.InformationAndCoding (IsProbabilityOn SupportIncluded)

variable {Ω : Type*} [Fintype Ω]

/-- Total probability mass of a finite event under a general `Probability Ω` (which permits
zero-mass worlds outside the observed component). -/
def probMass (ρ : Probability Ω) (s : Finset Ω) : ℝ :=
  ∑ x ∈ s, ρ.mass x

/-- Conditional expectation of a score `h` on the information cell `cell R w` under a general
`Probability Ω`. Intended domain: positive-mass cells `0 < probMass ρ (cell R w)`; as a total
real-valued function using Lean division, a null cell (`probMass ρ (cell R w) = 0`) defaults
to `0`. -/
def probCellMean (ρ : Probability Ω) (R : Setoid Ω) (h : Ω → ℝ) (w : Ω) : ℝ :=
  (∑ x ∈ cell R w, h x * ρ.mass x) / probMass ρ (cell R w)

/-- Conditional law on `cell R w` under a general `Probability Ω`, assigning zero mass outside
the cell. -/
def probCondLaw (ρ : Probability Ω) (R : Setoid Ω) (w : Ω)
    (hpos : 0 < probMass ρ (cell R w)) : Probability Ω where
  mass x := if x ∈ cell R w then ρ.mass x / probMass ρ (cell R w) else 0
  nonneg x := by
    split_ifs
    · exact div_nonneg (ρ.nonneg x) hpos.le
    · exact le_rfl
  total := by
    rw [sum_ite_mem, Finset.univ_inter, ← sum_div]
    exact div_self hpos.ne'

/-- Public tolerance bounds relative to private conditional expectations under general
(possibly zero-outside-component) probability laws `ρ` and `σ`. -/
def ProbReportsWithin (ρ σ : Probability Ω) (P Q : Setoid Ω) (h : Ω → ℝ)
    (p q e₁ e₂ : ℝ) (w : Ω) : Prop :=
  |probCellMean ρ P h w - p| ≤ e₁ ∧ |probCellMean σ Q h w - q| ≤ e₂

/-- A probability law `ρ` is supported inside a finite set `A`. -/
def SupportedOn (A : Finset Ω) (ρ : Probability Ω) : Prop :=
  ∀ x, x ∉ A → ρ.mass x = 0

lemma probCondLaw_supportedOn (ρ : Probability Ω) (R : Setoid Ω) (w : Ω)
    (hpos : 0 < probMass ρ (cell R w)) :
    SupportedOn (cell R w) (probCondLaw ρ R w hpos) := by
  intro x hx
  simp only [probCondLaw, hx, ite_false]

lemma expectation_probCondLaw (ρ : Probability Ω) (R : Setoid Ω) (w : Ω)
    (hpos : 0 < probMass ρ (cell R w)) (h : Ω → ℝ) :
    expectation (probCondLaw ρ R w hpos) h = probCellMean ρ R h w := by
  simp only [expectation, probCondLaw, mul_ite, mul_zero, ← mul_div_assoc,
    sum_ite_mem, Finset.univ_inter, ← sum_div, probCellMean]

lemma probMass_cell_pos_of_finer (ρ : Probability Ω) {R S : Setoid Ω}
    (refines : R ≤ S) (w : Ω) (hpos : 0 < probMass ρ (cell R w)) :
    0 < probMass ρ (cell S w) := by
  have hsub : cell R w ⊆ cell S w := fun x hx => mem_cell.mpr (refines (mem_cell.mp hx))
  exact hpos.trans_le (sum_le_sum_of_subset_of_nonneg hsub fun x _ _ => ρ.nonneg x)

private lemma prob_centered_sum (ρ : Probability Ω) (R : Setoid Ω) (h : Ω → ℝ) (p : ℝ) (w : Ω)
    (hpos : 0 < probMass ρ (cell R w)) :
    ∑ x ∈ cell R w, (h x - p) * ρ.mass x =
      (probCellMean ρ R h w - p) * probMass ρ (cell R w) := by
  rw [probCellMean, sub_mul, div_mul_cancel₀ _ hpos.ne']
  simp only [sub_mul, sum_sub_distrib, probMass, mul_sum]

/-- Refinement averaging for general probability laws requiring positive mass only on the
observed private cells inside `cell S w`. -/
theorem probCellMean_error_le_of_refinement (ρ : Probability Ω) {R S : Setoid Ω}
    (refines : R ≤ S) (h : Ω → ℝ) (w : Ω) (p e : ℝ)
    (hposR : ∀ x ∈ cell S w, 0 < probMass ρ (cell R x))
    (localErrors : ∀ x, S.r w x → |probCellMean ρ R h x - p| ≤ e) :
    |probCellMean ρ S h w - p| ≤ e := by
  have hposS : 0 < probMass ρ (cell S w) :=
    probMass_cell_pos_of_finer ρ refines w (hposR w (mem_cell.mpr (S.refl w)))
  obtain ⟨cover, disj⟩ := cell_decomposition R S (fun _ _ r => refines r) w
  have sum_blocks (g : Ω → ℝ) :
      ∑ x ∈ cell S w, g x = ∑ b ∈ blocks R S w, ∑ x ∈ b, g x := by
    conv_lhs => rw [← cover]
    exact sum_biUnion disj
  apply (mul_le_mul_iff_left₀ hposS).mp
  calc
    |probCellMean ρ S h w - p| * probMass ρ (cell S w) =
        |∑ x ∈ cell S w, (h x - p) * ρ.mass x| := by
      rw [prob_centered_sum ρ S h p w hposS, abs_mul, abs_of_pos hposS]
    _ ≤ ∑ b ∈ blocks R S w, |∑ x ∈ b, (h x - p) * ρ.mass x| := by
      rw [sum_blocks]
      exact abs_sum_le_sum_abs _ _
    _ ≤ ∑ b ∈ blocks R S w, e * probMass ρ b := by
      apply sum_le_sum
      intro b hb
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hb
      have hpx := hposR x hx
      rw [prob_centered_sum ρ R h p x hpx, abs_mul, abs_of_pos hpx]
      exact mul_le_mul_of_nonneg_right (localErrors x (mem_cell.mp hx)) hpx.le
    _ = e * probMass ρ (cell S w) := by
      rw [← mul_sum]
      exact congrArg (e * ·) (sum_blocks ρ.mass).symm

section LocalizedMetric

variable [MetricSpace Ω]

/-- `L`-Lipschitzness of a real-valued score restricted strictly to a finite cell `A`. -/
def IsLipschitzOn (A : Finset Ω) (L : ℝ) (f : Ω → ℝ) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, |f x - f y| ≤ L * dist x y

omit [MetricSpace Ω] in
private lemma coupling_zero_of_not_mem {A : Finset Ω} {ρ σ : Probability Ω} {γ : Ω → Ω → ℝ}
    (hγ : IsCoupling ρ σ γ) (hρ : SupportedOn A ρ) (hσ : SupportedOn A σ) {x y : Ω}
    (h : ¬ (x ∈ A ∧ y ∈ A)) : γ x y = 0 := by
  rcases not_and_or.mp h with hx | hy
  · have hle : γ x y ≤ ∑ j, γ x j := single_le_sum (fun j _ => hγ.nonneg x j) (Finset.mem_univ y)
    rw [hγ.row, hρ x hx] at hle
    exact le_antisymm hle (hγ.nonneg x y)
  · have hle : γ x y ≤ ∑ i, γ i y := single_le_sum (fun i _ => hγ.nonneg i y) (Finset.mem_univ x)
    rw [hγ.col, hσ y hy] at hle
    exact le_antisymm hle (hγ.nonneg x y)

/-- **Cell-localized Kantorovich bound**: if `ρ` and `σ` are supported on `A` and `f` is
`L`-Lipschitz on `A` (with arbitrary behavior outside `A`), then
`|E_ρ[f] - E_σ[f]| ≤ L * W_1(ρ, σ)`. -/
theorem expectation_gap_le_mul_wasserstein_localized {A : Finset Ω} {L : ℝ}
    {ρ σ : Probability Ω} (hρ : SupportedOn A ρ) (hσ : SupportedOn A σ)
    {f : Ω → ℝ} (hf : IsLipschitzOn A L f) :
    |expectation ρ f - expectation σ f| ≤ L * wasserstein1 ρ σ := by
  obtain ⟨γ, hγ, hcost⟩ := wasserstein1_attained ρ σ
  have hdiff : expectation ρ f - expectation σ f = ∑ x, ∑ y, (f x - f y) * γ x y := by
    have h1 : expectation ρ f - expectation σ f = dualValue ρ σ f := by
      simp only [expectation, dualValue, mul_sub, sum_sub_distrib]
    rw [h1, dualValue_eq_sum hγ]
  rw [hdiff, ← hcost, cost, mul_sum]
  calc
    |∑ x, ∑ y, (f x - f y) * γ x y|
        ≤ ∑ x, |∑ y, (f x - f y) * γ x y| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ x, ∑ y, |(f x - f y) * γ x y| :=
          sum_le_sum fun x _ => abs_sum_le_sum_abs _ _
    _ ≤ ∑ x, L * ∑ y, dist x y * γ x y := by
          refine sum_le_sum fun x _ => ?_
          rw [mul_sum]
          refine sum_le_sum fun y _ => ?_
          rw [abs_mul, abs_of_nonneg (hγ.nonneg x y)]
          by_cases hxy : x ∈ A ∧ y ∈ A
          · rw [← mul_assoc]
            exact mul_le_mul_of_nonneg_right (hf x hxy.1 y hxy.2) (hγ.nonneg x y)
          · rw [coupling_zero_of_not_mem hγ hρ hσ hxy, mul_zero, mul_zero, mul_zero]

/-- **Maximal TV coupling diameter bound**: for laws `ρ` and `σ` supported on `A` with diameter
at most `D` on `A`, `W_1(ρ, σ) ≤ D * TV(ρ, σ)`. -/
theorem wasserstein1_le_diam_mul_tv {A : Finset Ω} {D : ℝ}
    {ρ σ : Probability Ω} (hρ : SupportedOn A ρ) (hσ : SupportedOn A σ)
    (hdiam : ∀ x ∈ A, ∀ y ∈ A, dist x y ≤ D) :
    wasserstein1 ρ σ ≤ D * tv ρ.mass σ.mass := by
  let m : Ω → ℝ := fun x => min (ρ.mass x) (σ.mass x)
  let a : Ω → ℝ := fun x => ρ.mass x - m x
  let b : Ω → ℝ := fun x => σ.mass x - m x
  have ha_nn : ∀ x, 0 ≤ a x := fun x => sub_nonneg.mpr (min_le_left _ _)
  have hb_nn : ∀ x, 0 ≤ b x := fun x => sub_nonneg.mpr (min_le_right _ _)
  have hm_nn : ∀ x, 0 ≤ m x := fun x => le_min (ρ.nonneg x) (σ.nonneg x)
  have hsum_ab : ∑ x, (a x + b x) = ∑ x, |ρ.mass x - σ.mass x| := by
    refine sum_congr rfl fun x _ => ?_
    dsimp only [a, b, m]
    rcases le_total (ρ.mass x) (σ.mass x) with h | h
    · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]; ring
    · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]; ring
  have hsum_eq : ∑ x, a x = ∑ x, b x := by
    have h0 : ∑ x, (a x - b x) = 0 := by
      have hpt : ∀ x, a x - b x = ρ.mass x - σ.mass x := fun x => by dsimp only [a, b]; ring
      simp_rw [hpt, sum_sub_distrib, ρ.total, σ.total, sub_self]
    rw [sum_sub_distrib] at h0
    linarith
  have hsum_a : ∑ x, a x = tv ρ.mass σ.mass := by
    unfold tv
    rw [← hsum_ab, sum_add_distrib, ← hsum_eq]
    ring
  have hsum_b : ∑ x, b x = tv ρ.mass σ.mass := hsum_eq.symm.trans hsum_a
  have htv_nn : 0 ≤ tv ρ.mass σ.mass := by
    rw [← hsum_a]
    exact sum_nonneg fun x _ => ha_nn x
  rcases htv_nn.eq_or_lt with htv0 | htv_pos
  · have hsum_zero : ∑ x, |ρ.mass x - σ.mass x| = 0 := by
      unfold tv at htv0
      linarith
    have heq : ρ = σ := by
      apply Probability.ext
      funext x
      have hterm := (sum_eq_zero_iff_of_nonneg fun i _ => abs_nonneg _).mp hsum_zero x (Finset.mem_univ x)
      exact sub_eq_zero.mp (abs_eq_zero.mp hterm)
    rw [← htv0, heq, wasserstein1_self, mul_zero]
  · let t := tv ρ.mass σ.mass
    let γ : Ω → Ω → ℝ := fun x y => (if x = y then m x else 0) + a x * b y / t
    have hγ : IsCoupling ρ σ γ := by
      refine ⟨fun x y => ?_, fun x => ?_, fun y => ?_⟩
      · exact add_nonneg (ite_nonneg (hm_nn x) le_rfl)
          (div_nonneg (mul_nonneg (ha_nn x) (hb_nn y)) htv_pos.le)
      · simp only [γ, sum_add_distrib, sum_ite_eq, Finset.mem_univ, ite_true, ← sum_div, ← mul_sum,
          hsum_b]
        change m x + a x * t / t = ρ.mass x
        rw [mul_div_cancel_right₀ _ htv_pos.ne']
        dsimp only [a]; ring
      · simp only [γ, sum_add_distrib, sum_ite_eq', Finset.mem_univ, ite_true, ← sum_div, ← sum_mul,
          hsum_a]
        change m y + t * b y / t = σ.mass y
        rw [mul_div_cancel_left₀ _ htv_pos.ne']
        dsimp only [b]; ring
    have ha_out : ∀ x, x ∉ A → a x = 0 := fun x hx => by
      have h0 := hρ x hx
      have hm0 : m x = 0 := le_antisymm ((min_le_left _ _).trans_eq h0) (hm_nn x)
      simp [a, h0, hm0]
    have hb_out : ∀ y, y ∉ A → b y = 0 := fun y hy => by
      have h0 := hσ y hy
      have hm0 : m y = 0 := le_antisymm ((min_le_right _ _).trans_eq h0) (hm_nn y)
      simp [b, h0, hm0]
    refine (wasserstein1_le_cost hγ).trans ?_
    unfold cost
    calc
      ∑ x, ∑ y, dist x y * γ x y
          = ∑ x, ∑ y, dist x y * (a x * b y / t) := by
            refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
            dsimp only [γ]
            by_cases hxy : x = y
            · subst hxy; simp
            · simp [hxy]
      _ ≤ ∑ x, ∑ y, D * (a x * b y / t) := by
            refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
            by_cases hxy : x ∈ A ∧ y ∈ A
            · exact mul_le_mul_of_nonneg_right (hdiam x hxy.1 y hxy.2)
                (div_nonneg (mul_nonneg (ha_nn x) (hb_nn y)) htv_pos.le)
            · rcases not_and_or.mp hxy with hx | hy
              · simp [ha_out x hx]
              · simp [hb_out y hy]
      _ = D * t := by
            simp only [← mul_sum, ← sum_div, ← sum_mul, hsum_a, hsum_b]
            change D * (t * t / t) = D * t
            rw [mul_div_cancel_right₀ _ htv_pos.ne']

/-- **Finite Talagrand `T_1` inequality localized to `A`**:
For probability laws `ρ, σ` supported on `A` with diameter at most `D ≥ 0` on `A`, under the
support-inclusion hypothesis `SupportIncluded univ ρ.mass σ.mass` (excluding singular pairs
where the imported total real-valued `kl` defaults to zero),
`W_1(ρ, σ) ≤ D * sqrt (KL(ρ || σ) / 2)`. -/
theorem finite_talagrand_T1_localized {A : Finset Ω} {D : ℝ} (hD : 0 ≤ D)
    {ρ σ : Probability Ω} (hρ : SupportedOn A ρ) (hσ : SupportedOn A σ)
    (hdiam : ∀ x ∈ A, ∀ y ∈ A, dist x y ≤ D)
    (hsupp : SupportIncluded univ ρ.mass σ.mass) :
    wasserstein1 ρ σ ≤ D * Real.sqrt (kl ρ.mass σ.mass / 2) := by
  have hρ_prob : IsProbabilityOn univ ρ.mass := ⟨fun x _ => ρ.nonneg x, ρ.total⟩
  have hσ_prob : IsProbabilityOn univ σ.mass := ⟨fun x _ => σ.nonneg x, σ.total⟩
  have hpinsk := finite_pinsker hρ_prob hσ_prob hsupp
  have htv_le : tv ρ.mass σ.mass ≤ Real.sqrt (kl ρ.mass σ.mass / 2) :=
    Real.le_sqrt_of_sq_le (by linarith)
  exact (wasserstein1_le_diam_mul_tv hρ hσ hdiam).trans
    (mul_le_mul_of_nonneg_left htv_le hD)

/-- **Cell-Localized Aumann-Wasserstein + Finite Talagrand `T_1` Bound**:
On the observed common-knowledge component `A = cell (meet P Q) w`, assuming `L`-Lipschitzness
only on `A` (permitting zero-mass worlds outside `A`), strictly positive private-cell masses
`0 < probMass ρ (cell P x)` and `0 < probMass σ (cell Q x)` for every `x ∈ A`, and support
inclusion `SupportIncluded A ρ.mass σ.mass`, public report disagreement is bounded both by
`e₁ + L * W_1(ρ|_A, σ|_A) + e₂` and by `e₁ + L * D * sqrt (KL(ρ|_A || σ|_A) / 2) + e₂`. -/
theorem cell_localized_aumann_wasserstein_talagrand_bound
    (ρ σ : Probability Ω) (P Q : Setoid Ω) (w : Ω) (f : Ω → ℝ)
    (L D p q e₁ e₂ : ℝ) (hL : 0 ≤ L)
    (hLip : IsLipschitzOn (cell (meet P Q) w) L f)
    (hρP : ∀ x ∈ cell (meet P Q) w, 0 < probMass ρ (cell P x))
    (hσQ : ∀ x ∈ cell (meet P Q) w, 0 < probMass σ (cell Q x))
    (reports : CommonKnowledge P Q (ProbReportsWithin ρ σ P Q f p q e₁ e₂) w)
    (hdiam : ∀ x ∈ cell (meet P Q) w, ∀ y ∈ cell (meet P Q) w, dist x y ≤ D)
    (hsupp : SupportIncluded (cell (meet P Q) w) ρ.mass σ.mass) :
    let S := meet P Q
    let hρS := probMass_cell_pos_of_finer ρ (fun _ _ r => Relation.TransGen.single (Or.inl r)) w
      (hρP w (mem_cell.mpr (S.refl w)))
    let hσS := probMass_cell_pos_of_finer σ (fun _ _ r => Relation.TransGen.single (Or.inr r)) w
      (hσQ w (mem_cell.mpr (S.refl w)))
    let ρA := probCondLaw ρ S w hρS
    let σA := probCondLaw σ S w hσS
    |probCellMean ρ S f w - probCellMean σ S f w| ≤ L * wasserstein1 ρA σA ∧
    wasserstein1 ρA σA ≤ D * Real.sqrt (kl ρA.mass σA.mass / 2) ∧
    |p - q| ≤ e₁ + L * wasserstein1 ρA σA + e₂ ∧
    |p - q| ≤ e₁ + L * D * Real.sqrt (kl ρA.mass σA.mass / 2) + e₂ := by
  intro S hρS hσS ρA σA
  have hD : 0 ≤ D := by
    have hw := mem_cell.mpr (S.refl w)
    simpa [dist_self] using hdiam w hw w hw
  have hmid : |probCellMean ρ S f w - probCellMean σ S f w| ≤ L * wasserstein1 ρA σA := by
    rw [← expectation_probCondLaw ρ S w hρS f, ← expectation_probCondLaw σ S w hσS f]
    exact expectation_gap_le_mul_wasserstein_localized
      (probCondLaw_supportedOn ρ S w hρS) (probCondLaw_supportedOn σ S w hσS) hLip
  have hsuppA : SupportIncluded univ ρA.mass σA.mass := by
    intro x _ hx
    by_cases hxA : x ∈ cell S w
    · simp only [ρA, σA, probCondLaw, hxA, ite_true] at hx ⊢
      have hrx : 0 < ρ.mass x := (div_pos_iff_of_pos_right hρS).mp hx
      exact div_pos (hsupp x hxA hrx) hσS
    · simp only [ρA, probCondLaw, hxA, ite_false] at hx
      exact absurd hx (lt_irrefl 0)
  have htal : wasserstein1 ρA σA ≤ D * Real.sqrt (kl ρA.mass σA.mass / 2) :=
    finite_talagrand_T1_localized hD (probCondLaw_supportedOn ρ S w hρS)
      (probCondLaw_supportedOn σ S w hσS) hdiam hsuppA
  have hp := probCellMean_error_le_of_refinement ρ (S := S)
    (fun _ _ r => Relation.TransGen.single (Or.inl r)) f w p e₁ hρP (fun x hx => (reports x hx).1)
  have hq := probCellMean_error_le_of_refinement σ (S := S)
    (fun _ _ r => Relation.TransGen.single (Or.inr r)) f w q e₂ hσQ (fun x hx => (reports x hx).2)
  rw [abs_sub_comm] at hp
  have hgapW : |p - q| ≤ e₁ + L * wasserstein1 ρA σA + e₂ := calc
    |p - q| ≤ |p - probCellMean σ S f w| + |probCellMean σ S f w - q| := abs_sub_le _ _ _
    _ ≤ (|p - probCellMean ρ S f w| + |probCellMean ρ S f w - probCellMean σ S f w|) + e₂ :=
          add_le_add (abs_sub_le _ _ _) hq
    _ ≤ e₁ + L * wasserstein1 ρA σA + e₂ := add_le_add (add_le_add hp hmid) le_rfl
  have hgapKL : |p - q| ≤ e₁ + L * D * Real.sqrt (kl ρA.mass σA.mass / 2) + e₂ := by
    have hmul := mul_le_mul_of_nonneg_left htal hL
    linarith
  exact ⟨hmid, htal, hgapW, hgapKL⟩

/-- Concrete witness demonstrating that global `1`-Lipschitzness fails on a zero-mass world
outside the observed component `A = {0, 1}` with exact violation `|f 1 - f 2| = 999` at
distance `1` (`f 2 = 1000`), while `cell_localized_aumann_wasserstein_talagrand_bound` still
applies with sharp `L = 1` and diameter `D = 1` on `A`, yielding both the localized Wasserstein
and Talagrand KL disagreement bounds. -/
theorem localized_aumann_global_lipschitz_failure_witness :
    letI : MetricSpace (Fin 3) := lineMetric 3
    let P : Setoid (Fin 3) := Setoid.ker (fun i : Fin 3 => i = 2)
    let f : Fin 3 → ℝ := fun i => if i = 2 then 1000 else (i.val : ℝ)
    let ρ : Probability (Fin 3) := ⟨![1 / 2, 1 / 2, 0],
      fun i => by fin_cases i <;> norm_num, by simp [Fin.sum_univ_three]; norm_num⟩
    let σ : Probability (Fin 3) := ⟨![1 / 4, 3 / 4, 0],
      fun i => by fin_cases i <;> norm_num, by simp [Fin.sum_univ_three]; norm_num⟩
    ¬ IsOneLipschitz f ∧
    |f 1 - f 2| = 999 ∧ dist (1 : Fin 3) 2 = 1 ∧
    ρ.mass 2 = 0 ∧ σ.mass 2 = 0 ∧
    IsLipschitzOn (cell (meet P P) 0) 1 f ∧
    |probCellMean ρ (meet P P) f 0 - probCellMean σ (meet P P) f 0| ≤
      1 * wasserstein1 ρ σ ∧
    wasserstein1 ρ σ ≤ 1 * Real.sqrt (kl ρ.mass σ.mass / 2) ∧
    |probCellMean ρ (meet P P) f 0 - probCellMean σ (meet P P) f 0| ≤
      1 * Real.sqrt (kl ρ.mass σ.mass / 2) := by
  let : MetricSpace (Fin 3) := lineMetric 3
  let P : Setoid (Fin 3) := Setoid.ker (fun i : Fin 3 => i = 2)
  let f : Fin 3 → ℝ := fun i => if i = 2 then 1000 else (i.val : ℝ)
  let ρ : Probability (Fin 3) := ⟨![1 / 2, 1 / 2, 0],
    fun i => by fin_cases i <;> norm_num, by simp [Fin.sum_univ_three]; norm_num⟩
  let σ : Probability (Fin 3) := ⟨![1 / 4, 3 / 4, 0],
    fun i => by fin_cases i <;> norm_num, by simp [Fin.sum_univ_three]; norm_num⟩
  have hcell : cell (meet P P) 0 = {0, 1} := by
    ext i
    rw [mem_cell, meet_eq_sup, sup_idem]
    fin_cases i <;> simp [P]
  have hcellP : ∀ x ∈ cell (meet P P) 0, cell P x = {0, 1} := by
    intro x hx
    rw [hcell] at hx
    have hx' : x = 0 ∨ x = 1 := by simpa using hx
    rcases hx' with rfl | rfl <;> (ext i; rw [mem_cell]; fin_cases i <;> simp [P])
  have hnotLip : ¬ IsOneLipschitz f := by
    intro h
    have h12 := h 1 2
    change |f 1 - f 2| ≤ |(1 : ℝ) - 2| at h12
    norm_num [f] at h12
  have hviol : |f 1 - f 2| = 999 := by norm_num [f]
  have hdist12 : dist (1 : Fin 3) 2 = 1 := by
    change |(1 : ℝ) - 2| = 1
    norm_num
  have hlocLip : IsLipschitzOn (cell (meet P P) 0) 1 f := by
    intro x hx y hy
    rw [hcell] at hx hy
    have hx' : x = 0 ∨ x = 1 := by simpa using hx
    have hy' : y = 0 ∨ y = 1 := by simpa using hy
    rcases hx' with rfl | rfl <;> rcases hy' with rfl | rfl <;>
      change |f _ - f _| ≤ 1 * |(_ : ℝ) - _| <;> norm_num [f]
  have hdiam : ∀ x ∈ cell (meet P P) 0, ∀ y ∈ cell (meet P P) 0, dist x y ≤ 1 := by
    intro x hx y hy
    rw [hcell] at hx hy
    have hx' : x = 0 ∨ x = 1 := by simpa using hx
    have hy' : y = 0 ∨ y = 1 := by simpa using hy
    rcases hx' with rfl | rfl <;> rcases hy' with rfl | rfl <;>
      change |(_ : ℝ) - _| ≤ 1 <;> norm_num
  have hρP : ∀ x ∈ cell (meet P P) 0, 0 < probMass ρ (cell P x) := by
    intro x hx
    rw [probMass, hcellP x hx]
    norm_num [ρ]
  have hσP : ∀ x ∈ cell (meet P P) 0, 0 < probMass σ (cell P x) := by
    intro x hx
    rw [probMass, hcellP x hx]
    norm_num [σ]
  have hsupp : SupportIncluded (cell (meet P P) 0) ρ.mass σ.mass := by
    intro x hx _
    rw [hcell] at hx
    have hx' : x = 0 ∨ x = 1 := by simpa using hx
    rcases hx' with rfl | rfl <;> norm_num [σ]
  have hrep : CommonKnowledge P P
      (ProbReportsWithin ρ σ P P f (probCellMean ρ (meet P P) f 0)
        (probCellMean σ (meet P P) f 0) 0 0) 0 := by
    intro x hx
    have hxA : x ∈ cell (meet P P) 0 := mem_cell.mpr hx
    have hc : cell P x = cell (meet P P) 0 := (hcellP x hxA).trans hcell.symm
    simp only [ProbReportsWithin, probCellMean, probMass, hc, sub_self, abs_zero, le_rfl, and_self]
  have hbound := cell_localized_aumann_wasserstein_talagrand_bound ρ σ P P 0 f 1 1
    (probCellMean ρ (meet P P) f 0) (probCellMean σ (meet P P) f 0) 0 0
    zero_le_one hlocLip hρP hσP hrep hdiam hsupp
  dsimp only at hbound
  have hρ_mass : probMass ρ (cell (meet P P) 0) = 1 := by
    rw [probMass, hcell]; norm_num [ρ]
  have hσ_mass : probMass σ (cell (meet P P) 0) = 1 := by
    rw [probMass, hcell]; norm_num [σ]
  have hρA_eq : ∀ hpos, probCondLaw ρ (meet P P) 0 hpos = ρ := by
    intro hpos
    apply Probability.ext; funext i
    dsimp only [probCondLaw]
    rw [hρ_mass, div_one, hcell]
    fin_cases i <;> simp [ρ]
  have hσA_eq : ∀ hpos, probCondLaw σ (meet P P) 0 hpos = σ := by
    intro hpos
    apply Probability.ext; funext i
    dsimp only [probCondLaw]
    rw [hσ_mass, div_one, hcell]
    fin_cases i <;> simp [σ]
  rw [hρA_eq, hσA_eq] at hbound
  refine ⟨hnotLip, hviol, hdist12, rfl, rfl, hlocLip, hbound.1, hbound.2.1, ?_⟩
  linarith [hbound.2.2.2]

/-! ### Rockafellar-Uryasev CVaR and Sharp `1 / ε`-Amplified Wasserstein Sensitivity -/

/-- Rockafellar-Uryasev variational objective for upper-tail risk at tail fraction `ε`:
`t + ε⁻¹ * E_ρ[max (X - t) 0]`. -/
def ruObj (ρ : Probability Ω) (X : Ω → ℝ) (ε t : ℝ) : ℝ :=
  t + ε⁻¹ * expectation ρ (fun x => max (X x - t) 0)

/-- Finite-space Conditional Value-at-Risk
`CVaR_ε(ρ, X) := inf_{t ∈ ℝ} (t + ε⁻¹ * E_ρ[max (X - t) 0])`.
Intended domain: tail fractions `0 < ε ≤ 1`, where the Rockafellar-Uryasev objective is bounded
below by `expectation ρ X` (see `bddBelow_range_ruObj`). Outside this domain (for instance at
`ε = 0`, where `ε⁻¹ = 0` makes `ruObj ρ X 0 t = t` unbounded below), the real-valued `sInf`
defaults to `0`. -/
def cvar (ρ : Probability Ω) (X : Ω → ℝ) (ε : ℝ) : ℝ :=
  sInf (Set.range (ruObj ρ X ε))

omit [MetricSpace Ω] in
lemma expectation_le_ruObj (ρ : Probability Ω) (X : Ω → ℝ) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (t : ℝ) :
    expectation ρ X ≤ ruObj ρ X ε t := by
  have hinv : 1 ≤ ε⁻¹ := (one_le_inv₀ hε0).mpr hε1
  have hsum : expectation ρ X - t ≤ ε⁻¹ * expectation ρ (fun x => max (X x - t) 0) := by
    calc
      expectation ρ X - t
          = ∑ x, (X x - t) * ρ.mass x := by
            simp only [expectation, sub_mul, sum_sub_distrib, ← mul_sum, ρ.total, mul_one]
      _ ≤ ∑ x, max (X x - t) 0 * ρ.mass x :=
            sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (le_max_left _ _) (ρ.nonneg x)
      _ = 1 * expectation ρ (fun x => max (X x - t) 0) := (one_mul _).symm
      _ ≤ ε⁻¹ * expectation ρ (fun x => max (X x - t) 0) :=
            mul_le_mul_of_nonneg_right hinv
              (sum_nonneg fun x _ => mul_nonneg (le_max_right _ _) (ρ.nonneg x))
  unfold ruObj
  linarith

omit [MetricSpace Ω] in
lemma bddBelow_range_ruObj (ρ : Probability Ω) (X : Ω → ℝ) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    BddBelow (Set.range (ruObj ρ X ε)) :=
  ⟨expectation ρ X, by rintro _ ⟨t, rfl⟩; exact expectation_le_ruObj ρ X hε0 hε1 t⟩

omit [MetricSpace Ω] in
lemma cvar_le_ruObj (ρ : Probability Ω) (X : Ω → ℝ) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (t : ℝ) :
    cvar ρ X ε ≤ ruObj ρ X ε t :=
  csInf_le (bddBelow_range_ruObj ρ X hε0 hε1) ⟨t, rfl⟩

omit [MetricSpace Ω] in
lemma expectation_le_cvar (ρ : Probability Ω) (X : Ω → ℝ) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    expectation ρ X ≤ cvar ρ X ε :=
  le_csInf ⟨ruObj ρ X ε 0, 0, rfl⟩ (by rintro _ ⟨t, rfl⟩; exact expectation_le_ruObj ρ X hε0 hε1 t)

omit [Fintype Ω] in
lemma isOneLipschitz_hinge {X : Ω → ℝ} (hX : IsOneLipschitz X) (t : ℝ) :
    IsOneLipschitz (fun x => max (X x - t) 0) := by
  intro x y
  have h1 : |max (X x - t) 0 - max (X y - t) 0| ≤ |(X x - t) - (X y - t)| := by
    rcases le_total (X x - t) 0 with hx | hx <;> rcases le_total (X y - t) 0 with hy | hy
    · simp [max_eq_right hx, max_eq_right hy]
    · rw [max_eq_right hx, max_eq_left hy, zero_sub, abs_neg, abs_of_nonneg hy,
        abs_of_nonpos (by linarith)]
      linarith
    · rw [max_eq_left hx, max_eq_right hy, sub_zero, abs_of_nonneg hx,
        abs_of_nonneg (by linarith)]
      linarith
    · rw [max_eq_left hx, max_eq_left hy]
  rw [sub_sub_sub_cancel_right] at h1
  exact h1.trans (hX x y)

/-- **Sharp `1 / ε`-Amplified CVaR Tail-Risk Divergence Bound**:
For any `1`-Lipschitz loss `X` on a finite metric space and any tail level `0 < ε ≤ 1`,
`|CVaR_ε(ρ, X) - CVaR_ε(σ, X)| ≤ ε⁻¹ * W_1(ρ, σ)`. -/
theorem cvar_wasserstein_amplification_bound (ρ σ : Probability Ω) (X : Ω → ℝ)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hX : IsOneLipschitz X) :
    |cvar ρ X ε - cvar σ X ε| ≤ ε⁻¹ * wasserstein1 ρ σ := by
  have hhalf : ∀ p q : Probability Ω, cvar p X ε - cvar q X ε ≤ ε⁻¹ * wasserstein1 p q := by
    intro p q
    have hle : cvar p X ε - ε⁻¹ * wasserstein1 p q ≤ cvar q X ε := by
      refine le_csInf ⟨ruObj q X ε 0, 0, rfl⟩ ?_
      rintro _ ⟨t, rfl⟩
      have hgap := (abs_le.mp (expectation_gap_le_wasserstein p q _ (isOneLipschitz_hinge hX t))).2
      have hru : ruObj p X ε t ≤ ruObj q X ε t + ε⁻¹ * wasserstein1 p q := by
        unfold ruObj
        have hmul := mul_le_mul_of_nonneg_left hgap (inv_pos.mpr hε0).le
        linarith
      linarith [cvar_le_ruObj p X hε0 hε1 t]
    linarith
  have h1 := hhalf ρ σ
  have h2 := hhalf σ ρ
  rw [wasserstein1_symm σ ρ] at h2
  exact abs_le.mpr ⟨by linarith, h1⟩

/-- Bernoulli probability law on `Fin 2` placing mass `α` on state `1` and `1 - α` on state `0`. -/
def fin2Law (α : ℝ) (h0 : 0 ≤ α) (h1 : α ≤ 1) : Probability (Fin 2) where
  mass i := if i = 0 then 1 - α else α
  nonneg i := by
    fin_cases i
    · simpa using sub_nonneg.mpr h1
    · simpa using h0
  total := by
    simp [Fin.sum_univ_two]

/-- Unit-step `1`-Lipschitz loss on `Fin 2` (`0 ↦ 0`, `1 ↦ 1`). -/
def fin2Loss (i : Fin 2) : ℝ := if i = 0 then 0 else 1

lemma fin2Loss_isOneLipschitz :
    letI : MetricSpace (Fin 2) := lineMetric 2
    IsOneLipschitz fin2Loss := by
  let : MetricSpace (Fin 2) := lineMetric 2
  intro i j
  fin_cases i <;> fin_cases j <;>
    change |fin2Loss _ - fin2Loss _| ≤ |(_ : ℝ) - _| <;>
    norm_num [fin2Loss]

lemma expectation_fin2Law_loss {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1) :
    expectation (fin2Law α h0 h1) fin2Loss = α := by
  simp [expectation, fin2Law, fin2Loss, Fin.sum_univ_two]

lemma cvar_fin2Law_loss {α ε : ℝ} (h0 : 0 ≤ α) (hαε : α ≤ ε) (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    letI : MetricSpace (Fin 2) := lineMetric 2
    cvar (fin2Law α h0 (hαε.trans hε1)) fin2Loss ε = ε⁻¹ * α := by
  let : MetricSpace (Fin 2) := lineMetric 2
  let p := fin2Law α h0 (hαε.trans hε1)
  have h1 : α ≤ 1 := hαε.trans hε1
  have hinv_ge_one : 1 ≤ ε⁻¹ := (one_le_inv₀ hε0).mpr hε1
  have hinv_α_le_one : ε⁻¹ * α ≤ 1 := by
    rw [inv_mul_le_iff₀ hε0, mul_one]
    exact hαε
  have hat0 : ruObj p fin2Loss ε 0 = ε⁻¹ * α := by
    simp [ruObj, expectation, p, fin2Law, fin2Loss, Fin.sum_univ_two]
  refine le_antisymm ?_ ?_
  · rw [← hat0]
    exact cvar_le_ruObj p fin2Loss hε0 hε1 0
  · refine le_csInf ⟨ruObj p fin2Loss ε 0, 0, rfl⟩ ?_
    rintro _ ⟨t, rfl⟩
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    simp only [ruObj, expectation, fin2Law, fin2Loss, Fin.sum_univ_two,
      Fin.isValue, ite_true, h10, ite_false, zero_sub]
    rcases le_total t 0 with ht0 | ht0
    · rw [max_eq_left (by linarith : 0 ≤ -t), max_eq_left (by linarith : 0 ≤ 1 - t)]
      have hrew : t + ε⁻¹ * (-t * (1 - α) + (1 - t) * α) = ε⁻¹ * α + (1 - ε⁻¹) * t := by ring
      rw [hrew]
      nlinarith
    · rcases le_total t 1 with ht1 | ht1
      · rw [max_eq_right (by linarith : -t ≤ 0), max_eq_left (by linarith : 0 ≤ 1 - t)]
        have hrew : t + ε⁻¹ * (0 * (1 - α) + (1 - t) * α) = ε⁻¹ * α + (1 - ε⁻¹ * α) * t := by ring
        rw [hrew]
        nlinarith
      · rw [max_eq_right (by linarith : -t ≤ 0), max_eq_right (by linarith : 1 - t ≤ 0)]
        nlinarith

/-- **Sharp `Fin 2` Attainment Witness for `1 / ε`-Amplified CVaR Divergence**:
For EVERY `0 < ε < 1` and EVERY `0 < gap ≤ ε`, there exist laws `p, q` on `Fin 2` (with `lineMetric 2`)
and a `1`-Lipschitz loss `X` such that:
- mean disagreement is exactly `|E_p[X] - E_q[X]| = gap`,
- Wasserstein distance is exactly `W_1(p, q) = gap`,
- CVaR tail-risk divergence attains the exact upper bound `|CVaR_ε(p, X) - CVaR_ε(q, X)| = ε⁻¹ * W_1(p, q) = gap / ε`. -/
theorem cvar_fin2_amplification_attainment {ε gap : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hgap0 : 0 < gap) (hgapε : gap ≤ ε) :
    letI : MetricSpace (Fin 2) := lineMetric 2
    ∃ (p q : Probability (Fin 2)) (X : Fin 2 → ℝ),
      IsOneLipschitz X ∧
      |expectation p X - expectation q X| = gap ∧
      wasserstein1 p q = gap ∧
      |cvar p X ε - cvar q X ε| = ε⁻¹ * wasserstein1 p q ∧
      |cvar p X ε - cvar q X ε| = gap / ε := by
  let : MetricSpace (Fin 2) := lineMetric 2
  let p := fin2Law 0 le_rfl zero_le_one
  let q := fin2Law gap hgap0.le (hgapε.trans hε1.le)
  have hmean : |expectation p fin2Loss - expectation q fin2Loss| = gap := by
    rw [expectation_fin2Law_loss, expectation_fin2Law_loss, zero_sub, abs_neg, abs_of_pos hgap0]
  have hw1 : wasserstein1 p q = gap := by
    rw [wasserstein1_1d_cdf_exact]
    simp only [cdf, prefixMass, Fin.sum_univ_two, p, q, fin2Law]
    norm_num [abs_of_pos hgap0]
  have hupper : |cvar p fin2Loss ε - cvar q fin2Loss ε| ≤ ε⁻¹ * wasserstein1 p q :=
    cvar_wasserstein_amplification_bound p q fin2Loss hε0 hε1.le fin2Loss_isOneLipschitz
  have hcvar_p_le : cvar p fin2Loss ε ≤ 0 := by
    have hat0 : ruObj p fin2Loss ε 0 = 0 := by
      simp [ruObj, expectation, p, fin2Law, fin2Loss]
    exact hat0 ▸ cvar_le_ruObj p fin2Loss hε0 hε1.le 0
  have hcvar_q_ge : ε⁻¹ * gap ≤ cvar q fin2Loss ε := by
    have hinv_ge_one : 1 ≤ ε⁻¹ := (one_le_inv₀ hε0).mpr hε1.le
    have hinv_gap_le_one : ε⁻¹ * gap ≤ 1 := by
      rw [inv_mul_le_iff₀ hε0, mul_one]
      exact hgapε
    refine le_csInf ⟨ruObj q fin2Loss ε 0, 0, rfl⟩ ?_
    rintro _ ⟨t, rfl⟩
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    simp only [ruObj, expectation, q, fin2Law, fin2Loss, Fin.sum_univ_two,
      Fin.isValue, ite_true, h10, ite_false, zero_sub]
    rcases le_total t 0 with ht0 | ht0
    · rw [max_eq_left (by linarith : 0 ≤ -t), max_eq_left (by linarith : 0 ≤ 1 - t)]
      have hrew : t + ε⁻¹ * (-t * (1 - gap) + (1 - t) * gap) = ε⁻¹ * gap + (1 - ε⁻¹) * t := by ring
      rw [hrew]
      nlinarith
    · rcases le_total t 1 with ht1 | ht1
      · rw [max_eq_right (by linarith : -t ≤ 0), max_eq_left (by linarith : 0 ≤ 1 - t)]
        have hrew : t + ε⁻¹ * (0 * (1 - gap) + (1 - t) * gap) = ε⁻¹ * gap + (1 - ε⁻¹ * gap) * t := by ring
        rw [hrew]
        nlinarith
      · rw [max_eq_right (by linarith : -t ≤ 0), max_eq_right (by linarith : 1 - t ≤ 0)]
        nlinarith
  have hlower : ε⁻¹ * wasserstein1 p q ≤ |cvar p fin2Loss ε - cvar q fin2Loss ε| := by
    rw [hw1]
    calc
      ε⁻¹ * gap ≤ cvar q fin2Loss ε - cvar p fin2Loss ε := by linarith
      _ = -(cvar p fin2Loss ε - cvar q fin2Loss ε) := by ring
      _ ≤ |cvar p fin2Loss ε - cvar q fin2Loss ε| := neg_le_abs _
  have hattain : |cvar p fin2Loss ε - cvar q fin2Loss ε| = ε⁻¹ * wasserstein1 p q :=
    le_antisymm hupper hlower
  refine ⟨p, q, fin2Loss, fin2Loss_isOneLipschitz, hmean, hw1, hattain, ?_⟩
  rw [hattain, hw1, div_eq_inv_mul]

end LocalizedMetric

end LocalizedAumannAndCVaR

/-! ## Section 2: Exact `d ≤ 2` vs. `d ≥ 3` Copula Phase Transition & Binary Sklar Blindness -/

section MultivariateCopulaCliffAndSklarBlindness

open DDF.Foundations.FrechetCouplingAndCommonShock (JointTable2x2)

/-- The `S`-indexed vertex of the axis-aligned box `[a, b] ⊆ [0, 1]^d`. -/
def boxVertex {d : ℕ} (a b : Fin d → unitInterval) (S : Finset (Fin d)) : Fin d → unitInterval :=
  fun i => if i ∈ S then a i else b i

@[simp] lemma boxVertex_apply {d : ℕ} (a b : Fin d → unitInterval) (S : Finset (Fin d)) (i : Fin d) :
    boxVertex a b S i = if i ∈ S then a i else b i := rfl

@[simp] lemma boxVertex_empty {d : ℕ} (a b : Fin d → unitInterval) : boxVertex a b ∅ = b := by
  ext i; simp

/-- The `d`-dimensional inclusion-exclusion `C`-volume of `[a, b] ⊆ [0, 1]^d`. -/
def hyperrectVol {d : ℕ} (C : (Fin d → unitInterval) → ℝ) (a b : Fin d → unitInterval) : ℝ :=
  ∑ S : Finset (Fin d), (-1 : ℝ) ^ S.card * C (boxVertex a b S)

/-- Predicate asserting that `C : (Fin d → unitInterval) → ℝ` is a multivariate `d`-copula:
grounded, normalized at the top corner (`C (fun _ => 1) = 1`, ruling out degenerate `d = 0`
total-mass scaling), uniform one-dimensional marginals, and `d`-increasing
(`0 ≤ hyperrectVol C a b`). -/
def IsMultivariateCopula (d : ℕ) (C : (Fin d → unitInterval) → ℝ) : Prop :=
  (∀ u : Fin d → unitInterval, (∃ i : Fin d, u i = 0) → C u = 0) ∧
  (C (fun _ => 1) = 1) ∧
  (∀ (i : Fin d) (t : unitInterval), C (Function.update 1 i t) = t) ∧
  (∀ ⦃a b : Fin d → unitInterval⦄, a ≤ b → 0 ≤ hyperrectVol C a b)

/-- A bundled multivariate `d`-copula on `[0, 1]^d`. -/
structure MultivariateCopula (d : ℕ) where
  toFun : (Fin d → unitInterval) → ℝ
  grounded' : ∀ u : Fin d → unitInterval, (∃ i : Fin d, u i = 0) → toFun u = 0
  unit_val : toFun (fun _ => 1) = 1
  uniform_margin' : ∀ (i : Fin d) (t : unitInterval), toFun (Function.update 1 i t) = t
  hyperrectVol_nonneg' : ∀ ⦃a b : Fin d → unitInterval⦄, a ≤ b → 0 ≤ hyperrectVol toFun a b

instance {d : ℕ} : CoeFun (MultivariateCopula d) (fun _ => (Fin d → unitInterval) → ℝ) :=
  ⟨MultivariateCopula.toFun⟩

@[ext] lemma MultivariateCopula.ext {d : ℕ} {C₁ C₂ : MultivariateCopula d}
    (h : ∀ u, C₁ u = C₂ u) : C₁ = C₂ := by
  cases C₁; cases C₂; congr; ext u; exact h u

lemma MultivariateCopula.isMultivariateCopula {d : ℕ} (C : MultivariateCopula d) :
    IsMultivariateCopula d C :=
  ⟨C.grounded', C.unit_val, C.uniform_margin', C.hyperrectVol_nonneg'⟩

instance {d : ℕ} : PartialOrder (MultivariateCopula d) where
  le C₁ C₂ := ∀ u, C₁ u ≤ C₂ u
  le_refl _ _ := le_rfl
  le_trans _ _ _ h₁₂ h₂₃ u := (h₁₂ u).trans (h₂₃ u)
  le_antisymm _ _ h₁₂ h₂₁ := MultivariateCopula.ext fun u => le_antisymm (h₁₂ u) (h₂₁ u)

/-- The multivariate Frechet-Hoeffding lower-bound function
`W_d(u) = max ((∑ i, u i) - (d - 1)) 0`. -/
def frechetLowerFun (d : ℕ) (u : Fin d → unitInterval) : ℝ :=
  max ((∑ i : Fin d, (u i : ℝ)) - ((d : ℝ) - 1)) 0

private def halfUnit : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩

private lemma frechetLowerFun_boxVertex_half_one {d : ℕ} (S : Finset (Fin d)) :
    frechetLowerFun d (boxVertex (fun _ => halfUnit) 1 S) =
      max (1 - (S.card : ℝ) / 2) 0 := by
  unfold frechetLowerFun
  congr 1
  let v := boxVertex (fun _ : Fin d => halfUnit) 1 S
  have hsplit := (Finset.sum_sdiff (s₁ := S) (s₂ := Finset.univ) (Finset.subset_univ S)
    (f := fun i : Fin d => (v i : ℝ))).symm
  have hs1 : (∑ i ∈ Finset.univ \ S, (v i : ℝ)) = ((Finset.univ \ S).card : ℝ) := by
    have hc : (∑ i ∈ Finset.univ \ S, (v i : ℝ)) = ∑ _i ∈ Finset.univ \ S, (1 : ℝ) :=
      Finset.sum_congr rfl fun i hi => by rw [Finset.mem_sdiff] at hi; simp [v, hi.2]
    rw [hc]; simp
  have hs2 : (∑ i ∈ S, (v i : ℝ)) = (S.card : ℝ) * (1 / 2) := by
    have hc : (∑ i ∈ S, (v i : ℝ)) = ∑ _i ∈ S, (1 / 2 : ℝ) :=
      Finset.sum_congr rfl fun i hi => by simp [v, hi, halfUnit]
    rw [hc, Finset.sum_const, nsmul_eq_mul]
  have hle : S.card ≤ d := by simpa using Finset.card_le_univ S
  rw [hsplit, hs1, hs2, Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ,
    Fintype.card_fin, Nat.cast_sub hle]
  ring

/-- **Exact half-hypercube volume formula for `W_d`**: for every `d : ℕ`, the `W_d`-volume of
`[1 / 2, 1]^d` equals `1 - d / 2` (hence `-1 / 2 < 0` at `d = 3`). -/
theorem hyperrectVol_frechetLowerFun_half_one (d : ℕ) :
    hyperrectVol (frechetLowerFun d) (fun _ => ⟨1 / 2, by norm_num, by norm_num⟩) 1 =
      1 - (d : ℝ) / 2 := by
  unfold hyperrectVol
  have hterm (S : Finset (Fin d)) :
      (-1 : ℝ) ^ S.card * frechetLowerFun d (boxVertex (fun _ => halfUnit) 1 S) =
        if S = ∅ then 1 else if S.card = 1 then -(1 / 2) else 0 := by
    rw [frechetLowerFun_boxVertex_half_one]
    rcases eq_or_ne S ∅ with rfl | hne
    · simp
    · simp only [hne, ↓reduceIte]
      rcases eq_or_ne S.card 1 with hc1 | hc1
      · simp only [hc1, ↓reduceIte]; norm_num
      · simp only [hc1, ↓reduceIte]
        have hpos := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hne)
        have hle : (2 : ℝ) ≤ S.card := by exact_mod_cast (show 2 ≤ S.card by omega)
        rw [max_eq_right (by linarith), mul_zero]
  change ∑ S : Finset (Fin d), (-1 : ℝ) ^ S.card *
    frechetLowerFun d (boxVertex (fun _ => halfUnit) 1 S) = _
  simp_rw [hterm]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (∅ : Finset (Fin d)))]
  simp only [↓reduceIte]
  have herase : ∑ S ∈ Finset.univ.erase (∅ : Finset (Fin d)),
      (if S = ∅ then (1 : ℝ) else if S.card = 1 then -(1 / 2) else 0) =
      ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin d) => S.card = 1), (-(1 / 2 : ℝ)) := by
    rw [Finset.sum_filter]
    have h0 : (if (∅ : Finset (Fin d)).card = 1 then -(1 / 2 : ℝ) else 0) = 0 := by simp
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (∅ : Finset (Fin d))), h0, zero_add]
    exact Finset.sum_congr rfl fun S hS => by simp [Finset.ne_of_mem_erase hS]
  have hcard1 : (Finset.univ.filter (fun S : Finset (Fin d) => S.card = 1)).card = d := by
    have heq : Finset.univ.filter (fun S : Finset (Fin d) => S.card = 1) =
        (Finset.univ : Finset (Fin d)).powersetCard 1 := by ext S; simp [Finset.mem_powersetCard]
    rw [heq, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, Nat.choose_one_right]
  rw [herase, Finset.sum_const, hcard1, nsmul_eq_mul]
  ring

theorem hyperrectVol_frechetLowerFun_three :
    hyperrectVol (frechetLowerFun 3) (fun _ => ⟨1 / 2, by norm_num, by norm_num⟩) 1 = -(1 / 2) ∧
    hyperrectVol (frechetLowerFun 3) (fun _ => ⟨1 / 2, by norm_num, by norm_num⟩) 1 < 0 := by
  rw [hyperrectVol_frechetLowerFun_half_one 3]
  norm_num

private lemma frechetLowerFun_grounded {d : ℕ} (u : Fin d → unitInterval)
    (h : ∃ i : Fin d, u i = 0) : frechetLowerFun d u = 0 := by
  rcases h with ⟨i, hi⟩
  unfold frechetLowerFun
  rw [max_eq_right_iff]
  have hd1 : 1 ≤ d := Nat.pos_of_ne_zero fun hz => by subst hz; exact Fin.elim0 i
  have herase : ∑ j ∈ Finset.univ.erase i, (u j : ℝ) ≤ (d : ℝ) - 1 := by
    refine (Finset.sum_le_sum fun j _ => unitInterval.le_one (u j)).trans_eq ?_
    rw [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_erase_of_mem (Finset.mem_univ i),
      Finset.card_univ, Fintype.card_fin, Nat.cast_sub hd1, Nat.cast_one]
  have hsum := Finset.sum_erase_add Finset.univ (fun j => (u j : ℝ)) (Finset.mem_univ i)
  rw [hi, Set.Icc.coe_zero, add_zero] at hsum
  linarith

private lemma frechetLowerFun_uniform_margin {d : ℕ} (i : Fin d) (t : unitInterval) :
    frechetLowerFun d (Function.update 1 i t) = t := by
  unfold frechetLowerFun
  have hd1 : 1 ≤ d := Nat.pos_of_ne_zero fun hz => by subst hz; exact Fin.elim0 i
  have hsum : (∑ j : Fin d, ((Function.update (1 : Fin d → unitInterval) i t j :
      unitInterval) : ℝ)) = ((d : ℝ) - 1) + t := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i), Function.update_self]
    congr 1
    have hc : (∑ j ∈ Finset.univ.erase i,
        ((Function.update (1 : Fin d → unitInterval) i t j : unitInterval) : ℝ)) =
        ∑ _j ∈ Finset.univ.erase i, (1 : ℝ) :=
      Finset.sum_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]; rfl
    rw [hc, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_erase_of_mem (Finset.mem_univ i),
      Finset.card_univ, Fintype.card_fin, Nat.cast_sub hd1, Nat.cast_one]
  rw [hsum, add_sub_cancel_left, max_eq_left (unitInterval.nonneg t)]

private lemma hyperrectVol_two_eq (C : (Fin 2 → unitInterval) → ℝ) (a b : Fin 2 → unitInterval) :
    hyperrectVol C a b =
      C ![b 0, b 1] - C ![a 0, b 1] - C ![b 0, a 1] + C ![a 0, a 1] := by
  have huniv : (Finset.univ : Finset (Finset (Fin 2))) =
      {∅, {0}, {1}, {0, 1}} := by decide
  unfold hyperrectVol
  rw [huniv]
  have hv0 : boxVertex a b ∅ = ![b 0, b 1] := by ext i; fin_cases i <;> simp
  have hv1 : boxVertex a b {0} = ![a 0, b 1] := by ext i; fin_cases i <;> simp
  have hv2 : boxVertex a b {1} = ![b 0, a 1] := by ext i; fin_cases i <;> simp
  have hv3 : boxVertex a b {0, 1} = ![a 0, a 1] := by ext i; fin_cases i <;> simp
  have hne1 : (∅ : Finset (Fin 2)) ≠ {0} := by decide
  have hne2 : (∅ : Finset (Fin 2)) ≠ {1} := by decide
  have hne3 : (∅ : Finset (Fin 2)) ≠ {0, 1} := by decide
  have hne4 : ({0} : Finset (Fin 2)) ≠ {1} := by decide
  have hne5 : ({0} : Finset (Fin 2)) ≠ {0, 1} := by decide
  have hne6 : ({1} : Finset (Fin 2)) ≠ {0, 1} := by decide
  simp only [hne1, hne2, hne3, hne4, hne5, hne6, or_self, not_false_eq_true,
    Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    hv0, hv1, hv2, hv3]
  have hc0 : (∅ : Finset (Fin 2)).card = 0 := by decide
  have hc1 : ({0} : Finset (Fin 2)).card = 1 := by decide
  have hc2 : ({1} : Finset (Fin 2)).card = 1 := by decide
  have hc3 : ({0, 1} : Finset (Fin 2)).card = 2 := by decide
  rw [hc0, hc1, hc2, hc3]
  ring

private lemma frechetLowerFun_unit_val (d : ℕ) :
    frechetLowerFun d (fun _ => 1) = 1 := by
  unfold frechetLowerFun
  simp only [Set.Icc.coe_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one]
  norm_num

/-- **McNeil-Neslehova Dimension Phase Transition**: for every `d ≥ 1` (`[NeZero d]`),
the multivariate Frechet-Hoeffding lower bound `W_d` is a valid `d`-copula if and only if
`d ≤ 2`. -/
theorem isMultivariateCopula_frechetLowerFun_iff (d : ℕ) [NeZero d] :
    IsMultivariateCopula d (frechetLowerFun d) ↔ d ≤ 2 := by
  refine ⟨fun hC => ?_, fun hd2 => ?_⟩
  · by_contra hgt
    have hab : (fun _ : Fin d => (⟨1 / 2, by norm_num, by norm_num⟩ : unitInterval)) ≤ 1 :=
      fun _ => by change (1 / 2 : ℝ) ≤ 1; norm_num
    have hnn := hC.2.2.2 hab
    rw [hyperrectVol_frechetLowerFun_half_one d] at hnn
    have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast (show 3 ≤ d by omega)
    linarith
  · have hd1 : 1 ≤ d := NeZero.one_le
    interval_cases d
    · refine ⟨frechetLowerFun_grounded, frechetLowerFun_unit_val 1,
        frechetLowerFun_uniform_margin, fun a b hab => ?_⟩
      have huniv : (Finset.univ : Finset (Finset (Fin 1))) = {∅, {0}} := by
        ext S
        simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
        by_cases h0 : (0 : Fin 1) ∈ S
        · right; ext i; fin_cases i; simp [h0]
        · left; ext i; fin_cases i; simp [h0]
      unfold hyperrectVol
      rw [huniv, Finset.sum_insert (by simp [Finset.empty_ne_singleton]), Finset.sum_singleton,
        Finset.card_empty, Finset.card_singleton]
      simp only [pow_zero, one_mul, pow_one, neg_mul, frechetLowerFun, Fin.sum_univ_one,
        Nat.cast_one, sub_self, sub_zero, boxVertex_apply, Finset.notMem_empty, ↓reduceIte,
        Finset.mem_singleton, max_eq_left (unitInterval.nonneg _)]
      have h0 : (a 0 : ℝ) ≤ b 0 := hab 0
      linarith
    · refine ⟨frechetLowerFun_grounded, frechetLowerFun_unit_val 2,
        frechetLowerFun_uniform_margin, fun a b hab => ?_⟩
      rw [hyperrectVol_two_eq]
      simp only [frechetLowerFun, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Nat.cast_ofNat]
      have ha0 : (a 0 : ℝ) ≤ b 0 := hab 0
      have ha1 : (a 1 : ℝ) ≤ b 1 := hab 1
      rcases le_total ((a 0 : ℝ) + a 1 - (2 - 1)) 0 with hD | hD
      · rw [max_eq_right hD]
        rcases le_total ((a 0 : ℝ) + b 1 - (2 - 1)) 0 with hB | hB <;>
          rcases le_total ((b 0 : ℝ) + a 1 - (2 - 1)) 0 with hC | hC
        · rw [max_eq_right hB, max_eq_right hC]
          linarith [le_max_right ((b 0 : ℝ) + b 1 - (2 - 1)) 0]
        · rw [max_eq_right hB, max_eq_left hC, max_eq_left (by linarith)]
          linarith
        · rw [max_eq_left hB, max_eq_right hC, max_eq_left (by linarith)]
          linarith
        · rw [max_eq_left hB, max_eq_left hC, max_eq_left (by linarith)]
          linarith
      · rw [max_eq_left hD, max_eq_left (by linarith), max_eq_left (by linarith),
          max_eq_left (by linarith)]
        linarith

/-! ### Self-Contained Lower Envelope & Modular Circular-Shift `d`-Copula -/

private lemma hyperrectVol_of_sublevel_ind {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsFiniteMeasure μ] {d : ℕ} (Y : Fin d → α → ℝ) (hY : ∀ i, Measurable (Y i))
    {a b : Fin d → unitInterval} (hab : a ≤ b) (I : Finset (Fin d)) :
    ∑ S ∈ I.powerset, (-1 : ℝ) ^ S.card *
        μ.real {ω : α | ∀ i : Fin d, Y i ω ≤ boxVertex a b S i} =
      μ.real {ω : α | (∀ i ∈ I, (a i : ℝ) < Y i ω ∧ Y i ω ≤ b i) ∧
        (∀ i ∉ I, Y i ω ≤ b i)} := by
  induction I using Finset.induction_on generalizing b with
  | empty =>
    simp only [Finset.powerset_empty, Finset.sum_singleton, Finset.card_empty, pow_zero, one_mul,
      boxVertex_empty, Finset.notMem_empty, IsEmpty.forall_iff, implies_true, true_and,
      not_false_eq_true, forall_const]
  | insert k I hk ih =>
    have hdisj : Disjoint I.powerset (I.powerset.image (insert k)) := by
      rw [Finset.disjoint_left]
      intro S hS1 hS2
      rw [Finset.mem_powerset] at hS1
      rcases Finset.mem_image.mp hS2 with ⟨T, _, rfl⟩
      exact hk (hS1 (Finset.mem_insert_self k T))
    have hpow : (insert k I).powerset = I.powerset ∪ I.powerset.image (insert k) :=
      Finset.powerset_insert I k
    rw [hpow, Finset.sum_union hdisj, Finset.sum_image]
    swap
    · intro S₁ hS₁ S₂ hS₂ hEq
      have h1 : k ∉ S₁ := fun h => hk (Finset.mem_powerset.mp hS₁ h)
      have h2 : k ∉ S₂ := fun h => hk (Finset.mem_powerset.mp hS₂ h)
      have := congrArg (fun U => Finset.erase U k) hEq
      simpa [Finset.erase_insert h1, Finset.erase_insert h2] using this
    let b' : Fin d → unitInterval := Function.update b k (a k)
    have hab' : a ≤ b' := fun i => by
      dsimp only [b']
      by_cases hik : i = k
      · subst hik; simp
      · simp [hik, hab i]
    have hterm2 : ∑ S ∈ I.powerset, (-1 : ℝ) ^ (insert k S).card *
        μ.real {ω : α | ∀ i : Fin d, Y i ω ≤ boxVertex a b (insert k S) i} =
        -(∑ S ∈ I.powerset, (-1 : ℝ) ^ S.card *
          μ.real {ω : α | ∀ i : Fin d, Y i ω ≤ boxVertex a b' S i}) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun S hS => ?_
      have hkS : k ∉ S := fun h => hk (Finset.mem_powerset.mp hS h)
      have hcard : (insert k S).card = S.card + 1 := Finset.card_insert_of_notMem hkS
      have hbv : boxVertex a b (insert k S) = boxVertex a b' S := by
        ext i
        dsimp only [boxVertex, b']
        by_cases hik : i = k
        · subst hik; simp [hkS]
        · simp [hik]
      rw [hcard, pow_succ, hbv]
      ring
    rw [hterm2, ih hab, ih hab']
    let E1 : Set α := {ω : α | (∀ i ∈ I, (a i : ℝ) < Y i ω ∧ Y i ω ≤ b i) ∧
      (∀ i ∉ I, Y i ω ≤ b i)}
    let E2 : Set α := {ω : α | (∀ i ∈ I, (a i : ℝ) < Y i ω ∧ Y i ω ≤ b' i) ∧
      (∀ i ∉ I, Y i ω ≤ b' i)}
    have hsub : E2 ⊆ E1 := by
      intro ω ⟨h1, h2⟩
      refine ⟨fun i hi => ?_, fun i hi => ?_⟩
      · have hik : i ≠ k := fun he => hk (he ▸ hi)
        simpa [b', hik] using h1 i hi
      · by_cases hik : i = k
        · subst hik
          have hle := h2 i hi
          simp only [b', Function.update_self] at hle
          exact hle.trans (Subtype.coe_le_coe.mpr (hab i))
        · simpa [b', hik] using h2 i hi
    have hE2_meas : MeasurableSet E2 := by
      have heq : E2 = (⋂ i ∈ I, {ω | (a i : ℝ) < Y i ω} ∩ {ω | Y i ω ≤ b' i}) ∩
          (⋂ i ∈ (Finset.univ \ I), {ω | Y i ω ≤ b' i}) := by
        ext ω
        simp only [E2, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Finset.mem_sdiff,
          Finset.mem_univ, true_and]
      rw [heq]
      refine (MeasurableSet.biInter (Finset.countable_toSet I) fun i _ =>
        (measurableSet_lt measurable_const (hY i)).inter
          (measurableSet_le (hY i) measurable_const)).inter ?_
      exact MeasurableSet.biInter (Finset.countable_toSet _) fun i _ =>
        measurableSet_le (hY i) measurable_const
    have hsdiff : E1 \ E2 = {ω : α | (∀ i ∈ insert k I, (a i : ℝ) < Y i ω ∧ Y i ω ≤ b i) ∧
        (∀ i ∉ insert k I, Y i ω ≤ b i)} := by
      ext ω
      simp only [Set.mem_sdiff, E1, E2, Set.mem_ofPred_eq, Finset.mem_insert, not_or]
      constructor
      · rintro ⟨⟨hI, hnotI⟩, hnot2⟩
        have hka : (a k : ℝ) < Y k ω := by
          by_contra hle
          push Not at hle
          apply hnot2
          refine ⟨fun i hi => ?_, fun i hi => ?_⟩
          · have hik : i ≠ k := fun he => hk (he ▸ hi)
            simpa [b', hik] using hI i hi
          · by_cases hik : i = k
            · subst hik; simpa [b'] using hle
            · simpa [b', hik] using hnotI i hi
        refine ⟨fun i hi => ?_, fun i hi => hnotI i hi.2⟩
        rcases hi with hik | hi
        · rw [hik]; exact ⟨hka, hnotI k hk⟩
        · exact hI i hi
      · rintro ⟨hins, hnotins⟩
        refine ⟨⟨fun i hi => hins i (Or.inr hi), fun i hi => ?_⟩, fun h2 => ?_⟩
        · by_cases hik : i = k
          · subst hik; exact (hins i (Or.inl rfl)).2
          · exact hnotins i ⟨hik, hi⟩
        · have hkle := h2.2 k hk
          simp only [b', Function.update_self] at hkle
          exact (hins k (Or.inl rfl)).1.not_ge hkle
    rw [← sub_eq_add_neg, ← measureReal_sdiff hsub hE2_meas, hsdiff]

private lemma hyperrectVol_measureReal_sublevel {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsFiniteMeasure μ] {d : ℕ} (Y : Fin d → α → ℝ) (hY : ∀ i, Measurable (Y i))
    {a b : Fin d → unitInterval} (hab : a ≤ b) :
    hyperrectVol (fun u : Fin d → unitInterval => μ.real {ω : α | ∀ i : Fin d, Y i ω ≤ u i}) a b =
      μ.real {ω : α | ∀ i : Fin d, (a i : ℝ) < Y i ω ∧ Y i ω ≤ b i} := by
  have h := hyperrectVol_of_sublevel_ind μ Y hY hab Finset.univ
  simp only [Finset.powerset_univ, Finset.mem_univ, forall_const, not_true_eq_false,
    IsEmpty.forall_iff, implies_true, and_true] at h
  exact h

private lemma MultivariateCopula.nonneg {d : ℕ} (C : MultivariateCopula d) (u : Fin d → unitInterval) :
    0 ≤ C u := by
  have hle : (0 : Fin d → unitInterval) ≤ u := fun i => unitInterval.nonneg (u i)
  have hvol := C.hyperrectVol_nonneg' hle
  have hEq : hyperrectVol C 0 u = C u := by
    unfold hyperrectVol
    rw [Finset.sum_eq_single (∅ : Finset (Fin d))]
    · simp
    · intro S _ hSne
      obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hSne
      have hz : C (boxVertex 0 u S) = 0 := C.grounded' _ ⟨i, by simp [hi]⟩
      rw [hz, mul_zero]
    · simp
  rwa [hEq] at hvol

private lemma MultivariateCopula.increment_le {d : ℕ} (C : MultivariateCopula d)
    (u : Fin d → unitInterval) (i : Fin d) :
    C (Function.update u i 1) - C u ≤ 1 - (u i : ℝ) := by
  let Δ : (Fin d → unitInterval) → ℝ := fun v => C (Function.update v i 1) - C v
  have hstep : ∀ (v : Fin d → unitInterval) (j : Fin d), j ≠ i →
      Δ v ≤ Δ (Function.update v j 1) := by
    intro v j hji
    let a : Fin d → unitInterval := fun l => if l = i then v i else if l = j then v j else 0
    let b : Fin d → unitInterval := fun l => if l = i then 1 else if l = j then 1 else v l
    have hab : a ≤ b := fun l => by
      dsimp only [a, b]
      split_ifs
      · exact unitInterval.le_one _
      · exact unitInterval.le_one _
      · exact unitInterval.nonneg _
    have hvol := C.hyperrectVol_nonneg' hab
    have hkeep : ∀ S : Finset (Fin d), ¬ S ⊆ {i, j} →
        (-1 : ℝ) ^ S.card * C (boxVertex a b S) = 0 := by
      intro S hnot
      rw [Finset.not_subset] at hnot
      rcases hnot with ⟨l, hlS, hlnot⟩
      have hli : l ≠ i := fun h => hlnot (by simp [h])
      have hlj : l ≠ j := fun h => hlnot (by simp [h])
      have hz : C (boxVertex a b S) = 0 := C.grounded' _ ⟨l, by simp [a, hlS, hli, hlj]⟩
      rw [hz, mul_zero]
    have hsum : hyperrectVol C a b =
        ∑ S ∈ ({i, j} : Finset (Fin d)).powerset, (-1 : ℝ) ^ S.card * C (boxVertex a b S) := by
      unfold hyperrectVol
      symm
      exact Finset.sum_subset (Finset.subset_univ _) fun S _ hS =>
        hkeep S (by simpa [Finset.mem_powerset] using hS)
    have hpow : ({i, j} : Finset (Fin d)).powerset = {∅, {i}, {j}, {i, j}} := by
      ext S
      simp only [Finset.mem_powerset, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hS
        by_cases hi : i ∈ S <;> by_cases hj : j ∈ S
        · right; right; right; ext x; exact ⟨fun hx => hS hx, fun hx => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl <;> assumption⟩
        · right; left; ext x; exact ⟨fun hx => by
            have := hS hx; simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
            exact this.resolve_right fun h => hj (h ▸ hx), fun hx => by
            rw [Finset.mem_singleton.mp hx]; exact hi⟩
        · right; right; left; ext x; exact ⟨fun hx => by
            have := hS hx; simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
            exact this.resolve_left fun h => hi (h ▸ hx), fun hx => by
            rw [Finset.mem_singleton.mp hx]; exact hj⟩
        · left; ext x; exact ⟨fun hx => by
            have := hS hx; simp only [Finset.mem_insert, Finset.mem_singleton] at this
            rcases this with rfl | rfl <;> contradiction,
            fun hx => (Finset.notMem_empty x hx).elim⟩
      · rintro (rfl | rfl | rfl | rfl) <;> simp
    rw [hpow] at hsum
    have hij : i ≠ j := hji.symm
    have hne1 : (∅ : Finset (Fin d)) ∉
        ({({i} : Finset (Fin d)), ({j} : Finset (Fin d)), ({i, j} : Finset (Fin d))} :
          Finset (Finset (Fin d))) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨(Finset.singleton_ne_empty i).symm, (Finset.singleton_ne_empty j).symm,
        (Finset.insert_ne_empty i {j}).symm⟩
    have hne2 : ({i} : Finset (Fin d)) ∉
        ({({j} : Finset (Fin d)), ({i, j} : Finset (Fin d))} : Finset (Finset (Fin d))) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      refine ⟨fun h => hij (Finset.singleton_injective h), fun h => hij ?_⟩
      have hjmem : j ∈ ({i} : Finset (Fin d)) := h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self j)
      exact (Finset.mem_singleton.mp hjmem).symm
    have hne3 : ({j} : Finset (Fin d)) ∉
        ({({i, j} : Finset (Fin d))} : Finset (Finset (Fin d))) := by
      simp only [Finset.mem_singleton]
      intro h
      have himem : i ∈ ({j} : Finset (Fin d)) := h ▸ Finset.mem_insert_self i {j}
      exact hij (Finset.mem_singleton.mp himem)
    rw [Finset.sum_insert hne1, Finset.sum_insert hne2, Finset.sum_insert hne3,
      Finset.sum_singleton] at hsum
    have hv0 : boxVertex a b ∅ = Function.update (Function.update v j 1) i 1 := by
      ext l; dsimp only [boxVertex, a, b]
      by_cases hli : l = i
      · subst hli; simp
      · by_cases hlj : l = j
        · subst hlj; simp [hli]
        · simp [hli, hlj]
    have hvi : boxVertex a b {i} = Function.update v j 1 := by
      ext l; dsimp only [boxVertex, a, b]
      by_cases hli : l = i
      · subst hli; simp [hij]
      · by_cases hlj : l = j
        · subst hlj; simp [hji]
        · simp [hli, hlj]
    have hvj : boxVertex a b {j} = Function.update v i 1 := by
      ext l; dsimp only [boxVertex, a, b]
      by_cases hli : l = i
      · subst hli; simp [hij]
      · by_cases hlj : l = j
        · subst hlj; simp [hji]
        · simp [hli, hlj]
    have hvij : boxVertex a b {i, j} = v := by
      ext l; dsimp only [boxVertex, a, b]
      by_cases hli : l = i
      · subst hli; simp
      · by_cases hlj : l = j
        · subst hlj; simp [hji]
        · simp [hli, hlj]
    have hcij : ({i, j} : Finset (Fin d)).card = 2 := Finset.card_pair hij
    rw [hv0, hvi, hvj, hvij, Finset.card_empty, Finset.card_singleton, Finset.card_singleton,
      hcij] at hsum
    dsimp only [Δ]
    linarith
  have hraise : ∀ (S : Finset (Fin d)), i ∉ S →
      Δ u ≤ Δ (fun l => if l ∈ S then 1 else u l) := by
    intro S
    induction S using Finset.induction_on with
    | empty => intro _; simp
    | insert j S hjS ih =>
      intro hiin
      have hji : j ≠ i := fun h => hiin (h ▸ Finset.mem_insert_self j S)
      have hiS : i ∉ S := fun h => hiin (Finset.mem_insert_of_mem h)
      have heq : (fun l => if l ∈ insert j S then (1 : unitInterval) else u l) =
          Function.update (fun l => if l ∈ S then 1 else u l) j 1 := by
        ext l
        by_cases hlj : l = j
        · subst hlj; simp
        · simp [hlj]
      rw [heq]
      exact (ih hiS).trans (hstep _ j hji)
  have htop := hraise (Finset.univ.erase i) (Finset.notMem_erase i _)
  have htop_eq : (fun l => if l ∈ Finset.univ.erase i then (1 : unitInterval) else u l) =
      Function.update (1 : Fin d → unitInterval) i (u i) := by
    ext l
    by_cases hli : l = i
    · subst hli; simp
    · simp [hli]
  rw [htop_eq] at htop
  have hval : Δ (Function.update (1 : Fin d → unitInterval) i (u i)) = 1 - (u i : ℝ) := by
    dsimp only [Δ]
    have hupd : Function.update (Function.update (1 : Fin d → unitInterval) i (u i)) i 1 =
        Function.update (1 : Fin d → unitInterval) i 1 := by
      ext l; by_cases hli : l = i <;> simp [hli]
    rw [hupd, C.uniform_margin' i 1, C.uniform_margin' i (u i)]
    rfl
  exact htop.trans_eq hval

private lemma MultivariateCopula.frechetLowerFun_le {d : ℕ} [NeZero d]
    (C : MultivariateCopula d) (u : Fin d → unitInterval) :
    frechetLowerFun d u ≤ C u := by
  unfold frechetLowerFun
  refine max_le ?_ (C.nonneg u)
  let raise (k : ℕ) : Fin d → unitInterval := fun j => if j.val < k then 1 else u j
  have hstep (k : ℕ) (hk : k < d) :
      C (raise (k + 1)) - C (raise k) ≤ 1 - (u ⟨k, hk⟩ : ℝ) := by
    have h1 : raise (k + 1) = Function.update (raise k) ⟨k, hk⟩ 1 := by
      ext j
      dsimp only [raise]
      by_cases hjk : j = ⟨k, hk⟩
      · subst hjk; simp
      · have hval : j.val ≠ k := fun h => hjk (Fin.ext h)
        simp [hjk, show j.val < k + 1 ↔ j.val < k by omega]
    have h2 : raise k ⟨k, hk⟩ = u ⟨k, hk⟩ := by simp [raise]
    rw [h1]
    simpa [h2] using C.increment_le (raise k) ⟨k, hk⟩
  have htele : C (raise d) - C (raise 0) ≤ ∑ j : Fin d, (1 - (u j : ℝ)) := by
    have hsum_range : C (raise d) - C (raise 0) =
        ∑ k ∈ Finset.range d, (C (raise (k + 1)) - C (raise k)) :=
      (Finset.sum_range_sub (fun k => C (raise k)) d).symm
    rw [hsum_range, ← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_le_sum fun j _ => hstep j.val j.isLt
  have h0 : raise 0 = u := by ext j; simp [raise]
  have hd : raise d = 1 := by ext j; simp [raise, j.isLt]
  have hC1 : C 1 = 1 := by
    let i₀ : Fin d := ⟨0, NeZero.pos d⟩
    simpa [Function.update_eq_self i₀ (1 : Fin d → unitInterval)] using C.uniform_margin' i₀ 1
  rw [h0, hd, hC1, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one] at htele
  linarith

private lemma measureReal_fract_sub_ge (s : ℝ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    (volume.restrict (Set.Ico (0 : ℝ) 1)).real {t : ℝ | r ≤ Int.fract (t - s)} = 1 - r := by
  let α := Int.fract s
  have hα0 : 0 ≤ α := Int.fract_nonneg s
  have hα1 : α < 1 := Int.fract_lt_one s
  have hfract (t : ℝ) (ht : t ∈ Set.Ico (0 : ℝ) 1) :
      Int.fract (t - s) = if t < α then t - α + 1 else t - α := by
    rw [show t - s = (t - α) - (⌊s⌋ : ℝ) by dsimp only [α, Int.fract]; ring, Int.fract_sub_intCast]
    split_ifs with hlt
    · rw [← Int.fract_add_one (t - α), Int.fract_eq_self.mpr ⟨by linarith [ht.1], by linarith⟩]
    · exact Int.fract_eq_self.mpr ⟨by linarith, by linarith [ht.2]⟩
  have hmeas : MeasurableSet {t : ℝ | r ≤ Int.fract (t - s)} :=
    measurableSet_le measurable_const (measurable_fract.comp (measurable_id.sub_const s))
  rw [measureReal_restrict_apply hmeas]
  rcases le_or_gt (α + r) 1 with hsum | hsum
  · have hset : {t : ℝ | r ≤ Int.fract (t - s)} ∩ Set.Ico (0 : ℝ) 1 =
        Set.Ico 0 α ∪ Set.Ico (α + r) 1 := by
      ext t; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Ico, Set.mem_union]
      refine ⟨fun ⟨hr_le, ht0, ht1⟩ => ?_, fun h => ?_⟩
      · rw [hfract t ⟨ht0, ht1⟩] at hr_le
        split_ifs at hr_le with hlt
        · exact Or.inl ⟨ht0, hlt⟩
        · exact Or.inr ⟨by linarith, ht1⟩
      · rcases h with ⟨ht0, hlt⟩ | ⟨hge, ht1⟩
        · refine ⟨?_, ht0, hlt.trans hα1⟩
          rw [hfract t ⟨ht0, hlt.trans hα1⟩, ite_eq_left_iff.mpr fun h => (h hlt).elim]; linarith
        · refine ⟨?_, by linarith, ht1⟩
          rw [hfract t ⟨by linarith, ht1⟩, ite_eq_right_iff.mpr fun _ => by linarith]; linarith
    have hdisj : Disjoint (Set.Ico 0 α) (Set.Ico (α + r) 1) :=
      Set.disjoint_left.mpr fun _ h1 h2 => by linarith [h1.2, h2.1]
    rw [hset, measureReal_union hdisj measurableSet_Ico measure_Ico_lt_top.ne measure_Ico_lt_top.ne,
      Real.volume_real_Ico_of_le hα0, Real.volume_real_Ico_of_le hsum]; ring
  · have hset : {t : ℝ | r ≤ Int.fract (t - s)} ∩ Set.Ico (0 : ℝ) 1 = Set.Ico (α + r - 1) α := by
      ext t; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Ico]
      refine ⟨fun ⟨hr_le, ht0, ht1⟩ => ?_, fun ⟨hge, hlt⟩ => ?_⟩
      · rw [hfract t ⟨ht0, ht1⟩] at hr_le
        split_ifs at hr_le with hlt
        · exact ⟨by linarith, hlt⟩
        · exfalso; linarith
      · refine ⟨?_, by linarith, hlt.trans hα1⟩
        rw [hfract t ⟨by linarith, hlt.trans hα1⟩, ite_eq_left_iff.mpr fun h => (h hlt).elim]
        linarith
    rw [hset, Real.volume_real_Ico_of_le (by linarith)]; ring

/-- Partial circular shift prefix `s_k(uStar) = ∑_{j < k} (1 - uStar_j)`. -/
def shiftPrefix {d : ℕ} (uStar : Fin d → unitInterval) (k : ℕ) : ℝ :=
  ∑ j ∈ Finset.range k, (if hj : j < d then 1 - (uStar ⟨j, hj⟩ : ℝ) else 0)

/-- The modular circular-shift `d`-copula attaining `W_d(uStar)` at any prescribed anchor point
`uStar : Fin d → unitInterval`. -/
def modularShiftCopula {d : ℕ} (uStar : Fin d → unitInterval) : MultivariateCopula d where
  toFun u := (volume.restrict (Set.Ico (0 : ℝ) 1)).real
    {t : ℝ | ∀ i : Fin d, 1 - Int.fract (t - shiftPrefix uStar i.val) ≤ u i}
  grounded' := fun u ⟨i, hi⟩ => by
    have hempty : {t : ℝ | ∀ j : Fin d, 1 - Int.fract (t - shiftPrefix uStar j.val) ≤ u j} = ∅ := by
      ext t; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro ht; have hti := ht i; rw [hi, Set.Icc.coe_zero] at hti
      linarith [Int.fract_lt_one (t - shiftPrefix uStar i.val)]
    rw [hempty, measureReal_empty]
  unit_val := by
    have huniv : {t : ℝ | ∀ j : Fin d,
        1 - Int.fract (t - shiftPrefix uStar j.val) ≤ ((1 : unitInterval) : ℝ)} = Set.univ := by
      ext t; simp only [Set.mem_ofPred_eq, Set.Icc.coe_one, Set.mem_univ, iff_true]
      intro j
      linarith [Int.fract_nonneg (t - shiftPrefix uStar j.val)]
    rw [huniv, measureReal_restrict_apply MeasurableSet.univ, Set.univ_inter,
      Real.volume_real_Ico_of_le zero_le_one]
    norm_num
  uniform_margin' i s := by
    have heq : {t : ℝ | ∀ j : Fin d,
        1 - Int.fract (t - shiftPrefix uStar j.val) ≤
          ((Function.update (1 : Fin d → unitInterval) i s j : unitInterval) : ℝ)} =
        {t : ℝ | 1 - (s : ℝ) ≤ Int.fract (t - shiftPrefix uStar i.val)} := by
      ext t; simp only [Set.mem_ofPred_eq]
      refine ⟨fun h => by have hi := h i; simp only [Function.update_self] at hi; linarith,
        fun h j => ?_⟩
      rcases eq_or_ne j i with rfl | hji
      · simp only [Function.update_self]; linarith
      · simp only [Function.update_of_ne hji, Pi.one_apply, Set.Icc.coe_one]
        linarith [Int.fract_nonneg (t - shiftPrefix uStar j.val)]
    rw [heq, measureReal_fract_sub_ge (shiftPrefix uStar i.val) (unitInterval.one_sub_nonneg s)
      (by linarith [unitInterval.nonneg s])]; ring
  hyperrectVol_nonneg' a b hab := by
    let μ : Measure ℝ := volume.restrict (Set.Ico (0 : ℝ) 1)
    have : IsFiniteMeasure μ := ⟨by simp [μ]⟩
    have hmeas (i : Fin d) : Measurable (fun t : ℝ => 1 - Int.fract (t - shiftPrefix uStar i.val)) :=
      measurable_const.sub (measurable_fract.comp (measurable_id.sub_const _))
    rw [hyperrectVol_measureReal_sublevel μ _ hmeas hab]
    exact measureReal_nonneg

private lemma exists_interval_of_prefix_sum (n : ℕ) (g : ℕ → ℝ) (t : ℝ)
    (ht0 : 0 ≤ t) (hlt : t < ∑ j ∈ Finset.range n, g j) :
    ∃ k < n, ∑ j ∈ Finset.range k, g j ≤ t ∧ t < ∑ j ∈ Finset.range (k + 1), g j := by
  induction n with
  | zero => simp at hlt; linarith
  | succ n ih =>
    rw [Finset.sum_range_succ] at hlt
    by_cases hlt' : t < ∑ j ∈ Finset.range n, g j
    · obtain ⟨k, hkn, hlo, hhi⟩ := ih hlt'
      exact ⟨k, Nat.lt_succ_of_lt hkn, hlo, hhi⟩
    · exact ⟨n, Nat.lt_succ_self n, not_lt.mp hlt', by rwa [Finset.sum_range_succ]⟩

/-- Exact pointwise attainment `modularShiftCopula uStar uStar = W_d(uStar)`. -/
theorem modularShiftCopula_self {d : ℕ} (uStar : Fin d → unitInterval) :
    modularShiftCopula uStar uStar = frechetLowerFun d uStar := by
  let g : ℕ → ℝ := fun j => if hj : j < d then 1 - (uStar ⟨j, hj⟩ : ℝ) else 0
  have hg_nonneg (j : ℕ) : 0 ≤ g j := by
    dsimp only [g]; split_ifs with hj
    · exact unitInterval.one_sub_nonneg _
    · exact le_rfl
  have hnot_mem {t : ℝ} (ht0 : 0 ≤ t) (hlt : t < ∑ j ∈ Finset.range d, g j)
      (h_all : ∀ i : Fin d, 1 - Int.fract (t - shiftPrefix uStar i.val) ≤ uStar i) : False := by
    obtain ⟨k, hkd, htk_lo, htk_hi⟩ := exists_interval_of_prefix_sum d g t ht0 hlt
    rw [Finset.sum_range_succ] at htk_hi
    let i : Fin d := ⟨k, hkd⟩
    have hgk : g k = 1 - (uStar i : ℝ) := by simp [g, hkd, i]
    have hsk : (∑ j ∈ Finset.range k, g j) = shiftPrefix uStar i.val := rfl
    rw [hsk] at htk_lo
    rw [hsk, hgk] at htk_hi
    have hi := h_all i
    rw [Int.fract_eq_self.mpr ⟨by linarith, by linarith [unitInterval.nonneg (uStar i)]⟩] at hi
    linarith
  have hmeas_ev : MeasurableSet
      {t : ℝ | ∀ i : Fin d, 1 - Int.fract (t - shiftPrefix uStar i.val) ≤ uStar i} := by
    have heq : {t : ℝ | ∀ i : Fin d, 1 - Int.fract (t - shiftPrefix uStar i.val) ≤ uStar i} =
        ⋂ i : Fin d, {t : ℝ | 1 - (uStar i : ℝ) ≤ Int.fract (t - shiftPrefix uStar i.val)} := by
      ext t; simp only [Set.mem_ofPred_eq, Set.mem_iInter]
      exact forall_congr' fun _ => ⟨fun h => by linarith, fun h => by linarith⟩
    rw [heq]; exact MeasurableSet.iInter fun _ =>
      measurableSet_le measurable_const (measurable_fract.comp (measurable_id.sub_const _))
  change (volume.restrict (Set.Ico (0 : ℝ) 1)).real _ = _
  rw [measureReal_restrict_apply hmeas_ev, frechetLowerFun]
  have hS_eq : ∑ j ∈ Finset.range d, g j = ∑ i : Fin d, (1 - (uStar i : ℝ)) := by
    rw [← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun i _ => by simp [g, i.isLt]
  have hsum_ident : (∑ i : Fin d, (uStar i : ℝ)) - ((d : ℝ) - 1) =
      1 - ∑ j ∈ Finset.range d, g j := by
    rw [hS_eq, Finset.sum_sub_distrib]; simp; ring
  rw [hsum_ident]
  rcases le_or_gt 1 (∑ j ∈ Finset.range d, g j) with hge1 | hlt1
  · have hempty :
        {t : ℝ | ∀ i : Fin d, 1 - Int.fract (t - shiftPrefix uStar i.val) ≤ uStar i} ∩
          Set.Ico (0 : ℝ) 1 = ∅ := by
      ext t; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Ico,
        Set.mem_empty_iff_false, iff_false, not_and]
      exact fun h_all ht0 ht1 => hnot_mem ht0 (ht1.trans_le hge1) h_all
    rw [hempty, measureReal_empty, max_eq_right (by linarith)]
  · have htail :
        {t : ℝ | ∀ i : Fin d, 1 - Int.fract (t - shiftPrefix uStar i.val) ≤ uStar i} ∩
          Set.Ico (0 : ℝ) 1 = Set.Ico (∑ j ∈ Finset.range d, g j) 1 := by
      ext t; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Ico]
      refine ⟨fun ⟨h_all, ht0, ht1⟩ => ⟨by_contra fun h => hnot_mem ht0 (not_le.mp h) h_all, ht1⟩,
        fun ⟨hge, ht1⟩ => ?_⟩
      have ht0 : 0 ≤ t := (Finset.sum_nonneg fun j _ => hg_nonneg j).trans hge
      refine ⟨fun i => ?_, ht0, ht1⟩
      have hle := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.range_mono (Nat.succ_le_of_lt i.isLt)) fun j _ _ => hg_nonneg j
      rw [Finset.sum_range_succ, show g i.val = 1 - (uStar i : ℝ) by simp [g, i.isLt]] at hle
      have hsi_nonneg : 0 ≤ shiftPrefix uStar i.val :=
        Finset.sum_nonneg fun j _ => hg_nonneg j
      have hts_ge : 1 - (uStar i : ℝ) ≤ t - shiftPrefix uStar i.val := by
        change _ ≤ t - ∑ j ∈ Finset.range i.val, g j; linarith
      rw [Int.fract_eq_self.mpr ⟨(unitInterval.one_sub_nonneg (uStar i)).trans hts_ge, by linarith⟩]
      linarith
    rw [htail, Real.volume_real_Ico_of_le hlt1.le, max_eq_left (by linarith)]

/-- **No Universal Worst-Case Safeguard Copula for `d ≥ 3`**: for every `d ≥ 3`, there exists
no single `d`-copula `C_min` satisfying `C_min ≤ C` pointwise for every `d`-copula `C`. -/
theorem not_exists_least_of_three_le {d : ℕ} (hd : 3 ≤ d) :
    ¬ ∃ C_min : MultivariateCopula d, ∀ C : MultivariateCopula d, C_min ≤ C := by
  let _ : NeZero d := ⟨by omega⟩
  rintro ⟨C_min, hmin⟩
  have hEq : (C_min : (Fin d → unitInterval) → ℝ) = frechetLowerFun d := by
    ext u
    exact le_antisymm
      (by simpa only [modularShiftCopula_self] using hmin (modularShiftCopula u) u)
      (C_min.frechetLowerFun_le u)
  have hd2 := (isMultivariateCopula_frechetLowerFun_iff d).mp (hEq ▸ C_min.isMultivariateCopula)
  omega

/-! ### Binary Atomic Sklar Tail-Dependence Blindness -/

/-- The `2`-dimensional comonotonicity (Frechet-Hoeffding upper) copula `M_2(u, v) = min u v`. -/
def comonotonicCopula2 : MultivariateCopula 2 where
  toFun u := min (u 0 : ℝ) (u 1 : ℝ)
  grounded' := fun u ⟨i, hi⟩ => by
    fin_cases i
    · change u 0 = 0 at hi
      rw [hi, Set.Icc.coe_zero, min_eq_left (unitInterval.nonneg _)]
    · change u 1 = 0 at hi
      rw [hi, Set.Icc.coe_zero, min_eq_right (unitInterval.nonneg _)]
  unit_val := by simp
  uniform_margin' i t := by
    fin_cases i <;> simp
  hyperrectVol_nonneg' a b hab := by
    rw [hyperrectVol_two_eq]
    have h0 : (a 0 : ℝ) ≤ b 0 := hab 0
    have h1 : (a 1 : ℝ) ≤ b 1 := hab 1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, min_def]
    split_ifs <;> linarith

/-- The `2`-dimensional independence (product) copula `Π_2(u, v) = u * v`. -/
def indepCopula2 : MultivariateCopula 2 where
  toFun u := (u 0 : ℝ) * (u 1 : ℝ)
  grounded' := fun u ⟨i, hi⟩ => by
    fin_cases i
    · change u 0 = 0 at hi; simp [hi]
    · change u 1 = 0 at hi; simp [hi]
  unit_val := by simp
  uniform_margin' i t := by fin_cases i <;> simp
  hyperrectVol_nonneg' a b hab := by
    rw [hyperrectVol_two_eq]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    have hfac : (b 0 : ℝ) * b 1 - a 0 * b 1 - b 0 * a 1 + a 0 * a 1 =
        ((b 0 : ℝ) - a 0) * ((b 1 : ℝ) - a 1) := by ring
    rw [hfac]
    exact mul_nonneg (sub_nonneg.mpr (hab 0)) (sub_nonneg.mpr (hab 1))

private def halfScaleLower (x : unitInterval) : unitInterval :=
  Set.projIcc 0 1 zero_le_one (2 * (x : ℝ))

private def halfScaleUpper (x : unitInterval) : unitInterval :=
  Set.projIcc 0 1 zero_le_one (2 * (x : ℝ) - 1)

private lemma monotone_halfScaleLower : Monotone halfScaleLower := fun _ _ h =>
  Set.monotone_projIcc zero_le_one (by linarith [Subtype.coe_le_coe.mpr h])

private lemma monotone_halfScaleUpper : Monotone halfScaleUpper := fun _ _ h =>
  Set.monotone_projIcc zero_le_one (by linarith [Subtype.coe_le_coe.mpr h])

/-- Binary ordinal-sum `2`-copula pasting `M_2` on `[0, 1/2]^2` and `Π_2` on `[1/2, 1]^2`:
matches `M_2` at `(1/2, 1/2)` while having zero upper tail dependence `λ_U = 0`. -/
def ordinalSumHalfCopula : MultivariateCopula 2 where
  toFun u :=
    (1 / 2 : ℝ) * comonotonicCopula2 (fun i => halfScaleLower (u i)) +
    (1 / 2 : ℝ) * indepCopula2 (fun i => halfScaleUpper (u i))
  grounded' := fun u ⟨i, hi⟩ => by
    have hlo : halfScaleLower (u i) = 0 := by
      simp [halfScaleLower, hi]
    have hhi : halfScaleUpper (u i) = 0 := by
      rw [halfScaleUpper, hi, Set.Icc.coe_zero]
      exact Set.projIcc_of_le_left zero_le_one (by norm_num)
    rw [comonotonicCopula2.grounded' _ ⟨i, hlo⟩, indepCopula2.grounded' _ ⟨i, hhi⟩]
    ring
  unit_val := by
    have hlo1 : halfScaleLower 1 = 1 := Set.projIcc_of_right_le zero_le_one (by norm_num)
    have hhi1 : halfScaleUpper 1 = 1 := Set.projIcc_of_right_le zero_le_one (by norm_num)
    simp only [hlo1, hhi1, comonotonicCopula2.unit_val, indepCopula2.unit_val]
    norm_num
  uniform_margin' i t := by
    have hlo1 : halfScaleLower 1 = 1 := Set.projIcc_of_right_le zero_le_one (by norm_num)
    have hhi1 : halfScaleUpper 1 = 1 := Set.projIcc_of_right_le zero_le_one (by norm_num)
    have hargLo : (fun j : Fin 2 => halfScaleLower (Function.update (1 : Fin 2 → unitInterval) i t j)) =
        Function.update (1 : Fin 2 → unitInterval) i (halfScaleLower t) := by
      ext j; by_cases hji : j = i <;> simp [hji, hlo1]
    have hargHi : (fun j : Fin 2 => halfScaleUpper (Function.update (1 : Fin 2 → unitInterval) i t j)) =
        Function.update (1 : Fin 2 → unitInterval) i (halfScaleUpper t) := by
      ext j; by_cases hji : j = i <;> simp [hji, hhi1]
    rw [hargLo, hargHi, comonotonicCopula2.uniform_margin', indepCopula2.uniform_margin']
    rcases le_total (t : ℝ) (1 / 2) with ht | ht
    · have hl : (halfScaleLower t : ℝ) = 2 * (t : ℝ) := by
        dsimp only [halfScaleLower]
        rw [Set.coe_projIcc, min_eq_right (by linarith),
          max_eq_right (by linarith [unitInterval.nonneg t])]
      have hu : (halfScaleUpper t : ℝ) = 0 := by
        dsimp only [halfScaleUpper]
        rw [Set.coe_projIcc, min_eq_right (by linarith), max_eq_left (by linarith)]
      rw [hl, hu]; ring
    · have hl : (halfScaleLower t : ℝ) = 1 := by
        dsimp only [halfScaleLower]
        rw [Set.coe_projIcc, min_eq_left (by linarith), max_eq_right zero_le_one]
      have hu : (halfScaleUpper t : ℝ) = 2 * (t : ℝ) - 1 := by
        dsimp only [halfScaleUpper]
        rw [Set.coe_projIcc, min_eq_right (by linarith [unitInterval.le_one t]),
          max_eq_right (by linarith)]
      rw [hl, hu]; ring
  hyperrectVol_nonneg' a b hab := by
    have hlin : hyperrectVol (fun u : Fin 2 → unitInterval =>
        (1 / 2 : ℝ) * comonotonicCopula2 (fun i => halfScaleLower (u i)) +
        (1 / 2 : ℝ) * indepCopula2 (fun i => halfScaleUpper (u i))) a b =
        (1 / 2 : ℝ) * hyperrectVol comonotonicCopula2 (fun i => halfScaleLower (a i))
          (fun i => halfScaleLower (b i)) +
        (1 / 2 : ℝ) * hyperrectVol indepCopula2 (fun i => halfScaleUpper (a i))
          (fun i => halfScaleUpper (b i)) := by
      unfold hyperrectVol
      simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1 <;> refine Finset.sum_congr rfl fun S _ => ?_
      · have hcomp : (fun i => halfScaleLower (boxVertex a b S i)) =
            boxVertex (fun i => halfScaleLower (a i)) (fun i => halfScaleLower (b i)) S := by
          ext i; dsimp only [boxVertex]; split_ifs <;> rfl
        rw [hcomp]; ring
      · have hcomp : (fun i => halfScaleUpper (boxVertex a b S i)) =
            boxVertex (fun i => halfScaleUpper (a i)) (fun i => halfScaleUpper (b i)) S := by
          ext i; dsimp only [boxVertex]; split_ifs <;> rfl
        rw [hcomp]; ring
    rw [hlin]
    exact add_nonneg
      (mul_nonneg (by norm_num) (comonotonicCopula2.hyperrectVol_nonneg'
        fun i => monotone_halfScaleLower (hab i)))
      (mul_nonneg (by norm_num) (indepCopula2.hyperrectVol_nonneg'
        fun i => monotone_halfScaleUpper (hab i)))

/-- Symmetry predicate for a `2`-copula: `C ![u, v] = C ![v, u]`. -/
def IsSymmetric2 (C : MultivariateCopula 2) : Prop :=
  ∀ u v : unitInterval, C ![u, v] = C ![v, u]

/-- Upper tail-dependence coefficient `λ_U(C) = lim_{u → 1⁻} (1 - 2u + C(u, u)) / (1 - u)`. -/
def HasUpperTailDep2 (C : MultivariateCopula 2) (c : ℝ) : Prop :=
  Tendsto (fun u : ℝ =>
    (1 - 2 * u + C ![Set.projIcc 0 1 zero_le_one u, Set.projIcc 0 1 zero_le_one u]) / (1 - u))
    (𝓝[<] 1) (𝓝 c)

/-- Induced `2 x 2` fair-marginal binary joint table from any `2`-copula `C` split at `1 / 2`. -/
def inducedFairBinaryTable (C : MultivariateCopula 2) : JointTable2x2 ℝ where
  p11 := hyperrectVol C ![halfUnit, halfUnit] ![1, 1]
  p10 := hyperrectVol C ![halfUnit, 0] ![1, halfUnit]
  p01 := hyperrectVol C ![0, halfUnit] ![halfUnit, 1]
  p00 := hyperrectVol C ![0, 0] ![halfUnit, halfUnit]
  p11_nonneg := C.hyperrectVol_nonneg' fun i => by fin_cases i <;> change (1 / 2 : ℝ) ≤ 1 <;> norm_num
  p10_nonneg := C.hyperrectVol_nonneg' fun i => by
    fin_cases i
    · change (1 / 2 : ℝ) ≤ 1; norm_num
    · change (0 : ℝ) ≤ 1 / 2; norm_num
  p01_nonneg := C.hyperrectVol_nonneg' fun i => by
    fin_cases i
    · change (0 : ℝ) ≤ 1 / 2; norm_num
    · change (1 / 2 : ℝ) ≤ 1; norm_num
  p00_nonneg := C.hyperrectVol_nonneg' fun i => by fin_cases i <;> change (0 : ℝ) ≤ 1 / 2 <;> norm_num
  sum_one := by
    simp only [hyperrectVol_two_eq, Matrix.cons_val_zero, Matrix.cons_val_one]
    have h1 : C ![1, 1] = 1 := by
      have := C.uniform_margin' 0 1
      simpa [show Function.update (1 : Fin 2 → unitInterval) 0 1 = ![1, 1] by
        ext i; fin_cases i <;> simp] using this
    have h00 : C ![0, 0] = 0 := C.grounded' _ ⟨0, rfl⟩
    have h0h : C ![0, halfUnit] = 0 := C.grounded' _ ⟨0, rfl⟩
    have hh0 : C ![halfUnit, 0] = 0 := C.grounded' _ ⟨1, rfl⟩
    have h01 : C ![0, 1] = 0 := C.grounded' _ ⟨0, rfl⟩
    have h10 : C ![1, 0] = 0 := C.grounded' _ ⟨1, rfl⟩
    linarith

/-- Fair Bernoulli(`1 / 2`) marginal CDF on `ℝ` valued in `unitInterval`. -/
def fairBernoulliCdfUnit (x : ℝ) : unitInterval :=
  if x < 0 then 0 else if x < 1 then halfUnit else 1

/-- Fair Bernoulli(`1 / 2`) diagonal joint CDF on `ℝ × ℝ`. -/
def fairBernoulliDiagJointCdf (x y : ℝ) : ℝ :=
  min (fairBernoulliCdfUnit x : ℝ) (fairBernoulliCdfUnit y : ℝ)

private lemma inducedFairBinaryTable_of_half {C : MultivariateCopula 2}
    (hC : C ![halfUnit, halfUnit] = 1 / 2) :
    (inducedFairBinaryTable C).p11 = 1 / 2 ∧
    (inducedFairBinaryTable C).p10 = 0 ∧
    (inducedFairBinaryTable C).p01 = 0 ∧
    (inducedFairBinaryTable C).p00 = 1 / 2 := by
  have h11 : C ![1, 1] = 1 := by
    have harg : Function.update (1 : Fin 2 → unitInterval) 0 1 = ![1, 1] := by
      ext i; fin_cases i <;> simp
    rw [← harg, C.uniform_margin' 0 1]; rfl
  have h1h : C ![1, halfUnit] = 1 / 2 := by
    have harg : Function.update (1 : Fin 2 → unitInterval) 1 halfUnit = ![1, halfUnit] := by
      ext i; fin_cases i <;> simp
    rw [← harg, C.uniform_margin' 1 halfUnit]; rfl
  have hh1 : C ![halfUnit, 1] = 1 / 2 := by
    have harg : Function.update (1 : Fin 2 → unitInterval) 0 halfUnit = ![halfUnit, 1] := by
      ext i; fin_cases i <;> simp
    rw [← harg, C.uniform_margin' 0 halfUnit]; rfl
  have h00 : C ![0, 0] = 0 := C.grounded' _ ⟨0, rfl⟩
  have h0h : C ![0, halfUnit] = 0 := C.grounded' _ ⟨0, rfl⟩
  have hh0 : C ![halfUnit, 0] = 0 := C.grounded' _ ⟨1, rfl⟩
  have h01 : C ![0, 1] = 0 := C.grounded' _ ⟨0, rfl⟩
  have h10 : C ![1, 0] = 0 := C.grounded' _ ⟨1, rfl⟩
  simp only [inducedFairBinaryTable, hyperrectVol_two_eq, Matrix.cons_val_zero, Matrix.cons_val_one]
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem sklar_bernoulliDiag_of_half {C : MultivariateCopula 2}
    (hC : C ![halfUnit, halfUnit] = 1 / 2) (x y : ℝ) :
    fairBernoulliDiagJointCdf x y = C ![fairBernoulliCdfUnit x, fairBernoulliCdfUnit y] := by
  have h11 : C ![1, 1] = 1 := by
    have harg : Function.update (1 : Fin 2 → unitInterval) 0 1 = ![1, 1] := by
      ext i; fin_cases i <;> simp
    rw [← harg, C.uniform_margin' 0 1]; rfl
  have h1h : C ![1, halfUnit] = 1 / 2 := by
    have harg : Function.update (1 : Fin 2 → unitInterval) 1 halfUnit = ![1, halfUnit] := by
      ext i; fin_cases i <;> simp
    rw [← harg, C.uniform_margin' 1 halfUnit]; rfl
  have hh1 : C ![halfUnit, 1] = 1 / 2 := by
    have harg : Function.update (1 : Fin 2 → unitInterval) 0 halfUnit = ![halfUnit, 1] := by
      ext i; fin_cases i <;> simp
    rw [← harg, C.uniform_margin' 0 halfUnit]; rfl
  have h00 : C ![0, 0] = 0 := C.grounded' _ ⟨0, rfl⟩
  have h0h : C ![0, halfUnit] = 0 := C.grounded' _ ⟨0, rfl⟩
  have hh0 : C ![halfUnit, 0] = 0 := C.grounded' _ ⟨1, rfl⟩
  have h01 : C ![0, 1] = 0 := C.grounded' _ ⟨0, rfl⟩
  have h10 : C ![1, 0] = 0 := C.grounded' _ ⟨1, rfl⟩
  have hcases (z : ℝ) :
      fairBernoulliCdfUnit z = 0 ∨ fairBernoulliCdfUnit z = halfUnit ∨ fairBernoulliCdfUnit z = 1 := by
    unfold fairBernoulliCdfUnit
    split_ifs <;> simp
  unfold fairBernoulliDiagJointCdf
  rcases hcases x with hx | hx | hx <;> rcases hcases y with hy | hy | hy <;>
    rw [hx, hy] <;> simp only [h00, h0h, hh0, h01, h10, hC, h1h, hh1, h11] <;> norm_num [halfUnit]

/-- **Binary Atomic Sklar Tail-Dependence Blindness**:
The comonotonic `2`-copula `M_2` (upper tail dependence `λ_U = 1`) and the half-split ordinal-sum
`2`-copula `ordinalSumHalfCopula` (upper tail dependence `λ_U = 0`) are distinct symmetric
`2`-copulas that induce the exact same `2 x 2` fair Bernoulli diagonal table `(1/2, 0; 0, 1/2)`
and exact same real-line joint CDF everywhere on `ℝ × ℝ`. -/
theorem binary_sklar_tail_dependence_blindness :
    comonotonicCopula2 ≠ ordinalSumHalfCopula ∧
    IsSymmetric2 comonotonicCopula2 ∧
    IsSymmetric2 ordinalSumHalfCopula ∧
    HasUpperTailDep2 comonotonicCopula2 1 ∧
    HasUpperTailDep2 ordinalSumHalfCopula 0 ∧
    inducedFairBinaryTable comonotonicCopula2 = inducedFairBinaryTable ordinalSumHalfCopula ∧
    (inducedFairBinaryTable comonotonicCopula2).p11 = 1 / 2 ∧
    (inducedFairBinaryTable comonotonicCopula2).p10 = 0 ∧
    (inducedFairBinaryTable comonotonicCopula2).p01 = 0 ∧
    (inducedFairBinaryTable comonotonicCopula2).p00 = 1 / 2 ∧
    (∀ x y : ℝ, fairBernoulliDiagJointCdf x y =
        comonotonicCopula2 ![fairBernoulliCdfUnit x, fairBernoulliCdfUnit y]) ∧
    (∀ x y : ℝ, fairBernoulliDiagJointCdf x y =
        ordinalSumHalfCopula ![fairBernoulliCdfUnit x, fairBernoulliCdfUnit y]) := by
  have hM_half : comonotonicCopula2 ![halfUnit, halfUnit] = 1 / 2 := by
    change min (halfUnit : ℝ) (halfUnit : ℝ) = 1 / 2
    norm_num [halfUnit]
  have hO_half : ordinalSumHalfCopula ![halfUnit, halfUnit] = 1 / 2 := by
    have hlo : (halfScaleLower halfUnit : ℝ) = 1 := by
      dsimp only [halfScaleLower, halfUnit]
      rw [Set.coe_projIcc]; norm_num
    have hhi : (halfScaleUpper halfUnit : ℝ) = 0 := by
      dsimp only [halfScaleUpper, halfUnit]
      rw [Set.coe_projIcc]; norm_num
    change (1 / 2 : ℝ) * min (halfScaleLower halfUnit : ℝ) (halfScaleLower halfUnit : ℝ) +
      (1 / 2 : ℝ) * ((halfScaleUpper halfUnit : ℝ) * (halfScaleUpper halfUnit : ℝ)) = 1 / 2
    rw [hlo, hhi]; norm_num
  have hsymM : IsSymmetric2 comonotonicCopula2 := fun u v => by
    change min (u : ℝ) (v : ℝ) = min (v : ℝ) (u : ℝ)
    exact min_comm _ _
  have hsymO : IsSymmetric2 ordinalSumHalfCopula := fun u v => by
    change (1 / 2 : ℝ) * min (halfScaleLower u : ℝ) (halfScaleLower v : ℝ) +
      (1 / 2 : ℝ) * ((halfScaleUpper u : ℝ) * (halfScaleUpper v : ℝ)) =
      (1 / 2 : ℝ) * min (halfScaleLower v : ℝ) (halfScaleLower u : ℝ) +
      (1 / 2 : ℝ) * ((halfScaleUpper v : ℝ) * (halfScaleUpper u : ℝ))
    rw [min_comm, mul_comm (halfScaleUpper u : ℝ)]
  have htdM : HasUpperTailDep2 comonotonicCopula2 1 := by
    unfold HasUpperTailDep2
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with u hu
    have hproj : (Set.projIcc (0 : ℝ) 1 zero_le_one u : ℝ) = u := by
      rw [Set.coe_projIcc, min_eq_right hu.2.le, max_eq_right hu.1.le]
    have hne : 1 - u ≠ 0 := (sub_pos.mpr hu.2).ne'
    change 1 = (1 - 2 * u + min (Set.projIcc 0 1 zero_le_one u : ℝ)
      (Set.projIcc 0 1 zero_le_one u : ℝ)) / (1 - u)
    rw [hproj, min_self]
    field_simp [hne]
    ring
  have htdO : HasUpperTailDep2 ordinalSumHalfCopula 0 := by
    unfold HasUpperTailDep2
    have hlim : Tendsto (fun u : ℝ => 2 * (1 - u)) (𝓝[<] 1) (𝓝 0) := by
      have hc : Continuous (fun u : ℝ => 2 * (1 - u)) := by fun_prop
      simpa using (hc.tendsto 1).mono_left nhdsWithin_le_nhds
    refine hlim.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT (show (1 / 2 : ℝ) < 1 by norm_num)] with u hu
    have hu0 : 0 ≤ u := by linarith [hu.1]
    have hproj : (Set.projIcc (0 : ℝ) 1 zero_le_one u : ℝ) = u := by
      rw [Set.coe_projIcc, min_eq_right hu.2.le, max_eq_right hu0]
    have hlo : (halfScaleLower (Set.projIcc 0 1 zero_le_one u) : ℝ) = 1 := by
      dsimp only [halfScaleLower]
      rw [hproj, Set.coe_projIcc, min_eq_left (by linarith [hu.1]), max_eq_right zero_le_one]
    have hhi : (halfScaleUpper (Set.projIcc 0 1 zero_le_one u) : ℝ) = 2 * u - 1 := by
      dsimp only [halfScaleUpper]
      rw [hproj, Set.coe_projIcc, min_eq_right (by linarith [hu.2]), max_eq_right (by linarith [hu.1])]
    have hne : 1 - u ≠ 0 := (sub_pos.mpr hu.2).ne'
    change 2 * (1 - u) = (1 - 2 * u +
      ((1 / 2 : ℝ) * min (halfScaleLower (Set.projIcc 0 1 zero_le_one u) : ℝ)
        (halfScaleLower (Set.projIcc 0 1 zero_le_one u) : ℝ) +
      (1 / 2 : ℝ) * ((halfScaleUpper (Set.projIcc 0 1 zero_le_one u) : ℝ) *
        (halfScaleUpper (Set.projIcc 0 1 zero_le_one u) : ℝ)))) / (1 - u)
    rw [hlo, hhi, min_self]
    field_simp [hne]
    ring
  have hne : comonotonicCopula2 ≠ ordinalSumHalfCopula := by
    intro hEq
    have h0 : HasUpperTailDep2 comonotonicCopula2 0 := hEq ▸ htdO
    exact one_ne_zero (tendsto_nhds_unique htdM h0)
  have htabM := inducedFairBinaryTable_of_half hM_half
  have htabO := inducedFairBinaryTable_of_half hO_half
  have htabEq : inducedFairBinaryTable comonotonicCopula2 =
      inducedFairBinaryTable ordinalSumHalfCopula := by
    cases h1 : inducedFairBinaryTable comonotonicCopula2
    cases h2 : inducedFairBinaryTable ordinalSumHalfCopula
    rw [h1] at htabM
    rw [h2] at htabO
    simp only at htabM htabO
    congr <;> linarith
  exact ⟨hne, hsymM, hsymO, htdM, htdO, htabEq, htabM.1, htabM.2.1, htabM.2.2.1, htabM.2.2.2,
    sklar_bernoulliDiag_of_half hM_half, sklar_bernoulliDiag_of_half hO_half⟩

end MultivariateCopulaCliffAndSklarBlindness

/-! ## Section 3: Fisher-Pigou Identity, Dobrushin SDPI, and Noisy BROJA-Blackwell Emergence -/

section FisherPigouDobrushinBROJA

open DDF.FrontierDiscovery.BayesianPersuasionKamenicaGentzkow
open DDF.UnifiedReality.JusticeAndInstitutions.ZeroKnowledgePersuasionAndGovernance
  (posteriorVariance persuasion_auction_pigou_variance_identity)
open DDF.UnifiedReality.JusticeAndInstitutions.AntiCaptureVerificationAndOpacity (channelTV)
open DDF.UnifiedReality.JusticeAndInstitutions.DynamicalPhasesDisclosureAndSolvency (cost pay)
open DDF.UnifiedReality.CrossLayerSpine.CrossGeneratorCouplings
  (posteriorMovement posteriorMovement_eq_channelTV variance_zero_iff_channelTV)
open DDF.Economics.MechanismDesignAndIncentiveCompatibility (HighestBidRule)
open DDF.Foundations.InformationAndCoding
open DDF.FrontierDiscovery.EmergentDownwardCausationInformationMeasure

/-! ### 3(a): Exact Fisher-Pigou-Myerson Identity -/

/-- Score-variance observed Fisher information of the marginal signal law
`p_μ(s) = μ * w_1(s) + (1 - μ) * w_0(s)` with respect to the binary-state prior `μ`.
Intended domain: interior priors `0 < μ.val ∧ μ.val < 1` (as enforced in
`fisher_pigou_myerson_exact_identity`). At boundary priors (`μ = 0` or `μ = 1`) where a signal
has zero marginal mass `signalMass μ π s = 0`, Lean's total division `x / 0 = 0` drops that
summand (so, for example, a perfectly revealing experiment evaluates to `1` at `μ = 0` even
though its interior limit diverges). -/
def fisherInfo {S : Type*} [Fintype S] (π : Experiment S) (μ : Belief) : ℝ :=
  ∑ s : S, ((π true).mass s - (π false).mass s) ^ 2 / signalMass μ π s

lemma posteriorVariance_eq_fisherInfo {S : Type*} [Fintype S]
    {μ : Belief} {π : Experiment S} {τ : PosteriorLaw S}
    (hi : Induces μ π τ) :
    posteriorVariance μ τ = (μ.val * (1 - μ.val)) ^ 2 * fisherInfo π μ := by
  unfold posteriorVariance PosteriorLaw.expect fisherInfo
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  have hjoint : τ.weights.mass s * ((τ.belief s).val - μ.val) =
      (μ.val * (1 - μ.val)) * ((π true).mass s - (π false).mass s) := by
    rw [mul_sub, (hi s).2, (hi s).1, signalMass]
    ring
  have hwt : τ.weights.mass s = signalMass μ π s := (hi s).1
  rcases (τ.weights.nonneg s).eq_or_lt with h0 | hpos
  · have hsig0 : signalMass μ π s = 0 := hwt.symm.trans h0.symm
    rw [← h0, hsig0, zero_mul, div_zero, mul_zero]
  · have hsig_pos : 0 < signalMass μ π s := hwt ▸ hpos
    have hq : (τ.belief s).val - μ.val =
        (μ.val * (1 - μ.val)) * ((π true).mass s - (π false).mass s) / signalMass μ π s := by
      rw [eq_div_iff hsig_pos.ne', mul_comm, ← hwt]
      exact hjoint
    dsimp only
    rw [hwt, hq]
    field_simp [hsig_pos.ne']

/-- **Exact Fisher-Pigou-Myerson Identity**:
For any finite binary-state disclosure experiment `π` inducing posterior law `τ` at an interior
prior `μ ∈ (0, 1)`, the exact Pigou quadratic routing surplus (`cost q = 1 - q + q^2`) and twice
the two-bidder uniform-rival second-price Myerson auction payment excess (`pay R i q = q^2 / 2`)
both equal `(μ * (1 - μ))^2 * fisherInfo π μ`, with sharp chi-square TV floor
`4 * channelTV (π true) (π false) ^ 2 ≤ fisherInfo π μ` and zero-information equivalence
`fisherInfo π μ = 0 ↔ channelTV (π true) (π false) = 0`. -/
theorem fisher_pigou_myerson_exact_identity {S : Type*} [Fintype S]
    (R : HighestBidRule Bool) (i : Bool)
    {μ : Belief} {π : Experiment S} {τ : PosteriorLaw S}
    (hi : Induces μ π τ) (hμ : 0 < μ.val ∧ μ.val < 1) :
    τ.expect cost - cost μ = (μ.val * (1 - μ.val)) ^ 2 * fisherInfo π μ ∧
    2 * (τ.expect (pay R i) - pay R i μ) = (μ.val * (1 - μ.val)) ^ 2 * fisherInfo π μ ∧
    4 * channelTV (π true) (π false) ^ 2 ≤ fisherInfo π μ ∧
    (fisherInfo π μ = 0 ↔ channelTV (π true) (π false) = 0) := by
  have hvar := posteriorVariance_eq_fisherInfo hi
  have hpig := persuasion_auction_pigou_variance_identity R i μ π τ hi
  have hpos_fac : 0 < (μ.val * (1 - μ.val)) ^ 2 :=
    sq_pos_of_pos (mul_pos hμ.1 (sub_pos.mpr hμ.2))
  have hcost : τ.expect cost - cost μ = (μ.val * (1 - μ.val)) ^ 2 * fisherInfo π μ := by
    unfold cost
    linarith [hpig.2.2.2.1, hvar]
  have hpay : 2 * (τ.expect (pay R i) - pay R i μ) =
      (μ.val * (1 - μ.val)) ^ 2 * fisherInfo π μ := by
    unfold pay
    linarith [hpig.2.2.2.2.2.1, hvar]
  have hcs : posteriorMovement μ τ ^ 2 ≤ posteriorVariance μ τ := by
    unfold posteriorMovement posteriorVariance PosteriorLaw.expect
    calc
      (∑ s, τ.weights.mass s * |(τ.belief s).val - μ.val|) ^ 2
          ≤ (∑ s, τ.weights.mass s) * ∑ s, τ.weights.mass s * ((τ.belief s).val - μ.val) ^ 2 := by
            apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
            · exact fun s _ => τ.weights.nonneg s
            · exact fun s _ => mul_nonneg (τ.weights.nonneg s) (sq_nonneg _)
            · intro s _
              simp only [mul_pow, sq_abs]
              exact le_of_eq (by ring)
      _ = ∑ s, τ.weights.mass s * ((τ.belief s).val - μ.val) ^ 2 := by
            rw [τ.weights.total, one_mul]
  have htv_sq : 4 * channelTV (π true) (π false) ^ 2 ≤ fisherInfo π μ := by
    rw [posteriorMovement_eq_channelTV hi, hvar] at hcs
    have hmul : (μ.val * (1 - μ.val)) ^ 2 * (4 * channelTV (π true) (π false) ^ 2) ≤
        (μ.val * (1 - μ.val)) ^ 2 * fisherInfo π μ := by
      linarith [show (2 * μ.val * (1 - μ.val) * channelTV (π true) (π false)) ^ 2 =
        (μ.val * (1 - μ.val)) ^ 2 * (4 * channelTV (π true) (π false) ^ 2) by ring]
    exact (mul_le_mul_iff_right₀ hpos_fac).mp hmul
  have hzero : fisherInfo π μ = 0 ↔ channelTV (π true) (π false) = 0 := by
    rw [← variance_zero_iff_channelTV hi hμ, hvar, mul_eq_zero]
    exact (or_iff_right hpos_fac.ne').symm
  exact ⟨hcost, hpay, htv_sq, hzero⟩

/-- Binary symmetric channel experiment `BSC(η)` on `Fin 2`. -/
def bscExperiment (η : ℝ) (h0 : 0 ≤ η) (h1 : η ≤ 1) : Experiment (Fin 2) :=
  fun b =>
    { mass s := if (b == (s == 1)) then 1 - η else η
      nonneg s := by cases b <;> fin_cases s <;> simp [h0, sub_nonneg.mpr h1]
      total := by cases b <;> simp [Fin.sum_univ_two] }

/-- Exact instantiation at fair prior `μ = 1 / 2` and `BSC(1 / 4)`:
`fisherInfo = 1`, Pigou routing surplus `= 1 / 16`, and Myerson auction payment excess `= 1 / 32`. -/
theorem bsc_quarter_fisher_pigou_auction_witness (R : HighestBidRule Bool) (i : Bool) :
    let μ : Belief := ⟨1 / 2, by norm_num, by norm_num⟩
    let π := bscExperiment (1 / 4) (by norm_num) (by norm_num)
    ∃ τ : PosteriorLaw (Fin 2),
      Induces μ π τ ∧
      fisherInfo π μ = 1 ∧
      τ.expect cost - cost μ = 1 / 16 ∧
      τ.expect (pay R i) - pay R i μ = 1 / 32 := by
  intro μ π
  obtain ⟨τ, hi⟩ := experiment_induces_law μ π
  have hμ : 0 < μ.val ∧ μ.val < 1 := by norm_num [μ]
  have hF : fisherInfo π μ = 1 := by
    simp only [fisherInfo, signalMass, π, bscExperiment, μ, Fin.sum_univ_two]
    norm_num
  obtain ⟨hcost, hpay, _, _⟩ := fisher_pigou_myerson_exact_identity R i hi hμ
  rw [hF] at hcost hpay
  refine ⟨τ, hi, hF, ?_, ?_⟩
  · norm_num [μ] at hcost; exact hcost
  · norm_num [μ] at hpay; linarith

/-! ### 3(b): Dobrushin SDPI Contraction -/

/-- Pushforward of a finite signal law `P : Row S` through a Markov garbling kernel `K : S → Row T`. -/
def garbleRow {S T : Type*} [Fintype S] [Fintype T] (P : Row S) (K : S → Row T) : Row T where
  mass t := ∑ s, P.mass s * (K s).mass t
  nonneg t := Finset.sum_nonneg fun s _ => mul_nonneg (P.nonneg s) ((K s).nonneg t)
  total := by
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, fun s => (K s).total, mul_one, P.total]

/-- Post-processing of a binary-state experiment by a stochastic garbling kernel `K`. -/
def garbleExperiment {S T : Type*} [Fintype S] [Fintype T]
    (π : Experiment S) (K : S → Row T) : Experiment T :=
  fun b => garbleRow (π b) K

/-- Dobrushin ergodicity coefficient `max_{i, j} TV(K i, K j)` of a finite Markov kernel `K`. -/
def dobrushinCoeff {S T : Type*} [Fintype S] [Nonempty S] [Fintype T]
    (K : S → Row T) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun p : S × S => channelTV (K p.1) (K p.2))

lemma dobrushinCoeff_mem_Icc {S T : Type*} [Fintype S] [Nonempty S] [Fintype T]
    (K : S → Row T) : 0 ≤ dobrushinCoeff K ∧ dobrushinCoeff K ≤ 1 := by
  constructor
  · obtain ⟨s₀⟩ := ‹Nonempty S›
    have h0 : channelTV (K s₀) (K s₀) = 0 := by simp [channelTV]
    rw [← h0]
    exact Finset.le_sup' (fun p : S × S => channelTV (K p.1) (K p.2)) (Finset.mem_univ (s₀, s₀))
  · refine Finset.sup'_le _ _ fun ⟨i, j⟩ _ => ?_
    unfold channelTV
    have hle : ∑ t : T, |(K i).mass t - (K j).mass t| ≤ 2 := by
      calc
        ∑ t : T, |(K i).mass t - (K j).mass t|
            ≤ ∑ t : T, ((K i).mass t + (K j).mass t) :=
              Finset.sum_le_sum fun t _ => by
                have hi := (K i).nonneg t
                have hj := (K j).nonneg t
                rw [abs_le]; constructor <;> linarith
        _ = (∑ t : T, (K i).mass t) + ∑ t : T, (K j).mass t := Finset.sum_add_distrib
        _ = 2 := by rw [(K i).total, (K j).total]; norm_num
    linarith

/-- **Dobrushin Total-Variation Contraction**: post-processing any pair of laws `(P, Q)` by a
stochastic garbling matrix `K` contracts total variation by `dobrushinCoeff K`. -/
theorem channelTV_garbleRow_le {S T : Type*} [Fintype S] [Nonempty S] [Fintype T]
    (P Q : Row S) (K : S → Row T) :
    channelTV (garbleRow P K) (garbleRow Q K) ≤ dobrushinCoeff K * channelTV P Q := by
  let diff : S → ℝ := fun s => P.mass s - Q.mass s
  let dp : S → ℝ := fun s => max (diff s) 0
  let dm : S → ℝ := fun s => max (-diff s) 0
  have hdp_nn : ∀ s, 0 ≤ dp s := fun s => le_max_right _ _
  have hdm_nn : ∀ s, 0 ≤ dm s := fun s => le_max_right _ _
  have hsplit : ∀ s, diff s = dp s - dm s := fun s => by
    dsimp only [dp, dm]; rcases le_total (diff s) 0 with h | h
    · rw [max_eq_right h, max_eq_left (by linarith)]; ring
    · rw [max_eq_left h, max_eq_right (by linarith)]; ring
  have habs : ∀ s, |diff s| = dp s + dm s := fun s => by
    dsimp only [dp, dm]; rcases le_total (diff s) 0 with h | h
    · rw [abs_of_nonpos h, max_eq_right h, max_eq_left (by linarith)]; ring
    · rw [abs_of_nonneg h, max_eq_left h, max_eq_right (by linarith)]; ring
  have hsum_zero : ∑ s, diff s = 0 := by
    simp only [diff, Finset.sum_sub_distrib, P.total, Q.total, sub_self]
  have hsum_eq : ∑ s, dp s = ∑ s, dm s := by
    have h0 : ∑ s, (dp s - dm s) = 0 := by simp_rw [← hsplit]; exact hsum_zero
    rw [Finset.sum_sub_distrib] at h0
    linarith
  have hsum_p : ∑ s, dp s = channelTV P Q := by
    unfold channelTV
    have hsum_abs : ∑ s, |P.mass s - Q.mass s| = ∑ s, (dp s + dm s) :=
      Finset.sum_congr rfl fun s _ => habs s
    rw [hsum_abs, Finset.sum_add_distrib, ← hsum_eq]
    ring
  have hsum_m : ∑ s, dm s = channelTV P Q := hsum_eq.symm.trans hsum_p
  have hv_nn : 0 ≤ channelTV P Q := by
    rw [← hsum_p]; exact Finset.sum_nonneg fun s _ => hdp_nn s
  rcases hv_nn.eq_or_lt with hv0 | hv_pos
  · have hsum_abs0 : ∑ s, |P.mass s - Q.mass s| = 0 := by unfold channelTV at hv0; linarith
    have hPQ : ∀ s, P.mass s = Q.mass s := fun s =>
      sub_eq_zero.mp (abs_eq_zero.mp
        ((Finset.sum_eq_zero_iff_of_nonneg fun i _ => abs_nonneg _).mp hsum_abs0 s (Finset.mem_univ s)))
    have hgarb : ∀ t, (garbleRow P K).mass t = (garbleRow Q K).mass t := fun t => by
      simp [garbleRow, hPQ]
    rw [← hv0, mul_zero]
    simp [channelTV, hgarb]
  · let v := channelTV P Q
    have hdiff_t (t : T) :
        (garbleRow P K).mass t - (garbleRow Q K).mass t =
          v⁻¹ * ∑ i : S, ∑ j : S, dp i * dm j * ((K i).mass t - (K j).mass t) := by
      have hnum : ∑ i : S, ∑ j : S, dp i * dm j * ((K i).mass t - (K j).mass t) =
          v * ((garbleRow P K).mass t - (garbleRow Q K).mass t) := by
        have hrew (i j : S) : dp i * dm j * ((K i).mass t - (K j).mass t) =
            dm j * (dp i * (K i).mass t) - dp i * (dm j * (K j).mass t) := by ring
        calc
          ∑ i : S, ∑ j : S, dp i * dm j * ((K i).mass t - (K j).mass t)
              = (∑ i : S, ∑ j : S, dm j * (dp i * (K i).mass t)) -
                  (∑ i : S, ∑ j : S, dp i * (dm j * (K j).mass t)) := by
                simp_rw [hrew, Finset.sum_sub_distrib]
          _ = v * (∑ i : S, dp i * (K i).mass t) - v * (∑ j : S, dm j * (K j).mass t) := by
                congr 1
                · simp_rw [← Finset.sum_mul, hsum_m, ← Finset.mul_sum]; rfl
                · simp_rw [← Finset.mul_sum, ← Finset.sum_mul, hsum_p]; rfl
          _ = v * ((∑ s : S, dp s * (K s).mass t) - ∑ s : S, dm s * (K s).mass t) := by ring
          _ = v * ((garbleRow P K).mass t - (garbleRow Q K).mass t) := by
                change v * ((∑ s : S, dp s * (K s).mass t) - ∑ s : S, dm s * (K s).mass t) =
                  v * ((∑ s : S, P.mass s * (K s).mass t) - ∑ s : S, Q.mass s * (K s).mass t)
                rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
                congr 1
                refine Finset.sum_congr rfl fun s _ => ?_
                have hs := hsplit s
                dsimp only [diff] at hs
                rw [← sub_mul, ← sub_mul, hs]
      rw [hnum, inv_mul_cancel_left₀ hv_pos.ne']
    have hsum_bound :
        (∑ t : T, |(garbleRow P K).mass t - (garbleRow Q K).mass t|) / 2 ≤
          v⁻¹ * ∑ i : S, ∑ j : S, dp i * dm j * channelTV (K i) (K j) := by
      calc
        (∑ t : T, |(garbleRow P K).mass t - (garbleRow Q K).mass t|) / 2
            = (∑ t : T, v⁻¹ * |∑ i : S, ∑ j : S, dp i * dm j * ((K i).mass t - (K j).mass t)|) / 2 := by
              congr 1
              refine Finset.sum_congr rfl fun t _ => ?_
              rw [hdiff_t t, abs_mul, abs_of_pos (inv_pos.mpr hv_pos)]
        _ ≤ (∑ t : T, v⁻¹ * ∑ i : S, ∑ j : S,
              |dp i * dm j * ((K i).mass t - (K j).mass t)|) / 2 := by
              apply div_le_div_of_nonneg_right _ (by norm_num)
              refine Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_left ?_ (inv_pos.mpr hv_pos).le
              exact (abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => abs_sum_le_sum_abs _ _)
        _ = v⁻¹ * ∑ i : S, ∑ j : S, dp i * dm j * channelTV (K i) (K j) := by
              have hterm (t : T) (i j : S) :
                  |dp i * dm j * ((K i).mass t - (K j).mass t)| =
                    dp i * dm j * |(K i).mass t - (K j).mass t| := by
                rw [abs_mul, abs_of_nonneg (mul_nonneg (hdp_nn i) (hdm_nn j))]
              simp_rw [hterm, ← Finset.mul_sum]
              rw [mul_div_assoc]
              congr 1
              rw [Finset.sum_comm]
              simp_rw [Finset.sum_div]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [← Finset.sum_div, ← Finset.mul_sum, mul_div_assoc]
              rfl
    calc
      channelTV (garbleRow P K) (garbleRow Q K)
          ≤ v⁻¹ * ∑ i : S, ∑ j : S, dp i * dm j * channelTV (K i) (K j) := hsum_bound
      _ ≤ v⁻¹ * ∑ i : S, ∑ j : S, dp i * dm j * dobrushinCoeff K := by
            refine mul_le_mul_of_nonneg_left ?_ (inv_pos.mpr hv_pos).le
            refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
              mul_le_mul_of_nonneg_left
                (Finset.le_sup' (fun p : S × S => channelTV (K p.1) (K p.2))
                  (Finset.mem_univ (i, j)))
                (mul_nonneg (hdp_nn i) (hdm_nn j))
      _ = dobrushinCoeff K * v := by
            simp only [← Finset.sum_mul, ← Finset.mul_sum, hsum_p, hsum_m]
            change v⁻¹ * (v * v * dobrushinCoeff K) = dobrushinCoeff K * v
            field_simp [hv_pos.ne']

/-- **Dobrushin SDPI Contraction of Posterior Movement**:
Post-processing any experiment `π` by a stochastic garbling kernel `K` contracts both channel TV
and expected posterior movement `E|q - μ|` by `dobrushinCoeff K ≤ 1`. -/
theorem dobrushin_sdpi_posteriorMovement_contraction {S T : Type*}
    [Fintype S] [Nonempty S] [Fintype T]
    {μ : Belief} {π : Experiment S} {τ : PosteriorLaw S}
    (K : S → Row T) {τ' : PosteriorLaw T}
    (hi : Induces μ π τ) (hi' : Induces μ (garbleExperiment π K) τ') :
    0 ≤ dobrushinCoeff K ∧
    dobrushinCoeff K ≤ 1 ∧
    channelTV (garbleRow (π true) K) (garbleRow (π false) K) ≤
      dobrushinCoeff K * channelTV (π true) (π false) ∧
    posteriorMovement μ τ' ≤ dobrushinCoeff K * posteriorMovement μ τ := by
  have hbdd := dobrushinCoeff_mem_Icc K
  have htv := channelTV_garbleRow_le (π true) (π false) K
  have hfac : 0 ≤ 2 * μ.val * (1 - μ.val) :=
    mul_nonneg (mul_nonneg (by norm_num) μ.property.1) (sub_nonneg.mpr μ.property.2)
  have hmove : posteriorMovement μ τ' ≤ dobrushinCoeff K * posteriorMovement μ τ := by
    rw [posteriorMovement_eq_channelTV hi', posteriorMovement_eq_channelTV hi]
    calc
      2 * μ.val * (1 - μ.val) * channelTV (garbleRow (π true) K) (garbleRow (π false) K)
          ≤ 2 * μ.val * (1 - μ.val) * (dobrushinCoeff K * channelTV (π true) (π false)) :=
            mul_le_mul_of_nonneg_left htv hfac
      _ = dobrushinCoeff K * (2 * μ.val * (1 - μ.val) * channelTV (π true) (π false)) := by ring
  exact ⟨hbdd.1, hbdd.2, htv, hmove⟩

/-! ### 3(c): `Preserves`-Free Noisy BROJA-Blackwell Causal Emergence -/

/-- `(Y, A)` marginal of a finite tripartite distribution `Q : Y × A × B → ℝ`. -/
def margYA {Y A B : Type*} [Fintype B] (Q : Y × A × B → ℝ) (ya : Y × A) : ℝ :=
  ∑ b : B, Q (ya.1, ya.2, b)

/-- `(Y, B)` marginal of a finite tripartite distribution `Q : Y × A × B → ℝ`. -/
def margYB {Y A B : Type*} [Fintype A] (Q : Y × A × B → ℝ) (yb : Y × B) : ℝ :=
  ∑ a : A, Q (yb.1, a, yb.2)

/-- `(A, B)` marginal of a finite tripartite distribution `Q : Y × A × B → ℝ`. -/
def margAB {Y A B : Type*} [Fintype Y] (Q : Y × A × B → ℝ) (ab : A × B) : ℝ :=
  ∑ y : Y, Q (y, ab.1, ab.2)

/-- `B` marginal of a finite tripartite distribution `Q : Y × A × B → ℝ`. -/
def margB {Y A B : Type*} [Fintype Y] [Fintype A] (Q : Y × A × B → ℝ) (b : B) : ℝ :=
  ∑ ya : Y × A, Q (ya.1, ya.2, b)

/-- `A` marginal of a finite tripartite distribution `Q : Y × A × B → ℝ`. -/
def margA {Y A B : Type*} [Fintype Y] [Fintype B] (Q : Y × A × B → ℝ) (a : A) : ℝ :=
  ∑ yb : Y × B, Q (yb.1, a, yb.2)

/-- The BROJA coupling polytope `Δ_P`: all probability distributions `Q` on `Y × A × B`
preserving both `(Y, A)` and `(Y, B)` marginals of `P`. -/
def BrojaCouplings {Y A B : Type*} [Fintype Y] [Fintype A] [Fintype B]
    (P : Y × A × B → ℝ) : Set (Y × A × B → ℝ) :=
  { Q | IsProbabilityOn Finset.univ Q ∧ margYA Q = margYA P ∧ margYB Q = margYB P }

/-- Conditional mutual information `I_Q(Y; A | B)` in bits, defined as the `B`-marginal-weighted
average of conditional fiber mutual informations. -/
def condMI {Y A B : Type*} [Fintype Y] [Fintype A] [Fintype B] (Q : Y × A × B → ℝ) : ℝ :=
  ∑ b : B, margB Q b * mutualInformation (fun ya : Y × A => Q (ya.1, ya.2, b) / margB Q b)

/-- Finite-alphabet BROJA unique information `UI_P(Y : A \ B) := inf_{Q ∈ Δ_P} I_Q(Y; A | B)`.
Intended domain: valid probability laws `IsProbabilityOn Finset.univ P`, which ensure that
`BrojaCouplings P` is nonempty (containing `P` itself) and `condMI '' BrojaCouplings P` is
bounded below by `0`. For an invalid `P` whose coupling polytope `BrojaCouplings P` is empty
(such as the all-zero function), the real-valued `sInf` defaults to `0`. -/
def brojaUI {Y A B : Type*} [Fintype Y] [Fintype A] [Fintype B] (P : Y × A × B → ℝ) : ℝ :=
  sInf (condMI '' BrojaCouplings P)

lemma condMI_nonneg {Y A B : Type*} [Fintype Y] [Fintype A] [Fintype B]
    {Q : Y × A × B → ℝ} (hQ : IsProbabilityOn Finset.univ Q) :
    0 ≤ condMI Q := by
  refine Finset.sum_nonneg fun b _ => ?_
  have hmb_nn : 0 ≤ margB Q b :=
    Finset.sum_nonneg fun ya _ => hQ.1 (ya.1, ya.2, b) (Finset.mem_univ _)
  rcases hmb_nn.eq_or_lt with h0 | hpos
  · rw [← h0, zero_mul]
  · refine mul_nonneg hpos.le (mutualInformation_nonneg ?_)
    refine ⟨fun ya _ => div_nonneg (hQ.1 (ya.1, ya.2, b) (Finset.mem_univ _)) hpos.le, ?_⟩
    rw [← Finset.sum_div]
    exact div_self hpos.ne'

private lemma condMI_eq_entropy_formula {Y A B : Type*} [Fintype Y] [Fintype A] [Fintype B]
    {Q : Y × A × B → ℝ} (hQ : IsProbabilityOn Finset.univ Q) :
    condMI Q = entropy Finset.univ (margYB Q) + entropy Finset.univ (margAB Q) -
      entropy Finset.univ Q - entropy Finset.univ (margB Q) := by
  have hfiber (b : B) :
      margB Q b * mutualInformation (fun ya : Y × A => Q (ya.1, ya.2, b) / margB Q b) =
        (∑ y : Y, entropyTerm (margYB Q (y, b))) +
        (∑ a : A, entropyTerm (margAB Q (a, b))) -
        (∑ ya : Y × A, entropyTerm (Q (ya.1, ya.2, b))) -
        entropyTerm (margB Q b) := by
    have hmb_nn : 0 ≤ margB Q b :=
      Finset.sum_nonneg fun ya _ => hQ.1 (ya.1, ya.2, b) (Finset.mem_univ _)
    rcases hmb_nn.eq_or_lt with h0 | hpos
    · have hQ0 : ∀ y a, Q (y, a, b) = 0 := fun y a => by
        have hle : Q (y, a, b) ≤ margB Q b :=
          Finset.single_le_sum (f := fun ya : Y × A => Q (ya.1, ya.2, b))
            (fun ya _ => hQ.1 (ya.1, ya.2, b) (Finset.mem_univ _)) (Finset.mem_univ (y, a))
        exact le_antisymm (hle.trans_eq h0.symm) (hQ.1 (y, a, b) (Finset.mem_univ _))
      have hYB0 : ∀ y, margYB Q (y, b) = 0 := fun y =>
        Finset.sum_eq_zero fun a _ => hQ0 y a
      have hAB0 : ∀ a, margAB Q (a, b) = 0 := fun a =>
        Finset.sum_eq_zero fun y _ => hQ0 y a
      simp [← h0, hQ0, hYB0, hAB0, entropyTerm]
    · let r : Y × A → ℝ := fun ya => Q (ya.1, ya.2, b) / margB Q b
      have hr_prob : IsProbabilityOn Finset.univ r :=
        ⟨fun ya _ => div_nonneg (hQ.1 (ya.1, ya.2, b) (Finset.mem_univ _)) hpos.le,
          by simp only [r, ← Finset.sum_div]; exact div_self hpos.ne'⟩
      have hr1 : ∀ y, firstMarginal r y = margYB Q (y, b) / margB Q b := fun y => by
        simp [firstMarginal, r, margYB, Finset.sum_div]
      have hr2 : ∀ a, secondMarginal r a = margAB Q (a, b) / margB Q b := fun a => by
        simp [secondMarginal, r, margAB, Finset.sum_div]
      have hsum_r : ∑ ya : Y × A, entropyTerm (Q (ya.1, ya.2, b)) =
          entropyTerm (margB Q b) + margB Q b * entropy Finset.univ r := by
        have hfac (ya : Y × A) : Q (ya.1, ya.2, b) = margB Q b * r ya := by
          dsimp only [r]; field_simp [hpos.ne']
        simp_rw [hfac, entropyTerm_mul, Finset.sum_add_distrib, ← Finset.sum_mul,
          ← Finset.mul_sum, hr_prob.2, one_mul, entropy]
      have hsum_y : ∑ y : Y, entropyTerm (margYB Q (y, b)) =
          entropyTerm (margB Q b) + margB Q b * entropy Finset.univ (firstMarginal r) := by
        have hfac (y : Y) : margYB Q (y, b) = margB Q b * firstMarginal r y := by
          rw [hr1]; field_simp [hpos.ne']
        simp_rw [hfac, entropyTerm_mul, Finset.sum_add_distrib, ← Finset.sum_mul,
          ← Finset.mul_sum, (firstMarginal_isProbabilityOn hr_prob).2, one_mul, entropy]
      have hsum_a : ∑ a : A, entropyTerm (margAB Q (a, b)) =
          entropyTerm (margB Q b) + margB Q b * entropy Finset.univ (secondMarginal r) := by
        have hfac (a : A) : margAB Q (a, b) = margB Q b * secondMarginal r a := by
          rw [hr2]; field_simp [hpos.ne']
        simp_rw [hfac, entropyTerm_mul, Finset.sum_add_distrib, ← Finset.sum_mul,
          ← Finset.mul_sum, (secondMarginal_isProbabilityOn hr_prob).2, one_mul, entropy]
      have hmi : mutualInformation r =
          entropy Finset.univ (firstMarginal r) + entropy Finset.univ (secondMarginal r) -
            entropy Finset.univ r := by
        unfold mutualInformation conditionalEntropy; ring
      rw [hsum_r, hsum_y, hsum_a, hmi]
      ring
  unfold condMI
  simp_rw [hfiber, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have h1 : (∑ b : B, ∑ y : Y, entropyTerm (margYB Q (y, b))) = entropy Finset.univ (margYB Q) := by
    rw [Finset.sum_comm]; simp [entropy, Fintype.sum_prod_type]
  have h2 : (∑ b : B, ∑ a : A, entropyTerm (margAB Q (a, b))) = entropy Finset.univ (margAB Q) := by
    rw [Finset.sum_comm]; simp [entropy, Fintype.sum_prod_type]
  have h3 : (∑ b : B, ∑ ya : Y × A, entropyTerm (Q (ya.1, ya.2, b))) = entropy Finset.univ Q := by
    rw [Finset.sum_comm]
    simp only [entropy, Fintype.sum_prod_type]
  have h4 : (∑ b : B, entropyTerm (margB Q b)) = entropy Finset.univ (margB Q) := rfl
  rw [h1, h2, h3, h4]

/-- Fundamental BROJA lower bound: for every coupling `Q ∈ BrojaCouplings P`,
`I_P(Y; A) - I_P(Y; B) ≤ I_Q(Y; A | B)`. -/
theorem mutualInfo_sub_le_condMI_of_brojaCoupling {Y A B : Type*}
    [Fintype Y] [Fintype A] [Fintype B]
    {P Q : Y × A × B → ℝ} (hQ : Q ∈ BrojaCouplings P) :
    mutualInformation (margYA P) - mutualInformation (margYB P) ≤ condMI Q := by
  rcases hQ with ⟨hQprob, hYA, hYB⟩
  rw [← hYA, ← hYB]
  let Qswap : Y × B × A → ℝ := fun z => Q (z.1, z.2.2, z.2.1)
  have hQswap_prob : IsProbabilityOn Finset.univ Qswap := by
    refine ⟨fun z _ => hQprob.1 (z.1, z.2.2, z.2.1) (Finset.mem_univ _), ?_⟩
    let e : Y × B × A ≃ Y × A × B := Equiv.prodCongr (Equiv.refl Y) (Equiv.prodComm B A)
    have hQeq : (fun x => Qswap x) = fun x => Q (e x) := by funext ⟨y, b, a⟩; rfl
    change ∑ x, Qswap x = 1
    rw [hQeq]
    exact (e.sum_comp Q).trans hQprob.2
  have hcmiswap_nn : 0 ≤ condMI Qswap := condMI_nonneg hQswap_prob
  have hcmiswap_eq := condMI_eq_entropy_formula hQswap_prob
  have h1 : entropy Finset.univ (margYB Qswap) = entropy Finset.univ (margYA Q) := rfl
  have h2 : entropy Finset.univ (margAB Qswap) = entropy Finset.univ (margAB Q) := by
    have heq : margAB Qswap = margAB Q ∘ Prod.swap := by
      funext ⟨b, a⟩; rfl
    rw [heq]
    exact entropy_relabel (Equiv.prodComm A B) (margAB Q)
  have h3 : entropy Finset.univ Qswap = entropy Finset.univ Q := by
    let e : Y × A × B ≃ Y × B × A := Equiv.prodCongr (Equiv.refl Y) (Equiv.prodComm A B)
    have hQeq : Qswap = Q ∘ e.symm := by funext ⟨y, b, a⟩; rfl
    rw [hQeq]
    exact entropy_relabel e Q
  have h4 : entropy Finset.univ (margB Qswap) = entropy Finset.univ (margA Q) := by
    have heq : margB Qswap = margA Q := by
      funext a; simp [margB, margA, Qswap]
    rw [heq]
  have h1YA : firstMarginal (margYA Q) = firstMarginal (margYB Q) := by
    funext y
    simp only [firstMarginal, margYA, margYB]
    exact Finset.sum_comm
  have h2YA : secondMarginal (margYA Q) = margA Q := by
    funext a
    simp only [secondMarginal, margYA, margA, Fintype.sum_prod_type]
  have h2YB : secondMarginal (margYB Q) = margB Q := by
    funext b
    simp only [secondMarginal, margYB, margB, Fintype.sum_prod_type]
  have hdiff : condMI Q - (mutualInformation (margYA Q) - mutualInformation (margYB Q)) =
      condMI Qswap := by
    rw [condMI_eq_entropy_formula hQprob, hcmiswap_eq, h1, h2, h3, h4]
    unfold mutualInformation conditionalEntropy
    rw [h1YA, h2YA, h2YB]
    ring
  linarith

theorem mutualInfo_sub_le_brojaUI {Y A B : Type*} [Fintype Y] [Fintype A] [Fintype B]
    {P : Y × A × B → ℝ} (hP : IsProbabilityOn Finset.univ P) :
    mutualInformation (margYA P) - mutualInformation (margYB P) ≤ brojaUI P := by
  unfold brojaUI
  refine le_csInf ⟨condMI P, P, ⟨hP, rfl, rfl⟩, rfl⟩ ?_
  rintro _ ⟨Q, hQ, rfl⟩
  exact mutualInfo_sub_le_condMI_of_brojaCoupling hQ

/-- Finite-alphabet Blackwell sufficiency predicate: a Markov kernel `M : B → A → ℝ` degrades
`P_{Y, B}` into `P_{Y, A}`. -/
def IsBlackwellSufficientLaw {Y A B : Type*} [Fintype Y] [Fintype A] [Fintype B]
    (P : Y × A × B → ℝ) : Prop :=
  ∃ M : B → A → ℝ, (∀ b, IsProbabilityOn Finset.univ (M b)) ∧
    ∀ y a, margYA P (y, a) = ∑ b : B, margYB P (y, b) * M b a

/-- **Blackwell Sufficiency Implies Vanishing BROJA Unique Information**:
Whenever `P_{Y, B}` Blackwell-degrades into `P_{Y, A}` via a Markov kernel `M`, `brojaUI P = 0`. -/
theorem blackwell_sufficient_implies_brojaUI_zero {Y A B : Type*}
    [Fintype Y] [Fintype A] [Fintype B]
    {P : Y × A × B → ℝ} (hP : IsProbabilityOn Finset.univ P)
    (hB : IsBlackwellSufficientLaw P) :
    brojaUI P = 0 := by
  rcases hB with ⟨M, hM, hdeg⟩
  let Q : Y × A × B → ℝ := fun z => margYB P (z.1, z.2.2) * M z.2.2 z.2.1
  have hYB_nn : ∀ y b, 0 ≤ margYB P (y, b) := fun y b =>
    Finset.sum_nonneg fun a _ => hP.1 (y, a, b) (Finset.mem_univ _)
  have hQ_prob : IsProbabilityOn Finset.univ Q := by
    refine ⟨fun z _ => mul_nonneg (hYB_nn z.1 z.2.2) ((hM z.2.2).1 z.2.1 (Finset.mem_univ _)), ?_⟩
    simp only [Fintype.sum_prod_type, Q]
    calc
      ∑ y : Y, ∑ a : A, ∑ b : B, margYB P (y, b) * M b a
          = ∑ y : Y, ∑ b : B, margYB P (y, b) * ∑ a : A, M b a := by
            refine Finset.sum_congr rfl fun y _ => ?_
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun b _ => (Finset.mul_sum ..).symm
      _ = ∑ y : Y, ∑ b : B, margYB P (y, b) := by
            simp only [fun b => (hM b).2, mul_one]
      _ = 1 := by
            simp only [margYB]
            calc
              ∑ y : Y, ∑ b : B, ∑ a : A, P (y, a, b)
                  = ∑ y : Y, ∑ a : A, ∑ b : B, P (y, a, b) :=
                    Finset.sum_congr rfl fun y _ => Finset.sum_comm
              _ = 1 := by simpa [Fintype.sum_prod_type] using hP.2
  have hQ_mem : Q ∈ BrojaCouplings P := by
    refine ⟨hQ_prob, ?_, ?_⟩
    · funext ⟨y, a⟩
      exact (hdeg y a).symm
    · funext ⟨y, b⟩
      simp only [margYB, Q, ← Finset.mul_sum, (hM b).2, mul_one]
  have hQ_cmi : condMI Q = 0 := by
    apply Finset.sum_eq_zero
    intro b _
    have hmb_nn : 0 ≤ margB Q b :=
      Finset.sum_nonneg fun ya _ => hQ_prob.1 (ya.1, ya.2, b) (Finset.mem_univ _)
    rcases hmb_nn.eq_or_lt with h0 | hpos
    · rw [← h0, zero_mul]
    · apply mul_eq_zero_of_right
      let r : Y × A → ℝ := fun ya => Q (ya.1, ya.2, b) / margB Q b
      have hr_prob : IsProbabilityOn Finset.univ r :=
        ⟨fun ya _ => div_nonneg (hQ_prob.1 (ya.1, ya.2, b) (Finset.mem_univ _)) hpos.le,
          by simp only [r, ← Finset.sum_div]; exact div_self hpos.ne'⟩
      rw [mutualInformation_eq_zero_iff hr_prob]
      rintro ⟨y, a⟩
      have hr1 : firstMarginal r y = margYB P (y, b) / margB Q b := by
        simp only [firstMarginal, r, Q, ← Finset.sum_div, ← Finset.mul_sum, (hM b).2, mul_one]
      have hmb_eq : margB Q b = ∑ y' : Y, margYB P (y', b) := by
        simp only [margB, Fintype.sum_prod_type, Q, ← Finset.mul_sum, (hM b).2, mul_one]
      have hr2 : secondMarginal r a = M b a := by
        simp only [secondMarginal, r, Q, ← Finset.sum_div, ← Finset.sum_mul, ← hmb_eq]
        exact mul_div_cancel_left₀ _ hpos.ne'
      rw [hr1, hr2]
      dsimp only [r, Q]
      ring
  have hbdd : BddBelow (condMI '' BrojaCouplings P) :=
    ⟨0, by rintro _ ⟨R, hR, rfl⟩; exact condMI_nonneg hR.1⟩
  refine le_antisymm ?_ (le_csInf ⟨condMI Q, Q, hQ_mem, rfl⟩
    (by rintro _ ⟨R, hR, rfl⟩; exact condMI_nonneg hR.1))
  rw [← hQ_cmi]
  exact csInf_le hbdd ⟨Q, hQ_mem, rfl⟩

/-- Exact macro lumpability (Blackwell sufficiency of the coarse label `c.label X` for predicting
the next macro label `Y_macro` under transition `T`): `P(Y_macro | X = x) = K (c.label x)`. -/
def IsMacroLumpable {n m : ℕ} (T : Transition n) (c : Graining n m) : Prop :=
  ∃ K : Fin m → Fin m → ℝ, (∀ a, IsProbabilityOn Finset.univ (K a)) ∧
    ∀ x y, c.push (T.row x) y = K (c.label x) y

/-- Joint distribution of `(Y_macro, X, c(X))` on `Fin m × Fin n × Fin m` under micro input
distribution `p`. -/
def jointYMacro {n m : ℕ} (T : Transition n) (c : Graining n m) (p : Fin n → ℝ)
    (z : Fin m × Fin n × Fin m) : ℝ :=
  if z.2.2 = c.label z.2.1 then p z.2.1 * c.push (T.row z.2.1) z.1 else 0

lemma jointYMacro_isProbabilityOn {n m : ℕ} (T : Transition n) (c : Graining n m)
    {p : Fin n → ℝ} (hp : IsProbabilityOn Finset.univ p) :
    IsProbabilityOn Finset.univ (jointYMacro T c p) := by
  refine ⟨fun z _ => ?_, ?_⟩
  · dsimp only [jointYMacro]
    split_ifs
    · exact mul_nonneg (hp.1 _ (Finset.mem_univ _))
        ((c.push_law (T.stochastic _)).1 _ (Finset.mem_univ _))
    · exact le_rfl
  · simp only [Fintype.sum_prod_type, jointYMacro]
    calc
      ∑ y : Fin m, ∑ x : Fin n, ∑ b : Fin m,
          (if b = c.label x then p x * c.push (T.row x) y else 0)
          = ∑ y : Fin m, ∑ x : Fin n, p x * c.push (T.row x) y := by
            refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
            simp
      _ = ∑ x : Fin n, p x * ∑ y : Fin m, c.push (T.row x) y := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun x _ => (Finset.mul_sum ..).symm
      _ = 1 := by
            simp only [fun x => (c.push_law (T.stochastic x)).2, mul_one, hp.2]

/-- **Macro Lumpability Implies Zero BROJA Unique Information**:
Under uniform micro intervention `U n`, if `T` is macro-lumpable with respect to `c`
(`∃ K, P(Y_macro | X = x) = K (c.label x)`), then `brojaUI (jointYMacro T c (U n)) = 0`,
even when `¬ c.Preserves T`. -/
theorem macroLumpable_implies_brojaUI_zero {n m : ℕ} [NeZero n]
    (T : Transition n) (c : Graining n m) (hlump : IsMacroLumpable T c) :
    brojaUI (jointYMacro T c (U n)) = 0 := by
  apply blackwell_sufficient_implies_brojaUI_zero (jointYMacro_isProbabilityOn T c U_law)
  rcases hlump with ⟨K, _, hK⟩
  refine ⟨c.within, c.within_law, fun y x => ?_⟩
  have hYA : margYA (jointYMacro T c (U n)) (y, x) = U n x * K (c.label x) y := by
    simp [margYA, jointYMacro, hK x y]
  have hYB (b : Fin m) : margYB (jointYMacro T c (U n)) (y, b) = c.labelLaw b * K b y := by
    have hfilt : (Finset.univ.filter fun x' : Fin n => b = c.label x') = c.fiber b := by
      ext x'; simp [Graining.mem_fiber, eq_comm]
    calc
      margYB (jointYMacro T c (U n)) (y, b)
          = ∑ x' ∈ Finset.univ.filter (fun x' : Fin n => b = c.label x'),
              U n x' * c.push (T.row x') y := by
            simp only [margYB, jointYMacro, Finset.sum_filter]
      _ = ∑ x' ∈ c.fiber b, U n x' * K b y := by
            rw [hfilt]
            exact Finset.sum_congr rfl fun x' hx' => by rw [hK x' y, c.mem_fiber.mp hx']
      _ = c.labelLaw b * K b y := by
            rw [← Finset.sum_mul, Graining.labelLaw, Graining.push]
  rw [hYA]
  simp_rw [hYB]
  have hsum : ∑ b : Fin m, c.labelLaw b * K b y * c.within b x =
      ∑ b : Fin m, (c.labelLaw b * c.within b x) * K b y :=
    Finset.sum_congr rfl fun b _ => by ring
  rw [hsum]
  simp [c.disintegrate_atom]

private lemma coarse_row_eq_of_lumpable {n m : ℕ} (T : Transition n) (c : Graining n m)
    (K : Fin m → Fin m → ℝ) (hK : ∀ x y, c.push (T.row x) y = K (c.label x) y)
    (a b : Fin m) :
    (c.coarse T).row a b = K a b := by
  calc
    (c.coarse T).row a b
        = ∑ y ∈ c.fiber b, ∑ x : Fin n, c.within a x * T.row x y := by
          simp [Graining.coarse, Graining.push, output, secondMarginal, channelJoint]
    _ = ∑ x : Fin n, c.within a x * c.push (T.row x) b := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun x _ => (Finset.mul_sum ..).symm
    _ = ∑ x : Fin n, c.within a x * K a b := by
          refine Finset.sum_congr rfl fun x _ => ?_
          by_cases hx : c.label x = a
          · rw [hK x b, hx]
          · simp [Graining.within, hx]
    _ = K a b := by rw [← Finset.sum_mul, (c.within_law a).2, one_mul]

/-- Noisy (strictly positive everywhere, non-`Preserves`) `4 → 2` channel whose coarse macro
dynamics is `BSC(1 / 4)`: exact Blackwell sufficiency (`UI = 0`) and strict macro causal
emergence `EI T < EI (threeToOne.coarse T)`. -/
def noisyEmergeMicro : Transition 4 where
  row x y :=
    if x = 0 then
      if y = 0 then 3 / 4 else if y = 1 then 1 / 8 else 1 / 16
    else
      if y = 0 then 1 / 4 else if y = 1 then 3 / 8 else 3 / 16
  stochastic x := by
    constructor
    · intro y _
      fin_cases x <;> fin_cases y <;> norm_num
    · fin_cases x <;> simp [Fin.sum_univ_four] <;> norm_num

/-- Noisy (non-`Preserves`) `4 → 2` channel breaking fiber constancy inside `fiber 1 = {1, 2, 3}`:
positive BROJA unique information `UI ≥ (1 - binaryEntropy (1 / 4)) / 2 > 0` blocks exact
lumpability. -/
def noisyNonLumpableMicro : Transition 4 where
  row x y :=
    if x = 0 ∨ x = 1 then
      if y = 0 then 3 / 4 else if y = 1 then 1 / 8 else 1 / 16
    else if x = 2 then
      if y = 0 then 1 / 2 else if y = 1 then 1 / 4 else 1 / 8
    else
      if y = 0 then 1 / 4 else if y = 1 then 3 / 8 else 3 / 16
  stochastic x := by
    constructor
    · intro y _
      fin_cases x <;> fin_cases y <;> norm_num
    · fin_cases x <;> simp [Fin.sum_univ_four] <;> norm_num

private lemma logb_two_two : Real.logb 2 2 = 1 := Real.logb_self_eq_one (by norm_num)

private lemma entropy_split_three (p : ℝ) :
    entropy Finset.univ (fun y : Fin 4 =>
      if y = 0 then p else if y = 1 then (1 - p) / 2 else (1 - p) / 4) =
      binaryEntropy p + (1 - p) * (3 / 2) := by
  have h10 : (1 : Fin 4) ≠ 0 := by decide
  have h20 : (2 : Fin 4) ≠ 0 := by decide
  have h30 : (3 : Fin 4) ≠ 0 := by decide
  have h21 : (2 : Fin 4) ≠ 1 := by decide
  have h31 : (3 : Fin 4) ≠ 1 := by decide
  have h1 : (1 - p) / 2 = (1 - p) * (1 / 2) := by ring
  have h2 : (1 - p) / 4 = (1 - p) * (1 / 4) := by ring
  simp only [entropy, Fin.sum_univ_four, Fin.isValue, ite_true, h10, h20, h30, h21, h31,
    ite_false, binaryEntropy_eq, h1, h2, entropyTerm_mul]
  have het2 : entropyTerm (1 / 2) = 1 / 2 := by
    rw [entropyTerm_eq, one_div, Real.logb_inv, logb_two_two]; ring
  have het4 : entropyTerm (1 / 4) = 1 / 2 := by
    have h4 : Real.logb 2 4 = 2 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.logb_pow, logb_two_two]; norm_num
    rw [entropyTerm_eq, one_div, Real.logb_inv, h4]; ring
  rw [het2, het4]
  ring

/-- **`Preserves`-Free Noisy BROJA-Blackwell Causal Emergence Separation**:
On the `4 → 2` coarse-graining `threeToOne`:
1. `noisyEmergeMicro` fails deterministic `Preserves` (`¬ threeToOne.Preserves noisyEmergeMicro`),
   yet satisfies exact Blackwell lumpability (`IsMacroLumpable`), has vanishing BROJA unique
   information `brojaUI = 0`, and exhibits strict macro causal emergence
   `EI noisyEmergeMicro < EI (threeToOne.coarse noisyEmergeMicro)` with exact gap
   `1 - binaryEntropy (3 / 8) > 0`.
2. `noisyNonLumpableMicro` also fails `Preserves`, has strictly positive BROJA unique information
   `0 < (1 - binaryEntropy (1 / 4)) / 2 ≤ brojaUI`, and therefore cannot be macro-lumpable
   (`¬ IsMacroLumpable noisyNonLumpableMicro threeToOne`). -/
theorem noisy_preserves_free_broja_causal_emergence_separation :
    (¬ threeToOne.Preserves noisyEmergeMicro ∧
      IsMacroLumpable noisyEmergeMicro threeToOne ∧
      brojaUI (jointYMacro noisyEmergeMicro threeToOne (U 4)) = 0 ∧
      EI (threeToOne.coarse noisyEmergeMicro) = 1 - binaryEntropy (1 / 4) ∧
      EI noisyEmergeMicro = binaryEntropy (3 / 8) - binaryEntropy (1 / 4) ∧
      EI noisyEmergeMicro < EI (threeToOne.coarse noisyEmergeMicro)) ∧
    (¬ threeToOne.Preserves noisyNonLumpableMicro ∧
      0 < (1 - binaryEntropy (1 / 4)) / 2 ∧
      (1 - binaryEntropy (1 / 4)) / 2 ≤
        brojaUI (jointYMacro noisyNonLumpableMicro threeToOne (U 4)) ∧
      0 < brojaUI (jointYMacro noisyNonLumpableMicro threeToOne (U 4)) ∧
      ¬ IsMacroLumpable noisyNonLumpableMicro threeToOne) := by
  have hf0 : threeToOne.fiber 0 = {0} := by decide
  have hf1 : threeToOne.fiber 1 = {1, 2, 3} := by decide
  have hnotP1 : ¬ threeToOne.Preserves noisyEmergeMicro := by
    intro h
    have h01 := h 0 1 (by decide)
    norm_num [noisyEmergeMicro] at h01
  let K : Fin 2 → Fin 2 → ℝ := fun a b => if a = b then 3 / 4 else 1 / 4
  have hK_push : ∀ x y, threeToOne.push (noisyEmergeMicro.row x) y = K (threeToOne.label x) y := by
    intro x y
    fin_cases y
    · change threeToOne.push (noisyEmergeMicro.row x) 0 = K (threeToOne.label x) 0
      rw [Graining.push, hf0]
      fin_cases x <;> simp [threeToOne, classOf, noisyEmergeMicro, K]
    · change threeToOne.push (noisyEmergeMicro.row x) 1 = K (threeToOne.label x) 1
      rw [Graining.push, hf1]
      fin_cases x <;> simp [threeToOne, classOf, noisyEmergeMicro, K] <;> norm_num
  have hlump1 : IsMacroLumpable noisyEmergeMicro threeToOne := by
    refine ⟨K, fun a => ?_, hK_push⟩
    constructor
    · intro b _; fin_cases a <;> fin_cases b <;> norm_num [K]
    · fin_cases a <;> simp [K, Fin.sum_univ_two] <;> norm_num
  have hui1 : brojaUI (jointYMacro noisyEmergeMicro threeToOne (U 4)) = 0 :=
    macroLumpable_implies_brojaUI_zero noisyEmergeMicro threeToOne hlump1
  have hcoarse_row : ∀ a b : Fin 2,
      (threeToOne.coarse noisyEmergeMicro).row a b = if a = b then 3 / 4 else 1 / 4 :=
    coarse_row_eq_of_lumpable noisyEmergeMicro threeToOne K hK_push
  have hEI_macro : EI (threeToOne.coarse noisyEmergeMicro) = 1 - binaryEntropy (1 / 4) := by
    rw [EI, information_eq]
    have hout : output (threeToOne.coarse noisyEmergeMicro) (U 2) = fun _ => 1 / 2 := by
      funext b
      fin_cases b <;>
        simp [output, secondMarginal, channelJoint, U_apply, hcoarse_row, Fin.sum_univ_two] <;>
        norm_num
    have hent_out : entropy Finset.univ (output (threeToOne.coarse noisyEmergeMicro) (U 2)) = 1 := by
      rw [hout]
      have h2 := entropy_uniform_fin (n := 2) (by norm_num)
      simpa [logb_two_two] using h2
    have hent_row (a : Fin 2) :
        entropy Finset.univ ((threeToOne.coarse noisyEmergeMicro).row a) = binaryEntropy (1 / 4) := by
      have h10 : (1 : Fin 2) ≠ 0 := by decide
      have h01 : (0 : Fin 2) ≠ 1 := by decide
      fin_cases a
      · change entropy Finset.univ ((threeToOne.coarse noisyEmergeMicro).row 0) = binaryEntropy (1 / 4)
        simp only [entropy, Fin.sum_univ_two, Fin.isValue, hcoarse_row, ite_true, h01, ite_false,
          binaryEntropy_eq]
        rw [show (1 : ℝ) - 1 / 4 = 3 / 4 by norm_num]; ring
      · change entropy Finset.univ ((threeToOne.coarse noisyEmergeMicro).row 1) = binaryEntropy (1 / 4)
        simp only [entropy, Fin.sum_univ_two, Fin.isValue, hcoarse_row, ite_true, h10, ite_false,
          binaryEntropy_eq]
        rw [show (1 : ℝ) - 1 / 4 = 3 / 4 by norm_num]
    rw [hent_out]
    simp only [hent_row, ← Finset.sum_mul, U_law.2, one_mul]
  have hEI_micro : EI noisyEmergeMicro = binaryEntropy (3 / 8) - binaryEntropy (1 / 4) := by
    rw [EI, information_eq]
    have hrow0 : entropy Finset.univ (noisyEmergeMicro.row 0) =
        binaryEntropy (3 / 4) + (1 / 4) * (3 / 2) := by
      rw [show (1 / 4 : ℝ) = 1 - 3 / 4 by norm_num, ← entropy_split_three (3 / 4)]
      congr 1
      funext y; fin_cases y <;> norm_num [noisyEmergeMicro]
    have hrow_hi : ∀ x : Fin 4, x ≠ 0 →
        entropy Finset.univ (noisyEmergeMicro.row x) =
          binaryEntropy (1 / 4) + (3 / 4) * (3 / 2) := fun x hx => by
      rw [show (3 / 4 : ℝ) = 1 - 1 / 4 by norm_num, ← entropy_split_three (1 / 4)]
      congr 1
      funext y
      fin_cases x
      · exact (hx rfl).elim
      · fin_cases y <;> norm_num [noisyEmergeMicro]
      · fin_cases y <;> norm_num [noisyEmergeMicro]
      · fin_cases y <;> norm_num [noisyEmergeMicro]
    have hout : entropy Finset.univ (output noisyEmergeMicro (U 4)) =
        binaryEntropy (3 / 8) + (5 / 8) * (3 / 2) := by
      rw [show (5 / 8 : ℝ) = 1 - 3 / 8 by norm_num, ← entropy_split_three (3 / 8)]
      congr 1
      funext y; fin_cases y <;>
        simp [output, secondMarginal, channelJoint, U_apply, noisyEmergeMicro, Fin.sum_univ_four] <;>
        norm_num
    have hsym : binaryEntropy (3 / 4) = binaryEntropy (1 / 4) := by
      simp only [binaryEntropy_eq, show (1 : ℝ) - 3 / 4 = 1 / 4 by norm_num,
        show (1 : ℝ) - 1 / 4 = 3 / 4 by norm_num]
      ring
    rw [hout, Fin.sum_univ_four, hrow0, hrow_hi 1 (by decide), hrow_hi 2 (by decide),
      hrow_hi 3 (by decide), hsym]
    simp only [U_apply]
    norm_num
    ring
  have hgain : EI noisyEmergeMicro < EI (threeToOne.coarse noisyEmergeMicro) := by
    rw [hEI_micro, hEI_macro]
    have hlt : binaryEntropy (3 / 8) < 1 := by
      rw [binaryEntropy, div_lt_one (Real.log_pos (by norm_num))]
      exact Real.binEntropy_lt_log_two.mpr (by norm_num)
    linarith
  have hnotP2 : ¬ threeToOne.Preserves noisyNonLumpableMicro := by
    intro h
    have h01 := h 0 1 (by decide)
    norm_num [noisyNonLumpableMicro] at h01
  have hgap2_pos : 0 < (1 - binaryEntropy (1 / 4)) / 2 := by
    have hlt := quarter_flip_bounds.1.2
    linarith
  have hmi_diff :
      mutualInformation (margYA (jointYMacro noisyNonLumpableMicro threeToOne (U 4))) -
      mutualInformation (margYB (jointYMacro noisyNonLumpableMicro threeToOne (U 4))) =
        (1 - binaryEntropy (1 / 4)) / 2 := by
    let P2 := jointYMacro noisyNonLumpableMicro threeToOne (U 4)
    have hpush (x : Fin 4) (y : Fin 2) :
        threeToOne.push (noisyNonLumpableMicro.row x) y =
          if x = 0 ∨ x = 1 then (if y = 0 then 3 / 4 else 1 / 4)
          else if x = 2 then 1 / 2
          else (if y = 0 then 1 / 4 else 3 / 4) := by
      fin_cases y
      · change threeToOne.push (noisyNonLumpableMicro.row x) 0 = _
        rw [Graining.push, hf0]
        fin_cases x <;> simp [noisyNonLumpableMicro]
      · change threeToOne.push (noisyNonLumpableMicro.row x) 1 = _
        rw [Graining.push, hf1]
        fin_cases x <;> simp [noisyNonLumpableMicro] <;> norm_num
    have hYA_val (y : Fin 2) (x : Fin 4) :
        margYA P2 (y, x) = (1 / 4 : ℝ) * threeToOne.push (noisyNonLumpableMicro.row x) y := by
      simp [margYA, P2, jointYMacro, U_apply]
    have hYB_val (y b : Fin 2) :
        margYB P2 (y, b) =
          if b = 0 then (if y = 0 then 3 / 16 else 1 / 16) else 3 / 8 := by
      simp only [margYB, P2, jointYMacro, hpush, U_apply, Fin.sum_univ_four]
      fin_cases b <;> fin_cases y <;> simp [threeToOne, classOf] <;> norm_num
    have hfirst_eq : firstMarginal (margYA P2) = firstMarginal (margYB P2) := by
      funext y
      simp only [firstMarginal, margYA, margYB]
      exact Finset.sum_comm
    have hsecond_YA : secondMarginal (margYA P2) = fun _ => 1 / 4 := by
      funext x
      fin_cases x <;> simp [secondMarginal, hYA_val, hpush, Fin.sum_univ_two] <;> norm_num
    have hsecond_YB : secondMarginal (margYB P2) = fun b => if b = 0 then 1 / 4 else 3 / 4 := by
      funext b
      fin_cases b <;> simp [secondMarginal, hYB_val, Fin.sum_univ_two] <;> norm_num
    have hH_YA : entropy Finset.univ (margYA P2) =
        entropy Finset.univ (secondMarginal (margYA P2)) +
          (3 / 4) * binaryEntropy (1 / 4) + 1 / 4 := by
      have hb10 : (1 : Fin 2) ≠ 0 := by decide
      have hf20 : (2 : Fin 4) ≠ 0 := by decide
      have hf21 : (2 : Fin 4) ≠ 1 := by decide
      have hf30 : (3 : Fin 4) ≠ 0 := by decide
      have hf31 : (3 : Fin 4) ≠ 1 := by decide
      have hf32 : (3 : Fin 4) ≠ 2 := by decide
      have hf02 : (0 : Fin 4) ≠ 2 := by decide
      have hf12 : (1 : Fin 4) ≠ 2 := by decide
      have hcol (x : Fin 4) :
          ∑ y : Fin 2, entropyTerm (margYA P2 (y, x)) =
            entropyTerm (1 / 4) + (1 / 4) *
              (if x = 2 then 1 else binaryEntropy (1 / 4)) := by
        fin_cases x
        · change ∑ y : Fin 2, entropyTerm (margYA P2 (y, 0)) =
            entropyTerm (1 / 4) + (1 / 4) * (if (0 : Fin 4) = 2 then 1 else binaryEntropy (1 / 4))
          simp only [Fin.sum_univ_two, Fin.isValue, hYA_val, hpush, true_or, ite_true, hb10,
            hf02, ite_false, entropyTerm_mul, binaryEntropy_eq]
          rw [show (1 : ℝ) - 1 / 4 = 3 / 4 by norm_num]; ring
        · change ∑ y : Fin 2, entropyTerm (margYA P2 (y, 1)) =
            entropyTerm (1 / 4) + (1 / 4) * (if (1 : Fin 4) = 2 then 1 else binaryEntropy (1 / 4))
          simp only [Fin.sum_univ_two, Fin.isValue, hYA_val, hpush, or_true, ite_true, hb10,
            hf12, ite_false, entropyTerm_mul, binaryEntropy_eq]
          rw [show (1 : ℝ) - 1 / 4 = 3 / 4 by norm_num]; ring
        · change ∑ y : Fin 2, entropyTerm (margYA P2 (y, 2)) =
            entropyTerm (1 / 4) + (1 / 4) * (if (2 : Fin 4) = 2 then 1 else binaryEntropy (1 / 4))
          simp only [Fin.sum_univ_two, Fin.isValue, hYA_val, hpush, hf20, hf21, or_self,
            ite_false, ite_true, entropyTerm_mul]
          have het2 : entropyTerm (1 / 2) = 1 / 2 := by
            rw [entropyTerm_eq, one_div, Real.logb_inv, logb_two_two]; ring
          rw [het2]; ring
        · change ∑ y : Fin 2, entropyTerm (margYA P2 (y, 3)) =
            entropyTerm (1 / 4) + (1 / 4) * (if (3 : Fin 4) = 2 then 1 else binaryEntropy (1 / 4))
          simp only [Fin.sum_univ_two, Fin.isValue, hYA_val, hpush, hf30, hf31, hf32, or_self,
            ite_false, ite_true, hb10, entropyTerm_mul, binaryEntropy_eq]
          rw [show (1 : ℝ) - 1 / 4 = 3 / 4 by norm_num]; ring
      rw [entropy, Fintype.sum_prod_type, Finset.sum_comm]
      simp_rw [hcol, Fin.sum_univ_four]
      simp only [entropy, hsecond_YA, Fin.sum_univ_four, Fin.isValue, hf02, hf12, hf32, ite_false,
        ite_true]
      ring
    have hH_YB : entropy Finset.univ (margYB P2) =
        entropy Finset.univ (secondMarginal (margYB P2)) +
          (1 / 4) * binaryEntropy (1 / 4) + 3 / 4 := by
      have hb10 : (1 : Fin 2) ≠ 0 := by decide
      have hcol (b : Fin 2) :
          ∑ y : Fin 2, entropyTerm (margYB P2 (y, b)) =
            entropyTerm (if b = 0 then 1 / 4 else 3 / 4) +
              (if b = 0 then (1 / 4) * binaryEntropy (1 / 4) else 3 / 4) := by
        fin_cases b
        · change ∑ y : Fin 2, entropyTerm (margYB P2 (y, 0)) =
            entropyTerm (if (0 : Fin 2) = 0 then 1 / 4 else 3 / 4) +
              (if (0 : Fin 2) = 0 then (1 / 4) * binaryEntropy (1 / 4) else 3 / 4)
          simp only [Fin.sum_univ_two, Fin.isValue, hYB_val, ite_true, hb10, ite_false,
            binaryEntropy_eq]
          have h1 : (3 / 16 : ℝ) = (1 / 4) * (3 / 4) := by norm_num
          have h2 : (1 / 16 : ℝ) = (1 / 4) * (1 / 4) := by norm_num
          rw [h1, h2, entropyTerm_mul, entropyTerm_mul, show (1 : ℝ) - 1 / 4 = 3 / 4 by norm_num]
          ring
        · change ∑ y : Fin 2, entropyTerm (margYB P2 (y, 1)) =
            entropyTerm (if (1 : Fin 2) = 0 then 1 / 4 else 3 / 4) +
              (if (1 : Fin 2) = 0 then (1 / 4) * binaryEntropy (1 / 4) else 3 / 4)
          simp only [Fin.sum_univ_two, Fin.isValue, hYB_val, hb10, ite_false]
          have h38 : (3 / 8 : ℝ) = (3 / 4) * (1 / 2) := by norm_num
          have het2 : entropyTerm (1 / 2) = 1 / 2 := by
            rw [entropyTerm_eq, one_div, Real.logb_inv, logb_two_two]; ring
          rw [h38, entropyTerm_mul, het2]; ring
      rw [entropy, Fintype.sum_prod_type, Finset.sum_comm]
      simp_rw [hcol, Fin.sum_univ_two]
      simp only [entropy, hsecond_YB, Fin.sum_univ_two, Fin.isValue, ite_true, hb10, ite_false]
      ring
    unfold mutualInformation conditionalEntropy
    rw [hfirst_eq, hH_YA, hH_YB]
    ring
  have hui2_ge : (1 - binaryEntropy (1 / 4)) / 2 ≤
      brojaUI (jointYMacro noisyNonLumpableMicro threeToOne (U 4)) := by
    rw [← hmi_diff]
    exact mutualInfo_sub_le_brojaUI (jointYMacro_isProbabilityOn noisyNonLumpableMicro threeToOne U_law)
  have hui2_pos : 0 < brojaUI (jointYMacro noisyNonLumpableMicro threeToOne (U 4)) :=
    hgap2_pos.trans_le hui2_ge
  have hnotLump2 : ¬ IsMacroLumpable noisyNonLumpableMicro threeToOne := fun hl =>
    hui2_pos.ne' (macroLumpable_implies_brojaUI_zero noisyNonLumpableMicro threeToOne hl)
  exact ⟨⟨hnotP1, hlump1, hui1, hEI_macro, hEI_micro, hgain⟩,
    ⟨hnotP2, hgap2_pos, hui2_ge, hui2_pos, hnotLump2⟩⟩

end FisherPigouDobrushinBROJA

/-! ## Section 4: True Non-Commutative Operator KMS Petz Recovery -/

section NonCommutativeOperatorPetz

/-- A complex `n × n` density matrix: positive semidefinite with unit trace. -/
def IsDensityMatrix {n : ℕ} (ρ : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  ρ.PosSemidef ∧ ρ.trace = 1

/-- A completely positive trace-preserving (CPTP) quantum channel represented by `r` Kraus
operators `E_k : Matrix (Fin m) (Fin n) ℂ` satisfying `∑ k, E_kᴴ * E_k = 1`. -/
structure KrausChannel (n m r : ℕ) where
  kraus : Fin r → Matrix (Fin m) (Fin n) ℂ
  tracePreserving : ∑ k : Fin r, (kraus k)ᴴ * kraus k = 1

/-- Schrödinger-picture action `Φ(A) = ∑ k, E_k * A * E_kᴴ`. -/
def KrausChannel.apply {n m r : ℕ} (Φ : KrausChannel n m r)
    (A : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin m) (Fin m) ℂ :=
  ∑ k : Fin r, Φ.kraus k * A * (Φ.kraus k)ᴴ

/-- Heisenberg-picture Hilbert-Schmidt adjoint `Φ†(B) = ∑ k, E_kᴴ * B * E_k`. -/
def KrausChannel.adjoint {n m r : ℕ} (Φ : KrausChannel n m r)
    (B : Matrix (Fin m) (Fin m) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  ∑ k : Fin r, (Φ.kraus k)ᴴ * B * Φ.kraus k

lemma KrausChannel.adjoint_one {n m r : ℕ} (Φ : KrausChannel n m r) :
    Φ.adjoint 1 = 1 := by
  simpa [KrausChannel.adjoint] using Φ.tracePreserving

lemma KrausChannel.trace_apply {n m r : ℕ} (Φ : KrausChannel n m r)
    (A : Matrix (Fin n) (Fin n) ℂ) :
    (Φ.apply A).trace = A.trace := by
  unfold KrausChannel.apply
  rw [Matrix.trace_sum]
  calc
    ∑ k : Fin r, (Φ.kraus k * A * (Φ.kraus k)ᴴ).trace
        = ∑ k : Fin r, ((Φ.kraus k)ᴴ * Φ.kraus k * A).trace := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Matrix.trace_mul_cycle, Matrix.mul_assoc]
    _ = ((∑ k : Fin r, (Φ.kraus k)ᴴ * Φ.kraus k) * A).trace := by
          rw [Finset.sum_mul, Matrix.trace_sum]
    _ = A.trace := by rw [Φ.tracePreserving, Matrix.one_mul]

lemma KrausChannel.posSemidef_apply {n m r : ℕ} (Φ : KrausChannel n m r)
    {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.PosSemidef) :
    (Φ.apply A).PosSemidef :=
  Matrix.posSemidef_sum Finset.univ fun k _ => hA.mul_mul_conjTranspose_same (Φ.kraus k)

/-- Tensor extension `(I_d ⊗ Φ)` acting on `Matrix (Fin d × Fin n) (Fin d × Fin n) ℂ` via
Kronecker-product Kraus operators `(1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ E_k`. -/
def KrausChannel.tensorIdApply {n m r : ℕ} (d : ℕ) (Φ : KrausChannel n m r)
    (Z : Matrix (Fin d × Fin n) (Fin d × Fin n) ℂ) :
    Matrix (Fin d × Fin m) (Fin d × Fin m) ℂ :=
  ∑ k : Fin r,
    ((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ Φ.kraus k) * Z *
    ((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ Φ.kraus k)ᴴ

/-- Complete positivity of every Kraus channel on all finite ancillary dimensions `d`. -/
lemma KrausChannel.completelyPositive {n m r : ℕ} (Φ : KrausChannel n m r) (d : ℕ)
    {Z : Matrix (Fin d × Fin n) (Fin d × Fin n) ℂ} (hZ : Z.PosSemidef) :
    (Φ.tensorIdApply d Z).PosSemidef :=
  Matrix.posSemidef_sum Finset.univ fun k _ =>
    hZ.mul_mul_conjTranspose_same ((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ Φ.kraus k)

lemma KrausChannel.isDensityMatrix_apply {n m r : ℕ} (Φ : KrausChannel n m r)
    {ρ : Matrix (Fin n) (Fin n) ℂ} (hρ : IsDensityMatrix ρ) :
    IsDensityMatrix (Φ.apply ρ) :=
  ⟨Φ.posSemidef_apply hρ.1, by rw [Φ.trace_apply, hρ.2]⟩

/-- Explicit principal positive-semidefinite KMS square-root witness `(S, T, T_inv)` for a
reference state `σ` and CPTP channel `Φ`: `S.PosSemidef`, `T.PosSemidef`, `T_inv.PosSemidef`,
`S^2 = σ`, `T^2 = Φ(σ)`, and `T * T_inv = T_inv * T = 1`. Requiring positive semidefiniteness
uniquely selects the principal square roots and excludes sign-flipped Hermitian roots. -/
structure KMSRootWitness {n m r : ℕ} (σ : Matrix (Fin n) (Fin n) ℂ)
    (Φ : KrausChannel n m r) where
  S : Matrix (Fin n) (Fin n) ℂ
  T : Matrix (Fin m) (Fin m) ℂ
  T_inv : Matrix (Fin m) (Fin m) ℂ
  S_psd : S.PosSemidef
  T_psd : T.PosSemidef
  T_inv_psd : T_inv.PosSemidef
  S_sq : S * S = σ
  T_sq : T * T = Φ.apply σ
  T_mul_inv : T * T_inv = 1
  inv_mul_T : T_inv * T = 1

lemma KMSRootWitness.S_herm {n m r : ℕ} {σ : Matrix (Fin n) (Fin n) ℂ}
    {Φ : KrausChannel n m r} (w : KMSRootWitness σ Φ) : w.S.IsHermitian :=
  w.S_psd.isHermitian

lemma KMSRootWitness.T_herm {n m r : ℕ} {σ : Matrix (Fin n) (Fin n) ℂ}
    {Φ : KrausChannel n m r} (w : KMSRootWitness σ Φ) : w.T.IsHermitian :=
  w.T_psd.isHermitian

lemma KMSRootWitness.T_inv_herm {n m r : ℕ} {σ : Matrix (Fin n) (Fin n) ℂ}
    {Φ : KrausChannel n m r} (w : KMSRootWitness σ Φ) : w.T_inv.IsHermitian :=
  w.T_inv_psd.isHermitian

/-- Uniqueness of the principal positive-semidefinite square root of a complex matrix. -/
private lemma posSemidef_eq_of_sq_eq {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) (hsq : A * A = B * B) : A = B := by
  let U : Matrix (Fin n) (Fin n) ℂ := hA.isHermitian.eigenvectorUnitary
  let V : Matrix (Fin n) (Fin n) ℂ := hB.isHermitian.eigenvectorUnitary
  let a : Fin n → ℝ := hA.isHermitian.eigenvalues
  let b : Fin n → ℝ := hB.isHermitian.eigenvalues
  have hU_mul : U * Uᴴ = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using
      Unitary.coe_mul_star_self hA.isHermitian.eigenvectorUnitary
  have hU_mul' : Uᴴ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using
      Unitary.coe_star_mul_self hA.isHermitian.eigenvectorUnitary
  have hV_mul : V * Vᴴ = 1 := by
    simpa [V, Matrix.star_eq_conjTranspose] using
      Unitary.coe_mul_star_self hB.isHermitian.eigenvectorUnitary
  have hV_mul' : Vᴴ * V = 1 := by
    simpa [V, Matrix.star_eq_conjTranspose] using
      Unitary.coe_star_mul_self hB.isHermitian.eigenvectorUnitary
  have hA_spec : A = U * Matrix.diagonal (RCLike.ofReal ∘ a) * Uᴴ := by
    simpa [U, a, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.mul_assoc] using hA.isHermitian.spectral_theorem
  have hB_spec : B = V * Matrix.diagonal (RCLike.ofReal ∘ b) * Vᴴ := by
    simpa [V, b, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.mul_assoc] using hB.isHermitian.spectral_theorem
  let M : Matrix (Fin n) (Fin n) ℂ := Vᴴ * U
  have hAA : A * A = U * Matrix.diagonal (fun j => ((a j : ℂ) ^ 2)) * Uᴴ := by
    calc
      A * A = U * (Matrix.diagonal (RCLike.ofReal ∘ a) * (Uᴴ * U) *
          Matrix.diagonal (RCLike.ofReal ∘ a)) * Uᴴ := by
            conv_lhs => rw [hA_spec]
            simp only [Matrix.mul_assoc]
      _ = U * (Matrix.diagonal (RCLike.ofReal ∘ a) *
          Matrix.diagonal (RCLike.ofReal ∘ a)) * Uᴴ := by
            rw [hU_mul', Matrix.mul_one]
      _ = U * Matrix.diagonal (fun j => ((a j : ℂ) ^ 2)) * Uᴴ := by
            rw [Matrix.diagonal_mul_diagonal]
            congr 2; funext j; simp [sq]
  have hBB : B * B = V * Matrix.diagonal (fun i => ((b i : ℂ) ^ 2)) * Vᴴ := by
    calc
      B * B = V * (Matrix.diagonal (RCLike.ofReal ∘ b) * (Vᴴ * V) *
          Matrix.diagonal (RCLike.ofReal ∘ b)) * Vᴴ := by
            conv_lhs => rw [hB_spec]
            simp only [Matrix.mul_assoc]
      _ = V * (Matrix.diagonal (RCLike.ofReal ∘ b) *
          Matrix.diagonal (RCLike.ofReal ∘ b)) * Vᴴ := by
            rw [hV_mul', Matrix.mul_one]
      _ = V * Matrix.diagonal (fun i => ((b i : ℂ) ^ 2)) * Vᴴ := by
            rw [Matrix.diagonal_mul_diagonal]
            congr 2; funext i; simp [sq]
  have hsq_M : M * Matrix.diagonal (fun j => ((a j : ℂ) ^ 2)) =
      Matrix.diagonal (fun i => ((b i : ℂ) ^ 2)) * M := by
    have hconj : Vᴴ * (A * A) * U = Vᴴ * (B * B) * U := by rw [hsq]
    rw [hAA, hBB] at hconj
    calc
      M * Matrix.diagonal (fun j => ((a j : ℂ) ^ 2))
          = Vᴴ * (U * Matrix.diagonal (fun j => ((a j : ℂ) ^ 2)) * Uᴴ) * U := by
            simp only [M, Matrix.mul_assoc, hU_mul', Matrix.mul_one]
      _ = Vᴴ * (V * Matrix.diagonal (fun i => ((b i : ℂ) ^ 2)) * Vᴴ) * U := hconj
      _ = Matrix.diagonal (fun i => ((b i : ℂ) ^ 2)) * M := by
            simp only [M, ← Matrix.mul_assoc, hV_mul', Matrix.one_mul]
  have hlin_M : M * Matrix.diagonal (RCLike.ofReal ∘ a) =
      Matrix.diagonal (RCLike.ofReal ∘ b) * M := by
    ext i j
    have hij := congrFun (congrFun hsq_M i) j
    simp only [Matrix.mul_diagonal, Matrix.diagonal_mul] at hij ⊢
    simp only [Function.comp_apply, RCLike.ofReal_eq_complex_ofReal]
    by_cases hab : a j = b i
    · rw [hab]; ring
    · have ha_nn : 0 ≤ a j := hA.eigenvalues_nonneg j
      have hb_nn : 0 ≤ b i := hB.eigenvalues_nonneg i
      have hne_real : (a j) ^ 2 - (b i) ^ 2 ≠ 0 := by
        intro h0
        have hfac : (a j - b i) * (a j + b i) = 0 := by linarith
        rcases mul_eq_zero.mp hfac with h1 | h2
        · exact hab (sub_eq_zero.mp h1)
        · exact hab (by linarith)
      have hne : ((a j : ℂ) ^ 2 - (b i : ℂ) ^ 2) ≠ 0 := by
        exact_mod_cast hne_real
      have hM0 : M i j = 0 := by
        have hmul0 : M i j * ((a j : ℂ) ^ 2 - (b i : ℂ) ^ 2) = 0 := by
          linear_combination hij
        exact (mul_eq_zero.mp hmul0).resolve_right hne
      rw [hM0]; ring
  calc
    A = U * Matrix.diagonal (RCLike.ofReal ∘ a) * Uᴴ := hA_spec
    _ = (V * Vᴴ) * U * Matrix.diagonal (RCLike.ofReal ∘ a) * Uᴴ := by
          rw [hV_mul, Matrix.one_mul]
    _ = V * (M * Matrix.diagonal (RCLike.ofReal ∘ a)) * Uᴴ := by
          simp only [M, Matrix.mul_assoc]
    _ = V * (Matrix.diagonal (RCLike.ofReal ∘ b) * M) * Uᴴ := by rw [hlin_M]
    _ = V * Matrix.diagonal (RCLike.ofReal ∘ b) * (Vᴴ * (U * Uᴴ)) := by
          simp only [M, Matrix.mul_assoc]
    _ = V * Matrix.diagonal (RCLike.ofReal ∘ b) * Vᴴ := by
          rw [hU_mul, Matrix.mul_one]
    _ = B := hB_spec.symm

/-- Uniqueness of the principal positive-semidefinite KMS square-root witness:
any two witnesses for `(σ, Φ)` coincide identically, so `petzOp w` is canonical and independent
of witness choice. -/
theorem kmsRootWitness_unique {n m r : ℕ} {σ : Matrix (Fin n) (Fin n) ℂ}
    {Φ : KrausChannel n m r} (w₁ w₂ : KMSRootWitness σ Φ) : w₁ = w₂ := by
  have hS : w₁.S = w₂.S := posSemidef_eq_of_sq_eq w₁.S_psd w₂.S_psd (w₁.S_sq.trans w₂.S_sq.symm)
  have hT : w₁.T = w₂.T := posSemidef_eq_of_sq_eq w₁.T_psd w₂.T_psd (w₁.T_sq.trans w₂.T_sq.symm)
  have hTinv : w₁.T_inv = w₂.T_inv := by
    calc
      w₁.T_inv = w₁.T_inv * 1 := (Matrix.mul_one _).symm
      _ = w₁.T_inv * (w₂.T * w₂.T_inv) := by rw [w₂.T_mul_inv]
      _ = (w₁.T_inv * w₁.T) * w₂.T_inv := by rw [← hT, Matrix.mul_assoc]
      _ = w₂.T_inv := by rw [w₁.inv_mul_T, Matrix.one_mul]
  cases w₁; cases w₂
  simp only at hS hT hTinv
  subst hS; subst hT; subst hTinv
  rfl

/-- Canonical spectral-theorem construction of the principal positive-semidefinite square root
and its inverse for any positive-definite complex matrix `A`. -/
private lemma exists_posSemidef_sqrt_and_inv {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.PosDef) :
    ∃ (S S_inv : Matrix (Fin n) (Fin n) ℂ),
      S.PosSemidef ∧ S_inv.PosSemidef ∧ S * S = A ∧ S * S_inv = 1 ∧ S_inv * S = 1 := by
  let U : Matrix (Fin n) (Fin n) ℂ := hA.isHermitian.eigenvectorUnitary
  have hU_mul : U * Uᴴ = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using
      Unitary.coe_mul_star_self hA.isHermitian.eigenvectorUnitary
  have hU_mul' : Uᴴ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using
      Unitary.coe_star_mul_self hA.isHermitian.eigenvectorUnitary
  let lam : Fin n → ℝ := hA.isHermitian.eigenvalues
  have hlam : ∀ i, 0 < lam i := fun i => hA.eigenvalues_pos i
  let d : Fin n → ℂ := fun i => ((Real.sqrt (lam i) : ℝ) : ℂ)
  let dInv : Fin n → ℂ := fun i => (((Real.sqrt (lam i))⁻¹ : ℝ) : ℂ)
  let S : Matrix (Fin n) (Fin n) ℂ := U * Matrix.diagonal d * Uᴴ
  let S_inv : Matrix (Fin n) (Fin n) ℂ := U * Matrix.diagonal dInv * Uᴴ
  have hd_pd : (Matrix.diagonal d).PosDef :=
    Matrix.PosDef.diagonal fun i =>
      (RCLike.pos_iff (K := ℂ)).mpr ⟨Real.sqrt_pos.mpr (hlam i), rfl⟩
  have hdInv_pd : (Matrix.diagonal dInv).PosDef :=
    Matrix.PosDef.diagonal fun i =>
      (RCLike.pos_iff (K := ℂ)).mpr ⟨inv_pos.mpr (Real.sqrt_pos.mpr (hlam i)), rfl⟩
  have hS_psd : S.PosSemidef := hd_pd.posSemidef.mul_mul_conjTranspose_same U
  have hSinv_psd : S_inv.PosSemidef := hdInv_pd.posSemidef.mul_mul_conjTranspose_same U
  have hdd : Matrix.diagonal d * Matrix.diagonal d =
      Matrix.diagonal (RCLike.ofReal ∘ lam) := by
    rw [Matrix.diagonal_mul_diagonal]
    congr 1; funext i
    dsimp only [d, Function.comp_apply, RCLike.ofReal_eq_complex_ofReal]
    exact_mod_cast Real.mul_self_sqrt (hlam i).le
  have hddInv : Matrix.diagonal d * Matrix.diagonal dInv = 1 := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1; funext i
    dsimp only [d, dInv, Pi.one_apply]
    exact_mod_cast mul_inv_cancel₀ (Real.sqrt_pos.mpr (hlam i)).ne'
  have hdInvd : Matrix.diagonal dInv * Matrix.diagonal d = 1 := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1; funext i
    dsimp only [d, dInv, Pi.one_apply]
    exact_mod_cast inv_mul_cancel₀ (Real.sqrt_pos.mpr (hlam i)).ne'
  have hS_sq : S * S = A := by
    calc
      S * S = U * (Matrix.diagonal d * (Uᴴ * U) * Matrix.diagonal d) * Uᴴ := by
            simp only [S, Matrix.mul_assoc]
      _ = U * (Matrix.diagonal d * Matrix.diagonal d) * Uᴴ := by
            rw [hU_mul', Matrix.mul_one]
      _ = U * Matrix.diagonal (RCLike.ofReal ∘ lam) * Uᴴ := by rw [hdd]
      _ = A := by
            have hspec := hA.isHermitian.spectral_theorem
            simpa [U, lam, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
              Matrix.mul_assoc] using hspec.symm
  have hmul1 : S * S_inv = 1 := by
    calc
      S * S_inv = U * (Matrix.diagonal d * (Uᴴ * U) * Matrix.diagonal dInv) * Uᴴ := by
            simp only [S, S_inv, Matrix.mul_assoc]
      _ = U * (Matrix.diagonal d * Matrix.diagonal dInv) * Uᴴ := by
            rw [hU_mul', Matrix.mul_one]
      _ = 1 := by rw [hddInv, Matrix.mul_one, hU_mul]
  have hmul2 : S_inv * S = 1 := by
    calc
      S_inv * S = U * (Matrix.diagonal dInv * (Uᴴ * U) * Matrix.diagonal d) * Uᴴ := by
            simp only [S, S_inv, Matrix.mul_assoc]
      _ = U * (Matrix.diagonal dInv * Matrix.diagonal d) * Uᴴ := by
            rw [hU_mul', Matrix.mul_one]
      _ = 1 := by rw [hdInvd, Matrix.mul_one, hU_mul]
  exact ⟨S, S_inv, hS_psd, hSinv_psd, hS_sq, hmul1, hmul2⟩

/-- Every positive-definite density matrix `σ` and CPTP channel `Φ` with positive-definite image
`Φ(σ)` admits a principal positive-semidefinite KMS square-root witness. -/
theorem exists_kmsRootWitness {n m r : ℕ} {σ : Matrix (Fin n) (Fin n) ℂ}
    (Φ : KrausChannel n m r) (hσ : σ.PosDef) (hΦσ : (Φ.apply σ).PosDef) :
    Nonempty (KMSRootWitness σ Φ) := by
  obtain ⟨S, _, hSpsd, _, hSsq, _, _⟩ := exists_posSemidef_sqrt_and_inv hσ
  obtain ⟨T, T_inv, hTpsd, hTinvpsd, hTsq, hTmul, hinvT⟩ := exists_posSemidef_sqrt_and_inv hΦσ
  exact ⟨⟨S, T, T_inv, hSpsd, hTpsd, hTinvpsd, hSsq, hTsq, hTmul, hinvT⟩⟩

/-- **True Non-Commutative Operator KMS Petz Recovery Map**:
`petzOp w Y = σ^(1/2) * Φ†((Φ σ)^(-1/2) * Y * (Φ σ)^(-1/2)) * σ^(1/2)`. -/
def petzOp {n m r : ℕ} {σ : Matrix (Fin n) (Fin n) ℂ} {Φ : KrausChannel n m r}
    (w : KMSRootWitness σ Φ) (Y : Matrix (Fin m) (Fin m) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  w.S * Φ.adjoint (w.T_inv * Y * w.T_inv) * w.S

/-- Explicit bundled CPTP Kraus representation of the operator KMS Petz recovery map with
Kraus operators `R_k = σ^(1/2) * E_kᴴ * (Φ σ)^(-1/2)`. -/
def petzChannel {n m r : ℕ} {σ : Matrix (Fin n) (Fin n) ℂ} {Φ : KrausChannel n m r}
    (w : KMSRootWitness σ Φ) : KrausChannel m n r where
  kraus k := w.S * (Φ.kraus k)ᴴ * w.T_inv
  tracePreserving := by
    have hterm (k : Fin r) :
        (w.S * (Φ.kraus k)ᴴ * w.T_inv)ᴴ * (w.S * (Φ.kraus k)ᴴ * w.T_inv) =
          w.T_inv * (Φ.kraus k * σ * (Φ.kraus k)ᴴ) * w.T_inv := by
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        w.S_herm.eq, w.T_inv_herm.eq, Matrix.mul_assoc]
      have hss : w.S * (w.S * ((Φ.kraus k)ᴴ * w.T_inv)) =
          σ * ((Φ.kraus k)ᴴ * w.T_inv) := by
        rw [← Matrix.mul_assoc, w.S_sq]
      rw [hss]
    simp_rw [hterm, ← Finset.sum_mul, ← Finset.mul_sum]
    change w.T_inv * Φ.apply σ * w.T_inv = 1
    rw [← w.T_sq, ← Matrix.mul_assoc w.T_inv w.T w.T, w.inv_mul_T, Matrix.one_mul, w.T_mul_inv]

lemma petzChannel_apply_eq_petzOp {n m r : ℕ} {σ : Matrix (Fin n) (Fin n) ℂ}
    {Φ : KrausChannel n m r} (w : KMSRootWitness σ Φ) (Y : Matrix (Fin m) (Fin m) ℂ) :
    (petzChannel w).apply Y = petzOp w Y := by
  unfold petzChannel KrausChannel.apply petzOp KrausChannel.adjoint
  simp only [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    w.S_herm.eq, w.T_inv_herm.eq, Matrix.mul_assoc]

/-- **Operator KMS Petz Recovery Exactness & CPTP Theorem**:
For any reference matrix `σ`, any CPTP Kraus channel `Φ`, and any KMS square-root witness `w`:
1. Exact reference-state recovery: `petzOp w (Φ.apply σ) = σ`.
2. Trace preservation: `(petzOp w Y).trace = Y.trace` for all `Y`.
3. Positivity and density-matrix preservation: `IsDensityMatrix Y → IsDensityMatrix (petzOp w Y)`.
4. Manifest complete positivity: `petzOp w` coincides with the bundled CPTP Kraus channel
   `petzChannel w`, preserving `PosSemidef` on every Kronecker extension `Fin d × Fin m`. -/
theorem petzOp_exact_recovery_and_cptp {n m r : ℕ} {σ : Matrix (Fin n) (Fin n) ℂ}
    {Φ : KrausChannel n m r} (w : KMSRootWitness σ Φ) :
    petzOp w (Φ.apply σ) = σ ∧
    (∀ Y, (petzOp w Y).trace = Y.trace) ∧
    (∀ Y, Y.PosSemidef → (petzOp w Y).PosSemidef) ∧
    (∀ Y, IsDensityMatrix Y → IsDensityMatrix (petzOp w Y)) ∧
    (∀ (d : ℕ) (Z : Matrix (Fin d × Fin m) (Fin d × Fin m) ℂ),
      Z.PosSemidef → ((petzChannel w).tensorIdApply d Z).PosSemidef) := by
  have hrec : petzOp w (Φ.apply σ) = σ := by
    unfold petzOp
    have hmid : w.T_inv * Φ.apply σ * w.T_inv = 1 := by
      rw [← w.T_sq, ← Matrix.mul_assoc w.T_inv w.T w.T, w.inv_mul_T, Matrix.one_mul, w.T_mul_inv]
    rw [hmid, Φ.adjoint_one, Matrix.mul_one, w.S_sq]
  refine ⟨hrec, ?_, ?_, ?_, fun d Z hZ => (petzChannel w).completelyPositive d hZ⟩
  · intro Y
    rw [← petzChannel_apply_eq_petzOp]
    exact (petzChannel w).trace_apply Y
  · intro Y hY
    rw [← petzChannel_apply_eq_petzOp]
    exact (petzChannel w).posSemidef_apply hY
  · intro Y hY
    rw [← petzChannel_apply_eq_petzOp]
    exact (petzChannel w).isDensityMatrix_apply hY

/-- **Witness-Free Canonical Existence of the Operator Petz Recovery CPTP Channel**:
For EVERY full-rank positive-definite matrix `σ` and EVERY CPTP Kraus channel `Φ`
mapping `σ` to a positive-definite image `Φ(σ)`, there exist the unique principal
positive-semidefinite KMS square-root witness `w : KMSRootWitness σ Φ` and a CPTP Kraus recovery
channel `R : KrausChannel m n r` whose action coincides everywhere with the canonical operator
KMS Petz map (`∀ Y, R.apply Y = petzOp w Y`), recovering `R.apply (Φ.apply σ) = σ`, preserving
trace and density matrices, and preserving positivity across all Kronecker extensions. -/
theorem exists_canonical_petz_recovery_channel {n m r : ℕ} {σ : Matrix (Fin n) (Fin n) ℂ}
    (Φ : KrausChannel n m r) (hσ : σ.PosDef) (hΦσ : (Φ.apply σ).PosDef) :
    ∃ (w : KMSRootWitness σ Φ) (R : KrausChannel m n r),
      (∀ w' : KMSRootWitness σ Φ, w' = w) ∧
      (∀ Y, R.apply Y = petzOp w Y) ∧
      R.apply (Φ.apply σ) = σ ∧
      (∀ Y, (R.apply Y).trace = Y.trace) ∧
      (∀ Y, IsDensityMatrix Y → IsDensityMatrix (R.apply Y)) ∧
      (∀ (d : ℕ) (Z : Matrix (Fin d × Fin m) (Fin d × Fin m) ℂ),
        Z.PosSemidef → (R.tensorIdApply d Z).PosSemidef) := by
  obtain ⟨w⟩ := exists_kmsRootWitness Φ hσ hΦσ
  have h := petzOp_exact_recovery_and_cptp w
  refine ⟨w, petzChannel w, fun w' => kmsRootWitness_unique w' w,
    petzChannel_apply_eq_petzOp w, ?_, ?_, ?_, h.2.2.2.2⟩
  · rw [petzChannel_apply_eq_petzOp]; exact h.1
  · intro Y; rw [petzChannel_apply_eq_petzOp]; exact h.2.1 Y
  · intro Y hY; rw [petzChannel_apply_eq_petzOp]; exact h.2.2.2.1 Y hY

/-! ### Genuine Non-Commutative `2 × 2` Qubit Separation Witness -/

/-- Full-rank diagonal qubit reference state `σ = diag(9 / 25, 16 / 25)`. -/
def qubitSigma : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal ![(9 / 25 : ℂ), (16 / 25 : ℂ)]

/-- Full-rank coherent Hadamard-basis qubit state `ρ = !![1/2, 1/4; 1/4, 1/2]` (`ρ * σ ≠ σ * ρ`). -/
def qubitRho : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(1 / 2 : ℂ), 1 / 4; 1 / 4, 1 / 2]

/-- Partial Z-dephasing qubit CPTP channel `Φ_Z(A) = (16 / 25) A + (9 / 25) Z A Z`. -/
def qubitPartialDephasing : KrausChannel 2 2 2 where
  kraus k :=
    if k = 0 then !![(4 / 5 : ℂ), 0; 0, 4 / 5] else !![(3 / 5 : ℂ), 0; 0, -(3 / 5)]
  tracePreserving := by
    ext i j
    simp only [Fin.sum_univ_two, Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.one_apply]
    fin_cases i <;> fin_cases j <;> norm_num

private lemma qubitPartialDephasing_apply (A : Matrix (Fin 2) (Fin 2) ℂ) :
    qubitPartialDephasing.apply A =
      !![A 0 0, (7 / 25 : ℂ) * A 0 1; (7 / 25 : ℂ) * A 1 0, A 1 1] := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  ext i j
  simp only [KrausChannel.apply, qubitPartialDephasing, Fin.sum_univ_two, Matrix.sum_apply,
    Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.isValue, ite_true, h10, ite_false]
  fin_cases i <;> fin_cases j <;> simp <;> ring

private lemma qubitPartialDephasing_adjoint (B : Matrix (Fin 2) (Fin 2) ℂ) :
    qubitPartialDephasing.adjoint B =
      !![B 0 0, (7 / 25 : ℂ) * B 0 1; (7 / 25 : ℂ) * B 1 0, B 1 1] := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  ext i j
  simp only [KrausChannel.adjoint, qubitPartialDephasing, Fin.sum_univ_two, Matrix.sum_apply,
    Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.isValue, ite_true, h10, ite_false]
  fin_cases i <;> fin_cases j <;> simp <;> ring

/-- Explicit rational principal positive-semidefinite KMS square-root witness for `qubitSigma`
under `qubitPartialDephasing`. -/
def qubitKMSWitness : KMSRootWitness qubitSigma qubitPartialDephasing where
  S := Matrix.diagonal ![(3 / 5 : ℂ), (4 / 5 : ℂ)]
  T := Matrix.diagonal ![(3 / 5 : ℂ), (4 / 5 : ℂ)]
  T_inv := Matrix.diagonal ![(5 / 3 : ℂ), (5 / 4 : ℂ)]
  S_psd := (Matrix.PosDef.diagonal fun i => by
    fin_cases i <;> exact (RCLike.pos_iff (K := ℂ)).mpr (by norm_num)).posSemidef
  T_psd := (Matrix.PosDef.diagonal fun i => by
    fin_cases i <;> exact (RCLike.pos_iff (K := ℂ)).mpr (by norm_num)).posSemidef
  T_inv_psd := (Matrix.PosDef.diagonal fun i => by
    fin_cases i <;> exact (RCLike.pos_iff (K := ℂ)).mpr (by norm_num)).posSemidef
  S_sq := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [qubitSigma, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  T_sq := by
    rw [qubitPartialDephasing_apply]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [qubitSigma, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  T_mul_inv := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two]
  inv_mul_T := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- Classical diagonal Bayes transpose embedding corresponding to applying DDF's classical
`QuantumChannelRedressAndPetzRecovery.recover` to the diagonal probabilities of `qubitRho` under
the identity classical channel induced on computational-basis diagonals by `qubitPartialDephasing`. -/
def classicalDiagBayesRecover : Matrix (Fin 2) (Fin 2) ℂ :=
  let p : Fin 2 → ℝ := fun i => if i = 0 then 9 / 25 else 16 / 25
  let q : Fin 2 → ℝ := fun _ => 1 / 2
  let W : Fin 2 → Fin 2 → ℝ := fun x y => if y = x then 1 else 0
  Matrix.diagonal fun i =>
    ((DDF.FrontierDiscovery.QuantumChannelRedressAndPetzRecovery.recover p W q i : ℝ) : ℂ)

/-- **Genuine Non-Commutative `2 × 2` Qubit Petz Separation Witness**:
1. Both `qubitSigma` and `qubitRho` are strictly positive-definite (`PosDef`) complex density
   matrices (`IsDensityMatrix`).
2. They genuinely fail to commute: `qubitRho * qubitSigma ≠ qubitSigma * qubitRho`.
3. The operator KMS Petz recovery map recovers `qubitSigma` exactly:
   `petzOp qubitKMSWitness (qubitPartialDephasing.apply qubitSigma) = qubitSigma`.
4. On the non-commuting state `qubitRho`, operator KMS Petz recovery produces a valid density
   matrix retaining strictly nonzero off-diagonal quantum coherence `49 / 2500 ≠ 0`, strictly
   separating coherent operator Petz recovery from classical diagonal Bayes transpose
   (`classicalDiagBayesRecover 0 1 = 0`, hence
   `petzOp qubitKMSWitness (qubitPartialDephasing.apply qubitRho) ≠ classicalDiagBayesRecover`). -/
theorem noncommutative_qubit_petz_separation_witness :
    qubitSigma.PosDef ∧ IsDensityMatrix qubitSigma ∧
    qubitRho.PosDef ∧ IsDensityMatrix qubitRho ∧
    qubitRho * qubitSigma ≠ qubitSigma * qubitRho ∧
    petzOp qubitKMSWitness (qubitPartialDephasing.apply qubitSigma) = qubitSigma ∧
    IsDensityMatrix (petzOp qubitKMSWitness (qubitPartialDephasing.apply qubitRho)) ∧
    petzOp qubitKMSWitness (qubitPartialDephasing.apply qubitRho) 0 1 = (49 / 2500 : ℂ) ∧
    classicalDiagBayesRecover 0 1 = 0 ∧
    petzOp qubitKMSWitness (qubitPartialDephasing.apply qubitRho) ≠ classicalDiagBayesRecover := by
  have hσ_pd : qubitSigma.PosDef := by
    apply Matrix.PosDef.diagonal
    intro i
    fin_cases i
    · exact (RCLike.pos_iff (K := ℂ)).mpr (by norm_num)
    · exact (RCLike.pos_iff (K := ℂ)).mpr (by norm_num)
  have hσ_tr : qubitSigma.trace = 1 := by
    simp [qubitSigma, Matrix.trace, Fin.sum_univ_two]; norm_num
  have hσ_dens : IsDensityMatrix qubitSigma := ⟨hσ_pd.posSemidef, hσ_tr⟩
  have hρ_pd : qubitRho.PosDef := by
    have hdecomp : qubitRho = Matrix.diagonal ![(1 / 4 : ℂ), (1 / 4 : ℂ)] +
        (1 / 4 : ℂ) • Matrix.vecMulVec (![1, 1] : Fin 2 → ℂ) (star (![1, 1] : Fin 2 → ℂ)) := by
      ext i j
      simp only [qubitRho, Matrix.add_apply, Matrix.diagonal_apply, Matrix.smul_apply,
        Matrix.vecMulVec_apply, Pi.star_apply, smul_eq_mul]
      fin_cases i <;> fin_cases j <;> norm_num
    rw [hdecomp]
    refine Matrix.PosDef.add_posSemidef ?_ ?_
    · apply Matrix.PosDef.diagonal
      intro i
      fin_cases i <;> exact (RCLike.pos_iff (K := ℂ)).mpr (by norm_num)
    · exact (Matrix.posSemidef_vecMulVec_self_star _).smul
        ((RCLike.nonneg_iff (K := ℂ)).mpr (by norm_num))
  have hρ_tr : qubitRho.trace = 1 := by
    simp [qubitRho, Matrix.trace, Fin.sum_univ_two]; norm_num
  have hρ_dens : IsDensityMatrix qubitRho := ⟨hρ_pd.posSemidef, hρ_tr⟩
  have hnoncomm : qubitRho * qubitSigma ≠ qubitSigma * qubitRho := by
    intro h
    have h01 := congrFun (congrFun h 0) 1
    simp only [qubitRho, qubitSigma, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.diagonal_apply] at h01
    norm_num at h01
  have hpetz := petzOp_exact_recovery_and_cptp qubitKMSWitness
  have hrec_dens : IsDensityMatrix (petzOp qubitKMSWitness (qubitPartialDephasing.apply qubitRho)) :=
    hpetz.2.2.2.1 _ (qubitPartialDephasing.isDensityMatrix_apply hρ_dens)
  have hcoh : petzOp qubitKMSWitness (qubitPartialDephasing.apply qubitRho) 0 1 =
      (49 / 2500 : ℂ) := by
    unfold petzOp
    rw [qubitPartialDephasing_apply, qubitPartialDephasing_adjoint]
    simp only [qubitKMSWitness, qubitRho, Matrix.mul_apply, Matrix.diagonal_apply,
      Fin.sum_univ_two, Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  have hdiag01 : classicalDiagBayesRecover 0 1 = 0 := by
    simp [classicalDiagBayesRecover]
  have hsep : petzOp qubitKMSWitness (qubitPartialDephasing.apply qubitRho) ≠
      classicalDiagBayesRecover := by
    intro h
    have h01 := congrFun (congrFun h 0) 1
    rw [hcoh, hdiag01] at h01
    norm_num at h01
  exact ⟨hσ_pd, hσ_dens, hρ_pd, hρ_dens, hnoncomm, hpetz.1, hrec_dens, hcoh, hdiag01, hsep⟩

end NonCommutativeOperatorPetz

/-! ## Section 5: Witness Gates, Transfer Catalog, and Master Synthesis -/

open DDF.FrontierDiscovery.OptimalTransportKantorovichWassersteinDuality
open DDF.FrontierDiscovery.EpistemicLogicCommonKnowledgeAumannAgreement
open DDF.FrontierDiscovery.BayesianPersuasionKamenicaGentzkow
open DDF.UnifiedReality.JusticeAndInstitutions.AntiCaptureVerificationAndOpacity (channelTV)
open DDF.UnifiedReality.JusticeAndInstitutions.DynamicalPhasesDisclosureAndSolvency (cost pay)
open DDF.UnifiedReality.CrossLayerSpine.CrossGeneratorCouplings (posteriorMovement)

#ddf_witness cvar_wasserstein_amplification_bound :
    letI : MetricSpace (Fin 2) := lineMetric 2
    |cvar (fin2Law 0 le_rfl zero_le_one) fin2Loss (1 / 4) -
      cvar (fin2Law (1 / 4) (by norm_num) (by norm_num)) fin2Loss (1 / 4)| ≤
      (1 / 4 : ℝ)⁻¹ * wasserstein1 (fin2Law 0 le_rfl zero_le_one)
        (fin2Law (1 / 4) (by norm_num) (by norm_num)) :=
  letI : MetricSpace (Fin 2) := lineMetric 2
  cvar_wasserstein_amplification_bound (fin2Law 0 le_rfl zero_le_one)
    (fin2Law (1 / 4) (by norm_num) (by norm_num)) fin2Loss
    (by norm_num) (by norm_num) fin2Loss_isOneLipschitz

#ddf_witness fisher_pigou_myerson_exact_identity :
    let μ : Belief := ⟨1 / 2, by norm_num, by norm_num⟩
    let π := bscExperiment (1 / 4) (by norm_num) (by norm_num)
    ∃ τ : PosteriorLaw (Fin 2),
      Induces μ π τ ∧
      τ.expect cost - cost μ = (μ.val * (1 - μ.val)) ^ 2 * fisherInfo π μ ∧
      τ.expect cost - cost μ = 1 / 16 := by
  let μ : Belief := ⟨1 / 2, by norm_num, by norm_num⟩
  let π := bscExperiment (1 / 4) (by norm_num) (by norm_num)
  obtain ⟨τ, hi⟩ := experiment_induces_law μ π
  let R := DDF.Economics.MechanismDesignAndIncentiveCompatibility.highestBidRule (ι := Bool)
  have h := fisher_pigou_myerson_exact_identity R true hi (by norm_num [μ])
  have hF : fisherInfo π μ = 1 := by
    simp only [fisherInfo, signalMass, π, bscExperiment, μ, Fin.sum_univ_two]
    norm_num
  refine ⟨τ, hi, h.1, ?_⟩
  rw [h.1, hF]
  norm_num [μ]

#ddf_witness dobrushin_sdpi_posteriorMovement_contraction :
    let μ : Belief := ⟨1 / 2, by norm_num, by norm_num⟩
    let π := bscExperiment (1 / 4) (by norm_num) (by norm_num)
    let K : Fin 2 → Row (Fin 2) := fun b => π (b == 1)
    ∃ τ τ' : PosteriorLaw (Fin 2),
      Induces μ π τ ∧
      Induces μ (garbleExperiment π K) τ' ∧
      dobrushinCoeff K = 1 / 2 ∧
      posteriorMovement μ τ = 1 / 4 ∧
      posteriorMovement μ τ' = 1 / 8 ∧
      posteriorMovement μ τ' ≤ dobrushinCoeff K * posteriorMovement μ τ := by
  let μ : Belief := ⟨1 / 2, by norm_num, by norm_num⟩
  let π := bscExperiment (1 / 4) (by norm_num) (by norm_num)
  let K : Fin 2 → Row (Fin 2) := fun b => π (b == 1)
  obtain ⟨τ, hi⟩ := experiment_induces_law μ π
  obtain ⟨τ', hi'⟩ := experiment_induces_law μ (garbleExperiment π K)
  have hdob : dobrushinCoeff K = 1 / 2 := by
    apply le_antisymm
    · refine Finset.sup'_le _ _ fun ⟨i, j⟩ _ => ?_
      fin_cases i <;> fin_cases j <;>
        simp [channelTV, K, π, bscExperiment, Fin.sum_univ_two] <;> norm_num
    · have h01 : channelTV (K 0) (K 1) = 1 / 2 := by
        simp [channelTV, K, π, bscExperiment, Fin.sum_univ_two]; norm_num
      rw [← h01]
      exact Finset.le_sup' (fun p : Fin 2 × Fin 2 => channelTV (K p.1) (K p.2))
        (Finset.mem_univ (0, 1))
  have hm1 : posteriorMovement μ τ = 1 / 4 := by
    rw [DDF.UnifiedReality.CrossLayerSpine.CrossGeneratorCouplings.posteriorMovement_eq_channelTV hi]
    simp [channelTV, π, bscExperiment, μ, Fin.sum_univ_two]
    norm_num
  have hm2 : posteriorMovement μ τ' = 1 / 8 := by
    rw [DDF.UnifiedReality.CrossLayerSpine.CrossGeneratorCouplings.posteriorMovement_eq_channelTV hi']
    simp [channelTV, garbleExperiment, garbleRow, K, π, bscExperiment, μ, Fin.sum_univ_two]
    norm_num
  exact ⟨τ, τ', hi, hi', hdob, hm1, hm2,
    (dobrushin_sdpi_posteriorMovement_contraction K hi hi').2.2.2⟩

#ddf_witness petzOp_exact_recovery_and_cptp :
    petzOp qubitKMSWitness (qubitPartialDephasing.apply qubitSigma) = qubitSigma ∧
    (petzOp qubitKMSWitness (qubitPartialDephasing.apply qubitRho)).trace =
      (qubitPartialDephasing.apply qubitRho).trace := by
  have h := petzOp_exact_recovery_and_cptp qubitKMSWitness
  exact ⟨h.1, h.2.1 _⟩

/-- Helper registering a verified cross-layer constraint transfer. -/
private def w7Transfer (id : String) (source target : CanonicalNode)
    (law result : Lean.Name) (kind : TransferKind)
    (eliminates : List String) (pricesOrShapes leavesOpen regime : String) :
    ConstraintTransfer :=
  ⟨id, source, target, law.toString, result.toString, kind,
    eliminates, pricesOrShapes, leavesOpen, regime⟩

/-- Six cross-layer constraint transfers prefixed `"XFER.W7TFP."`, covering
`.forbids`, `.prices`, `.shapes`, and `.leavesOpen`. -/
def wave7TailRiskFisherPetzTransfers : List ConstraintTransfer :=
  [ w7Transfer "XFER.W7TFP.CVAR_AMP" .r4_regulatoryTarget .r7_consciousWelfare
      ``cvar_wasserstein_amplification_bound ``cvar_fin2_amplification_attainment .prices
      ["Treating small mean-report disagreement as a guarantee against large catastrophic CVaR disagreement"]
      "Tail-risk CVaR divergence is bounded by W_1 / ε, with equality attainable sharply on Fin 2 for every 0 < ε < 1 and 0 < gap ≤ ε."
      "Which tail fraction ε is operationally material in a given domain."
      "Finite metric spaces with 1-Lipschitz loss functions and tail level 0 < ε < 1."
  , w7Transfer "XFER.W7TFP.COPULA_CLIFF" .informationalQuantumSubstrate .r4_regulatoryTarget
      ``hyperrectVol_frechetLowerFun_half_one ``not_exists_least_of_three_le .forbids
      ["Existence of a single universal worst-case safeguard d-copula in dimensions d ≥ 3"]
      "The Frechet lower function W_d assigns negative volume 1 - d / 2 to [1/2, 1]^d for every d ≥ 3."
      "Anchor-dependent worst-case modular-shift copulas for specific evaluation vectors."
      "Multivariate d-copulas on [0, 1]^d with d ≥ 3."
  , w7Transfer "XFER.W7TFP.SKLAR_BLIND" .r4_regulatoryTarget .r8_moralObligation
      ``sklar_bernoulliDiag_of_half ``binary_sklar_tail_dependence_blindness .leavesOpen
      ["Unique recovery of continuous upper tail dependence from a discrete 2 x 2 binary audit table"]
      "Distinct symmetric 2-copulas with λ_U = 1 and λ_U = 0 induce the identical Bernoulli diagonal law (1/2, 0; 0, 1/2)."
      "Continuous extreme-tail copula structure whenever only binary threshold audits are observed."
      "Discrete atomic marginals evaluated via Sklar representation on [0, 1]^2."
  , w7Transfer "XFER.W7TFP.FISHER_PIGOU" .informationalQuantumSubstrate .r6_organismicGoal
      ``fisher_pigou_myerson_exact_identity ``bsc_quarter_fisher_pigou_auction_witness .prices
      ["Treating Pigou quadratic routing surplus or two-bidder uniform-rival quadratic Myerson auction excess (pay R i q = q^2 / 2) as divorced from marginal Fisher information"]
      "For Pigou routing cost (1 - q + q^2) and two-bidder uniform-rival quadratic second-price payment pay R i q = q^2 / 2, Pigou surplus and twice auction payment excess both equal (μ * (1 - μ))^2 * fisherInfo π μ."
      "Non-quadratic Myerson payment rules (such as t(q) = 2 * q^3 / 3) and higher-order skewness beyond quadratic variance geometry."
      "Finite binary-state persuasion experiments at interior prior μ ∈ (0, 1) with Pigou quadratic routing cost and two-bidder uniform-rival second-price payment pay R i q = q^2 / 2."
  , w7Transfer "XFER.W7TFP.DOBRUSHIN_BROJA" .r2_causalRole .r4_regulatoryTarget
      ``blackwell_sufficient_implies_brojaUI_zero ``noisy_preserves_free_broja_causal_emergence_separation .shapes
      ["Equating macro causal emergence exclusively with deterministic Preserves transitions"]
      "Dobrushin contracts movement by max pairwise TV, while Blackwell lumpability drives BROJA UI to zero even on noisy channels."
      "Partial synergy and non-zero unique information decomposition when lumpability fails."
      "Finite Markov channels with stochastic garblings and coarse-grained macro partitions."
  , w7Transfer "XFER.W7TFP.QUANTUM_PETZ" .informationalQuantumSubstrate .r2_causalRole
      ``petzOp_exact_recovery_and_cptp ``noncommutative_qubit_petz_separation_witness .forbids
      ["Reducing non-commutative quantum Petz recovery to classical diagonal Bayes reversal"]
      "Principal-root operator KMS Petz recovery is CPTP, recovers σ whenever both σ and Φ(σ) are positive definite, and retains nonzero off-diagonal coherence (49 / 2500) on the partial-dephasing qubit witness."
      "Approximate Petz fidelity bounds for non-sufficient channels with positive relative entropy drop."
      "Finite-dimensional complex density matrices under CPTP Kraus channels where both σ and Φ(σ) are positive definite."
  ]

/-- Structural catalog check for `wave7TailRiskFisherPetzTransfers`: verifies unique bridge IDs,
entry count `6`, `"XFER.W7TFP."` prefix conformance, and coverage of all four `TransferKind`
constructors (structural metadata invariants only, not semantic entailment of prose fields). -/
theorem wave7TailRiskFisherPetzTransfers_verified :
    (wave7TailRiskFisherPetzTransfers.map ConstraintTransfer.bridgeId).Nodup ∧
    wave7TailRiskFisherPetzTransfers.length = 6 ∧
    (∀ t ∈ wave7TailRiskFisherPetzTransfers, t.bridgeId.toList.take 11 = "XFER.W7TFP.".toList) ∧
    ∀ k : TransferKind, (wave7TailRiskFisherPetzTransfers.map ConstraintTransfer.kind).contains k := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  intro k
  cases k <;> decide

/-- **Master Synthesis Theorem (`levelParams = []`)**:
Unites all four collisions (cell-localized Aumann-Wasserstein + Talagrand `T_1` + sharp `1/ε`
CVaR amplification, `d ≤ 2` vs. `d ≥ 3` copula cliff + binary Sklar tail-dependence blindness,
exact Fisher-Pigou-Myerson identity + Dobrushin SDPI contraction + `Preserves`-free noisy
BROJA-Blackwell causal emergence, and true non-commutative operator KMS Petz recovery) with
the structurally checked six-entry `"XFER.W7TFP."` transfer catalog. -/
theorem wave7_tail_risk_aumann_fisher_petz_master :
    (type_of% @cell_localized_aumann_wasserstein_talagrand_bound.{0}) ∧
    (type_of% @localized_aumann_global_lipschitz_failure_witness) ∧
    (type_of% @cvar_wasserstein_amplification_bound.{0}) ∧
    (type_of% @cvar_fin2_amplification_attainment) ∧
    (type_of% @hyperrectVol_frechetLowerFun_half_one) ∧
    (type_of% @hyperrectVol_frechetLowerFun_three) ∧
    (type_of% @isMultivariateCopula_frechetLowerFun_iff) ∧
    (type_of% @modularShiftCopula_self) ∧
    (type_of% @not_exists_least_of_three_le) ∧
    (type_of% @binary_sklar_tail_dependence_blindness) ∧
    (type_of% @fisher_pigou_myerson_exact_identity.{0}) ∧
    (type_of% @bsc_quarter_fisher_pigou_auction_witness) ∧
    (type_of% @dobrushin_sdpi_posteriorMovement_contraction.{0, 0}) ∧
    (type_of% @blackwell_sufficient_implies_brojaUI_zero.{0, 0, 0}) ∧
    (type_of% @macroLumpable_implies_brojaUI_zero) ∧
    (type_of% @noisy_preserves_free_broja_causal_emergence_separation) ∧
    (type_of% @exists_kmsRootWitness) ∧
    (type_of% @petzOp_exact_recovery_and_cptp) ∧
    (type_of% @exists_canonical_petz_recovery_channel) ∧
    (type_of% @noncommutative_qubit_petz_separation_witness) ∧
    (type_of% @wave7TailRiskFisherPetzTransfers_verified) :=
  ⟨@cell_localized_aumann_wasserstein_talagrand_bound.{0},
    @localized_aumann_global_lipschitz_failure_witness,
    @cvar_wasserstein_amplification_bound.{0},
    @cvar_fin2_amplification_attainment,
    @hyperrectVol_frechetLowerFun_half_one,
    @hyperrectVol_frechetLowerFun_three,
    @isMultivariateCopula_frechetLowerFun_iff,
    @modularShiftCopula_self,
    @not_exists_least_of_three_le,
    @binary_sklar_tail_dependence_blindness,
    @fisher_pigou_myerson_exact_identity.{0},
    @bsc_quarter_fisher_pigou_auction_witness,
    @dobrushin_sdpi_posteriorMovement_contraction.{0, 0},
    @blackwell_sufficient_implies_brojaUI_zero.{0, 0, 0},
    @macroLumpable_implies_brojaUI_zero,
    @noisy_preserves_free_broja_causal_emergence_separation,
    @exists_kmsRootWitness,
    @petzOp_exact_recovery_and_cptp,
    @exists_canonical_petz_recovery_channel,
    @noncommutative_qubit_petz_separation_witness,
    @wave7TailRiskFisherPetzTransfers_verified⟩

#ddf_audit_frontier_module {
  label := "Tail-Risk Aumann Disagreement and Fisher Persuasion"
  master := some ``wave7_tail_risk_aumann_fisher_petz_master
  auditNonVacuous := true
  checkAllLocalStructures := true
  transfers := AuditTransfer.ofList wave7TailRiskFisherPetzTransfers
  reachabilityMode := .transitiveDdfThmPruned
  bridgeIdPrefix := "XFER.W7TFP."
  -- Standalone pure-math targets (`not_exists_least_of_three_le`, `binary_sklar_tail_dependence_blindness`, `noncommutative_qubit_petz_separation_witness`) invoke zero imported DDF theorems.
  requireImportedSources := false
  requireLocalTargets := true
  requireAllFourKinds := true
  expectedTransferCount := some 6
}

end

end DDF.UnifiedReality.HingesAndCalibration.TailRiskAumannDisagreementAndFisherPersuasion
