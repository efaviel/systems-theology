/-
  DDF.UnifiedReality.CombinatoricsAndGraphs.SheafCohomologyBraessBorelCantelliAndSpeedLimit
  Discipline: Systems Theology | Elijah Faviel

  Cross-Model Convergence Frontier uniting five coupled formal architectures:
  1. Universal finite 1-dimensional cellular sheaf cohomology over `ℚ` (`H0`, `H1`,
     sheaf Laplacian `L_F = δ⁰ᵀ ∘ δ⁰`, exact rank-nullity, Euler-Poincare identity,
     Hodge harmonicity `ker L_F = H0`, and cellular sheaf encodings of stemma
     crossing triples with `det = -2` integral parity obstruction, the List-Pettit
     discursive dilemma, and automorphism-induced semantic re-grounding).
  2. Exact 4-node AC/Kuramoto power-grid Braess's paradox countermodel inside
     `GridPhaseSynchronizationAndFaultCurrent`: every nonzero-injection equilibrium
     requires strictly positive active inter-node dissipation
     (`network_fault_dissipation_decomposition`), adding link `(1, 2)` exhibits a
     genuine conductance phase transition (strict-margin equilibria for all
     `0 ≤ C < 1 / 20`, witnessed explicitly at `C = 0` and `C = 1 / 40`, versus
     complete nonexistence of equilibrium for all `C ≥ 1`), while exact weighted
     and unweighted Laplacian spectral gaps increase monotonically in `C`
     (`λ₂(C) = min 2 (2 + C - √((1 - C)^2 + 1))`).
  3. Borel-Cantelli revelation-vs-lawfulness complementarity wall uniting
     `AuditedCascadeInfiniteScheduleZeroOneLaw` and
     `VanishingRateMiracleSummabilityDichotomy` on a shared rate sequence `δ` over
     an independent Bernoulli product space, plus the exact `1 / (2t)` critical
     fading-archive first-hit dichotomy (`Pr(no hit before n) = centralBinom n / 4^n`,
     `Pr(T < ∞) = 1`, and `E[T] = ∞` via the exact tail-sum formula).
  4. Activity-based discrete Wasserstein thermodynamic speed limit (clearly
     distinguished from Vu & Saito's dynamical state-mobility variational identity)
     over sparse-support `JumpStepLaw` chains, coupled to `SharedHouseholdBudget`
     on the shared interval `τ = B.b - B.a` (with concrete `W₁ = 3/8, τ = 1,
     headroom = 1/4, τ_crit = 9/8` collapse witness), to Aumann disagreement on
     nontrivial proper common-knowledge components, and to bearer-preserving dated
     redress entropy floors, paired with Cantillon `!`-dilution expropriation where
     outsider credit invariance `d.OnlyTo insiders` is derived directly from CLL
     ledger budget laws.
  5. Six direct pruned proof-body constraint transfers (`XFER.W10SBC.*`),
     monomorphic master theorem (`levelParams = []`), non-degenerate constructive
     witnesses, non-vacuity checks, and compile-time kernel hygiene and pruning
     audit.

-/

import DDF.UnifiedReality.CombinatoricsAndGraphs.RamanujanHalfCutExpanderRoutingAndHallLenses
import DDF.FrontierDiscovery.NormalizationOfDevianceAndDiscursiveDilemma
import DDF.FrontierDiscovery.FiniteVocabularyCompressionAndFramingReversal
import DDF.FrontierDiscovery.GridPhaseSynchronizationAndFaultCurrent
import DDF.FrontierDiscovery.AuditedCascadeInfiniteScheduleZeroOneLaw
import DDF.FrontierDiscovery.VanishingRateMiracleSummabilityDichotomy
import DDF.FrontierDiscovery.ObservedCurrentTURAndRedundantResetHeat
import DDF.FrontierDiscovery.BearerPreservingOptimalTransportRedress
import DDF.FrontierDiscovery.AumannWassersteinDisagreementBound
import DDF.UnifiedReality.MetaphysicsAndTheology.FourPillarsAndSharedBudgetCoupling
import DDF.Economics.MonetaryStabilityInflationAndCantillonEffects
import DDF.FrontierDiscovery.SubstructuralDeonticLinearLogicOfMoralDebt
import DDF.Reality.TypedBridgeConstitution
import DDF.Meta.KernelHygieneAndVacuityAudit
import Mathlib.Probability.BorelCantelli

/-!
# Convergence Frontier: Cellular Sheaf Cohomology, AC Braess Paradox, Borel-Cantelli Wall, Activity-Based Optimal-Transport Speed Limit, and Cantillon Linear Dilution

This module builds a five-part coupled formal architecture inside systems theology and multi-layer mathematical physics, information
theory, and substructural ethics.

1. **Section 1 (Cellular Sheaf Cohomology Engine and Three-Domain Encodings):**
   Defines finite 1-dimensional cellular sheaves `CellularSheaf V E` over `ℚ`, the
   coboundary map `δ⁰`, zeroth and first cohomology `H0` and `H1`, and the sheaf
   Laplacian `L_F = δ⁰ᵀ ∘ δ⁰`. Proves exact rank-nullity, Euler-Poincare
   `finrank H0 - finrank H1 = |V| - |E|`, Hodge harmonicity `ker L_F = H0`, and
   vanishing-surjectivity equivalence, then exhibits explicit cellular sheaf
   encodings across stemma crossing triples (`crossing_minor`, `det = -2`, integral
   parity obstruction), List-Pettit discursive-dilemma majorities, and
   center-shifting semantic re-grounding, with explicit nonzero sections and
   obstructed `H¹` classes.
2. **Section 2 (AC Power-Grid Braess Paradox Countermodel):**
   Proves via `network_fault_dissipation_decomposition` that any nonzero-injection
   AC equilibrium requires strictly positive active inter-node dissipation, then
   exhibits a 4-node AC/Kuramoto conductance phase transition: for every
   `0 ≤ C < 1 / 20` (witnessed explicitly at `C = 0` and `C = 1 / 40`), the network
   possesses a strict-margin equilibrium (`|sin Δφ| < 1`), whereas for every
   `C ≥ 1` no synchronous equilibrium exists across all `θ : Fin 4 → ℝ` even though
   both the exact weighted Laplacian spectral gap
   `λ₂(C) = min 2 (2 + C - √((1 - C)^2 + 1))` and the unweighted support-graph gap
   increase monotonically with link addition.
3. **Section 3 (Borel-Cantelli Revelation-vs-Lawfulness Wall and Critical Fading Archive):**
   Couples independent Bernoulli intervention schedules `scheduleLaw rate` with
   `AuditedCascadeInfiniteScheduleZeroOneLaw` and `VanishingRateMiracleSummabilityDichotomy`
   via Mathlib's First and Second Borel-Cantelli Lemmas, proving that no rate sequence
   can simultaneously sustain a positive lawful-order likelihood floor and achieve
   almost-sure cascade recovery. Also proves the exact critical fading-archive
   first-hit dichotomy: `Pr(no hit before n) = centralBinom n / 4 ^ n`,
   `Pr(firstHitTime < ∞) = 1`, `∫⁻ firstHitTime = ∞`, and `PainPanel` likelihood
   collapse to `0`, paired with a strictly positive finite-prefix coin panel
   realizing both `2 ^ (-(i + 1))` and `1 / (2 * (i + 1))`.
4. **Section 4 (Activity-Based Discrete Wasserstein Speed Limit and Cantillon Linear Dilution):**
   Derives the activity-based discrete Wasserstein-1 thermodynamic speed limit
   `2 * W_1^2 ≤ L^2 * A_total * Σ_total` over sparse-support `JumpStepLaw` chains
   from `ObservedCurrentTURAndRedundantResetHeat` and Kantorovich-Rubinstein
   duality (distinguished from Vu & Saito's dynamical state-mobility variational
   identity), couples `Σ_total` on the shared interval `τ = B.b - B.a` into
   `SharedHouseholdBudget` (with concrete `W₁ = 3/8, τ = 1, headroom = 1/4,
   τ_crit = 9/8` collapse witness), proves separate coupled entropy floors for
   Aumann disagreement on proper common-knowledge components and bearer-preserving
   dated redress, and proves that any CLL-valid insider `!`-minting plan derives
   `d.OnlyTo insiders` from the ledger budget proof and confiscates exact real
   purchasing power from outsiders unless issuance is pro rata.
5. **Section 5 (Transfers, Monomorphic Master, Witnesses, and Kernel Audit):**
   Packages six direct pruned proof-body transfers (`XFER.W10SBC.*`) spanning all four
   `TransferKind` modes, a universe-monomorphic master theorem (`levelParams = []`),
   non-degenerate constructive witnesses, non-vacuity checks, and a compile-time
   pruning and hygiene audit.
-/

namespace DDF.UnifiedReality.CombinatoricsAndGraphs.SheafCohomologyBraessBorelCantelliAndSpeedLimit

open Filter MeasureTheory ProbabilityTheory Set Finset
open scoped BigOperators Topology NNReal ENNReal Matrix

open DDF.UnifiedReality.CombinatoricsAndGraphs.RamanujanHalfCutExpanderRoutingAndHallLenses
  (crossingRows crossing_minor)
open DDF.UnifiedReality.CombinatoricsAndGraphs.RamanujanHalfCutExpanderRoutingAndHallLenses.Incidence
  (finsetFamilyIncidence)
open DDF.FrontierDiscovery.SpectralGraphExpanderMixingAndCheegerBounds
  (spectralGap rayleigh quadratic_form_identity spectralGap_has_eigenvector
   spectralGap_le_rayleigh)
open DDF.FrontierDiscovery.NormalizationOfDevianceAndDiscursiveDilemma
  (Ballot ConsistentBallot propMajority discursive_dilemma_for_all_n_ge_three)
open DDF.FrontierDiscovery.FiniteVocabularyCompressionAndFramingReversal
  (regrounding_preserves_relations_and_shifts_center cycleAdj rot4 cycleAdj_rot4)
open DDF.FrontierDiscovery.GridPhaseSynchronizationAndFaultCurrent
  (syncTorque nodeNetTorque totalNetworkPowerInjection networkBusFault
   networkInterNodeDissipation network_fault_dissipation_decomposition
   phasorMismatchSq phasorMismatchSq_eq_voltage_and_phase phasorMismatchSq_nonneg)
open DDF.FrontierDiscovery.EpistemicLockInAndPolarizationPhaseTransition
  (Accuracy Stream law)
open DDF.FrontierDiscovery.AuditedCascadeInfiniteScheduleZeroOneLaw
  (auditedPosteriorError finite_schedule_freezes
   audited_cascade_consistent_iff_infinite_schedule)
open DDF.FrontierDiscovery.FifthHingePreHumanAnimalPainAndFullHiddenness
  (PainPanel likelihoodRatio stepRatio)
open DDF.FrontierDiscovery.VanishingRateMiracleSummabilityDichotomy
  (vanishing_rate_prod_bound divergent_sum_collapses_to_zero
   positive_floor_implies_summable_and_budget positive_floor_iff_summable_interventions)
open DDF.FrontierDiscovery.QuantumThermodynamicUncertaintyRelation
  (PathLaw logarithmic_mean_bound)
open DDF.FrontierDiscovery.ObservedCurrentTURAndRedundantResetHeat
  (full_current_optimum)
open DDF.FrontierDiscovery.OptimalTransportKantorovichWassersteinDuality
  (Probability IsCoupling dualValue dualValue_eq_sum IsOneLipschitz
   wasserstein1 wasserstein1_nonneg wasserstein1_triangle wasserstein1_isGreatest_dual
   kantorovich_rubinstein_strong_duality)
open DDF.FrontierDiscovery.BearerPreservingOptimalTransportRedress
  (DatedUnits bearerCount bearers totalDelay cutDiscrepancy
   least_bearer_preserving_delay_cost swappedClaims swappedReceipts
   swapped_delivery_separation dateLaw)
open DDF.FrontierDiscovery.AumannWassersteinDisagreementBound
  (conditionalLaw ReportsWithin common_component_report_gap_le_wasserstein)
open DDF.FrontierDiscovery.EpistemicLogicCommonKnowledgeAumannAgreement
  (Prior CommonKnowledge meet cell)
open DDF.UnifiedReality.MetaphysicsAndTheology.FourPillarsAndSharedBudgetCoupling
  (SharedHouseholdBudget shared_budget_squeeze_forces_care_and_consent_collapse
   mkHouseholdDecision squeezeHouseholdEnv)
open DDF.UnifiedReality.MindBioAndFormation.ThermoBioEconCoupling (ProtectedPayoff)
open DDF.Economics.InequalityGiniAtkinsonAndPovertyFloors (povertyGap)
open DDF.CorruptionAndFormation.GenerationalTraumaAndTransmission (Environment Support)
open DDF.MindAndLanguage.PredictiveMindAndAttention (Allocation Channel)
open DDF.LawAndEthics.ContractConsentCoercionAndDuress (Decision Response ValidConsent)
open DDF.Economics.MonetaryStabilityInflationAndCantillonEffects
  (Economy Issue)
open DDF.FrontierDiscovery.SubstructuralDeonticLinearLogicOfMoralDebt
  (Entry Source Ledger IntegerValid demand deliveries weight
   ledger_iff ledger_iff_integerValid budget)
open DDF.Reality.TypedBridgeConstitution
  (ConstraintTransfer TransferKind)

noncomputable section

/-! ## Section 1: Universal Finite Cellular Sheaf Cohomology Engine and Three-Domain Unification -/

section CellularSheafCohomology

/-- A finite 1-dimensional cellular sheaf over `ℚ` with scalar vertex and edge
stalks `ℚ`, edge incidence endpoints `src, dst : E → V`, and linear restriction
weights `wSrc, wDst : E → ℚ`. -/
structure CellularSheaf (V E : Type) where
  /-- Source vertex of each 1-cell (edge). -/
  src : E → V
  /-- Target vertex of each 1-cell (edge). -/
  dst : E → V
  /-- Restriction map scalar from `src e` into edge stalk `e`. -/
  wSrc : E → ℚ
  /-- Restriction map scalar from `dst e` into edge stalk `e`. -/
  wDst : E → ℚ

namespace CellularSheaf

variable {V E : Type} (F : CellularSheaf V E)

/-- Exact sheaf coboundary linear map `δ⁰ : (V → ℚ) →ₗ[ℚ] (E → ℚ)` given by
`(δ⁰ x) e = wDst e * x (dst e) - wSrc e * x (src e)`. -/
def coboundary : (V → ℚ) →ₗ[ℚ] (E → ℚ) where
  toFun x e := F.wDst e * x (F.dst e) - F.wSrc e * x (F.src e)
  map_add' x y := by
    funext e
    simp only [Pi.add_apply]
    ring
  map_smul' c x := by
    funext e
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

/-- Zeroth cellular sheaf cohomology `H⁰(F) = ker δ⁰`: space of global sections. -/
abbrev H0 : Submodule ℚ (V → ℚ) := LinearMap.ker F.coboundary

/-- First cellular sheaf cohomology `H¹(F) = (E → ℚ) ⧸ im δ⁰`: space of
cohomological gluing obstructions. -/
abbrev H1 : Type := (E → ℚ) ⧸ LinearMap.range F.coboundary

/-- Canonical cohomology class `[c] ∈ H¹(F)` of a 1-cochain `c : E → ℚ`. -/
def cohomClass (c : E → ℚ) : F.H1 := Submodule.Quotient.mk c

theorem cohomClass_eq_zero_iff (c : E → ℚ) :
    F.cohomClass c = 0 ↔ ∃ x : V → ℚ, F.coboundary x = c := by
  change Submodule.Quotient.mk c = 0 ↔ _
  rw [Submodule.Quotient.mk_eq_zero]
  rfl

section FiniteSheaf

variable [Fintype V] [DecidableEq V] [Fintype E]

/-- Exact inner-product transpose `δ⁰ᵀ : (E → ℚ) →ₗ[ℚ] (V → ℚ)` of `F.coboundary`. -/
def coboundaryAdj : (E → ℚ) →ₗ[ℚ] (V → ℚ) where
  toFun y v :=
    (∑ e : E, if F.dst e = v then F.wDst e * y e else 0) -
      ∑ e : E, if F.src e = v then F.wSrc e * y e else 0
  map_add' y z := by
    funext v
    simp only [Pi.add_apply, mul_add, ite_add_zero, Finset.sum_add_distrib]
    ring
  map_smul' c y := by
    funext v
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    have h1 : ∀ e : E, (if F.dst e = v then F.wDst e * (c * y e) else 0) =
        c * (if F.dst e = v then F.wDst e * y e else 0) := fun e => by
      split_ifs <;> ring
    have h2 : ∀ e : E, (if F.src e = v then F.wSrc e * (c * y e) else 0) =
        c * (if F.src e = v then F.wSrc e * y e else 0) := fun e => by
      split_ifs <;> ring
    simp_rw [h1, h2, ← Finset.mul_sum]
    ring

/-- Sheaf Laplacian `L_F := δ⁰ᵀ ∘ δ⁰ : (V → ℚ) →ₗ[ℚ] (V → ℚ)`. -/
def laplacian : (V → ℚ) →ₗ[ℚ] (V → ℚ) := F.coboundaryAdj.comp F.coboundary

/-- Exact adjointness between `δ⁰` and `δ⁰ᵀ` under the standard `ℚ`-dot product. -/
theorem coboundary_adjoint_inner (x : V → ℚ) (y : E → ℚ) :
    ∑ v : V, x v * F.coboundaryAdj y v = ∑ e : E, F.coboundary x e * y e := by
  have hdst :
      ∑ v : V, x v * (∑ e : E, if F.dst e = v then F.wDst e * y e else 0) =
        ∑ e : E, F.wDst e * x (F.dst e) * y e := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => ?_
    have hterm : ∀ v : V, x v * (if F.dst e = v then F.wDst e * y e else 0) =
        if F.dst e = v then F.wDst e * x (F.dst e) * y e else 0 := fun v => by
      split_ifs with h
      · subst h; ring
      · ring
    simp [hterm]
  have hsrc :
      ∑ v : V, x v * (∑ e : E, if F.src e = v then F.wSrc e * y e else 0) =
        ∑ e : E, F.wSrc e * x (F.src e) * y e := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => ?_
    have hterm : ∀ v : V, x v * (if F.src e = v then F.wSrc e * y e else 0) =
        if F.src e = v then F.wSrc e * x (F.src e) * y e else 0 := fun v => by
      split_ifs with h
      · subst h; ring
      · ring
    simp [hterm]
  calc
    ∑ v : V, x v * F.coboundaryAdj y v
        = (∑ v : V, x v * (∑ e : E, if F.dst e = v then F.wDst e * y e else 0)) -
            ∑ v : V, x v * (∑ e : E, if F.src e = v then F.wSrc e * y e else 0) := by
          simp only [coboundaryAdj, LinearMap.coe_mk, AddHom.coe_mk, mul_sub,
            Finset.sum_sub_distrib]
    _ = (∑ e : E, F.wDst e * x (F.dst e) * y e) - ∑ e : E, F.wSrc e * x (F.src e) * y e := by
          rw [hdst, hsrc]
    _ = ∑ e : E, F.coboundary x e * y e := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun e _ => ?_
          change F.wDst e * x (F.dst e) * y e - F.wSrc e * x (F.src e) * y e =
            (F.wDst e * x (F.dst e) - F.wSrc e * x (F.src e)) * y e
          ring

/-- Dirichlet energy identity for the sheaf Laplacian:
`⟨x, L_F x⟩ = ∑ e, (δ⁰ x e)^2`. -/
theorem laplacian_quadratic_form (x : V → ℚ) :
    ∑ v : V, x v * F.laplacian x v = ∑ e : E, (F.coboundary x e) ^ 2 := by
  change ∑ v : V, x v * F.coboundaryAdj (F.coboundary x) v = _
  rw [F.coboundary_adjoint_inner]
  refine Finset.sum_congr rfl fun e _ => by ring

/-- **Exact Sheaf Rank-Nullity, Euler-Poincare Identity, and Hodge Harmonicity:**
For any finite 1-dimensional cellular sheaf `F` over `ℚ`:
1. Rank-nullity: `finrank ℚ H0 + finrank ℚ (range δ⁰) = |V|`.
2. Euler-Poincare: `(finrank ℚ H0 : ℤ) - (finrank ℚ H1 : ℤ) = |V| - |E|`.
3. Hodge harmonicity: `ker L_F = H0` (harmonic 0-cochains are global sections).
4. Vanishing equivalence: `finrank ℚ H1 = 0 ↔ Surjective δ⁰` and
   `Subsingleton H1 ↔ Surjective δ⁰`. -/
theorem sheaf_rank_nullity_and_harmonic_ker :
    Module.finrank ℚ F.H0 + Module.finrank ℚ (LinearMap.range F.coboundary) = Fintype.card V ∧
    (Module.finrank ℚ F.H0 : ℤ) - (Module.finrank ℚ F.H1 : ℤ) =
      (Fintype.card V : ℤ) - (Fintype.card E : ℤ) ∧
    LinearMap.ker F.laplacian = F.H0 ∧
    (Module.finrank ℚ F.H1 = 0 ↔ Function.Surjective F.coboundary) ∧
    (Subsingleton F.H1 ↔ Function.Surjective F.coboundary) := by
  have hRN : Module.finrank ℚ F.H0 + Module.finrank ℚ (LinearMap.range F.coboundary) =
      Fintype.card V := by
    have h := LinearMap.finrank_range_add_finrank_ker F.coboundary
    rw [Module.finrank_pi] at h
    dsimp only [H0]
    omega
  have hQuot : Module.finrank ℚ F.H1 + Module.finrank ℚ (LinearMap.range F.coboundary) =
      Fintype.card E := by
    have h := Submodule.finrank_quotient_add_finrank (LinearMap.range F.coboundary)
    rwa [Module.finrank_pi] at h
  have hEuler : (Module.finrank ℚ F.H0 : ℤ) - (Module.finrank ℚ F.H1 : ℤ) =
      (Fintype.card V : ℤ) - (Fintype.card E : ℤ) := by
    omega
  have hHodge : LinearMap.ker F.laplacian = F.H0 := by
    ext x
    simp only [LinearMap.mem_ker]
    constructor
    · intro hLx
      have hsum : ∑ e : E, (F.coboundary x e) ^ 2 = 0 := by
        rw [← F.laplacian_quadratic_form x, hLx]
        simp
      have hall := (Finset.sum_eq_zero_iff_of_nonneg (fun e (_ : e ∈ Finset.univ) =>
        sq_nonneg (F.coboundary x e))).mp hsum
      funext e
      exact sq_eq_zero_iff.mp (hall e (Finset.mem_univ e))
    · intro hdx
      change F.coboundaryAdj (F.coboundary x) = 0
      rw [hdx, map_zero]
  have hSurjIffTop : Function.Surjective F.coboundary ↔ LinearMap.range F.coboundary = ⊤ :=
    LinearMap.range_eq_top.symm
  have hFinrankZero : Module.finrank ℚ F.H1 = 0 ↔ Function.Surjective F.coboundary := by
    rw [hSurjIffTop]
    constructor
    · intro h0
      have hEq : Module.finrank ℚ (LinearMap.range F.coboundary) = Module.finrank ℚ (E → ℚ) := by
        rw [Module.finrank_pi]
        omega
      exact Submodule.eq_top_of_finrank_eq hEq
    · intro hTop
      have hEq : Module.finrank ℚ (LinearMap.range F.coboundary) = Fintype.card E := by
        rw [hTop, finrank_top, Module.finrank_pi]
      omega
  have hSubsing : Subsingleton F.H1 ↔ Function.Surjective F.coboundary := by
    rw [hSurjIffTop, Submodule.Quotient.subsingleton_iff]
  exact ⟨hRN, hEuler, hHodge, hFinrankZero, hSubsing⟩

end FiniteSheaf

end CellularSheaf

/-! ### Three-Domain Cellular Sheaf Encodings -/

/-- Untwisted laminar tree sheaf on 3 vertices (`0 - 1 - 2`, 2 edges). -/
def laminarTreeSheaf : CellularSheaf (Fin 3) (Fin 2) where
  src e := if e = 0 then 0 else 1
  dst e := if e = 0 then 1 else 2
  wSrc _ := 1
  wDst _ := 1

/-- Stemma crossing-triple sheaf on 3 tips (`Fin 3`) and 4 edges (`Fin 4`):
edges `0, 1, 2` implement the exact crossing-pair incidence constraints
`x 0 + x 1`, `x 0 + x 2`, `x 1 + x 2` matching `finsetFamilyIncidence ℚ crossingRows`,
and edge `3` adds the compatibility seam `(0, 1)`. -/
def stemmaCrossingSheaf : CellularSheaf (Fin 3) (Fin 4) where
  src e := match e with
    | ⟨0, _⟩ => 0
    | ⟨1, _⟩ => 0
    | ⟨2, _⟩ => 1
    | ⟨3, _⟩ => 0
  dst e := match e with
    | ⟨0, _⟩ => 1
    | ⟨1, _⟩ => 2
    | ⟨2, _⟩ => 2
    | ⟨3, _⟩ => 1
  wSrc e := if e = 3 then 1 else -1
  wDst _ := 1

/-- Constant sheaf on the oriented 3-cycle `0 → 1 → 2 → 0` for propositionwise
judgment consistency over `{P, Q, P ∧ Q}`. -/
def cycle3ConstantSheaf : CellularSheaf (Fin 3) (Fin 3) where
  src e := match e with
    | ⟨0, _⟩ => 0
    | ⟨1, _⟩ => 1
    | ⟨2, _⟩ => 2
  dst e := match e with
    | ⟨0, _⟩ => 1
    | ⟨1, _⟩ => 2
    | ⟨2, _⟩ => 0
  wSrc _ := 1
  wDst _ := 1

/-- Boolean indicator cast into `ℚ`. -/
def boolToQ (b : Bool) : ℚ := if b then 1 else 0

/-- Local discrepancy 1-cochain `c_b : Fin 3 → ℚ` associated to a ballot
`b = (p, q, pq)` on the 3-cycle `(P, Q, P ∧ Q)`:
- edge `0 → 1`: `val Q - val P`,
- edge `1 → 2`: `val (P ∧ Q) - val Q`,
- edge `2 → 0`: `val P - val (recorded pq)`.
Its cycle holonomy `c_b 0 + c_b 1 + c_b 2` vanishes iff `ConsistentBallot b`. -/
def ballotCocycle (b : Ballot) : Fin 3 → ℚ
  | ⟨0, _⟩ => boolToQ b.2.1 - boolToQ b.1
  | ⟨1, _⟩ => boolToQ (b.1 && b.2.1) - boolToQ b.2.1
  | ⟨2, _⟩ => boolToQ b.1 - boolToQ b.2.2

/-- Twisted ballot consistency sheaf on `Fin 3` vertices and `Fin 4` edges:
edges `0, 1, 2` enforce agreement around the 3-cycle, and edge `3` applies a
deductive-consistency sign twist at vertex `2` iff `¬ ConsistentBallot b`. -/
def ballotConsistencySheaf (b : Ballot) : CellularSheaf (Fin 3) (Fin 4) where
  src e := match e with
    | ⟨0, _⟩ => 0
    | ⟨1, _⟩ => 1
    | ⟨2, _⟩ => 2
    | ⟨3, _⟩ => 2
  dst e := match e with
    | ⟨0, _⟩ => 1
    | ⟨1, _⟩ => 2
    | ⟨2, _⟩ => 0
    | ⟨3, _⟩ => 2
  wSrc e := if e = 3 then (if b.2.2 == (b.1 && b.2.1) then 1 else -1) else 1
  wDst _ := 1

/-- Discourse comparison sheaf induced by two interpretations `I₁, I₂ : Fin 4 → P`
at center token `v₀ : Fin 4`: edges `0..3` trace the 4-cycle `(i, i + 1)` of
`cycleAdj`, and edge `4` checks center agreement at `v₀`, twisting sign `-1`
precisely when `I₁ v₀ ≠ I₂ v₀`. -/
def regroundingDiscourseSheaf {P : Type} [DecidableEq P]
    (I₁ I₂ : Fin 4 → P) (v₀ : Fin 4) : CellularSheaf (Fin 4) (Fin 5) where
  src e := match e with
    | ⟨0, _⟩ => 0
    | ⟨1, _⟩ => 1
    | ⟨2, _⟩ => 2
    | ⟨3, _⟩ => 3
    | ⟨4, _⟩ => v₀
  dst e := match e with
    | ⟨0, _⟩ => 1
    | ⟨1, _⟩ => 2
    | ⟨2, _⟩ => 3
    | ⟨3, _⟩ => 0
    | ⟨4, _⟩ => v₀
  wSrc e := if e = 4 then (if I₁ v₀ = I₂ v₀ then 1 else -1) else 1
  wDst _ := 1

/-- Untwisted 4-vertex spanning tree sheaf (`0 - 1 - 2 - 3`, 3 edges) serving as
the aligned acyclic baseline with `finrank H0 = 1` and `finrank H1 = 0`. -/
def alignedTree4Sheaf : CellularSheaf (Fin 4) (Fin 3) where
  src e := match e with
    | ⟨0, _⟩ => 0
    | ⟨1, _⟩ => 1
    | ⟨2, _⟩ => 2
  dst e := match e with
    | ⟨0, _⟩ => 1
    | ⟨1, _⟩ => 2
    | ⟨2, _⟩ => 3
  wSrc _ := 1
  wDst _ := 1

private theorem finrank_span_const_eq_one {n : ℕ} (hn : 0 < n) :
    Module.finrank ℚ (Submodule.span ℚ ({(fun _ : Fin n => (1 : ℚ))} : Set (Fin n → ℚ))) = 1 := by
  refine finrank_span_singleton ?_
  intro h
  have h0 := congrFun h ⟨0, hn⟩
  norm_num at h0

theorem laminarTreeSheaf_cohomology :
    Module.finrank ℚ laminarTreeSheaf.H0 = 1 ∧
    Module.finrank ℚ laminarTreeSheaf.H1 = 0 ∧
    Function.Surjective laminarTreeSheaf.coboundary := by
  have hker : laminarTreeSheaf.H0 = Submodule.span ℚ ({(fun _ : Fin 3 => (1 : ℚ))} : Set (Fin 3 → ℚ)) := by
    ext x
    rw [LinearMap.mem_ker, Submodule.mem_span_singleton]
    constructor
    · intro hx
      have h0 : x 1 - x 0 = 0 := by
        simpa [CellularSheaf.coboundary, laminarTreeSheaf] using congrFun hx 0
      have h1 : x 2 - x 1 = 0 := by
        simpa [CellularSheaf.coboundary, laminarTreeSheaf] using congrFun hx 1
      refine ⟨x 0, ?_⟩
      funext i
      fin_cases i
      · change x 0 * 1 = x 0; ring
      · change x 0 * 1 = x 1; linarith
      · change x 0 * 1 = x 2; linarith
    · rintro ⟨c, rfl⟩
      funext e
      fin_cases e <;> simp [CellularSheaf.coboundary, laminarTreeSheaf]
  have hH0 : Module.finrank ℚ laminarTreeSheaf.H0 = 1 := by
    rw [hker]
    exact finrank_span_const_eq_one (by decide)
  have hSpec := laminarTreeSheaf.sheaf_rank_nullity_and_harmonic_ker
  have hEuler := hSpec.2.1
  simp only [Fintype.card_fin, hH0] at hEuler
  have hH1 : Module.finrank ℚ laminarTreeSheaf.H1 = 0 := by omega
  exact ⟨hH0, hH1, hSpec.2.2.2.1.mp hH1⟩

theorem alignedTree4Sheaf_cohomology :
    Module.finrank ℚ alignedTree4Sheaf.H0 = 1 ∧
    Module.finrank ℚ alignedTree4Sheaf.H1 = 0 ∧
    Function.Surjective alignedTree4Sheaf.coboundary := by
  have hker : alignedTree4Sheaf.H0 = Submodule.span ℚ ({(fun _ : Fin 4 => (1 : ℚ))} : Set (Fin 4 → ℚ)) := by
    ext x
    rw [LinearMap.mem_ker, Submodule.mem_span_singleton]
    constructor
    · intro hx
      have h0 : x 1 - x 0 = 0 := by
        simpa [CellularSheaf.coboundary, alignedTree4Sheaf] using congrFun hx 0
      have h1 : x 2 - x 1 = 0 := by
        simpa [CellularSheaf.coboundary, alignedTree4Sheaf] using congrFun hx 1
      have h2 : x 3 - x 2 = 0 := by
        simpa [CellularSheaf.coboundary, alignedTree4Sheaf] using congrFun hx 2
      refine ⟨x 0, ?_⟩
      funext i
      fin_cases i
      · change x 0 * 1 = x 0; ring
      · change x 0 * 1 = x 1; linarith
      · change x 0 * 1 = x 2; linarith
      · change x 0 * 1 = x 3; linarith
    · rintro ⟨c, rfl⟩
      funext e
      fin_cases e <;> simp [CellularSheaf.coboundary, alignedTree4Sheaf]
  have hH0 : Module.finrank ℚ alignedTree4Sheaf.H0 = 1 := by
    rw [hker]
    exact finrank_span_const_eq_one (by decide)
  have hSpec := alignedTree4Sheaf.sheaf_rank_nullity_and_harmonic_ker
  have hEuler := hSpec.2.1
  simp only [Fintype.card_fin, hH0] at hEuler
  have hH1 : Module.finrank ℚ alignedTree4Sheaf.H1 = 0 := by omega
  exact ⟨hH0, hH1, hSpec.2.2.2.1.mp hH1⟩

/-- Exact cocycle-vanishing equivalence for the discursive dilemma: a ballot's
local discrepancy 1-cochain is trivial in `H¹(cycle3ConstantSheaf)` if and only
if the ballot is deductively consistent. -/
theorem ballotCocycle_cohomClass_eq_zero_iff (b : Ballot) :
    cycle3ConstantSheaf.cohomClass (ballotCocycle b) = 0 ↔ ConsistentBallot b := by
  rw [CellularSheaf.cohomClass_eq_zero_iff]
  constructor
  · rintro ⟨x, hx⟩
    have h0 : x 1 - x 0 = ballotCocycle b 0 := by
      simpa [CellularSheaf.coboundary, cycle3ConstantSheaf] using congrFun hx 0
    have h1 : x 2 - x 1 = ballotCocycle b 1 := by
      simpa [CellularSheaf.coboundary, cycle3ConstantSheaf] using congrFun hx 1
    have h2 : x 0 - x 2 = ballotCocycle b 2 := by
      simpa [CellularSheaf.coboundary, cycle3ConstantSheaf] using congrFun hx 2
    have hsum : ballotCocycle b 0 + ballotCocycle b 1 + ballotCocycle b 2 = 0 := by linarith
    rcases b with ⟨p, q, pq⟩
    cases p <;> cases q <;> cases pq <;>
      simp [ConsistentBallot, ballotCocycle, boolToQ] at hsum ⊢
  · intro hcons
    have heq : b.2.2 = (b.1 && b.2.1) := hcons
    refine ⟨fun i => match i with
      | ⟨0, _⟩ => boolToQ b.1
      | ⟨1, _⟩ => boolToQ b.2.1
      | ⟨2, _⟩ => boolToQ b.2.2, ?_⟩
    funext e
    fin_cases e
    · simp [CellularSheaf.coboundary, cycle3ConstantSheaf, ballotCocycle]
    · simp [CellularSheaf.coboundary, cycle3ConstantSheaf, ballotCocycle, heq]
    · simp [CellularSheaf.coboundary, cycle3ConstantSheaf, ballotCocycle]

theorem ballotConsistencySheaf_cohomology_iff (b : Ballot) :
    (ConsistentBallot b →
      Module.finrank ℚ (ballotConsistencySheaf b).H0 = 1 ∧
      (fun _ : Fin 3 => (1 : ℚ)) ∈ (ballotConsistencySheaf b).H0 ∧
      Module.finrank ℚ (ballotConsistencySheaf b).H1 = 2) ∧
    (¬ ConsistentBallot b →
      (ballotConsistencySheaf b).H0 = ⊥ ∧
      Module.finrank ℚ (ballotConsistencySheaf b).H0 = 0 ∧
      Module.finrank ℚ (ballotConsistencySheaf b).H1 = 1 ∧
      (ballotConsistencySheaf b).cohomClass (fun e => if e = 2 then (1 : ℚ) else 0) ≠ 0) := by
  have hSpec := (ballotConsistencySheaf b).sheaf_rank_nullity_and_harmonic_ker
  have hEuler := hSpec.2.1
  simp only [Fintype.card_fin] at hEuler
  constructor
  · intro hcons
    have hbeq : (b.2.2 == (b.1 && b.2.1)) = true := beq_iff_eq.mpr hcons
    have hker : (ballotConsistencySheaf b).H0 =
        Submodule.span ℚ ({(fun _ : Fin 3 => (1 : ℚ))} : Set (Fin 3 → ℚ)) := by
      ext x
      rw [LinearMap.mem_ker, Submodule.mem_span_singleton]
      constructor
      · intro hx
        have h0 : x 1 - x 0 = 0 := by
          simpa [CellularSheaf.coboundary, ballotConsistencySheaf] using congrFun hx 0
        have h1 : x 2 - x 1 = 0 := by
          simpa [CellularSheaf.coboundary, ballotConsistencySheaf] using congrFun hx 1
        refine ⟨x 0, ?_⟩
        funext i
        fin_cases i
        · change x 0 * 1 = x 0; ring
        · change x 0 * 1 = x 1; linarith
        · change x 0 * 1 = x 2; linarith
      · rintro ⟨c, rfl⟩
        funext e
        fin_cases e <;> simp [CellularSheaf.coboundary, ballotConsistencySheaf, hbeq]
    have hH0 : Module.finrank ℚ (ballotConsistencySheaf b).H0 = 1 := by
      rw [hker]
      exact finrank_span_const_eq_one (by decide)
    have hmem : (fun _ : Fin 3 => (1 : ℚ)) ∈ (ballotConsistencySheaf b).H0 := by
      rw [hker]
      exact Submodule.subset_span (Set.mem_singleton _)
    exact ⟨hH0, hmem, by omega⟩
  · intro hincons
    have hbeq : (b.2.2 == (b.1 && b.2.1)) = false := beq_false_of_ne hincons
    have hbot : (ballotConsistencySheaf b).H0 = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro x hx
      rw [LinearMap.mem_ker] at hx
      have h0 : x 1 - x 0 = 0 := by
        simpa [CellularSheaf.coboundary, ballotConsistencySheaf] using congrFun hx 0
      have h1 : x 2 - x 1 = 0 := by
        simpa [CellularSheaf.coboundary, ballotConsistencySheaf] using congrFun hx 1
      have h3 : x 2 + x 2 = 0 := by
        have h3' := congrFun hx 3
        simp only [CellularSheaf.coboundary, LinearMap.coe_mk, AddHom.coe_mk,
          ballotConsistencySheaf, hbeq, ↓reduceIte, Bool.false_eq_true, one_mul, neg_mul,
          sub_neg_eq_add, Pi.zero_apply] at h3'
        exact h3'
      funext i
      fin_cases i
      · change x 0 = 0; linarith
      · change x 1 = 0; linarith
      · change x 2 = 0; linarith
    have hH0 : Module.finrank ℚ (ballotConsistencySheaf b).H0 = 0 := by
      rw [hbot, finrank_bot]
    have hObs : (ballotConsistencySheaf b).cohomClass (fun e => if e = 2 then (1 : ℚ) else 0) ≠ 0 := by
      rw [ne_eq, CellularSheaf.cohomClass_eq_zero_iff]
      rintro ⟨x, hx⟩
      have h0 : x 1 - x 0 = 0 := by
        simpa [CellularSheaf.coboundary, ballotConsistencySheaf] using congrFun hx 0
      have h1 : x 2 - x 1 = 0 := by
        simpa [CellularSheaf.coboundary, ballotConsistencySheaf] using congrFun hx 1
      have h2 : x 0 - x 2 = 1 := by
        simpa [CellularSheaf.coboundary, ballotConsistencySheaf] using congrFun hx 2
      linarith
    exact ⟨hbot, hH0, by omega, hObs⟩

theorem regroundingDiscourseSheaf_cohomology {P : Type} [DecidableEq P]
    (I₁ I₂ : Fin 4 → P) (v₀ : Fin 4) :
    (I₁ v₀ = I₂ v₀ →
      Module.finrank ℚ (regroundingDiscourseSheaf I₁ I₂ v₀).H0 = 1 ∧
      (fun _ : Fin 4 => (1 : ℚ)) ∈ (regroundingDiscourseSheaf I₁ I₂ v₀).H0 ∧
      Module.finrank ℚ (regroundingDiscourseSheaf I₁ I₂ v₀).H1 = 2) ∧
    (I₁ v₀ ≠ I₂ v₀ →
      (regroundingDiscourseSheaf I₁ I₂ v₀).H0 = ⊥ ∧
      Module.finrank ℚ (regroundingDiscourseSheaf I₁ I₂ v₀).H0 = 0 ∧
      Module.finrank ℚ (regroundingDiscourseSheaf I₁ I₂ v₀).H1 = 1 ∧
      (regroundingDiscourseSheaf I₁ I₂ v₀).cohomClass (fun e => if e = 3 then (1 : ℚ) else 0) ≠ 0) := by
  have hSpec := (regroundingDiscourseSheaf I₁ I₂ v₀).sheaf_rank_nullity_and_harmonic_ker
  have hEuler := hSpec.2.1
  simp only [Fintype.card_fin] at hEuler
  constructor
  · intro heq
    have hker : (regroundingDiscourseSheaf I₁ I₂ v₀).H0 =
        Submodule.span ℚ ({(fun _ : Fin 4 => (1 : ℚ))} : Set (Fin 4 → ℚ)) := by
      ext x
      rw [LinearMap.mem_ker, Submodule.mem_span_singleton]
      constructor
      · intro hx
        have h0 : x 1 - x 0 = 0 := by
          simpa [CellularSheaf.coboundary, regroundingDiscourseSheaf] using congrFun hx 0
        have h1 : x 2 - x 1 = 0 := by
          simpa [CellularSheaf.coboundary, regroundingDiscourseSheaf] using congrFun hx 1
        have h2 : x 3 - x 2 = 0 := by
          simpa [CellularSheaf.coboundary, regroundingDiscourseSheaf] using congrFun hx 2
        refine ⟨x 0, ?_⟩
        funext i
        fin_cases i
        · change x 0 * 1 = x 0; ring
        · change x 0 * 1 = x 1; linarith
        · change x 0 * 1 = x 2; linarith
        · change x 0 * 1 = x 3; linarith
      · rintro ⟨c, rfl⟩
        funext e
        fin_cases e <;> simp [CellularSheaf.coboundary, regroundingDiscourseSheaf, heq]
    have hH0 : Module.finrank ℚ (regroundingDiscourseSheaf I₁ I₂ v₀).H0 = 1 := by
      rw [hker]
      exact finrank_span_const_eq_one (by decide)
    have hmem : (fun _ : Fin 4 => (1 : ℚ)) ∈ (regroundingDiscourseSheaf I₁ I₂ v₀).H0 := by
      rw [hker]
      exact Submodule.subset_span (Set.mem_singleton _)
    exact ⟨hH0, hmem, by omega⟩
  · intro hne
    have hbot : (regroundingDiscourseSheaf I₁ I₂ v₀).H0 = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro x hx
      rw [LinearMap.mem_ker] at hx
      have h0 : x 1 - x 0 = 0 := by
        simpa [CellularSheaf.coboundary, regroundingDiscourseSheaf] using congrFun hx 0
      have h1 : x 2 - x 1 = 0 := by
        simpa [CellularSheaf.coboundary, regroundingDiscourseSheaf] using congrFun hx 1
      have h2 : x 3 - x 2 = 0 := by
        simpa [CellularSheaf.coboundary, regroundingDiscourseSheaf] using congrFun hx 2
      have h4 : x v₀ + x v₀ = 0 := by
        have h4' := congrFun hx 4
        simp only [CellularSheaf.coboundary, LinearMap.coe_mk, AddHom.coe_mk,
          regroundingDiscourseSheaf, hne, ↓reduceIte, one_mul, neg_mul, sub_neg_eq_add,
          Pi.zero_apply] at h4'
        exact h4'
      have hxv₀ : x v₀ = 0 := by linarith
      have hall_eq : ∀ i : Fin 4, x i = x 0 := by
        intro i
        fin_cases i
        · rfl
        · change x 1 = x 0; linarith
        · change x 2 = x 0; linarith
        · change x 3 = x 0; linarith
      have hx0 : x 0 = 0 := (hall_eq v₀).symm.trans hxv₀
      funext i
      exact (hall_eq i).trans hx0
    have hH0 : Module.finrank ℚ (regroundingDiscourseSheaf I₁ I₂ v₀).H0 = 0 := by
      rw [hbot, finrank_bot]
    have hObs : (regroundingDiscourseSheaf I₁ I₂ v₀).cohomClass
        (fun e => if e = 3 then (1 : ℚ) else 0) ≠ 0 := by
      rw [ne_eq, CellularSheaf.cohomClass_eq_zero_iff]
      rintro ⟨x, hx⟩
      have h0 : x 1 - x 0 = 0 := by
        simpa [CellularSheaf.coboundary, regroundingDiscourseSheaf] using congrFun hx 0
      have h1 : x 2 - x 1 = 0 := by
        simpa [CellularSheaf.coboundary, regroundingDiscourseSheaf] using congrFun hx 1
      have h2 : x 3 - x 2 = 0 := by
        simpa [CellularSheaf.coboundary, regroundingDiscourseSheaf] using congrFun hx 2
      have h3 : x 0 - x 3 = 1 := by
        simpa [CellularSheaf.coboundary, regroundingDiscourseSheaf] using congrFun hx 3
      linarith
    exact ⟨hbot, hH0, by omega, hObs⟩

/-- **Unified Three-Domain Cellular Sheaf Encoding Obstruction Theorem:**
Demonstrates that one cellular sheaf cohomology engine (`CellularSheaf`) encodes
structural obstructions across textual stemmatology, corporate judgment aggregation,
and semantic re-grounding:
1. **Stemma crossing triples (`RamanujanHalfCutExpanderRoutingAndHallLenses.crossing_minor`):** the crossing-pair
   incidence matrix (`det = -2`) forms the top 3 rows of `stemmaCrossingSheaf.coboundary`.
   Using `crossing_minor` directly via the adjugate identity forces BOTH:
   - rational collapse `H0 = ⊥`, `finrank H0 = 0`, `finrank H1 = 1` with explicit
     nonzero obstructed class `stemmaCrossingSheaf.cohomClass (fun e => if e = 3 then 1 else 0) ≠ 0`,
     contrasted with `laminarTreeSheaf` (`finrank H0 = 1`, `finrank H1 = 0`), AND
   - the exact integral parity obstruction over `ℤ`:
     `¬ ∃ x : Fin 3 → ℤ, Matrix.mulVec (finsetFamilyIncidence ℤ crossingRows) x = (fun r => if r = 0 then 1 else 0)`.
2. **Discursive dilemma (`NormalizationOfDevianceAndDiscursiveDilemma`):** for
   every `n ≥ 3`, every individual voter in the dilemma profile has trivial
   cocycle class `0` in `H¹(cycle3ConstantSheaf)` and nonzero constant global section
   `(fun _ => 1) ∈ H0` (`finrank H0 = 1`, `finrank H1 = 2`), whereas collective
   `propMajority` has nonzero class in `H¹(cycle3ConstantSheaf)`, `H0 = ⊥`,
   `finrank H1 = 1`, and explicit obstructed class in `H¹(ballotConsistencySheaf)`.
3. **Twisted semantic re-grounding (`FiniteVocabularyCompressionAndFramingReversal`):**
   every relation-preserving automorphism shifting the grounding center preserves
   every surface relation while collapsing `regroundingDiscourseSheaf` from aligned
   (`finrank H0 = 1`, constant section `(fun _ => 1) ∈ H0`, `finrank H1 = 2`) to
   shifted (`H0 = ⊥`, `finrank H1 = 1`, explicit obstructed 4-cycle class
   `cohomClass (fun e => if e = 3 then 1 else 0) ≠ 0`), witnessed concretely on
   `(Fin 4, cycleAdj, rot4)` against `alignedTree4Sheaf` (`finrank H0 = 1`,
   `finrank H1 = 0`). -/
theorem three_domain_sheaf_obstruction_unification :
    -- 1. Stemma crossing triples (`det = -2` drives both rational H1 and integral parity obstruction)
    ((finsetFamilyIncidence ℤ crossingRows).det = -2 ∧
      (∀ (x : Fin 3 → ℚ) (r : Fin 3),
        stemmaCrossingSheaf.coboundary x r.castSucc =
          Matrix.mulVec (finsetFamilyIncidence ℚ crossingRows) x r) ∧
      (¬ ∃ x : Fin 3 → ℤ,
        Matrix.mulVec (finsetFamilyIncidence ℤ crossingRows) x =
          (fun r => if r = 0 then (1 : ℤ) else 0)) ∧
      stemmaCrossingSheaf.H0 = ⊥ ∧
      Module.finrank ℚ stemmaCrossingSheaf.H0 = 0 ∧
      Module.finrank ℚ stemmaCrossingSheaf.H1 = 1 ∧
      stemmaCrossingSheaf.cohomClass (fun e => if e = 3 then (1 : ℚ) else 0) ≠ 0 ∧
      Module.finrank ℚ laminarTreeSheaf.H0 = 1 ∧
      Module.finrank ℚ laminarTreeSheaf.H1 = 0) ∧
    -- 2. Discursive dilemma for every electorate size n >= 3
    (∀ n : ℕ, 3 ≤ n →
      ∃ profile : Fin n → Ballot,
        (∀ i : Fin n,
          ConsistentBallot (profile i) ∧
          cycle3ConstantSheaf.cohomClass (ballotCocycle (profile i)) = 0 ∧
          Module.finrank ℚ (ballotConsistencySheaf (profile i)).H0 = 1 ∧
          (fun _ : Fin 3 => (1 : ℚ)) ∈ (ballotConsistencySheaf (profile i)).H0 ∧
          Module.finrank ℚ (ballotConsistencySheaf (profile i)).H1 = 2) ∧
        cycle3ConstantSheaf.cohomClass (ballotCocycle (propMajority profile)) ≠ 0 ∧
        (ballotConsistencySheaf (propMajority profile)).H0 = ⊥ ∧
        Module.finrank ℚ (ballotConsistencySheaf (propMajority profile)).H1 = 1 ∧
        (ballotConsistencySheaf (propMajority profile)).cohomClass
          (fun e => if e = 2 then (1 : ℚ) else 0) ≠ 0) ∧
    -- 3. Twisted semantic re-grounding vs. aligned discourse (aligned H1 = 2 vs shifted H1 = 1)
    ((∀ {P ι : Type} [DecidableEq P] (R : ι → P → P → Prop) (v₀ : Fin 4)
        (I₁ : Fin 4 → P) (σ : P ≃ P),
        (∀ i x y, R i (σ x) (σ y) ↔ R i x y) →
        σ (I₁ v₀) ≠ I₁ v₀ →
        let I₂ := σ ∘ I₁
        (∀ i u v, R i (I₁ u) (I₁ v) ↔ R i (I₂ u) (I₂ v)) ∧
        Module.finrank ℚ (regroundingDiscourseSheaf I₁ I₁ v₀).H0 = 1 ∧
        (fun _ : Fin 4 => (1 : ℚ)) ∈ (regroundingDiscourseSheaf I₁ I₁ v₀).H0 ∧
        Module.finrank ℚ (regroundingDiscourseSheaf I₁ I₁ v₀).H1 = 2 ∧
        (regroundingDiscourseSheaf I₁ I₂ v₀).H0 = ⊥ ∧
        Module.finrank ℚ (regroundingDiscourseSheaf I₁ I₂ v₀).H1 = 1 ∧
        (regroundingDiscourseSheaf I₁ I₂ v₀).cohomClass
          (fun e => if e = 3 then (1 : ℚ) else 0) ≠ 0) ∧
      (Module.finrank ℚ (regroundingDiscourseSheaf id (⇑rot4) 0).H0 = 0 ∧
        Module.finrank ℚ (regroundingDiscourseSheaf id (⇑rot4) 0).H1 = 1 ∧
        Module.finrank ℚ (regroundingDiscourseSheaf id id 0).H1 = 2 ∧
        Module.finrank ℚ alignedTree4Sheaf.H0 = 1 ∧
        Module.finrank ℚ alignedTree4Sheaf.H1 = 0)) := by
  -- Domain 1: stemma crossing matrix (`crossing_minor`, det = -2)
  have hRows : ∀ (x : Fin 3 → ℚ) (r : Fin 3),
      stemmaCrossingSheaf.coboundary x r.castSucc =
        Matrix.mulVec (finsetFamilyIncidence ℚ crossingRows) x r := by
    intro x r
    fin_cases r <;>
      simp [CellularSheaf.coboundary, stemmaCrossingSheaf, Matrix.mulVec, dotProduct,
        finsetFamilyIncidence, crossingRows, Fin.sum_univ_three] <;> ring
  have hDetQ : (finsetFamilyIncidence ℚ crossingRows).det = -2 := by
    have hmap : finsetFamilyIncidence ℚ crossingRows =
        (Int.castRingHom ℚ).mapMatrix (finsetFamilyIncidence ℤ crossingRows) := by
      ext r c
      fin_cases r <;> fin_cases c <;>
        simp [finsetFamilyIncidence, crossingRows]
    rw [hmap, ← RingHom.map_det, crossing_minor]
    norm_num
  have hIntParity : ¬ ∃ x : Fin 3 → ℤ,
      Matrix.mulVec (finsetFamilyIncidence ℤ crossingRows) x =
        (fun r => if r = 0 then (1 : ℤ) else 0) := by
    rintro ⟨x, hx⟩
    have hAdj := congrArg (Matrix.mulVec (finsetFamilyIncidence ℤ crossingRows).adjugate) hx
    rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec,
      crossing_minor] at hAdj
    have h0 := congrFun hAdj 0
    have hAdj00 :
        Matrix.mulVec (finsetFamilyIncidence ℤ crossingRows).adjugate
          (fun r => if r = 0 then (1 : ℤ) else 0) 0 = -1 := by
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      simp only [Matrix.adjugate_apply, Matrix.det_fin_three, Matrix.updateRow_apply,
        Pi.single_apply, finsetFamilyIncidence, crossingRows]
      decide
    rw [hAdj00] at h0
    change (-2 : ℤ) * x 0 = -1 at h0
    omega
  have hStemBot : stemmaCrossingSheaf.H0 = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro x hx
    rw [LinearMap.mem_ker] at hx
    have hMul : Matrix.mulVec (finsetFamilyIncidence ℚ crossingRows) x = 0 := by
      funext r
      rw [← hRows x r, hx]
      rfl
    have hAdj := congrArg (Matrix.mulVec (finsetFamilyIncidence ℚ crossingRows).adjugate) hMul
    rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec,
      Matrix.mulVec_zero, hDetQ] at hAdj
    have hne : (-2 : ℚ) ≠ 0 := by norm_num
    exact (smul_eq_zero.mp hAdj).resolve_left hne
  have hStemH0 : Module.finrank ℚ stemmaCrossingSheaf.H0 = 0 := by
    rw [hStemBot, finrank_bot]
  have hStemEuler := stemmaCrossingSheaf.sheaf_rank_nullity_and_harmonic_ker.2.1
  simp only [Fintype.card_fin, hStemH0] at hStemEuler
  have hStemH1 : Module.finrank ℚ stemmaCrossingSheaf.H1 = 1 := by omega
  have hStemObs : stemmaCrossingSheaf.cohomClass (fun e => if e = 3 then (1 : ℚ) else 0) ≠ 0 := by
    rw [ne_eq, CellularSheaf.cohomClass_eq_zero_iff]
    rintro ⟨x, hx⟩
    have h1 : x 2 + x 0 = 0 := by
      simpa [CellularSheaf.coboundary, stemmaCrossingSheaf] using congrFun hx 1
    have h2 : x 2 + x 1 = 0 := by
      simpa [CellularSheaf.coboundary, stemmaCrossingSheaf] using congrFun hx 2
    have h3 : x 1 - x 0 = 1 := by
      simpa [CellularSheaf.coboundary, stemmaCrossingSheaf] using congrFun hx 3
    linarith
  have hLam := laminarTreeSheaf_cohomology
  -- Domain 2: discursive dilemma
  have hDiscursive : ∀ n : ℕ, 3 ≤ n →
      ∃ profile : Fin n → Ballot,
        (∀ i : Fin n,
          ConsistentBallot (profile i) ∧
          cycle3ConstantSheaf.cohomClass (ballotCocycle (profile i)) = 0 ∧
          Module.finrank ℚ (ballotConsistencySheaf (profile i)).H0 = 1 ∧
          (fun _ : Fin 3 => (1 : ℚ)) ∈ (ballotConsistencySheaf (profile i)).H0 ∧
          Module.finrank ℚ (ballotConsistencySheaf (profile i)).H1 = 2) ∧
        cycle3ConstantSheaf.cohomClass (ballotCocycle (propMajority profile)) ≠ 0 ∧
        (ballotConsistencySheaf (propMajority profile)).H0 = ⊥ ∧
        Module.finrank ℚ (ballotConsistencySheaf (propMajority profile)).H1 = 1 ∧
        (ballotConsistencySheaf (propMajority profile)).cohomClass
          (fun e => if e = 2 then (1 : ℚ) else 0) ≠ 0 := by
    intro n hn
    obtain ⟨profile, hcons, _, _, _, _, hincons, _⟩ := discursive_dilemma_for_all_n_ge_three hn
    have hMaj := (ballotConsistencySheaf_cohomology_iff (propMajority profile)).2 hincons
    refine ⟨profile, fun i => ?_, ?_, hMaj.1, hMaj.2.2.1, hMaj.2.2.2⟩
    · have hi := (ballotConsistencySheaf_cohomology_iff (profile i)).1 (hcons i)
      exact ⟨hcons i, (ballotCocycle_cohomClass_eq_zero_iff (profile i)).mpr (hcons i),
        hi.1, hi.2.1, hi.2.2⟩
    · exact fun h0 => hincons ((ballotCocycle_cohomClass_eq_zero_iff _).mp h0)
  -- Domain 3: semantic re-grounding
  have hReground : ∀ {P ι : Type} [DecidableEq P] (R : ι → P → P → Prop) (v₀ : Fin 4)
      (I₁ : Fin 4 → P) (σ : P ≃ P),
      (∀ i x y, R i (σ x) (σ y) ↔ R i x y) →
      σ (I₁ v₀) ≠ I₁ v₀ →
      let I₂ := σ ∘ I₁
      (∀ i u v, R i (I₁ u) (I₁ v) ↔ R i (I₂ u) (I₂ v)) ∧
      Module.finrank ℚ (regroundingDiscourseSheaf I₁ I₁ v₀).H0 = 1 ∧
      (fun _ : Fin 4 => (1 : ℚ)) ∈ (regroundingDiscourseSheaf I₁ I₁ v₀).H0 ∧
      Module.finrank ℚ (regroundingDiscourseSheaf I₁ I₁ v₀).H1 = 2 ∧
      (regroundingDiscourseSheaf I₁ I₂ v₀).H0 = ⊥ ∧
      Module.finrank ℚ (regroundingDiscourseSheaf I₁ I₂ v₀).H1 = 1 ∧
      (regroundingDiscourseSheaf I₁ I₂ v₀).cohomClass
        (fun e => if e = 3 then (1 : ℚ) else 0) ≠ 0 := by
    intro P ι _ R v₀ I₁ σ hR hshift
    have hRG := regrounding_preserves_relations_and_shifts_center R v₀ I₁ σ hR hshift
    have hAligned := (regroundingDiscourseSheaf_cohomology I₁ I₁ v₀).1 rfl
    have hTwisted := (regroundingDiscourseSheaf_cohomology I₁ (σ ∘ I₁) v₀).2 hRG.2.2
    exact ⟨hRG.2.1, hAligned.1, hAligned.2.1, hAligned.2.2,
      hTwisted.1, hTwisted.2.2.1, hTwisted.2.2.2⟩
  have hRotShift : rot4 (id (0 : Fin 4)) ≠ id (0 : Fin 4) := by decide
  have hRotR : ∀ (_ : Unit) (x y : Fin 4), cycleAdj (rot4 x) (rot4 y) ↔ cycleAdj x y :=
    fun _ x y => cycleAdj_rot4 x y
  have hRotSpec := hReground (fun _ : Unit => cycleAdj) 0 id rot4 hRotR hRotShift
  have hRotH0 : Module.finrank ℚ (regroundingDiscourseSheaf id (⇑rot4) 0).H0 = 0 := by
    have hBot : (regroundingDiscourseSheaf id (⇑rot4) 0).H0 = ⊥ := hRotSpec.2.2.2.2.1
    rw [hBot, finrank_bot]
  have hRotH1 : Module.finrank ℚ (regroundingDiscourseSheaf id (⇑rot4) 0).H1 = 1 :=
    hRotSpec.2.2.2.2.2.1
  have hAlignedH1 : Module.finrank ℚ (regroundingDiscourseSheaf id id 0).H1 = 2 :=
    hRotSpec.2.2.2.1
  have hTree4 := alignedTree4Sheaf_cohomology
  exact ⟨⟨crossing_minor, hRows, hIntParity, hStemBot, hStemH0, hStemH1, hStemObs, hLam.1, hLam.2.1⟩,
    hDiscursive, ⟨hReground, ⟨hRotH0, hRotH1, hAlignedH1, hTree4.1, hTree4.2.1⟩⟩⟩

end CellularSheafCohomology

/-! ## Section 2: AC Power-Grid Braess's Paradox Countermodel Inside `GridPhaseSynchronizationAndFaultCurrent` -/

section ACGridBraessParadox

/-- Base 4-node AC grid coupling matrix `K₀`: unit-conductance 4-node path
`1 - 0 - 3 - 2` (edges `(0, 1)`, `(0, 3)`, `(2, 3)`). -/
def braessBaseK (i j : Fin 4) : ℝ :=
  if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨
     (i = 0 ∧ j = 3) ∨ (i = 3 ∧ j = 0) ∨
     (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) then 1 else 0

/-- Shortcut-augmented 4-node AC grid coupling matrix `K₁(C)`: adds a single
positive-conductance transmission link `(1, 2)` of weight `C` to `braessBaseK`,
closing the 4-cycle `1 - 0 - 3 - 2 - 1`. -/
def braessShortcutK (C : ℝ) (i j : Fin 4) : ℝ :=
  braessBaseK i j + if (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then C else 0

/-- Balanced net active-power injections on `Fin 4`:
relay node `0` injects `0`, generator nodes `1` and `2` each inject `19 / 20`,
and sink node `3` draws `-19 / 10`. -/
def braessInjection : Fin 4 → ℝ
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 19 / 20
  | ⟨2, _⟩ => 19 / 20
  | ⟨3, _⟩ => -(19 / 10)

/-- Underlying 4-node path simple graph `1 - 0 - 3 - 2` (before shortcut). -/
def braessBaseGraph : SimpleGraph (Fin 4) where
  Adj i j := (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨
    (i = 0 ∧ j = 3) ∨ (i = 3 ∧ j = 0) ∨
    (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2)
  symm := ⟨fun _ _ h => by
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp⟩
  loopless := ⟨fun i h => by fin_cases i <;> simp at h⟩

instance : DecidableRel braessBaseGraph.Adj := fun i j =>
  inferInstanceAs (Decidable ((i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨
    (i = 0 ∧ j = 3) ∨ (i = 3 ∧ j = 0) ∨ (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2)))

/-- Underlying 4-node cycle simple graph `1 - 0 - 3 - 2 - 1` (after adding link `(1, 2)`). -/
def braessCycleGraph : SimpleGraph (Fin 4) where
  Adj i j := braessBaseGraph.Adj i j ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1)
  symm := ⟨fun a b h => by
    rcases h with hb | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl (braessBaseGraph.symm.symm a b hb)
    · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
  loopless := ⟨fun i h => by
    rcases h with hb | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact braessBaseGraph.loopless.irrefl i hb
    · rw [h1] at h2; exact (by decide : (1 : Fin 4) ≠ 2) h2
    · rw [h1] at h2; exact (by decide : (2 : Fin 4) ≠ 1) h2⟩

instance : DecidableRel braessCycleGraph.Adj := fun i j =>
  inferInstanceAs (Decidable (braessBaseGraph.Adj i j ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1)))

/-- **General Scalar Expander Monotonicity:** Adding edges (`G₀ ≤ G₁`) can never
decrease the Laplacian spectral gap `spectralGap`. -/
theorem adding_edge_monotone_spectralGap {n : ℕ} (hn : 2 ≤ n)
    (G₀ G₁ : SimpleGraph (Fin n)) [DecidableRel G₀.Adj] [DecidableRel G₁.Adj]
    (hle : G₀ ≤ G₁) :
    spectralGap G₀ ≤ spectralGap G₁ := by
  obtain ⟨x, hsum, hne, heig⟩ := spectralGap_has_eigenvector G₁ hn
  have hxx : 0 < x ⬝ᵥ x := by
    have hnn : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)
    exact lt_of_le_of_ne hnn (Ne.symm fun hz => hne (dotProduct_self_eq_zero.mp hz))
  have hquad : x ⬝ᵥ (G₀.lapMatrix ℝ *ᵥ x) ≤ x ⬝ᵥ (G₁.lapMatrix ℝ *ᵥ x) := by
    rw [quadratic_form_identity G₀ x, quadratic_form_identity G₁ x]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply Finset.sum_le_sum; intro i _
    apply Finset.sum_le_sum; intro j _
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    simp only [SimpleGraph.adjMatrix_apply]
    split_ifs with h0 h1
    · exact le_rfl
    · exact (h1 (hle h0)).elim
    · norm_num
    · exact le_rfl
  have hray1 : rayleigh G₁ x = spectralGap G₁ := by
    rw [rayleigh, heig, dotProduct_smul, smul_eq_mul, mul_div_cancel_right₀ _ hxx.ne']
  have hray_le : rayleigh G₀ x ≤ rayleigh G₁ x :=
    div_le_div_of_nonneg_right hquad hxx.le
  exact (spectralGap_le_rayleigh G₀ hsum hne).trans (hray_le.trans_eq hray1)

/-- Adding link `(1, 2)` strictly boosts scalar spectral connectivity on `Fin 4`:
`spectralGap braessBaseGraph ≤ 1 < 2 ≤ spectralGap braessCycleGraph`. -/
theorem braess_graphs_spectralGap_strict_increase :
    braessBaseGraph ≤ braessCycleGraph ∧
    spectralGap braessBaseGraph ≤ 1 ∧
    2 ≤ spectralGap braessCycleGraph ∧
    spectralGap braessBaseGraph < spectralGap braessCycleGraph := by
  have hle : braessBaseGraph ≤ braessCycleGraph := fun _ _ h => Or.inl h
  have hBaseLe1 : spectralGap braessBaseGraph ≤ 1 := by
    let x : Fin 4 → ℝ := fun i => match i with
      | ⟨0, _⟩ => 1
      | ⟨1, _⟩ => 1
      | ⟨2, _⟩ => -1
      | ⟨3, _⟩ => -1
    have hsum : ∑ i : Fin 4, x i = 0 := by
      rw [Fin.sum_univ_four]; norm_num [x]
    have hne : x ≠ 0 := by
      intro h
      have h0 := congrFun h 0
      norm_num [x] at h0
    have hray : rayleigh braessBaseGraph x = 1 := by
      unfold rayleigh
      rw [quadratic_form_identity braessBaseGraph x]
      simp only [SimpleGraph.adjMatrix_apply, Fin.sum_univ_four, dotProduct]
      simp [braessBaseGraph, x]
      norm_num
    exact (spectralGap_le_rayleigh braessBaseGraph hsum hne).trans_eq hray
  have hCycleGe2 : 2 ≤ spectralGap braessCycleGraph := by
    obtain ⟨x, hsum, hne, heig⟩ := spectralGap_has_eigenvector braessCycleGraph (by decide)
    have hxx : 0 < x ⬝ᵥ x := by
      have hnn : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)
      exact lt_of_le_of_ne hnn (Ne.symm fun hz => hne (dotProduct_self_eq_zero.mp hz))
    have hsum4 : x 0 + x 1 + x 2 + x 3 = 0 := by
      simpa only [Fin.sum_univ_four] using hsum
    have hquad_eq : x ⬝ᵥ (braessCycleGraph.lapMatrix ℝ *ᵥ x) =
        2 * (x ⬝ᵥ x) + 2 * (x 0 + x 2) ^ 2 := by
      rw [quadratic_form_identity braessCycleGraph x]
      simp only [SimpleGraph.adjMatrix_apply, Fin.sum_univ_four, dotProduct]
      simp [braessCycleGraph, braessBaseGraph]
      linear_combination -2 * (x 0 + x 2) * hsum4
    have hquad_ge : 2 * (x ⬝ᵥ x) ≤ x ⬝ᵥ (braessCycleGraph.lapMatrix ℝ *ᵥ x) := by
      linarith [sq_nonneg (x 0 + x 2)]
    have hray_eq : rayleigh braessCycleGraph x = spectralGap braessCycleGraph := by
      rw [rayleigh, heig, dotProduct_smul, smul_eq_mul, mul_div_cancel_right₀ _ hxx.ne']
    rw [← hray_eq, rayleigh, le_div_iff₀ hxx]
    exact hquad_ge
  exact ⟨hle, hBaseLe1, hCycleGe2, by linarith⟩

/-- Weighted Laplacian Dirichlet energy `(1/2) ∑ i, ∑ j, K i j * (x i - x j)^2` on `Fin 4`. -/
def weightedDirichlet (K : Fin 4 → Fin 4 → ℝ) (x : Fin 4 → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ i : Fin 4, ∑ j : Fin 4, K i j * (x i - x j) ^ 2

/-- Weighted Rayleigh quotient on `Fin 4`. -/
def weightedRayleigh (K : Fin 4 → Fin 4 → ℝ) (x : Fin 4 → ℝ) : ℝ :=
  weightedDirichlet K x / (x ⬝ᵥ x)

/-- Weighted Laplacian Fiedler spectral gap on `Fin 4`: infimum of the weighted
Rayleigh quotient over nonzero zero-sum vectors. -/
def weightedSpectralGap (K : Fin 4 → Fin 4 → ℝ) : ℝ :=
  sInf {r : ℝ | ∃ x : Fin 4 → ℝ, (∑ i : Fin 4, x i = 0) ∧ x ≠ 0 ∧ weightedRayleigh K x = r}

/-- Exact closed-form weighted Laplacian Fiedler spectral gap for `braessShortcutK C`
(`C ≥ 0`): `weightedSpectralGap (braessShortcutK C) = min 2 (2 + C - √((1 - C)^2 + 1))`,
strictly increasing above `2 - √2` for every `C > 0` and monotone in `C ≥ 0`. -/
theorem braess_weighted_spectralGap_exact (C : ℝ) (hC : 0 ≤ C) :
    weightedSpectralGap (braessShortcutK C) =
      min 2 ((2 + C) - Real.sqrt ((1 - C) ^ 2 + 1)) ∧
    (0 < C → 2 - Real.sqrt 2 < weightedSpectralGap (braessShortcutK C)) ∧
    (1 ≤ C → weightedSpectralGap (braessShortcutK C) = 2) := by
  set r : ℝ := Real.sqrt ((1 - C) ^ 2 + 1)
  set μ : ℝ := (2 + C) - r
  set lam : ℝ := min 2 μ
  have hr_sq : r ^ 2 = (1 - C) ^ 2 + 1 := Real.sq_sqrt (by positivity)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (by positivity)
  have h3sub_pos : 0 < 3 - μ := by
    have hlt : (1 - C) ^ 2 < r ^ 2 := by linarith
    have habs : |1 - C| < r := by
      have h1 : |1 - C| ^ 2 < r ^ 2 := by simpa [sq_abs] using hlt
      nlinarith [abs_nonneg (1 - C), hr_pos]
    have hneg : -(1 - C) < r := lt_of_le_of_lt (neg_le_abs (1 - C)) habs
    dsimp only [μ]
    linarith
  have hprod1 : (3 - μ) * (1 + 2 * C - μ) = 1 := by
    dsimp only [μ]
    linear_combination hr_sq
  have hDecomp : ∀ x : Fin 4 → ℝ, ∑ i : Fin 4, x i = 0 →
      let s := (x 0 + x 3) / 2
      let u := (x 0 - x 3) / 2
      let v := (x 1 - x 2) / 2
      x ⬝ᵥ x = 4 * s ^ 2 + 2 * u ^ 2 + 2 * v ^ 2 ∧
      weightedDirichlet (braessShortcutK C) x =
        8 * s ^ 2 + 2 * (3 * u ^ 2 - 2 * u * v + (1 + 2 * C) * v ^ 2) := by
    intro x hsum s u v
    have hsum4 : x 0 + x 1 + x 2 + x 3 = 0 := by simpa only [Fin.sum_univ_four] using hsum
    have hx0 : x 0 = s + u := by dsimp only [s, u]; ring
    have hx3 : x 3 = s - u := by dsimp only [s, u]; ring
    have hx1 : x 1 = -s + v := by dsimp only [s, v]; linarith
    have hx2 : x 2 = -s - v := by dsimp only [s, v]; linarith
    constructor
    · simp only [dotProduct, Fin.sum_univ_four]
      rw [hx0, hx1, hx2, hx3]
      ring
    · unfold weightedDirichlet
      simp [Fin.sum_univ_four, braessShortcutK, braessBaseK]
      rw [hx0, hx1, hx2, hx3]
      ring
  have hQuadNonneg : ∀ u v : ℝ,
      μ * (u ^ 2 + v ^ 2) ≤ 3 * u ^ 2 - 2 * u * v + (1 + 2 * C) * v ^ 2 := by
    intro u v
    have hmul : 0 ≤ (3 - μ) * ((3 * u ^ 2 - 2 * u * v + (1 + 2 * C) * v ^ 2) - μ * (u ^ 2 + v ^ 2)) := by
      have hid : (3 - μ) * ((3 * u ^ 2 - 2 * u * v + (1 + 2 * C) * v ^ 2) - μ * (u ^ 2 + v ^ 2)) =
          ((3 - μ) * u - v) ^ 2 := by
        linear_combination v ^ 2 * hprod1
      rw [hid]
      exact sq_nonneg _
    nlinarith [h3sub_pos, hmul]
  let xSym : Fin 4 → ℝ := fun i => match i with
    | ⟨0, _⟩ => 1
    | ⟨1, _⟩ => -1
    | ⟨2, _⟩ => -1
    | ⟨3, _⟩ => 1
  have hxSymSum : ∑ i : Fin 4, xSym i = 0 := by rw [Fin.sum_univ_four]; norm_num [xSym]
  have hxSymNe : xSym ≠ 0 := by
    intro h; have h0 := congrFun h 0; norm_num [xSym] at h0
  have hxSymRay : weightedRayleigh (braessShortcutK C) xSym = 2 := by
    unfold weightedRayleigh
    obtain ⟨hd, hq⟩ := hDecomp xSym hxSymSum
    rw [hd, hq]
    norm_num [xSym]
  have hBdd : ∀ y ∈ {t : ℝ | ∃ x : Fin 4 → ℝ, (∑ i : Fin 4, x i = 0) ∧ x ≠ 0 ∧
      weightedRayleigh (braessShortcutK C) x = t}, lam ≤ y := by
    rintro y ⟨x, hsum, hne, rfl⟩
    have hxx : 0 < x ⬝ᵥ x := by
      have hnn : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)
      exact lt_of_le_of_ne hnn (Ne.symm fun hz => hne (dotProduct_self_eq_zero.mp hz))
    rw [weightedRayleigh, le_div_iff₀ hxx]
    obtain ⟨hd, hq⟩ := hDecomp x hsum
    rw [hd, hq]
    have hlam2 : lam ≤ 2 := min_le_left _ _
    have hlamMu : lam ≤ μ := min_le_right _ _
    have hqUV := hQuadNonneg ((x 0 - x 3) / 2) ((x 1 - x 2) / 2)
    nlinarith [sq_nonneg ((x 0 + x 3) / 2), sq_nonneg ((x 0 - x 3) / 2),
      sq_nonneg ((x 1 - x 2) / 2)]
  have hNonempty : {t : ℝ | ∃ x : Fin 4 → ℝ, (∑ i : Fin 4, x i = 0) ∧ x ≠ 0 ∧
      weightedRayleigh (braessShortcutK C) x = t}.Nonempty :=
    ⟨2, xSym, hxSymSum, hxSymNe, hxSymRay⟩
  have hBddBelow : BddBelow {t : ℝ | ∃ x : Fin 4 → ℝ, (∑ i : Fin 4, x i = 0) ∧ x ≠ 0 ∧
      weightedRayleigh (braessShortcutK C) x = t} := ⟨lam, hBdd⟩
  have hGe : lam ≤ weightedSpectralGap (braessShortcutK C) := le_csInf hNonempty hBdd
  have hLe2 : weightedSpectralGap (braessShortcutK C) ≤ 2 :=
    csInf_le hBddBelow ⟨xSym, hxSymSum, hxSymNe, hxSymRay⟩
  let a : ℝ := 3 - μ
  let xAnti : Fin 4 → ℝ := fun i => match i with
    | ⟨0, _⟩ => 1
    | ⟨1, _⟩ => a
    | ⟨2, _⟩ => -a
    | ⟨3, _⟩ => -1
  have hxAntiSum : ∑ i : Fin 4, xAnti i = 0 := by
    rw [Fin.sum_univ_four]
    change (1 : ℝ) + a + (-a) + (-1) = 0
    ring
  have hxAntiNe : xAnti ≠ 0 := by
    intro h; have h0 := congrFun h 0; norm_num [xAnti] at h0
  have hxAntiRay : weightedRayleigh (braessShortcutK C) xAnti = μ := by
    unfold weightedRayleigh
    obtain ⟨hd, hq⟩ := hDecomp xAnti hxAntiSum
    have hden_pos : (0 : ℝ) < 2 * (1 + a ^ 2) := by positivity
    have hdot : xAnti ⬝ᵥ xAnti = 2 * (1 + a ^ 2) := by
      rw [hd]
      change 4 * ((1 + (-1)) / 2) ^ 2 + 2 * ((1 - (-1)) / 2) ^ 2 + 2 * ((a - (-a)) / 2) ^ 2 = _
      ring
    have hdir : weightedDirichlet (braessShortcutK C) xAnti = μ * (2 * (1 + a ^ 2)) := by
      rw [hq]
      change 8 * ((1 + (-1)) / 2) ^ 2 +
        2 * (3 * ((1 - (-1)) / 2) ^ 2 - 2 * ((1 - (-1)) / 2) * ((a - (-a)) / 2) +
          (1 + 2 * C) * ((a - (-a)) / 2) ^ 2) = μ * (2 * (1 + a ^ 2))
      dsimp only [a]
      linear_combination 2 * (3 - μ) * hprod1
    rw [hdot, hdir, mul_div_cancel_right₀ _ hden_pos.ne']
  have hLeMu : weightedSpectralGap (braessShortcutK C) ≤ μ :=
    csInf_le hBddBelow ⟨xAnti, hxAntiSum, hxAntiNe, hxAntiRay⟩
  have hExact : weightedSpectralGap (braessShortcutK C) = lam :=
    le_antisymm (le_min hLe2 hLeMu) hGe
  refine ⟨hExact, ?_, ?_⟩
  · intro hCpos
    rw [hExact]
    refine lt_min ?_ ?_
    · have hsq2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
      linarith
    · dsimp only [μ]
      have hsq2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
      have hsq2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have hlt_sq : r ^ 2 < (C + Real.sqrt 2) ^ 2 := by
        rw [hr_sq]
        nlinarith [hCpos, hsq2_pos, hsq2_sq]
      nlinarith [hr_pos, hCpos, hsq2_pos]
  · intro hCge1
    rw [hExact]
    dsimp only [lam, μ]
    rw [min_eq_left]
    have hle_sq : r ^ 2 ≤ C ^ 2 := by
      rw [hr_sq]
      nlinarith
    nlinarith [hr_pos]

/-- Monotonicity of the weighted Laplacian Fiedler spectral gap on `braessShortcutK C`
across all `0 ≤ C₁ ≤ C₂`. -/
theorem braess_weighted_spectralGap_monotone {C₁ C₂ : ℝ} (hC₁ : 0 ≤ C₁) (hC : C₁ ≤ C₂) :
    weightedSpectralGap (braessShortcutK C₁) ≤ weightedSpectralGap (braessShortcutK C₂) := by
  have hC₂ : 0 ≤ C₂ := hC₁.trans hC
  rw [(braess_weighted_spectralGap_exact C₁ hC₁).1, (braess_weighted_spectralGap_exact C₂ hC₂).1]
  refine min_le_min le_rfl ?_
  have hr1_pos : 0 < Real.sqrt ((1 - C₁) ^ 2 + 1) := Real.sqrt_pos.mpr (by positivity)
  have hr2_pos : 0 < Real.sqrt ((1 - C₂) ^ 2 + 1) := Real.sqrt_pos.mpr (by positivity)
  have hr1_sq : Real.sqrt ((1 - C₁) ^ 2 + 1) ^ 2 = (1 - C₁) ^ 2 + 1 := Real.sq_sqrt (by positivity)
  have hr2_sq : Real.sqrt ((1 - C₂) ^ 2 + 1) ^ 2 = (1 - C₂) ^ 2 + 1 := Real.sq_sqrt (by positivity)
  -- Equivalently √((1-C₂)^2+1) - √((1-C₁)^2+1) ≤ C₂ - C₁
  have hdiff : Real.sqrt ((1 - C₂) ^ 2 + 1) - Real.sqrt ((1 - C₁) ^ 2 + 1) ≤ C₂ - C₁ := by
    have hsum_pos : 0 < Real.sqrt ((1 - C₂) ^ 2 + 1) + Real.sqrt ((1 - C₁) ^ 2 + 1) :=
      add_pos hr2_pos hr1_pos
    have hmul : (Real.sqrt ((1 - C₂) ^ 2 + 1) - Real.sqrt ((1 - C₁) ^ 2 + 1)) *
        (Real.sqrt ((1 - C₂) ^ 2 + 1) + Real.sqrt ((1 - C₁) ^ 2 + 1)) =
        (C₂ - C₁) * (C₁ + C₂ - 2) := by
      linear_combination hr2_sq - hr1_sq
    have hbound1 : C₁ - 1 ≤ Real.sqrt ((1 - C₁) ^ 2 + 1) := by
      have h1 : (C₁ - 1) ^ 2 ≤ Real.sqrt ((1 - C₁) ^ 2 + 1) ^ 2 := by rw [hr1_sq]; nlinarith
      nlinarith [hr1_pos]
    have hbound2 : C₂ - 1 ≤ Real.sqrt ((1 - C₂) ^ 2 + 1) := by
      have h2 : (C₂ - 1) ^ 2 ≤ Real.sqrt ((1 - C₂) ^ 2 + 1) ^ 2 := by rw [hr2_sq]; nlinarith
      nlinarith [hr2_pos]
    nlinarith [hC, hsum_pos, hmul, hbound1, hbound2]
  linarith

/-- **Load-Bearing Dissipation Law (`GridPhaseSynchronizationAndFaultCurrent`):**
Directly from `network_fault_dissipation_decomposition`, ANY AC synchronous
equilibrium `θ : ι → ℝ` on a symmetric nonnegative coupling network `K` carrying
at least one nonzero nodal injection `P i₀ ≠ 0` MUST exhibit strictly positive
total active inter-node dissipation (`0 < totalNetworkPowerInjection`).
Dissipation-free steady AC power transfer is impossible. -/
theorem nonzero_injection_equilibrium_forces_positive_dissipation
    {ι : Type*} [Fintype ι] {K : ι → ι → ℝ}
    (hKnn : ∀ i j, 0 ≤ K i j) (hKsymm : ∀ i j, K i j = K j i)
    {P θ : ι → ℝ} (hEq : ∀ i, ∑ j, K i j * Real.sin (θ i - θ j) = P i)
    (hNz : ∃ i₀, P i₀ ≠ 0) :
    0 < totalNetworkPowerInjection (fun _ => 0) K (fun _ => 1) θ 1 0 := by
  rw [network_fault_dissipation_decomposition (g := fun _ => 0) hKsymm (fun _ => 1) θ 1 0]
  have hbus0 : networkBusFault (fun _ => 0) (fun _ => 1) θ 1 0 = 0 := by
    simp [networkBusFault,
      DDF.FrontierDiscovery.GridPhaseSynchronizationAndFaultCurrent.nodeBusFault,
      DDF.FrontierDiscovery.GridPhaseSynchronizationAndFaultCurrent.faultPower]
  rw [hbus0, zero_add]
  have hnn : 0 ≤ networkInterNodeDissipation K (fun _ => 1) θ := by
    unfold networkInterNodeDissipation
    exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      mul_nonneg (hKnn i j) (phasorMismatchSq_nonneg _ _ _ _))
  refine lt_of_le_of_ne hnn (Ne.symm fun hz => ?_)
  obtain ⟨i₀, hi₀⟩ := hNz
  unfold networkInterNodeDissipation at hz
  have hsum0 : ∑ i : ι, ∑ j : ι, K i j * phasorMismatchSq 1 (θ i) 1 (θ j) = 0 := by linarith
  have hall_i := (Finset.sum_eq_zero_iff_of_nonneg (fun i (_ : i ∈ Finset.univ) =>
    Finset.sum_nonneg fun j _ => mul_nonneg (hKnn i j) (phasorMismatchSq_nonneg _ _ _ _))).mp hsum0
  have hall_j := (Finset.sum_eq_zero_iff_of_nonneg (fun j (_ : j ∈ Finset.univ) =>
    mul_nonneg (hKnn i₀ j) (phasorMismatchSq_nonneg _ _ _ _))).mp (hall_i i₀ (Finset.mem_univ i₀))
  have hP0 : P i₀ = 0 := by
    rw [← hEq i₀]
    refine Finset.sum_eq_zero fun j _ => ?_
    have hterm := hall_j j (Finset.mem_univ j)
    rcases mul_eq_zero.mp hterm with hK0 | hmis0
    · rw [hK0, zero_mul]
    · rw [phasorMismatchSq_eq_voltage_and_phase] at hmis0
      have hcos1 : Real.cos (θ i₀ - θ j) = 1 := by linarith
      have hsin_sq : Real.sin (θ i₀ - θ j) ^ 2 = 0 := by
        have hpyth := Real.cos_sq_add_sin_sq (θ i₀ - θ j)
        rw [hcos1] at hpyth
        linarith
      rw [sq_eq_zero_iff.mp hsin_sq, mul_zero]
  exact hi₀ hP0

private theorem braess_small_shortcut_equilibrium (C : ℝ) (hC0 : 0 ≤ C) (hClt : C < 1 / 20) :
    ∃ θ : Fin 4 → ℝ,
      (∀ i : Fin 4, ∑ j : Fin 4, braessShortcutK C i j * Real.sin (θ i - θ j) = braessInjection i) ∧
      (∀ i : Fin 4, braessInjection i +
        nodeNetTorque (fun _ => 0) (braessShortcutK C) (fun _ => 1) θ 1 0 i = 0) ∧
      (∀ i j : Fin 4, 0 < braessShortcutK C i j → |Real.sin (θ i - θ j)| < 1) := by
  have h1sub_pos : 0 < 1 - C := by linarith
  set sZ : ℝ := (19 / 20) / (1 - C)
  set sX : ℝ := (19 / 20) * (1 - 2 * C) / (1 - C)
  have hsZ_pos : 0 < sZ := div_pos (by norm_num) h1sub_pos
  have hsZ_lt1 : sZ < 1 := (div_lt_one h1sub_pos).mpr (by linarith)
  have hsX_pos : 0 < sX := div_pos (mul_pos (by norm_num) (by linarith)) h1sub_pos
  have hsX_lt1 : sX < 1 := (div_lt_one h1sub_pos).mpr (by linarith)
  let x : ℝ := Real.arcsin sX
  let z : ℝ := Real.arcsin sZ
  have hSinX : Real.sin x = sX := Real.sin_arcsin (by linarith) hsX_lt1.le
  have hSinZ : Real.sin z = sZ := Real.sin_arcsin (by linarith) hsZ_lt1.le
  let θ : Fin 4 → ℝ := fun i => match i with
    | ⟨0, _⟩ => Real.pi - x
    | ⟨1, _⟩ => Real.pi
    | ⟨2, _⟩ => z
    | ⟨3, _⟩ => 0
  have hEq : ∀ i : Fin 4,
      ∑ j : Fin 4, braessShortcutK C i j * Real.sin (θ i - θ j) = braessInjection i := by
    intro i
    fin_cases i
    · simp [Fin.sum_univ_four, braessShortcutK, braessBaseK, braessInjection, θ]
    · simp [Fin.sum_univ_four, braessShortcutK, braessBaseK, braessInjection, θ]
      rw [hSinX, hSinZ]
      dsimp only [sX, sZ]
      field_simp [h1sub_pos.ne']
      ring
    · simp [Fin.sum_univ_four, braessShortcutK, braessBaseK, braessInjection, θ]
      rw [hSinZ]
      dsimp only [sZ]
      field_simp [h1sub_pos.ne']
      ring
    · simp [Fin.sum_univ_four, braessShortcutK, braessBaseK, braessInjection, θ]
      rw [hSinX, hSinZ]
      dsimp only [sX, sZ]
      field_simp [h1sub_pos.ne']
      ring
  have hTorque : ∀ i : Fin 4,
      braessInjection i + nodeNetTorque (fun _ => 0) (braessShortcutK C) (fun _ => 1) θ 1 0 i = 0 := by
    intro i
    have hi := hEq i
    unfold nodeNetTorque syncTorque
    simp only [neg_zero, zero_mul, zero_add, mul_one]
    have hneg : ∑ j : Fin 4, -braessShortcutK C i j * Real.sin (θ i - θ j) =
        -(∑ j : Fin 4, braessShortcutK C i j * Real.sin (θ i - θ j)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hneg, hi]
    ring
  have hMargin : ∀ i j : Fin 4, 0 < braessShortcutK C i j → |Real.sin (θ i - θ j)| < 1 := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      simp [braessShortcutK, braessBaseK, θ] at hij ⊢
    · rw [hSinX, abs_of_pos hsX_pos]; exact hsX_lt1
    · rw [hSinX, abs_of_pos hsX_pos]; exact hsX_lt1
    · rw [hSinX, abs_of_pos hsX_pos]; exact hsX_lt1
    · rw [hSinZ, abs_of_pos hsZ_pos]; exact hsZ_lt1
    · rw [hSinZ, abs_of_pos hsZ_pos]; exact hsZ_lt1
    · rw [hSinZ, abs_of_pos hsZ_pos]; exact hsZ_lt1
    · rw [hSinX, abs_of_pos hsX_pos]; exact hsX_lt1
    · rw [hSinZ, abs_of_pos hsZ_pos]; exact hsZ_lt1
  exact ⟨θ, hEq, hTorque, hMargin⟩

private theorem braess_shortcut_no_equilibrium (C : ℝ) (hC : 1 ≤ C) :
    ¬ ∃ θ : Fin 4 → ℝ,
      ∀ i : Fin 4, ∑ j : Fin 4, braessShortcutK C i j * Real.sin (θ i - θ j) =
        braessInjection i := by
  rintro ⟨θ, hθ⟩
  set x : ℝ := θ 1 - θ 0
  set y : ℝ := θ 0 - θ 3
  set z : ℝ := θ 2 - θ 3
  have h0 : -Real.sin x + Real.sin y = 0 := by
    have h := hθ 0
    simp [Fin.sum_univ_four, braessShortcutK, braessBaseK, braessInjection] at h
    have hneg : Real.sin (θ 0 - θ 1) = -Real.sin x := by
      rw [show θ 0 - θ 1 = -x by dsimp [x]; ring, Real.sin_neg]
    rw [hneg] at h
    change -Real.sin x + Real.sin y = 0 at h
    exact h
  have h3 : -Real.sin y - Real.sin z = -(19 / 10) := by
    have h := hθ 3
    simp [Fin.sum_univ_four, braessShortcutK, braessBaseK, braessInjection] at h
    have hnegY : Real.sin (θ 3 - θ 0) = -Real.sin y := by
      rw [show θ 3 - θ 0 = -y by dsimp [y]; ring, Real.sin_neg]
    have hnegZ : Real.sin (θ 3 - θ 2) = -Real.sin z := by
      rw [show θ 3 - θ 2 = -z by dsimp [z]; ring, Real.sin_neg]
    rw [hnegY, hnegZ] at h
    linarith only [h]
  have h1 : Real.sin x + C * Real.sin (x + y - z) = 19 / 20 := by
    have h := hθ 1
    simp [Fin.sum_univ_four, braessShortcutK, braessBaseK, braessInjection] at h
    have hxyz : θ 1 - θ 2 = x + y - z := by dsimp [x, y, z]; ring
    rw [hxyz] at h
    change Real.sin x + C * Real.sin (x + y - z) = 19 / 20 at h
    exact h
  have hSinXY : Real.sin y = Real.sin x := by linarith only [h0]
  have hSinSum : Real.sin y + Real.sin z = 19 / 10 := by linarith only [h3]
  have hSinY_le : Real.sin y ≤ 1 := Real.sin_le_one y
  have hSinZ_le : Real.sin z ≤ 1 := Real.sin_le_one z
  have hSinX_ge : 9 / 10 ≤ Real.sin x := by linarith only [hSinXY, hSinSum, hSinZ_le]
  have hSinZ_ge : 9 / 10 ≤ Real.sin z := by linarith only [hSinSum, hSinY_le]
  have hSinX_le : Real.sin x ≤ 1 := Real.sin_le_one x
  have hCsin_le : C * Real.sin (x + y - z) ≤ 1 / 20 := by linarith only [h1, hSinX_ge]
  have hCosSqEq : Real.cos y ^ 2 = Real.cos x ^ 2 := by
    have hx1 := Real.cos_sq_add_sin_sq x
    have hy1 := Real.cos_sq_add_sin_sq y
    rw [hSinXY] at hy1
    linarith only [hx1, hy1]
  have hCosCases : Real.cos y = Real.cos x ∨ Real.cos y = -Real.cos x := by
    have hfac : (Real.cos y - Real.cos x) * (Real.cos y + Real.cos x) = 0 := by
      linear_combination hCosSqEq
    rcases mul_eq_zero.mp hfac with hsub | hadd
    · exact Or.inl (by linarith only [hsub])
    · exact Or.inr (by linarith only [hadd])
  have hExpand : Real.sin (x + y - z) =
      (Real.sin x * Real.cos y + Real.cos x * Real.sin y) * Real.cos z -
        (Real.cos x * Real.cos y - Real.sin x * Real.sin y) * Real.sin z := by
    rw [Real.sin_sub, Real.sin_add, Real.cos_add]
  rcases hCosCases with hSame | hOpp
  · have hSinXYZ : Real.sin (x + y - z) =
        2 * Real.sin x * Real.cos x * Real.cos z + (2 * Real.sin x ^ 2 - 1) * Real.sin z := by
      rw [hExpand, hSinXY, hSame]
      have hpyth := Real.cos_sq_add_sin_sq x
      linear_combination -Real.sin z * hpyth
    have hCosX_sq : Real.cos x ^ 2 ≤ 19 / 100 := by
      have hpyth := Real.cos_sq_add_sin_sq x
      nlinarith only [hpyth, hSinX_ge]
    have hCosZ_sq : Real.cos z ^ 2 ≤ 19 / 100 := by
      have hpyth := Real.cos_sq_add_sin_sq z
      nlinarith only [hpyth, hSinZ_ge]
    have hAMGM_lo : -(Real.cos x ^ 2 + Real.cos z ^ 2) ≤ 2 * Real.cos x * Real.cos z := by
      nlinarith only [sq_nonneg (Real.cos x + Real.cos z)]
    have hCross_lo : -(38 / 100 : ℝ) ≤ 2 * Real.sin x * Real.cos x * Real.cos z := by
      have h1' : -(38 / 100 : ℝ) ≤ 2 * Real.cos x * Real.cos z := by
        linarith only [hAMGM_lo, hCosX_sq, hCosZ_sq]
      nlinarith only [h1', hSinX_ge, hSinX_le]
    have hMain_lo : 558 / 1000 ≤ (2 * Real.sin x ^ 2 - 1) * Real.sin z := by
      have h2s : 62 / 100 ≤ 2 * Real.sin x ^ 2 - 1 := by nlinarith only [hSinX_ge]
      nlinarith only [h2s, hSinZ_ge]
    have hSinXYZ_ge : 178 / 1000 ≤ Real.sin (x + y - z) := by
      linarith only [hSinXYZ, hCross_lo, hMain_lo]
    have hCmul : 178 / 1000 ≤ C * Real.sin (x + y - z) := by nlinarith only [hC, hSinXYZ_ge]
    linarith only [hCmul, hCsin_le]
  · have hSinXYZ : Real.sin (x + y - z) = Real.sin z := by
      rw [hExpand, hSinXY, hOpp]
      have hpyth := Real.cos_sq_add_sin_sq x
      linear_combination Real.sin z * hpyth
    have hCmul : 9 / 10 ≤ C * Real.sin (x + y - z) := by
      rw [hSinXYZ]
      nlinarith only [hC, hSinZ_ge]
    linarith only [hCmul, hCsin_le]

/-- **AC Power-Grid Braess's Paradox & Conductance Phase Transition Theorem:**
On the 4-node AC/Kuramoto oscillator network with balanced injections
`braessInjection = (0, 19/20, 19/20, -19/10)`:
1. **Small-conductance equilibrium regime (`0 ≤ C < 1 / 20`, explicitly witnessing
   both `C = 0` and `C = 1 / 40`):** There exists an exact phase-locked synchronous
   equilibrium `θ : Fin 4 → ℝ` satisfying AC power balance
   (`P i + nodeNetTorque 0 (braessShortcutK C) 1 θ 1 0 i = 0`), strict line safety
   margins `|sin(θ i - θ j)| < 1` on EVERY active line, AND strictly positive
   active inter-node dissipation (`0 < totalNetworkPowerInjection`) forced by
   `nonzero_injection_equilibrium_forces_positive_dissipation`.
2. **Large-conductance Braess destruction regime (`C ≥ 1`):** Even though every
   coupling increases (`K₀ i j ≤ K₁(C) i j`), NO global phase-locked synchronous
   equilibrium `θ : Fin 4 → ℝ` exists anywhere on `ℝ⁴`.
3. **Sharp contrast with both weighted and unweighted Laplacian spectral gaps:**
   Adding link `(1, 2)` monotonically and strictly increases the weighted Fiedler
   eigenvalue (`2 - √2 < weightedSpectralGap (braessShortcutK C)` for every `C > 0`,
   reaching `2` for `C ≥ 1`) as well as the unweighted support-graph spectral gap
   (`spectralGap braessBaseGraph ≤ 1 < 2 ≤ spectralGap braessCycleGraph`),
   proving that link addition is monotone for scalar spectral expansion yet
   NON-MONOTONE for phase-coupled AC synchronization. -/
theorem ac_grid_braess_paradox_link_addition_destroys_equilibrium :
    (∑ i : Fin 4, braessInjection i = 0) ∧
    (∀ C : ℝ, 0 ≤ C → C < 1 / 20 →
      ∃ θ : Fin 4 → ℝ,
        (∀ i : Fin 4, ∑ j : Fin 4, braessShortcutK C i j * Real.sin (θ i - θ j) = braessInjection i) ∧
        (∀ i : Fin 4, braessInjection i +
          nodeNetTorque (fun _ => 0) (braessShortcutK C) (fun _ => 1) θ 1 0 i = 0) ∧
        (∀ i j : Fin 4, 0 < braessShortcutK C i j → |Real.sin (θ i - θ j)| < 1) ∧
        0 < totalNetworkPowerInjection (fun _ => 0) (braessShortcutK C) (fun _ => 1) θ 1 0) ∧
    (∃ θ : Fin 4 → ℝ,
      (∀ i : Fin 4, ∑ j : Fin 4, braessShortcutK (1 / 40) i j * Real.sin (θ i - θ j) =
        braessInjection i) ∧
      (∀ i j : Fin 4, 0 < braessShortcutK (1 / 40) i j → |Real.sin (θ i - θ j)| < 1)) ∧
    (∀ C : ℝ, 1 ≤ C →
      (∀ i j : Fin 4, braessBaseK i j ≤ braessShortcutK C i j) ∧
      ¬ ∃ θ : Fin 4 → ℝ,
        ∀ i : Fin 4, ∑ j : Fin 4, braessShortcutK C i j * Real.sin (θ i - θ j) =
          braessInjection i) ∧
    (braessBaseGraph ≤ braessCycleGraph ∧
      spectralGap braessBaseGraph < spectralGap braessCycleGraph ∧
      (∀ C : ℝ, 0 < C →
        weightedSpectralGap (braessShortcutK 0) < weightedSpectralGap (braessShortcutK C))) := by
  have hBal : ∑ i : Fin 4, braessInjection i = 0 := by
    rw [Fin.sum_univ_four]
    norm_num [braessInjection]
  have hKSymm : ∀ C i j, braessShortcutK C i j = braessShortcutK C j i := by
    intro C i j
    fin_cases i <;> fin_cases j <;> simp [braessShortcutK, braessBaseK]
  have hKNN : ∀ C, 0 ≤ C → ∀ i j, 0 ≤ braessShortcutK C i j := by
    intro C hC i j
    fin_cases i <;> fin_cases j <;> simp [braessShortcutK, braessBaseK] <;> linarith
  have hSmall : ∀ C : ℝ, 0 ≤ C → C < 1 / 20 →
      ∃ θ : Fin 4 → ℝ,
        (∀ i : Fin 4, ∑ j : Fin 4, braessShortcutK C i j * Real.sin (θ i - θ j) = braessInjection i) ∧
        (∀ i : Fin 4, braessInjection i +
          nodeNetTorque (fun _ => 0) (braessShortcutK C) (fun _ => 1) θ 1 0 i = 0) ∧
        (∀ i j : Fin 4, 0 < braessShortcutK C i j → |Real.sin (θ i - θ j)| < 1) ∧
        0 < totalNetworkPowerInjection (fun _ => 0) (braessShortcutK C) (fun _ => 1) θ 1 0 := by
    intro C hC0 hClt
    obtain ⟨θ, hEq, hTorque, hMargin⟩ := braess_small_shortcut_equilibrium C hC0 hClt
    have hDiss := nonzero_injection_equilibrium_forces_positive_dissipation
      (hKNN C hC0) (hKSymm C) hEq ⟨1, by norm_num [braessInjection]⟩
    exact ⟨θ, hEq, hTorque, hMargin, hDiss⟩
  have hSmallQuarter : ∃ θ : Fin 4 → ℝ,
      (∀ i : Fin 4, ∑ j : Fin 4, braessShortcutK (1 / 40) i j * Real.sin (θ i - θ j) =
        braessInjection i) ∧
      (∀ i j : Fin 4, 0 < braessShortcutK (1 / 40) i j → |Real.sin (θ i - θ j)| < 1) := by
    obtain ⟨θ, hEq, _, hMargin, _⟩ := hSmall (1 / 40) (by norm_num) (by norm_num)
    exact ⟨θ, hEq, hMargin⟩
  have hNoEq : ∀ C : ℝ, 1 ≤ C →
      (∀ i j : Fin 4, braessBaseK i j ≤ braessShortcutK C i j) ∧
      ¬ ∃ θ : Fin 4 → ℝ,
        ∀ i : Fin 4, ∑ j : Fin 4, braessShortcutK C i j * Real.sin (θ i - θ j) =
          braessInjection i := by
    intro C hC
    refine ⟨fun i j => ?_, braess_shortcut_no_equilibrium C hC⟩
    unfold braessShortcutK
    split_ifs <;> linarith
  have hSpecGap := braess_graphs_spectralGap_strict_increase
  have hBaseW : weightedSpectralGap (braessShortcutK 0) = 2 - Real.sqrt 2 := by
    have h0 := (braess_weighted_spectralGap_exact 0 le_rfl).1
    rw [h0]
    norm_num
  have hWStrict : ∀ C : ℝ, 0 < C →
      weightedSpectralGap (braessShortcutK 0) < weightedSpectralGap (braessShortcutK C) := by
    intro C hC
    rw [hBaseW]
    exact (braess_weighted_spectralGap_exact C hC.le).2.1 hC
  exact ⟨hBal, hSmall, hSmallQuarter, hNoEq, ⟨hSpecGap.1, hSpecGap.2.2.2, hWStrict⟩⟩

end ACGridBraessParadox

/-! ## Section 3: The Borel-Cantelli Revelation-vs-Lawfulness Complementarity Wall -/

section BorelCantelliComplementarityWall

/-- Unit-interval conversion of a per-step probability `rate i ∈ [0, 1)`. -/
def rateUnit (rate : ℕ → ℝ) (hrate : ∀ i, 0 ≤ rate i ∧ rate i < 1) (i : ℕ) : unitInterval :=
  ⟨rate i, (hrate i).1, (hrate i).2.le⟩

/-- Independent Bernoulli product probability law on randomized schedules
`ω : ℕ → Bool` with step-`i` activation probability `rate i`. -/
def scheduleLaw (rate : ℕ → ℝ) (hrate : ∀ i, 0 ≤ rate i ∧ rate i < 1) : Measure (ℕ → Bool) :=
  Measure.infinitePi fun i => bernoulliMeasure true false (rateUnit rate hrate i)

instance instIsProbScheduleLaw (rate : ℕ → ℝ) (hrate : ∀ i, 0 ≤ rate i ∧ rate i < 1) :
    IsProbabilityMeasure (scheduleLaw rate hrate) := by
  unfold scheduleLaw
  infer_instance

/-- Random audit/intervention schedule realized by sample sequence `ω : ℕ → Bool`. -/
def randomSchedule (ω : ℕ → Bool) : Set ℕ := {i | ω i = true}

/-- Event that step `i` is selected by the randomized schedule. -/
def auditEvent (i : ℕ) : Set (ℕ → Bool) := {ω | ω i = true}

theorem measurableSet_auditEvent (i : ℕ) : MeasurableSet (auditEvent i) := by
  change MeasurableSet ((fun ω : ℕ → Bool => ω i) ⁻¹' {true})
  exact (measurable_pi_apply i) (measurableSet_singleton true)

theorem scheduleLaw_auditEvent (rate : ℕ → ℝ) (hrate : ∀ i, 0 ≤ rate i ∧ rate i < 1) (i : ℕ) :
    scheduleLaw rate hrate (auditEvent i) = ENNReal.ofReal (rate i) := by
  have hpi : auditEvent i = Set.pi ({i} : Finset ℕ) (fun _ => ({true} : Set Bool)) := by
    ext ω
    simp [auditEvent]
  rw [hpi, scheduleLaw, Measure.infinitePi_pi _ (fun _ _ => measurableSet_singleton _),
    Finset.prod_singleton]
  have hreal : (bernoulliMeasure true false (rateUnit rate hrate i)).real {true} = rate i := by
    simp [rateUnit]
  rw [← hreal, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]

theorem scheduleLaw_iIndepSet (rate : ℕ → ℝ) (hrate : ∀ i, 0 ≤ rate i ∧ rate i < 1) :
    iIndepSet auditEvent (scheduleLaw rate hrate) := by
  rw [iIndepSet_iff_meas_biInter measurableSet_auditEvent]
  intro s
  have hpi : (⋂ i ∈ s, auditEvent i) = Set.pi (s : Set ℕ) (fun _ => ({true} : Set Bool)) := by
    ext ω
    simp [auditEvent]
  rw [hpi, scheduleLaw, Measure.infinitePi_pi _ (fun _ _ => measurableSet_singleton _)]
  refine Finset.prod_congr rfl fun i _ => ?_
  change (bernoulliMeasure true false (rateUnit rate hrate i)) {true} =
    scheduleLaw rate hrate (auditEvent i)
  rw [scheduleLaw_auditEvent]
  have hreal : (bernoulliMeasure true false (rateUnit rate hrate i)).real {true} = rate i := by
    simp [rateUnit]
  rw [← hreal, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]

/-- Exact Borel-Cantelli 0-1 dichotomy on the independent schedule space:
- If `Summable rate`, `randomSchedule ω` is almost surely finite (First Borel-Cantelli).
- If `¬ Summable rate`, `randomSchedule ω` is almost surely infinite (Second Borel-Cantelli). -/
theorem scheduleLaw_borel_cantelli_dichotomy (rate : ℕ → ℝ) (hrate : ∀ i, 0 ≤ rate i ∧ rate i < 1) :
    (Summable rate → ∀ᵐ ω ∂scheduleLaw rate hrate, (randomSchedule ω).Finite) ∧
    (¬ Summable rate → ∀ᵐ ω ∂scheduleLaw rate hrate, (randomSchedule ω).Infinite) := by
  have hmeas_eq : ∀ i, scheduleLaw rate hrate (auditEvent i) = ENNReal.ofReal (rate i) :=
    scheduleLaw_auditEvent rate hrate
  constructor
  · intro hsum
    have hfin : (∑' i, scheduleLaw rate hrate (auditEvent i)) ≠ ⊤ := by
      simp_rw [hmeas_eq]
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun i => (hrate i).1) hsum]
      exact ENNReal.ofReal_ne_top
    simpa only [randomSchedule, auditEvent, Set.mem_ofPred_eq] using
      MeasureTheory.ae_finite_setOfPred_mem hfin
  · intro hdiv
    have htop : (∑' i, scheduleLaw rate hrate (auditEvent i)) = ⊤ := by
      simp_rw [hmeas_eq]
      by_contra hne
      have hsumNN : Summable (fun i => Real.toNNReal (rate i)) :=
        ENNReal.tsum_coe_ne_top_iff_summable.mp (by
          simpa only [ENNReal.ofReal] using hne)
      have hsumR : Summable rate := by
        refine (NNReal.summable_coe.mpr hsumNN).congr fun i => ?_
        exact Real.coe_toNNReal (rate i) (hrate i).1
      exact hdiv hsumR
    have hone : scheduleLaw rate hrate (limsup auditEvent atTop) = 1 :=
      ProbabilityTheory.measure_limsup_eq_one measurableSet_auditEvent
        (scheduleLaw_iIndepSet rate hrate) htop
    have hae : ∀ᵐ ω ∂scheduleLaw rate hrate, ω ∈ limsup auditEvent atTop := by
      rw [ae_iff]
      have hmeasLimsup : MeasurableSet (limsup auditEvent atTop) := by
        rw [Filter.limsup_eq_iInf_iSup_of_nat]
        simp only [Set.iInf_eq_iInter, Set.iSup_eq_iUnion]
        exact MeasurableSet.iInter fun _ => MeasurableSet.iUnion fun i =>
          MeasurableSet.iUnion fun _ => measurableSet_auditEvent i
      have hcompl : scheduleLaw rate hrate (limsup auditEvent atTop)ᶜ = 0 := by
        rw [prob_compl_eq_one_sub hmeasLimsup, hone, tsub_self]
      simpa only [Set.compl_def, Set.mem_ofPred_eq] using hcompl
    filter_upwards [hae] with ω hω
    have hfreq : ∃ᶠ i in atTop, ω i = true := by
      rw [Filter.limsup_eq_iInf_iSup_of_nat, Set.iInf_eq_iInter] at hω
      rw [Filter.frequently_atTop]
      intro n
      have hn := Set.mem_iInter.mp hω n
      rw [Set.iSup_eq_iUnion] at hn
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hn
      rw [Set.iSup_eq_iUnion] at hi
      obtain ⟨hge, htrue⟩ := Set.mem_iUnion.mp hi
      exact ⟨i, hge, htrue⟩
    exact Set.infinite_iff_exists_gt.mpr fun m => by
      obtain ⟨k, hk, htrue⟩ := Filter.frequently_atTop.mp hfreq (m + 1)
      exact ⟨k, htrue, by omega⟩

/-- Positive lawful-order likelihood floor predicate on an unbounded `PainPanel`. -/
def PositiveLawfulFloor {Ω Site : Type*} [MeasurableSpace Ω] {firstHuman : ℕ}
    (panel : PainPanel Ω Site firstHuman) (design biology : Measure Ω)
    (rival : ∀ n, 0 < biology.real (panel.history n)) : Prop :=
  ∃ L : ℝ, 0 < L ∧ ∀ n, L ≤ likelihoodRatio design biology (panel.history n) (rival n)

/-- Almost-sure audited-cascade recovery predicate over randomized schedules
governed by `scheduleLaw rate hrate`. -/
def AlmostSureCascadeRecovery (a : Accuracy) (θ : Bool)
    (rate : ℕ → ℝ) (hrate : ∀ i, 0 ≤ rate i ∧ rate i < 1) : Prop :=
  ∀ᵐ ω ∂scheduleLaw rate hrate,
    ∀ᵐ x ∂law a θ, Tendsto (auditedPosteriorError a θ (randomSchedule ω) x) atTop (𝓝 0)

/-- **The Borel-Cantelli Revelation-vs-Lawfulness Complementarity Wall:**
On a shared per-episode rate sequence `rate : ℕ → ℝ` (`0 ≤ rate i < 1`) governing both
selective physical-rule suspension (`VanishingRateMiracleSummabilityDichotomy`)
and an independent randomized epistemic audit schedule (`scheduleLaw rate hrate` driving
`AuditedCascadeInfiniteScheduleZeroOneLaw`):
1. **Summable regime (`Summable rate`):** `PositiveLawfulFloor` holds (with every
   floor `L > 0` capping the total budget `∑' i, rate i ≤ -Real.log L`), AND almost
   surely `randomSchedule ω` is finite, forcing the epistemic herd to freeze at a
   strictly positive error floor (`finite_schedule_freezes`) and failing posterior
   consistency!
2. **Divergent regime (`¬ Summable rate`):** `AlmostSureCascadeRecovery` holds (the
   randomized audit schedule is almost surely infinite and breaks the herd with
   error `→ 0`), AND the lawful-order likelihood ratio collapses to `0`!
3. **Complementarity Wall:** NO independent rate sequence `rate` can simultaneously
   achieve BOTH `PositiveLawfulFloor` AND `AlmostSureCascadeRecovery`! -/
theorem borel_cantelli_revelation_vs_lawfulness_wall
    {Ω Site : Type*} [MeasurableSpace Ω] {firstHuman : ℕ}
    (panel : PainPanel Ω Site firstHuman) (design biology : Measure Ω)
    [IsProbabilityMeasure design] [IsProbabilityMeasure biology]
    (rate : ℕ → ℝ) (hrate : ∀ i, 0 ≤ rate i ∧ rate i < 1)
    (rival : ∀ n, 0 < biology.real (panel.history n))
    (hstep : ∀ i, 0 < design.real (panel.history i) →
      stepRatio design biology (panel.history i) (panel.episode i).event = 1 - rate i)
    (a : Accuracy) (θ : Bool) :
    (Summable rate →
      PositiveLawfulFloor panel design biology rival ∧
      (∀ L > 0, (∀ n, L ≤ likelihoodRatio design biology (panel.history n) (rival n)) →
        ∑' i, rate i ≤ -Real.log L) ∧
      (∀ᵐ ω ∂scheduleLaw rate hrate,
        (randomSchedule ω).Finite ∧
        (∀ᵐ x ∂law a θ, ∃ c : ℝ, 0 < c ∧
          ∀ᶠ n in atTop, auditedPosteriorError a θ (randomSchedule ω) x n = c) ∧
        ¬ (∀ᵐ x ∂law a θ, Tendsto (auditedPosteriorError a θ (randomSchedule ω) x) atTop (𝓝 0)))) ∧
    (¬ Summable rate →
      AlmostSureCascadeRecovery a θ rate hrate ∧
      Tendsto (fun n => likelihoodRatio design biology (panel.history n) (rival n))
        atTop (𝓝 0)) ∧
    ¬ (PositiveLawfulFloor panel design biology rival ∧
      AlmostSureCascadeRecovery a θ rate hrate) := by
  have hBC := scheduleLaw_borel_cantelli_dichotomy rate hrate
  have hSumBranch : Summable rate →
      PositiveLawfulFloor panel design biology rival ∧
      (∀ L > 0, (∀ n, L ≤ likelihoodRatio design biology (panel.history n) (rival n)) →
        ∑' i, rate i ≤ -Real.log L) ∧
      (∀ᵐ ω ∂scheduleLaw rate hrate,
        (randomSchedule ω).Finite ∧
        (∀ᵐ x ∂law a θ, ∃ c : ℝ, 0 < c ∧
          ∀ᶠ n in atTop, auditedPosteriorError a θ (randomSchedule ω) x n = c) ∧
        ¬ (∀ᵐ x ∂law a θ, Tendsto (auditedPosteriorError a θ (randomSchedule ω) x) atTop (𝓝 0))) := by
    intro hsum
    have hFloor : PositiveLawfulFloor panel design biology rival :=
      (positive_floor_iff_summable_interventions panel design biology rate hrate rival hstep).mpr hsum
    have hBudget : ∀ L > 0,
        (∀ n, L ≤ likelihoodRatio design biology (panel.history n) (rival n)) →
        ∑' i, rate i ≤ -Real.log L := fun L hL hf =>
      (positive_floor_implies_summable_and_budget panel design biology rate hrate rival
        (fun i hi => (hstep i hi).le) hL hf).2.1
    have hFreeze : ∀ᵐ ω ∂scheduleLaw rate hrate,
        (randomSchedule ω).Finite ∧
        (∀ᵐ x ∂law a θ, ∃ c : ℝ, 0 < c ∧
          ∀ᶠ n in atTop, auditedPosteriorError a θ (randomSchedule ω) x n = c) ∧
        ¬ (∀ᵐ x ∂law a θ, Tendsto (auditedPosteriorError a θ (randomSchedule ω) x) atTop (𝓝 0)) := by
      filter_upwards [hBC.1 hsum] with ω hfin
      refine ⟨hfin, finite_schedule_freezes a θ hfin, fun hcons => ?_⟩
      exact hfin.not_infinite ((audited_cascade_consistent_iff_infinite_schedule a θ (randomSchedule ω)).mp hcons)
    exact ⟨hFloor, hBudget, hFreeze⟩
  have hDivBranch : ¬ Summable rate →
      AlmostSureCascadeRecovery a θ rate hrate ∧
      Tendsto (fun n => likelihoodRatio design biology (panel.history n) (rival n))
        atTop (𝓝 0) := by
    intro hdiv
    have hRec : AlmostSureCascadeRecovery a θ rate hrate := by
      filter_upwards [hBC.2 hdiv] with ω hinf
      exact (audited_cascade_consistent_iff_infinite_schedule a θ (randomSchedule ω)).mpr hinf
    have hCol := divergent_sum_collapses_to_zero panel design biology rate hrate hdiv rival
      (fun i hi => (hstep i hi).le)
    exact ⟨hRec, hCol⟩
  have hWall : ¬ (PositiveLawfulFloor panel design biology rival ∧
      AlmostSureCascadeRecovery a θ rate hrate) := by
    rintro ⟨⟨L, hL, hfloor⟩, hrec⟩
    have hsum : Summable rate :=
      (positive_floor_implies_summable_and_budget panel design biology rate hrate rival
        (fun i hi => (hstep i hi).le) hL hfloor).1
    obtain ⟨ω, hrecω, hfinω⟩ := (hrec.and (hBC.1 hsum)).exists
    exact hfinω.not_infinite ((audited_cascade_consistent_iff_infinite_schedule a θ (randomSchedule ω)).mp hrecω)
  exact ⟨hSumBranch, hDivBranch, hWall⟩

/-- Critical `1 / (2t)` fading-archive intervention rate `δ_arch k = 1 / (2 * (k + 1))`. -/
def fadingArchiveRate (k : ℕ) : ℝ := 1 / (2 * ((k : ℝ) + 1))

theorem fadingArchiveRate_bounds (k : ℕ) :
    0 ≤ fadingArchiveRate k ∧ fadingArchiveRate k < 1 := by
  unfold fadingArchiveRate
  have hpos : (0 : ℝ) < 2 * ((k : ℝ) + 1) := by positivity
  have hgt : (1 : ℝ) < 2 * ((k : ℝ) + 1) := by
    have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    linarith
  exact ⟨div_nonneg zero_le_one hpos.le, (div_lt_one hpos).mpr hgt⟩

/-- Event that no hit occurs strictly before index `n` (`ω k = false` for all `k < n`). -/
def noHitBefore (n : ℕ) : Set (ℕ → Bool) := {ω | ∀ k < n, ω k = false}

theorem measurableSet_noHitBefore (n : ℕ) : MeasurableSet (noHitBefore n) := by
  have hpi : noHitBefore n = Set.pi (Finset.range n : Set ℕ) (fun _ => ({false} : Set Bool)) := by
    ext ω
    simp [noHitBefore]
  rw [hpi]
  exact MeasurableSet.pi (Finset.countable_toSet _) fun _ _ => measurableSet_singleton false

/-- Exact no-hit-before-`n` survival product identity under `scheduleLaw`:
`Pr(noHitBefore n) = ∏ k ∈ Finset.range n, (1 - rate k)`. -/
theorem scheduleLaw_noHitBefore (rate : ℕ → ℝ) (hrate : ∀ i, 0 ≤ rate i ∧ rate i < 1) (n : ℕ) :
    scheduleLaw rate hrate (noHitBefore n) =
      ENNReal.ofReal (∏ k ∈ Finset.range n, (1 - rate k)) ∧
    (scheduleLaw rate hrate).real (noHitBefore n) =
      ∏ k ∈ Finset.range n, (1 - rate k) := by
  have hpi : noHitBefore n = Set.pi (Finset.range n : Set ℕ) (fun _ => ({false} : Set Bool)) := by
    ext ω
    simp [noHitBefore]
  have hfalse : ∀ k : ℕ,
      (bernoulliMeasure true false (rateUnit rate hrate k)) {false} =
        ENNReal.ofReal (1 - rate k) := by
    intro k
    have hcompl : ({false} : Set Bool) = ({true} : Set Bool)ᶜ := by
      ext b; cases b <;> simp
    have htrue : (bernoulliMeasure true false (rateUnit rate hrate k)) {true} =
        ENNReal.ofReal (rate k) := by
      have hreal : (bernoulliMeasure true false (rateUnit rate hrate k)).real {true} = rate k := by
        simp [rateUnit]
      rw [← hreal, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
    rw [hcompl, prob_compl_eq_one_sub (measurableSet_singleton true), htrue,
      ← ENNReal.ofReal_one, ENNReal.ofReal_sub _ (hrate k).1]
  have hMeas : scheduleLaw rate hrate (noHitBefore n) =
      ENNReal.ofReal (∏ k ∈ Finset.range n, (1 - rate k)) := by
    rw [hpi, scheduleLaw, Measure.infinitePi_pi _ (fun _ _ => measurableSet_singleton _)]
    simp_rw [hfalse]
    rw [← ENNReal.ofReal_prod_of_nonneg (fun k _ => sub_nonneg.mpr (hrate k).2.le)]
  have hReal : (scheduleLaw rate hrate).real (noHitBefore n) =
      ∏ k ∈ Finset.range n, (1 - rate k) := by
    rw [measureReal_def, hMeas, ENNReal.toReal_ofReal
      (Finset.prod_nonneg fun k _ => sub_nonneg.mpr (hrate k).2.le)]
  exact ⟨hMeas, hReal⟩

/-- One-based first-hit time `T(ω) ∈ ℝ≥0∞`: equals `k + 1` at the least index `k` with
`ω k = true`, and equals `⊤` if `ω k = false` for all `k : ℕ`. -/
def firstHitTime (ω : ℕ → Bool) : ℝ≥0∞ :=
  ⨅ k : ℕ, if ω k = true then ((k + 1 : ℕ) : ℝ≥0∞) else ⊤

theorem measurable_firstHitTime : Measurable firstHitTime :=
  Measurable.iInf fun k =>
    Measurable.ite (measurableSet_auditEvent k) measurable_const measurable_const

theorem firstHitTime_eq_top_iff (ω : ℕ → Bool) :
    firstHitTime ω = ⊤ ↔ ∀ n : ℕ, ω ∈ noHitBefore n := by
  unfold firstHitTime noHitBefore
  constructor
  · intro h n k hk
    have hle : (⨅ j : ℕ, if ω j = true then ((j + 1 : ℕ) : ℝ≥0∞) else ⊤) ≤
        if ω k = true then ((k + 1 : ℕ) : ℝ≥0∞) else ⊤ := iInf_le _ k
    rw [h] at hle
    have hk_top : (if ω k = true then ((k + 1 : ℕ) : ℝ≥0∞) else ⊤) = ⊤ := top_unique hle
    cases hωk : ω k
    · rfl
    · simp [hωk] at hk_top
  · intro h
    refine eq_top_iff.mpr (le_iInf fun k => ?_)
    have hfk : ω k = false := h (k + 1) k (Nat.lt_succ_self k)
    simp [hfk]

/-- Pointwise tail-sum indicator representation of the one-based first-hit time `firstHitTime`. -/
theorem firstHitTime_eq_tsum_indicator (ω : ℕ → Bool) :
    firstHitTime ω = ∑' n : ℕ, (noHitBefore n).indicator (fun _ => (1 : ℝ≥0∞)) ω := by
  classical
  by_cases h : ∃ k : ℕ, ω k = true
  · let m : ℕ := Nat.find h
    have hm_true : ω m = true := Nat.find_spec h
    have hm_min : ∀ j < m, ω j = false := by
      intro j hj
      have hne : ω j ≠ true := Nat.find_min h hj
      cases hωj : ω j
      · rfl
      · exact (hne hωj).elim
    have hLHS : firstHitTime ω = ((m + 1 : ℕ) : ℝ≥0∞) := by
      unfold firstHitTime
      refine le_antisymm ?_ (le_iInf fun k => ?_)
      · calc
          (⨅ k : ℕ, if ω k = true then ((k + 1 : ℕ) : ℝ≥0∞) else ⊤)
              ≤ if ω m = true then ((m + 1 : ℕ) : ℝ≥0∞) else ⊤ := iInf_le _ m
          _ = ((m + 1 : ℕ) : ℝ≥0∞) := by simp [hm_true]
      · by_cases hk : ω k = true
        · have hle : m ≤ k := Nat.find_min' h hk
          simp only [hk, ↓reduceIte]
          exact_mod_cast Nat.succ_le_succ hle
        · simp [hk]
    have hRHS : (∑' n : ℕ, (noHitBefore n).indicator (fun _ => (1 : ℝ≥0∞)) ω) =
        ((m + 1 : ℕ) : ℝ≥0∞) := by
      rw [tsum_eq_sum (s := Finset.range (m + 1))]
      · have hsum1 : ∑ n ∈ Finset.range (m + 1),
            (noHitBefore n).indicator (fun _ => (1 : ℝ≥0∞)) ω =
            ∑ _n ∈ Finset.range (m + 1), (1 : ℝ≥0∞) := by
          refine Finset.sum_congr rfl fun n hn => ?_
          have hmem : ω ∈ noHitBefore n := fun j hj =>
            hm_min j (lt_of_lt_of_le hj (Nat.le_of_lt_succ (Finset.mem_range.mp hn)))
          simp [hmem]
        rw [hsum1, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      · intro n hn
        have hgt : m < n := Nat.lt_of_not_ge fun hle => hn (Finset.mem_range.mpr (Nat.lt_succ_of_le hle))
        have hnot : ω ∉ noHitBefore n := fun hmem => by
          have hf := hmem m hgt
          rw [hm_true] at hf
          exact Bool.noConfusion hf
        simp [hnot]
    rw [hLHS, hRHS]
  · push Not at h
    have hall : ∀ k : ℕ, ω k = false := fun k => by
      cases hωk : ω k
      · rfl
      · exact (h k hωk).elim
    have hLHS : firstHitTime ω = ⊤ :=
      (firstHitTime_eq_top_iff ω).mpr fun _ k _ => hall k
    have hRHS : (∑' n : ℕ, (noHitBefore n).indicator (fun _ => (1 : ℝ≥0∞)) ω) = ⊤ := by
      have hind : ∀ n : ℕ, (noHitBefore n).indicator (fun _ => (1 : ℝ≥0∞)) ω = 1 := fun n => by
        have hmem : ω ∈ noHitBefore n := fun k _ => hall k
        simp [hmem]
      simp_rw [hind]
      have hge : ∀ M : ℕ, (M : ℝ≥0∞) ≤ ∑' _n : ℕ, (1 : ℝ≥0∞) := fun M => by
        calc
          (M : ℝ≥0∞) = ∑ _n ∈ Finset.range M, (1 : ℝ≥0∞) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
          _ ≤ ∑' _n : ℕ, (1 : ℝ≥0∞) := sum_le_tsum (Finset.range M)
      exact ENNReal.eq_top_of_forall_nnreal_le fun r => by
        obtain ⟨M, hM⟩ := exists_nat_ge (r : ℝ)
        have hle : (r : ℝ≥0∞) ≤ (M : ℝ≥0∞) := by exact_mod_cast hM
        exact hle.trans (hge M)
    rw [hLHS, hRHS]

/-- Exact tail-sum expectation identity for the first-hit waiting time under `scheduleLaw`:
`E[firstHitTime] = ∑' n, Pr(noHitBefore n) = ∑' n, ∏_{k < n} (1 - rate k)`. -/
theorem scheduleLaw_firstHitTime_tail_sum
    (rate : ℕ → ℝ) (hrate : ∀ i, 0 ≤ rate i ∧ rate i < 1) :
    ∫⁻ ω, firstHitTime ω ∂scheduleLaw rate hrate =
      ∑' n : ℕ, ENNReal.ofReal (∏ k ∈ Finset.range n, (1 - rate k)) := by
  simp_rw [firstHitTime_eq_tsum_indicator]
  rw [lintegral_tsum (fun n => (measurable_const.indicator (measurableSet_noHitBefore n)).aemeasurable)]
  refine tsum_congr fun n => ?_
  rw [lintegral_indicator (measurableSet_noHitBefore n), setLIntegral_one,
    (scheduleLaw_noHitBefore rate hrate n).1]

/-- **Critical `1 / (2t)` Fading-Archive First-Hit & Survival Dichotomy:**
For the boundary rate `δ_arch k = 1 / (2 * (k + 1))`:
1. Exact probabilistic no-hit survival identity under `scheduleLaw`:
   `Pr(noHitBefore n) = ∏ k ∈ range n, (1 - 1 / (2 * (k + 1))) = (Nat.centralBinom n : ℝ) / 4 ^ n`.
2. Sharp inverse-square-root decay bound `(Nat.centralBinom n : ℝ) / 4 ^ n ≤ 1 / √(n + 1)`.
3. Guaranteed eventual recovery in finite time:
   `scheduleLaw fadingArchiveRate _ {ω | firstHitTime ω < ⊤} = 1` (`Pr(T < ∞) = 1`).
4. Infinite expected waiting time via the exact tail-sum formula:
   `∫⁻ ω, firstHitTime ω ∂scheduleLaw fadingArchiveRate _ = ⊤` (`E[T] = ∞`).
5. Direct coupling to any `PainPanel` capped by `1 - fadingArchiveRate i`:
   `likelihoodRatio n ≤ Pr(noHitBefore n)` for every `n`, and the lawful-order
   likelihood ratio collapses to `0` (`divergent_sum_collapses_to_zero`). -/
theorem fading_archive_critical_survival_dichotomy
    {Ω Site : Type*} [MeasurableSpace Ω] {firstHuman : ℕ}
    (panel : PainPanel Ω Site firstHuman) (design biology : Measure Ω)
    [IsProbabilityMeasure design] [IsProbabilityMeasure biology]
    (rival : ∀ n, 0 < biology.real (panel.history n))
    (cap : ∀ i, 0 < design.real (panel.history i) →
      stepRatio design biology (panel.history i) (panel.episode i).event ≤
        1 - fadingArchiveRate i) :
    (∀ n : ℕ, (scheduleLaw fadingArchiveRate fadingArchiveRate_bounds).real (noHitBefore n) =
      (Nat.centralBinom n : ℝ) / 4 ^ n) ∧
    (∀ n : ℕ, (Nat.centralBinom n : ℝ) / 4 ^ n ≤ 1 / Real.sqrt ((n : ℝ) + 1)) ∧
    scheduleLaw fadingArchiveRate fadingArchiveRate_bounds {ω | firstHitTime ω < ⊤} = 1 ∧
    (∫⁻ ω, firstHitTime ω ∂scheduleLaw fadingArchiveRate fadingArchiveRate_bounds) = ⊤ ∧
    ¬ Summable fadingArchiveRate ∧
    (∀ n : ℕ, likelihoodRatio design biology (panel.history n) (rival n) ≤
      (scheduleLaw fadingArchiveRate fadingArchiveRate_bounds).real (noHitBefore n)) ∧
    Tendsto (fun n => likelihoodRatio design biology (panel.history n) (rival n))
      atTop (𝓝 0) := by
  have hProd : ∀ n : ℕ, ∏ k ∈ Finset.range n, (1 - fadingArchiveRate k) =
      (Nat.centralBinom n : ℝ) / 4 ^ n := by
    intro n
    induction n with
    | zero => simp [Nat.centralBinom_zero]
    | succ m ih =>
      rw [Finset.prod_range_succ, ih]
      unfold fadingArchiveRate
      have hrec : ((m + 1 : ℕ) : ℝ) * (Nat.centralBinom (m + 1) : ℝ) =
          2 * (2 * (m : ℝ) + 1) * (Nat.centralBinom m : ℝ) := by
        exact_mod_cast Nat.succ_mul_centralBinom_succ m
      have hm1 : ((m : ℝ) + 1) ≠ 0 := by positivity
      have h4m : (4 : ℝ) ^ m ≠ 0 := by positivity
      rw [pow_succ]
      have hcast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := Nat.cast_add_one m
      rw [hcast] at hrec
      field_simp [hm1, h4m]
      linarith
  have hProbNoHit : ∀ n : ℕ,
      (scheduleLaw fadingArchiveRate fadingArchiveRate_bounds).real (noHitBefore n) =
        (Nat.centralBinom n : ℝ) / 4 ^ n := fun n =>
    (scheduleLaw_noHitBefore fadingArchiveRate fadingArchiveRate_bounds n).2.trans (hProd n)
  have hSqBound : ∀ n : ℕ, ((Nat.centralBinom n : ℝ) / 4 ^ n) ^ 2 * ((n : ℝ) + 1) ≤ 1 := by
    intro n
    induction n with
    | zero => simp [Nat.centralBinom_zero]
    | succ m ih =>
      have hstep : (Nat.centralBinom (m + 1) : ℝ) / 4 ^ (m + 1) =
          ((Nat.centralBinom m : ℝ) / 4 ^ m) * ((2 * (m : ℝ) + 1) / (2 * ((m : ℝ) + 1))) := by
        have h1 := hProd (m + 1)
        rw [Finset.prod_range_succ, hProd m] at h1
        rw [← h1]
        unfold fadingArchiveRate
        have hm1 : (2 * ((m : ℝ) + 1)) ≠ 0 := by positivity
        congr 1
        field_simp [hm1]
        ring
      rw [hstep, mul_pow]
      have hratio : ((2 * (m : ℝ) + 1) / (2 * ((m : ℝ) + 1))) ^ 2 * ((m + 1 : ℕ) + 1 : ℝ) ≤
          (m : ℝ) + 1 := by
        have hden : (0 : ℝ) < (2 * ((m : ℝ) + 1)) ^ 2 := by positivity
        rw [div_pow, div_mul_eq_mul_div, div_le_iff₀ hden, Nat.cast_add_one]
        have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
        nlinarith
      calc
        ((Nat.centralBinom m : ℝ) / 4 ^ m) ^ 2 *
            ((2 * (m : ℝ) + 1) / (2 * ((m : ℝ) + 1))) ^ 2 * ((m + 1 : ℕ) + 1 : ℝ)
            = ((Nat.centralBinom m : ℝ) / 4 ^ m) ^ 2 *
                (((2 * (m : ℝ) + 1) / (2 * ((m : ℝ) + 1))) ^ 2 * ((m + 1 : ℕ) + 1 : ℝ)) := by ring
        _ ≤ ((Nat.centralBinom m : ℝ) / 4 ^ m) ^ 2 * ((m : ℝ) + 1) :=
              mul_le_mul_of_nonneg_left hratio (sq_nonneg _)
        _ ≤ 1 := ih
  have hSqrt : ∀ n : ℕ, (Nat.centralBinom n : ℝ) / 4 ^ n ≤ 1 / Real.sqrt ((n : ℝ) + 1) := by
    intro n
    have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hsqpos : 0 < Real.sqrt ((n : ℝ) + 1) := Real.sqrt_pos.mpr hpos
    rw [le_div_iff₀ hsqpos]
    have hsq_le : ((Nat.centralBinom n : ℝ) / 4 ^ n * Real.sqrt ((n : ℝ) + 1)) ^ 2 ≤ 1 ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hpos.le, one_pow]
      exact hSqBound n
    nlinarith [mul_nonneg (div_nonneg (Nat.cast_nonneg (Nat.centralBinom n)) (by positivity))
      hsqpos.le]
  have hLimSqrt : Tendsto (fun n : ℕ => 1 / Real.sqrt ((n : ℝ) + 1)) atTop (𝓝 0) := by
    have htop : Tendsto (fun n : ℕ => Real.sqrt ((n : ℝ) + 1)) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp
        ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)
    exact tendsto_const_nhds.div_atTop htop
  have hLim : Tendsto (fun n : ℕ => (Nat.centralBinom n : ℝ) / 4 ^ n) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hLimSqrt
      (fun n => by positivity) hSqrt
  have hProbFin : scheduleLaw fadingArchiveRate fadingArchiveRate_bounds {ω | firstHitTime ω < ⊤} = 1 := by
    have hTopEq : {ω | firstHitTime ω = ⊤} = ⋂ n : ℕ, noHitBefore n := by
      ext ω
      simp [firstHitTime_eq_top_iff]
    have hMeasTop : MeasurableSet {ω | firstHitTime ω = ⊤} := by
      rw [hTopEq]
      exact MeasurableSet.iInter measurableSet_noHitBefore
    have hTopZero : scheduleLaw fadingArchiveRate fadingArchiveRate_bounds {ω | firstHitTime ω = ⊤} = 0 := by
      have hle_n : ∀ n : ℕ,
          scheduleLaw fadingArchiveRate fadingArchiveRate_bounds {ω | firstHitTime ω = ⊤} ≤
            ENNReal.ofReal ((Nat.centralBinom n : ℝ) / 4 ^ n) := fun n => by
        calc
          scheduleLaw fadingArchiveRate fadingArchiveRate_bounds {ω | firstHitTime ω = ⊤}
              ≤ scheduleLaw fadingArchiveRate fadingArchiveRate_bounds (noHitBefore n) :=
                measure_mono (by rw [hTopEq]; exact Set.iInter_subset _ n)
          _ = ENNReal.ofReal ((Nat.centralBinom n : ℝ) / 4 ^ n) := by
                rw [(scheduleLaw_noHitBefore fadingArchiveRate fadingArchiveRate_bounds n).1, hProd n]
      have hLimENN : Tendsto (fun n : ℕ => ENNReal.ofReal ((Nat.centralBinom n : ℝ) / 4 ^ n))
          atTop (𝓝 0) := by
        simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hLim
      exact le_antisymm (ge_of_tendsto' hLimENN hle_n) bot_le
    have hCompl : {ω | firstHitTime ω < ⊤} = ({ω | firstHitTime ω = ⊤})ᶜ := by
      ext ω
      simp [lt_top_iff_ne_top]
    rw [hCompl, prob_compl_eq_one_sub hMeasTop, hTopZero, tsub_zero]
  have hNotSumRate : ¬ Summable fadingArchiveRate := by
    intro hsum
    have h2 : Summable (fun k : ℕ => 2 * fadingArchiveRate k) := hsum.mul_left 2
    have heq : (fun k : ℕ => 2 * fadingArchiveRate k) = (fun k : ℕ => (1 : ℝ) / ((k + 1 : ℕ) : ℝ)) := by
      funext k
      unfold fadingArchiveRate
      have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
      rw [Nat.cast_add_one]
      field_simp [hk1]
    rw [heq] at h2
    exact Real.not_summable_one_div_natCast ((summable_nat_add_iff 1).mp h2)
  have hNotSumSurv : ¬ Summable (fun n : ℕ => (Nat.centralBinom n : ℝ) / 4 ^ n) := by
    intro hsum
    have hle : ∀ n : ℕ, fadingArchiveRate n ≤ (Nat.centralBinom n : ℝ) / 4 ^ n := by
      intro n
      have h4 : (4 : ℝ) ^ n ≤ (2 * (n : ℝ) + 1) * (Nat.centralBinom n : ℝ) := by
        exact_mod_cast Nat.four_pow_le_two_mul_add_one_mul_centralBinom n
      have hden1 : (0 : ℝ) < 2 * ((n : ℝ) + 1) := by positivity
      have hden2 : (0 : ℝ) < 4 ^ n := by positivity
      unfold fadingArchiveRate
      rw [div_le_div_iff₀ hden1 hden2]
      have hcb : (0 : ℝ) ≤ (Nat.centralBinom n : ℝ) := Nat.cast_nonneg _
      nlinarith
    exact hNotSumRate (Summable.of_nonneg_of_le (fun n => (fadingArchiveRate_bounds n).1) hle hsum)
  have hExpTop : (∫⁻ ω, firstHitTime ω ∂scheduleLaw fadingArchiveRate fadingArchiveRate_bounds) = ⊤ := by
    rw [scheduleLaw_firstHitTime_tail_sum]
    simp_rw [hProd]
    by_contra hne
    have hsumNN : Summable (fun n : ℕ => Real.toNNReal ((Nat.centralBinom n : ℝ) / 4 ^ n)) :=
      ENNReal.tsum_coe_ne_top_iff_summable.mp (by simpa only [ENNReal.ofReal] using hne)
    have hsumR : Summable (fun n : ℕ => (Nat.centralBinom n : ℝ) / 4 ^ n) := by
      refine (NNReal.summable_coe.mpr hsumNN).congr fun n => ?_
      exact Real.coe_toNNReal _ (by positivity)
    exact hNotSumSurv hsumR
  have hRatioLeSurv : ∀ n : ℕ,
      likelihoodRatio design biology (panel.history n) (rival n) ≤
        (scheduleLaw fadingArchiveRate fadingArchiveRate_bounds).real (noHitBefore n) := fun n => by
    rw [(scheduleLaw_noHitBefore fadingArchiveRate fadingArchiveRate_bounds n).2]
    exact vanishing_rate_prod_bound panel design biology fadingArchiveRate
      fadingArchiveRate_bounds (rival n) (fun i _ hi => cap i hi)
  have hCollapse := divergent_sum_collapses_to_zero panel design biology
    fadingArchiveRate fadingArchiveRate_bounds hNotSumRate rival cap
  exact ⟨hProbNoHit, hSqrt, hProbFin, hExpTop, hNotSumRate, hRatioLeSurv, hCollapse⟩

/-- Strictly positive non-constant geometric rate `geoHalfRate i = (1 / 2) ^ (i + 1)`,
bounded by `1 / 2 < 1` and summable. -/
def geoHalfRate (i : ℕ) : ℝ := (1 / 2 : ℝ) ^ (i + 1)

theorem geoHalfRate_bounds (i : ℕ) :
    0 ≤ geoHalfRate i ∧ geoHalfRate i < 1 := by
  unfold geoHalfRate
  have hpos : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (i + 1) := by positivity
  have hle : (1 / 2 : ℝ) ^ (i + 1) ≤ (1 / 2 : ℝ) ^ 1 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.succ_le_succ (Nat.zero_le i))
  exact ⟨hpos, lt_of_le_of_lt hle (by norm_num)⟩

theorem geoHalfRate_summable : Summable geoHalfRate := by
  have h := summable_geometric_two
  have hshift : Summable (fun i : ℕ => ((1 / 2 : ℝ) ^ (i + 1))) :=
    (summable_nat_add_iff 1).mpr h
  exact hshift

/-- Non-degenerate independent coin-flip `PainPanel` on `Ω = ℕ → Bool` whose episode
`i` is `auditEvent i = {ω | ω i = true}`. Every finite prefix has strictly positive
probability under both `biology` (rate `1 / 2`) and `design` (rate `(1 - rate i) / 2`). -/
def coinPainPanel : PainPanel (ℕ → Bool) ℕ 3 :=
  ⟨fun i => ⟨i, 0, 0, by decide⟩, fun s _ => ⟨auditEvent s, measurableSet_auditEvent s⟩⟩

theorem coinPainPanel_episode_event (i : ℕ) :
    (coinPainPanel.episode i).event = auditEvent i := by
  change (⋂ _ : Fin 2, auditEvent i) = auditEvent i
  exact Set.iInter_const (auditEvent i)

theorem coinPainPanel_history_eq_pi (n : ℕ) :
    coinPainPanel.history n = Set.pi (Finset.range n : Set ℕ) (fun _ => ({true} : Set Bool)) := by
  induction n with
  | zero =>
    ext ω
    simp [DDF.FrontierDiscovery.FifthHingePreHumanAnimalPainAndFullHiddenness.PainPanel.history,
      DDF.FrontierDiscovery.FifthHingePreHumanAnimalPainAndFullHiddenness.prefixEvent]
  | succ m ih =>
    change coinPainPanel.history m ∩ (coinPainPanel.episode m).event = _
    rw [ih, coinPainPanel_episode_event]
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_pi, Finset.coe_range, Set.mem_Iio,
      Set.mem_singleton_iff, auditEvent, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hm, htrue⟩ k hk
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
      · exact hm k hlt
      · exact htrue
    · intro hall
      exact ⟨fun k hk => hall k (Nat.lt_succ_of_lt hk), hall m (Nat.lt_succ_self m)⟩

theorem coinPainPanel_stepRatio_eq (rate : ℕ → ℝ) (hrate : ∀ i, 0 ≤ rate i ∧ rate i < 1) :
    let hBio : ∀ _ : ℕ, (0 : ℝ) ≤ 1 / 2 ∧ (1 / 2 : ℝ) < 1 := fun _ => by norm_num
    let hDes : ∀ i : ℕ, 0 ≤ (1 - rate i) / 2 ∧ (1 - rate i) / 2 < 1 := fun i =>
      ⟨by linarith [(hrate i).2], by linarith [(hrate i).1]⟩
    let biology := scheduleLaw (fun _ => (1 / 2 : ℝ)) hBio
    let design := scheduleLaw (fun i => (1 - rate i) / 2) hDes
    (∀ n : ℕ, 0 < biology.real (coinPainPanel.history n)) ∧
    (∀ n : ℕ, 0 < design.real (coinPainPanel.history n)) ∧
    (∀ i : ℕ, stepRatio design biology (coinPainPanel.history i) (coinPainPanel.episode i).event =
      1 - rate i) := by
  intro hBio hDes biology design
  have hPrefix : ∀ (p : ℕ → ℝ) (hp : ∀ i, 0 ≤ p i ∧ p i < 1) (n : ℕ),
      scheduleLaw p hp (coinPainPanel.history n) =
        ENNReal.ofReal (∏ k ∈ Finset.range n, p k) := by
    intro p hp n
    rw [coinPainPanel_history_eq_pi, scheduleLaw,
      Measure.infinitePi_pi _ (fun _ _ => measurableSet_singleton _)]
    have hpt : ∀ k : ℕ,
        (bernoulliMeasure true false (rateUnit p hp k)) {true} = ENNReal.ofReal (p k) := by
      intro k
      have hreal : (bernoulliMeasure true false (rateUnit p hp k)).real {true} = p k := by
        simp [rateUnit]
      rw [← hreal, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
    simp_rw [hpt]
    rw [← ENNReal.ofReal_prod_of_nonneg (fun k _ => (hp k).1)]
  have hBioPos : ∀ n : ℕ, 0 < biology.real (coinPainPanel.history n) := fun n => by
    rw [measureReal_def, hPrefix _ hBio n,
      ENNReal.toReal_ofReal (Finset.prod_nonneg fun _ _ => by norm_num)]
    exact Finset.prod_pos fun _ _ => by norm_num
  have hDesPos : ∀ n : ℕ, 0 < design.real (coinPainPanel.history n) := fun n => by
    rw [measureReal_def, hPrefix _ hDes n,
      ENNReal.toReal_ofReal (Finset.prod_nonneg fun k _ => (hDes k).1)]
    exact Finset.prod_pos fun k _ => by linarith [(hrate k).2]
  have hChance : ∀ (p : ℕ → ℝ) (hp : ∀ i, 0 ≤ p i ∧ p i < 1) (hpos : ∀ i, 0 < p i) (i : ℕ),
      DDF.Hinges.EvidentialHorrorAndHiddennessHinge.chance (scheduleLaw p hp)
        (coinPainPanel.history i) (coinPainPanel.episode i).event = p i := by
    intro p hp hpos i
    have hMeasHist : MeasurableSet (coinPainPanel.history i) := by
      rw [coinPainPanel_history_eq_pi]
      exact MeasurableSet.pi (Finset.countable_toSet _) fun _ _ => measurableSet_singleton true
    unfold DDF.Hinges.EvidentialHorrorAndHiddennessHinge.chance
    rw [ProbabilityTheory.cond_apply hMeasHist]
    have hinter : coinPainPanel.history i ∩ (coinPainPanel.episode i).event =
        coinPainPanel.history (i + 1) := rfl
    rw [hinter, hPrefix p hp i, hPrefix p hp (i + 1), Finset.prod_range_succ]
    have hprod_pos : 0 < ∏ k ∈ Finset.range i, p k := Finset.prod_pos fun k _ => hpos k
    rw [ENNReal.ofReal_mul hprod_pos.le, ← mul_assoc,
      ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hprod_pos).ne' ENNReal.ofReal_ne_top,
      one_mul, ENNReal.toReal_ofReal (hp i).1]
  have hStep : ∀ i : ℕ,
      stepRatio design biology (coinPainPanel.history i) (coinPainPanel.episode i).event =
        1 - rate i := fun i => by
    unfold stepRatio
    rw [hChance _ hDes (fun k => by linarith [(hrate k).2]) i,
      hChance _ hBio (fun _ => by norm_num) i]
    ring
  exact ⟨hBioPos, hDesPos, hStep⟩

end BorelCantelliComplementarityWall

/-! ## Section 4: Activity-Based Discrete Wasserstein Speed Limit and Cantillon Linear Dilution -/

section OptimalTransportSpeedLimit

/-- A single discrete-time Markov jump transition step over a finite state space `X`,
with arbitrary reversal-invariant active transition support `support ⊆ X × X` and a
strictly positive `PathLaw` on the active support subtype. Supporting arbitrary
proper subsets `support ⊆ X × X` lets marginal distributions vanish outside proper
common-knowledge components or forbid cross-bearer transitions. -/
structure JumpStepLaw (X : Type) [Fintype X] [DecidableEq X] where
  /-- Active reversal-invariant transition support `support ⊆ X × X`. -/
  support : Finset (X × X)
  /-- Reversal invariance of active transition support: `(i, j) ∈ support → (j, i) ∈ support`. -/
  support_symm : ∀ z ∈ support, z.swap ∈ support
  /-- Strictly positive forward transition path law on the active support subtype. -/
  path : PathLaw {z : X × X // z ∈ support}
  /-- Time reversal on active transitions swaps origin and destination states. -/
  rev_eq : ∀ z : {z : X × X // z ∈ support}, (path.reverse z).1 = z.1.swap

namespace JumpStepLaw

variable {X : Type} [Fintype X] [DecidableEq X] (J : JumpStepLaw X)

/-- Ambient joint transition mass on `X × X` (zero outside `J.support`). -/
def mass (i j : X) : ℝ :=
  if h : (i, j) ∈ J.support then J.path.mass ⟨(i, j), h⟩ else 0

theorem mass_nonneg (i j : X) : 0 ≤ J.mass i j := by
  unfold mass
  split_ifs with h
  · exact (J.path.positive ⟨(i, j), h⟩).le
  · exact le_rfl

/-- Exact bridge between ambient sums weighted by `J.mass` and sums over the active
support subtype `{z : X × X // z ∈ J.support}`. -/
theorem sum_mass_eq_sum_support (f : X × X → ℝ) :
    ∑ i : X, ∑ j : X, f (i, j) * J.mass i j =
      ∑ z : {z : X × X // z ∈ J.support}, f z.1 * J.path.mass z := by
  rw [← Fintype.sum_prod_type']
  have hsub : ∑ p : X × X, f p * J.mass p.1 p.2 =
      ∑ p ∈ J.support, f p * J.mass p.1 p.2 := by
    refine (Finset.sum_subset (Finset.subset_univ J.support) fun p _ hp => ?_).symm
    simp [mass, hp]
  rw [hsub, ← Finset.sum_coe_sort J.support (fun p => f p * J.mass p.1 p.2)]
  refine Finset.sum_congr rfl fun z _ => ?_
  simp [mass, z.2]

/-- Initial (source) marginal probability distribution `p₀(i) = ∑ j, J.mass i j`. -/
def sourceProb : Probability X where
  mass i := ∑ j : X, J.mass i j
  nonneg i := Finset.sum_nonneg fun j _ => J.mass_nonneg i j
  total := by
    have h := J.sum_mass_eq_sum_support (fun _ => (1 : ℝ))
    simp only [one_mul] at h
    rw [h]
    exact J.path.normalized

/-- Final (target) marginal probability distribution `p₁(j) = ∑ i, J.mass i j`. -/
def targetProb : Probability X where
  mass j := ∑ i : X, J.mass i j
  nonneg j := Finset.sum_nonneg fun i _ => J.mass_nonneg i j
  total := by
    rw [Finset.sum_comm]
    exact J.sourceProb.total

/-- The joint transition mass is a valid optimal-transport coupling of its marginals. -/
theorem isCoupling : IsCoupling J.sourceProb J.targetProb J.mass where
  nonneg i j := J.mass_nonneg i j
  row _ := rfl
  col _ := rfl

/-- Total jump dynamical activity `A = ∑_{i ≠ j} J.mass i j`. -/
def activity : ℝ :=
  ∑ i : X, ∑ j : X, if i ≠ j then J.mass i j else 0

theorem activity_eq_sum_support :
    J.activity = ∑ z : {z : X × X // z ∈ J.support}, if z.1.1 ≠ z.1.2 then J.path.mass z else 0 := by
  have h := J.sum_mass_eq_sum_support (fun p => if p.1 ≠ p.2 then (1 : ℝ) else 0)
  have hL : (∑ i : X, ∑ j : X, (if i ≠ j then (1 : ℝ) else 0) * J.mass i j) = J.activity := by
    unfold activity
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> ring
  have hR : (∑ z : {z : X × X // z ∈ J.support},
      (if z.1.1 ≠ z.1.2 then (1 : ℝ) else 0) * J.path.mass z) =
      ∑ z : {z : X × X // z ∈ J.support}, if z.1.1 ≠ z.1.2 then J.path.mass z else 0 := by
    refine Finset.sum_congr rfl fun z _ => ?_
    split_ifs <;> ring
  rw [← hL, ← hR]
  exact h

theorem activity_nonneg : 0 ≤ J.activity :=
  Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    ite_nonneg (J.mass_nonneg i j) le_rfl

/-- Discrete step entropy production `Σ = ∑_{z ∈ support} Q(z) * log(Q(z) / Q(z.swap))`. -/
def entropyProd : ℝ := J.path.entropy

/-- Exact pairwise antisymmetric entropy-production decomposition over `J.support`. -/
theorem entropyProd_eq_pairwise :
    J.entropyProd =
      (1 / 2 : ℝ) * ∑ z : {z : X × X // z ∈ J.support},
        (J.path.mass z - J.path.mass ⟨z.1.swap, J.support_symm z.1 z.2⟩) *
          Real.log (J.path.mass z / J.path.mass ⟨z.1.swap, J.support_symm z.1 z.2⟩) := by
  have hrev : ∀ z : {z : X × X // z ∈ J.support},
      J.path.reverse z = ⟨z.1.swap, J.support_symm z.1 z.2⟩ := fun z =>
    Subtype.ext (J.rev_eq z)
  have h1 : J.entropyProd =
      ∑ z : {z : X × X // z ∈ J.support},
        J.path.mass z * Real.log (J.path.mass z / J.path.mass ⟨z.1.swap, J.support_symm z.1 z.2⟩) := by
    unfold entropyProd PathLaw.entropy PathLaw.mean PathLaw.sigma PathLaw.reversedMass
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [hrev z]
  have hswap :
      ∑ z : {z : X × X // z ∈ J.support},
          J.path.mass ⟨z.1.swap, J.support_symm z.1 z.2⟩ *
            Real.log (J.path.mass z / J.path.mass ⟨z.1.swap, J.support_symm z.1 z.2⟩) =
        -(∑ z : {z : X × X // z ∈ J.support},
          J.path.mass z *
            Real.log (J.path.mass z / J.path.mass ⟨z.1.swap, J.support_symm z.1 z.2⟩)) := by
    have hcomp := J.path.reverse.sum_comp (fun z =>
      J.path.mass z * Real.log (J.path.mass z / J.path.mass (J.path.reverse z)))
    have hL :
        ∑ z : {z : X × X // z ∈ J.support},
            J.path.mass ⟨z.1.swap, J.support_symm z.1 z.2⟩ *
              Real.log (J.path.mass z / J.path.mass ⟨z.1.swap, J.support_symm z.1 z.2⟩) =
          -(∑ z : {z : X × X // z ∈ J.support},
            J.path.mass (J.path.reverse z) *
              Real.log (J.path.mass (J.path.reverse z) / J.path.mass (J.path.reverse (J.path.reverse z)))) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [hrev z, ← hrev z, J.path.involutive z,
        Real.log_div (J.path.positive _).ne' (J.path.positive _).ne',
        Real.log_div (J.path.positive _).ne' (J.path.positive _).ne']
      ring
    rw [hL, hcomp]
    congr 1
  rw [h1]
  have hsub :
      ∑ z : {z : X × X // z ∈ J.support},
          (J.path.mass z - J.path.mass ⟨z.1.swap, J.support_symm z.1 z.2⟩) *
            Real.log (J.path.mass z / J.path.mass ⟨z.1.swap, J.support_symm z.1 z.2⟩) =
        (∑ z : {z : X × X // z ∈ J.support},
          J.path.mass z * Real.log (J.path.mass z / J.path.mass ⟨z.1.swap, J.support_symm z.1 z.2⟩)) -
          (∑ z : {z : X × X // z ∈ J.support},
            J.path.mass ⟨z.1.swap, J.support_symm z.1 z.2⟩ *
              Real.log (J.path.mass z / J.path.mass ⟨z.1.swap, J.support_symm z.1 z.2⟩)) := by
    simp_rw [sub_mul, Finset.sum_sub_distrib]
  rw [hsub, hswap]
  ring

theorem entropyProd_nonneg : 0 ≤ J.entropyProd := by
  rw [J.entropyProd_eq_pairwise]
  apply mul_nonneg (by norm_num)
  apply Finset.sum_nonneg; intro z _
  have hlm := logarithmic_mean_bound (J.path.positive z)
    (J.path.positive ⟨z.1.swap, J.support_symm z.1 z.2⟩)
  have hsq : 0 ≤ (J.path.mass z - J.path.mass ⟨z.1.swap, J.support_symm z.1 z.2⟩) ^ 2 /
      (J.path.mass z + J.path.mass ⟨z.1.swap, J.support_symm z.1 z.2⟩) :=
    div_nonneg (sq_nonneg _) (add_pos (J.path.positive _) (J.path.positive _)).le
  linarith

end JumpStepLaw

/-- Helper bound linking `PathLaw.imbalance` to `PathLaw.entropy` directly via
`logarithmic_mean_bound`. -/
private theorem two_mul_imbalance_le_entropy {Ω : Type*} [Fintype Ω] (P : PathLaw Ω) :
    2 * P.imbalance ≤ P.entropy := by
  have h1 : 2 * P.imbalance =
      ∑ ω : Ω, (P.mass ω - P.reversedMass ω) ^ 2 / (P.mass ω + P.reversedMass ω) := by
    unfold PathLaw.imbalance PathLaw.weight PathLaw.bias
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ω _ => ?_
    have hpos : 0 < P.mass ω + P.reversedMass ω := add_pos (P.positive _) (P.positive _)
    field_simp [hpos.ne']
  have h2 : P.entropy =
      (1 / 2 : ℝ) * ∑ ω : Ω, (P.mass ω - P.reversedMass ω) *
        Real.log (P.mass ω / P.reversedMass ω) := by
    have heq : ∑ ω : Ω, P.reversedMass ω * Real.log (P.mass ω / P.reversedMass ω) =
        -P.entropy := by
      unfold PathLaw.entropy PathLaw.mean PathLaw.sigma PathLaw.reversedMass
      rw [← P.reverse.sum_comp (fun ω => P.mass ω * Real.log (P.mass ω / P.mass (P.reverse ω))),
        ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun ω _ => ?_
      rw [P.involutive ω,
        Real.log_div (P.positive _).ne' (P.positive _).ne',
        Real.log_div (P.positive _).ne' (P.positive _).ne']
      ring
    have hsub :
        ∑ ω : Ω, (P.mass ω - P.reversedMass ω) * Real.log (P.mass ω / P.reversedMass ω) =
          P.entropy - ∑ ω : Ω, P.reversedMass ω * Real.log (P.mass ω / P.reversedMass ω) := by
      simp_rw [sub_mul, Finset.sum_sub_distrib]
      rfl
    rw [hsub, heq]
    ring
  rw [h1, h2, Finset.mul_sum]
  refine Finset.sum_le_sum fun ω _ => ?_
  have hlm := logarithmic_mean_bound (P.positive ω) (P.positive (P.reverse ω))
  simpa only [PathLaw.reversedMass, mul_assoc] using hlm

/-- **Activity-Based Multi-Step Discrete Wasserstein Thermodynamic Speed Limit:**
Over any finite metric space `(X, d)`, any `N`-step sparse-support discrete Markov
chain of `JumpStepLaw X` transitions connecting marginals `p 0 → p 1 → ... → p N`
with maximum supported jump length `L > 0` (`∀ k, ∀ z ∈ (steps k).support, dist z.1 z.2 ≤ L`),
horizon `τ > 0`, and dynamical activity bound `A_total = ∑ k, (steps k).activity ≤ a_max * τ`
(`a_max > 0`):
1. For every step `k` and every 1-Lipschitz potential `φ`,
   `2 * (dualValue (steps k).sourceProb (steps k).targetProb φ)^2 ≤ L^2 * A_k * Σ_k`,
   derived directly from `ObservedCurrentTURAndRedundantResetHeat.full_current_optimum`
   and `logarithmic_mean_bound`.
2. Telescoping via `wasserstein1_triangle` and Cauchy-Schwarz yields the exact
   activity-based discrete Wasserstein thermodynamic speed limit (distinguished
   from Vu & Saito's dynamical state-mobility variational identity):
   `2 * wasserstein1 (p 0) (p (Fin.last N))^2 ≤ L^2 * A_total * Σ_total`.
3. Under bounded dynamical activity `A_total ≤ a_max * τ`, cumulative entropy
   production obeys the exact inverse-horizon floor:
   `2 * wasserstein1 (p 0) (p (Fin.last N))^2 / (L^2 * a_max * τ) ≤ Σ_total`. -/
theorem discrete_wasserstein_thermodynamic_speed_limit
    {X : Type} [Fintype X] [DecidableEq X] [MetricSpace X]
    {N : ℕ} (p : Fin (N + 1) → Probability X)
    (steps : Fin N → JumpStepLaw X)
    (hsrc : ∀ k : Fin N, (steps k).sourceProb = p k.castSucc)
    (htgt : ∀ k : Fin N, (steps k).targetProb = p k.succ)
    {L a_max τ : ℝ} (hL : 0 < L)
    (hdist : ∀ k : Fin N, ∀ z ∈ (steps k).support, dist z.1 z.2 ≤ L)
    (ha : 0 < a_max) (hτ : 0 < τ)
    (hActBound : ∑ k : Fin N, (steps k).activity ≤ a_max * τ) :
    let A_total := ∑ k : Fin N, (steps k).activity
    let S_total := ∑ k : Fin N, (steps k).entropyProd
    (∀ (k : Fin N) (φ : X → ℝ), IsOneLipschitz φ →
      2 * dualValue (steps k).sourceProb (steps k).targetProb φ ^ 2 ≤
        L ^ 2 * (steps k).activity * (steps k).entropyProd) ∧
    2 * wasserstein1 (p 0) (p (Fin.last N)) ^ 2 ≤ L ^ 2 * A_total * S_total ∧
    2 * wasserstein1 (p 0) (p (Fin.last N)) ^ 2 / (L ^ 2 * a_max * τ) ≤ S_total := by
  intro A_total S_total
  -- 1. Single-step dual speed limit via full_current_optimum + logarithmic_mean_bound
  have hStepDual : ∀ (k : Fin N) (φ : X → ℝ), IsOneLipschitz φ →
      2 * dualValue (steps k).sourceProb (steps k).targetProb φ ^ 2 ≤
        L ^ 2 * (steps k).activity * (steps k).entropyProd := by
    intro k φ hφ
    let Jcur : {z : X × X // z ∈ (steps k).support} → ℝ := fun z => φ z.1.1 - φ z.1.2
    have hOdd : (steps k).path.OddCurrent Jcur := fun z => by
      dsimp only [Jcur]
      rw [(steps k).rev_eq z]
      simp only [Prod.fst_swap, Prod.snd_swap]
      ring
    have hOpt := (full_current_optimum (steps k).path).1.2 Jcur hOdd
    have hMean : (steps k).path.mean Jcur = dualValue (steps k).sourceProb (steps k).targetProb φ := by
      rw [dualValue_eq_sum (steps k).isCoupling φ]
      have hsum := (steps k).sum_mass_eq_sum_support (fun z => φ z.1 - φ z.2)
      rw [hsum]
      unfold PathLaw.mean
      refine Finset.sum_congr rfl fun z _ => ?_
      dsimp only [Jcur]
      ring
    have hSec : (steps k).path.second Jcur ≤ L ^ 2 * (steps k).activity := by
      unfold PathLaw.second PathLaw.mean
      rw [(steps k).activity_eq_sum_support, Finset.mul_sum]
      refine Finset.sum_le_sum fun z _ => ?_
      by_cases hij : z.1.1 = z.1.2
      · simp [Jcur, hij]
      · simp only [hij, ne_eq, not_false_eq_true, ↓reduceIte, Jcur]
        have hlip : (φ z.1.1 - φ z.1.2) ^ 2 ≤ L ^ 2 := by
          have habs : |φ z.1.1 - φ z.1.2| ≤ L := (hφ z.1.1 z.1.2).trans (hdist k z.1 z.2)
          rw [← sq_abs (φ z.1.1 - φ z.1.2)]
          exact pow_le_pow_left₀ (abs_nonneg _) habs 2
        have hm : 0 ≤ (steps k).path.mass z := ((steps k).path.positive z).le
        nlinarith
    have hEnt : 2 * (steps k).path.imbalance ≤ (steps k).entropyProd :=
      two_mul_imbalance_le_entropy (steps k).path
    have hSecNN : 0 ≤ (steps k).path.second Jcur := (steps k).path.second_nonneg Jcur
    have hEntNN : 0 ≤ (steps k).entropyProd := (steps k).entropyProd_nonneg
    rw [hMean] at hOpt
    calc
      2 * dualValue (steps k).sourceProb (steps k).targetProb φ ^ 2
          ≤ 2 * ((steps k).path.imbalance * (steps k).path.second Jcur) := by linarith
      _ = (2 * (steps k).path.imbalance) * (steps k).path.second Jcur := by ring
      _ ≤ (steps k).entropyProd * (steps k).path.second Jcur :=
            mul_le_mul_of_nonneg_right hEnt hSecNN
      _ ≤ (steps k).entropyProd * (L ^ 2 * (steps k).activity) :=
            mul_le_mul_of_nonneg_left hSec hEntNN
      _ = L ^ 2 * (steps k).activity * (steps k).entropyProd := by ring
  -- 2. Single-step W1 bound via Kantorovich-Rubinstein strong duality
  have hStepW1 : ∀ k : Fin N,
      2 * wasserstein1 (p k.castSucc) (p k.succ) ^ 2 ≤
        L ^ 2 * (steps k).activity * (steps k).entropyProd := by
    intro k
    rw [← hsrc k, ← htgt k]
    obtain ⟨φ, hφ, hdual⟩ := kantorovich_rubinstein_strong_duality
      (steps k).sourceProb (steps k).targetProb
    rw [← hdual]
    exact hStepDual k φ hφ
  -- 3. Multi-step triangle inequality on W1
  have hTri : ∀ m : ℕ, ∀ (hm : m ≤ N),
      wasserstein1 (p 0) (p ⟨m, Nat.lt_succ_of_le hm⟩) ≤
        ∑ k : Fin N, if k.val < m then wasserstein1 (p k.castSucc) (p k.succ) else 0 := by
    intro m
    induction m with
    | zero =>
      intro _
      simp only [Nat.not_lt_zero, ↓reduceIte, Finset.sum_const_zero]
      change wasserstein1 (p 0) (p 0) ≤ 0
      rw [DDF.FrontierDiscovery.OptimalTransportKantorovichWassersteinDuality.wasserstein1_self]
    | succ m ih =>
      intro hm
      have hm_lt : m < N := Nat.lt_of_succ_le hm
      have hprev := ih (Nat.le_of_lt hm_lt)
      let km : Fin N := ⟨m, hm_lt⟩
      have htri_step : wasserstein1 (p 0) (p ⟨m + 1, Nat.lt_succ_of_le hm⟩) ≤
          wasserstein1 (p 0) (p ⟨m, Nat.lt_succ_of_le (Nat.le_of_lt hm_lt)⟩) +
            wasserstein1 (p km.castSucc) (p km.succ) :=
        wasserstein1_triangle (p 0) (p ⟨m, Nat.lt_succ_of_le (Nat.le_of_lt hm_lt)⟩)
          (p ⟨m + 1, Nat.lt_succ_of_le hm⟩)
      have hsum_split :
          (∑ k : Fin N, if k.val < m + 1 then wasserstein1 (p k.castSucc) (p k.succ) else 0) =
          (∑ k : Fin N, if k.val < m then wasserstein1 (p k.castSucc) (p k.succ) else 0) +
            wasserstein1 (p km.castSucc) (p km.succ) := by
        have hpt : ∀ k : Fin N,
            (if k.val < m + 1 then wasserstein1 (p k.castSucc) (p k.succ) else 0) =
            (if k.val < m then wasserstein1 (p k.castSucc) (p k.succ) else 0) +
              (if k = km then wasserstein1 (p k.castSucc) (p k.succ) else 0) := by
          intro k
          by_cases hkeq : k = km
          · subst hkeq
            simp [km]
          · have hkne : k.val ≠ m := fun h => hkeq (Fin.ext h)
            have hiff : k.val < m + 1 ↔ k.val < m := by omega
            simp [hkeq, hiff]
        calc
          (∑ k : Fin N, if k.val < m + 1 then wasserstein1 (p k.castSucc) (p k.succ) else 0)
              = ∑ k : Fin N, ((if k.val < m then wasserstein1 (p k.castSucc) (p k.succ) else 0) +
                  (if k = km then wasserstein1 (p k.castSucc) (p k.succ) else 0)) :=
                Finset.sum_congr rfl fun k _ => hpt k
          _ = (∑ k : Fin N, if k.val < m then wasserstein1 (p k.castSucc) (p k.succ) else 0) +
                ∑ k : Fin N, if k = km then wasserstein1 (p k.castSucc) (p k.succ) else 0 :=
                Finset.sum_add_distrib
          _ = (∑ k : Fin N, if k.val < m then wasserstein1 (p k.castSucc) (p k.succ) else 0) +
                wasserstein1 (p km.castSucc) (p km.succ) := by
                simp
      linarith
  have hW1Sum : wasserstein1 (p 0) (p (Fin.last N)) ≤
      ∑ k : Fin N, wasserstein1 (p k.castSucc) (p k.succ) := by
    have h := hTri N le_rfl
    have hlast : (⟨N, Nat.lt_succ_of_le le_rfl⟩ : Fin (N + 1)) = Fin.last N := rfl
    rw [hlast] at h
    refine h.trans_eq ?_
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [k.isLt]
  -- 4. Cauchy-Schwarz across all N steps
  have hCS : (∑ k : Fin N, wasserstein1 (p k.castSucc) (p k.succ)) ^ 2 ≤
      (∑ k : Fin N, (1 / 2 : ℝ) * L ^ 2 * (steps k).activity) *
        (∑ k : Fin N, (steps k).entropyProd) := by
    refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ ?_ ?_ ?_
    · intro k _
      exact mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg L)) (steps k).activity_nonneg
    · intro k _
      exact (steps k).entropyProd_nonneg
    · intro k _
      linarith [hStepW1 k]
  have hAfactor : ∑ k : Fin N, (1 / 2 : ℝ) * L ^ 2 * (steps k).activity =
      (1 / 2 : ℝ) * L ^ 2 * A_total := by
    rw [← Finset.mul_sum]
  have hJoint : 2 * wasserstein1 (p 0) (p (Fin.last N)) ^ 2 ≤ L ^ 2 * A_total * S_total := by
    have hsq : wasserstein1 (p 0) (p (Fin.last N)) ^ 2 ≤
        (∑ k : Fin N, wasserstein1 (p k.castSucc) (p k.succ)) ^ 2 :=
      pow_le_pow_left₀ (wasserstein1_nonneg _ _) hW1Sum 2
    rw [hAfactor] at hCS
    linarith
  have hDenPos : 0 < L ^ 2 * a_max * τ := mul_pos (mul_pos (pow_pos hL 2) ha) hτ
  have hSigmaNN : 0 ≤ S_total := Finset.sum_nonneg fun k _ => (steps k).entropyProd_nonneg
  have hFloor : 2 * wasserstein1 (p 0) (p (Fin.last N)) ^ 2 / (L ^ 2 * a_max * τ) ≤ S_total := by
    rw [div_le_iff₀ hDenPos]
    have hmono : L ^ 2 * A_total * S_total ≤ L ^ 2 * (a_max * τ) * S_total := by
      have h1 : L ^ 2 * A_total ≤ L ^ 2 * (a_max * τ) :=
        mul_le_mul_of_nonneg_left hActBound (sq_nonneg L)
      exact mul_le_mul_of_nonneg_right h1 hSigmaNN
    calc
      2 * wasserstein1 (p 0) (p (Fin.last N)) ^ 2
          ≤ L ^ 2 * A_total * S_total := hJoint
      _ ≤ L ^ 2 * (a_max * τ) * S_total := hmono
      _ = S_total * (L ^ 2 * a_max * τ) := by ring
  exact ⟨hStepDual, hJoint, hFloor⟩

/-- **Speed-Limit-to-Household-Consent Collapse Theorem (Shared Interval `τ = B.b - B.a`):**
Feeds the activity-based discrete Wasserstein entropy floor `Σ_total` directly into
`DDF.UnifiedReality.MetaphysicsAndTheology.FourPillarsAndSharedBudgetCoupling.SharedHouseholdBudget` over the SAME
physical maintenance window `[B.a, B.b]` of duration `τ := B.b - B.a > 0`:
whenever a household must complete a positive Wasserstein-1 redress or belief
transition (`0 < W₁`) inside `[B.a, B.b]` with `Σ_total ≤ B.flux.entropyExport B.a B.b`
and positive spare headroom `H_min := B.E_total - (r * D + gap + min R S) > 0`,
define the exact critical rush horizon
`τ_crit := 2 * B.kappa * B.flux.temperature * W₁ ^ 2 / (L ^ 2 * a_max * H_min)`.
Rushing the window past `τ_crit` (`B.b - B.a ≤ τ_crit`) pushes `B.E_thermo` above the
household's spare headroom and forces BOTH:
- total collapse of valid consent (`∀ resp, ¬ ValidConsent (d.record resp)`), AND
- collapse of caregiver trauma reset (`env.buffered env.equilibrium sup.buffer ≠ env.baseline`),
even when `ProtectedPayoff` is maintained on `B.E_cash`. -/
theorem rushing_redress_past_speed_limit_collapses_household_consent
    {X ι Fact Exit Resource : Type} [Fintype X] [DecidableEq X] [MetricSpace X]
    {N : ℕ} (p : Fin (N + 1) → Probability X)
    (steps : Fin N → JumpStepLaw X)
    (hsrc : ∀ k : Fin N, (steps k).sourceProb = p k.castSucc)
    (htgt : ∀ k : Fin N, (steps k).targetProb = p k.succ)
    {L a_max : ℝ} (hL : 0 < L)
    (hdist : ∀ k : Fin N, ∀ z ∈ (steps k).support, dist z.1 z.2 ≤ L)
    (ha : 0 < a_max)
    (B : SharedHouseholdBudget)
    (hIntervalPos : 0 < B.b - B.a)
    (hActBound : ∑ k : Fin N, (steps k).activity ≤ a_max * (B.b - B.a))
    (hW1Pos : 0 < wasserstein1 (p 0) (p (Fin.last N)))
    (hKappaPos : 0 < B.kappa)
    (hExportCovers : ∑ k : Fin N, (steps k).entropyProd ≤ B.flux.entropyExport B.a B.b)
    (s : Finset ι) (floor income loss : ι → ℝ)
    {r D : ℝ} (hr : 0 < r) (hD : 0 < D)
    (hSolvent : ProtectedPayoff s floor income loss B.E_cash r D)
    (env : Environment) (sup : Support)
    {ρ : ℝ} (hRhoLt : ρ < 1)
    (alloc : Allocation Channel B.E_care)
    (hLock : env.equilibrium ≤ alloc.grant .threat)
    (d : Decision Fact Exit Resource)
    (hNeeds : d.person.canDecide d.purpose → ρ ≤
      DDF.UnifiedReality.MindBioAndFormation.ImmunologyTraumaConsentSafeguarding.revisionShare alloc)
    (hBurden : 0 < env.equilibrium)
    (hOwnLe : (sup.available : ℝ) ≤ max 0 (B.E_care - env.equilibrium))
    (hSparePos : 0 < B.E_total - (r * D + povertyGap s floor (fun i => income i - loss i) +
      min ((1 + env.retention) * env.equilibrium) (env.equilibrium + ρ / (1 - ρ))))
    (hRush : B.b - B.a ≤ 2 * B.kappa * B.flux.temperature * wasserstein1 (p 0) (p (Fin.last N)) ^ 2 /
      (L ^ 2 * a_max * (B.E_total - (r * D + povertyGap s floor (fun i => income i - loss i) +
        min ((1 + env.retention) * env.equilibrium) (env.equilibrium + ρ / (1 - ρ)))))) :
    let gap := povertyGap s floor (fun i => income i - loss i)
    let R := (1 + env.retention) * env.equilibrium
    let S := env.equilibrium + ρ / (1 - ρ)
    let H_min := B.E_total - (r * D + gap + min R S)
    let τ_crit := 2 * B.kappa * B.flux.temperature * wasserstein1 (p 0) (p (Fin.last N)) ^ 2 /
      (L ^ 2 * a_max * H_min)
    0 < τ_crit ∧
    B.E_total ≤ B.E_thermo + r * D + gap + min R S ∧
    (∀ resp : Response, ¬ ValidConsent (d.record resp)) ∧
    env.buffered env.equilibrium sup.buffer ≠ env.baseline := by
  intro gap R S H_min τ_crit
  have hSpeed := (discrete_wasserstein_thermodynamic_speed_limit p steps hsrc htgt
    hL hdist ha hIntervalPos hActBound).2.2
  have hTpos : 0 < B.flux.temperature := B.flux.temperature_pos
  have hKTpos : 0 < B.kappa * B.flux.temperature := mul_pos hKappaPos hTpos
  have hDenCrit : 0 < L ^ 2 * a_max * H_min :=
    mul_pos (mul_pos (pow_pos hL 2) ha) hSparePos
  have hTauCritPos : 0 < τ_crit :=
    div_pos (mul_pos (mul_pos (mul_pos (by norm_num) hKappaPos) hTpos) (pow_pos hW1Pos 2)) hDenCrit
  have hRushMul : (B.b - B.a) * (L ^ 2 * a_max * H_min) ≤
      2 * B.kappa * B.flux.temperature * wasserstein1 (p 0) (p (Fin.last N)) ^ 2 :=
    (le_div_iff₀ hDenCrit).mp hRush
  have hEthLower : H_min ≤ B.E_thermo := by
    have h1 : B.kappa * B.flux.temperature *
        (2 * wasserstein1 (p 0) (p (Fin.last N)) ^ 2 / (L ^ 2 * a_max * (B.b - B.a))) ≤ B.E_thermo := by
      unfold SharedHouseholdBudget.E_thermo
      have hmul := mul_le_mul_of_nonneg_left (hSpeed.trans hExportCovers) hKTpos.le
      linarith
    have hDenTau : 0 < L ^ 2 * a_max * (B.b - B.a) := mul_pos (mul_pos (pow_pos hL 2) ha) hIntervalPos
    have h2 : H_min ≤ B.kappa * B.flux.temperature *
        (2 * wasserstein1 (p 0) (p (Fin.last N)) ^ 2 / (L ^ 2 * a_max * (B.b - B.a))) := by
      rw [mul_div_assoc', le_div_iff₀ hDenTau]
      linarith
    exact h2.trans h1
  have hSqueezeBound : B.E_total ≤ B.E_thermo + r * D + gap + min R S := by
    dsimp only [H_min] at hEthLower
    linarith
  have hCollapse := (shared_budget_squeeze_forces_care_and_consent_collapse
    B s floor income loss hr hD hSolvent env sup hRhoLt alloc hLock d hNeeds
    hBurden hOwnLe).2.2.2 hSqueezeBound
  exact ⟨hTauCritPos, hSqueezeBound, hCollapse.1, hCollapse.2⟩

/-- **Concrete Joint Household-Speed-Limit Collapse Witness (`W₁ = 3/8, τ = 1, H_min = 1/4, τ_crit = 9/8`):**
Exhibits an explicit 1-step `JumpStepLaw (Fin 2)` with `W₁ = 3 / 8`, coupled on the
exact shared interval `[0, 1]` (`τ = B.b - B.a = 1`) into `SharedHouseholdBudget`
(`E_total = 33 / 4`, `E_thermo = 1`, `E_cash = 21 / 4`, `E_care = 2`, `H_min = 1 / 4`,
`τ_crit = 9 / 8 ≥ 1`), proving simultaneously that `ProtectedPayoff` holds while
`rushing_redress_past_speed_limit_collapses_household_consent` collapses BOTH
`ValidConsent` and caregiver trauma reset. -/
theorem household_speed_limit_collapse_witness :
    let s : Finset Unit := {()}
    let floor : Unit → ℝ := fun _ => 10
    let income : Unit → ℝ := fun _ => 8
    let loss : Unit → ℝ := fun _ => 1
    let p_env := squeezeHouseholdEnv
    ∃ (p : Fin 2 → Probability (Fin 2)) (steps : Fin 1 → JumpStepLaw (Fin 2))
      (B : SharedHouseholdBudget) (sup : Support) (alloc : Allocation Channel B.E_care),
      let W₁ := @wasserstein1 (Fin 2) _
        (DDF.FrontierDiscovery.OptimalTransportKantorovichWassersteinDuality.lineMetric 2)
        (p 0) (p 1)
      let gap := povertyGap s floor (fun i => income i - loss i)
      let H_min := B.E_total - (1 / 2 * 4 + gap +
        min ((1 + p_env.retention) * p_env.equilibrium) (p_env.equilibrium + (1 / 2) / (1 - 1 / 2)))
      let τ_crit := 2 * B.kappa * B.flux.temperature * W₁ ^ 2 / (1 ^ 2 * 1 * H_min)
      (steps 0).sourceProb = p 0 ∧
      (steps 0).targetProb = p 1 ∧
      (steps 0).entropyProd ≤ B.flux.entropyExport B.a B.b ∧
      W₁ = 3 / 8 ∧
      B.b - B.a = 1 ∧
      H_min = 1 / 4 ∧
      τ_crit = 9 / 8 ∧
      ProtectedPayoff s floor income loss B.E_cash (1 / 2) 4 ∧
      (∀ resp : Response, ¬ ValidConsent ((mkHouseholdDecision alloc (1 / 2)).record resp)) ∧
      p_env.buffered p_env.equilibrium sup.buffer ≠ p_env.baseline := by
  intro s floor income loss p_env
  let _ : MetricSpace (Fin 2) :=
    DDF.FrontierDiscovery.OptimalTransportKantorovichWassersteinDuality.lineMetric 2
  let mQ : Fin 2 × Fin 2 → ℝ := fun z =>
    if z = (0, 0) then 1 / 4
    else if z = (0, 1) then 1 / 2
    else if z = (1, 0) then 1 / 8
    else 1 / 8
  let Q : PathLaw {z : Fin 2 × Fin 2 // z ∈ (Finset.univ : Finset (Fin 2 × Fin 2))} :=
    { reverse :=
        { toFun := fun z => ⟨z.1.swap, Finset.mem_univ _⟩
          invFun := fun z => ⟨z.1.swap, Finset.mem_univ _⟩
          left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
          right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl }
      involutive := fun ⟨⟨_, _⟩, _⟩ => rfl
      mass := fun z => mQ z.1
      positive := fun ⟨⟨i, j⟩, _⟩ => by fin_cases i <;> fin_cases j <;> simp [mQ]
      normalized := by
        rw [Finset.sum_coe_sort (Finset.univ : Finset (Fin 2 × Fin 2)) mQ,
          Fintype.sum_prod_type]
        simp [Fin.sum_univ_two, mQ]
        norm_num }
  let J : JumpStepLaw (Fin 2) :=
    { support := Finset.univ
      support_symm := fun _ _ => Finset.mem_univ _
      path := Q
      rev_eq := fun _ => rfl }
  let p : Fin 2 → Probability (Fin 2) := fun k => if k = 0 then J.sourceProb else J.targetProb
  let steps : Fin 1 → JumpStepLaw (Fin 2) := fun _ => J
  have hp0_0 : (p 0).mass 0 = 3 / 4 := by
    simp [p, JumpStepLaw.sourceProb, JumpStepLaw.mass, J, Q, mQ, Fin.sum_univ_two]
    norm_num
  have hp0_1 : (p 0).mass 1 = 1 / 4 := by
    simp [p, JumpStepLaw.sourceProb, JumpStepLaw.mass, J, Q, mQ, Fin.sum_univ_two]
    norm_num
  have hp1_0 : (p 1).mass 0 = 3 / 8 := by
    simp [p, JumpStepLaw.targetProb, JumpStepLaw.mass, J, Q, mQ, Fin.sum_univ_two]
    norm_num
  have hp1_1 : (p 1).mass 1 = 5 / 8 := by
    simp [p, JumpStepLaw.targetProb, JumpStepLaw.mass, J, Q, mQ, Fin.sum_univ_two]
    norm_num
  have hW1_eq : wasserstein1 (p 0) (p 1) = 3 / 8 := by
    apply le_antisymm
    · obtain ⟨ψ, hψ, hdual⟩ := kantorovich_rubinstein_strong_duality (p 0) (p 1)
      rw [← hdual]
      unfold dualValue
      rw [Fin.sum_univ_two, hp0_0, hp0_1, hp1_0, hp1_1]
      have hlip : |ψ 0 - ψ 1| ≤ 1 := by
        have h := hψ 0 1
        simpa [DDF.FrontierDiscovery.OptimalTransportKantorovichWassersteinDuality.line_dist] using h
      have hle : ψ 0 - ψ 1 ≤ 1 := (le_abs_self _).trans hlip
      linarith
    · let φ : Fin 2 → ℝ := fun i => if i = 0 then 1 else 0
      have hφ : IsOneLipschitz φ := fun i j => by
        fin_cases i <;> fin_cases j <;>
          simp [φ, DDF.FrontierDiscovery.OptimalTransportKantorovichWassersteinDuality.line_dist]
      have hge := (wasserstein1_isGreatest_dual (p 0) (p 1)).2 ⟨φ, hφ, rfl⟩
      have hval : dualValue (p 0) (p 1) φ = 3 / 8 := by
        unfold dualValue
        rw [Fin.sum_univ_two, hp0_0, hp0_1, hp1_0, hp1_1]
        norm_num [φ]
      linarith
  let F : DDF.Physics.InformationThermodynamicsAndLife.ReservoirFlux :=
    { temperature := 1
      temperature_pos := by norm_num
      power := fun _ => 1
      power_nonneg := fun _ => by norm_num
      power_continuous := continuous_const }
  have hFexport : F.entropyExport 0 1 = 1 := by
    unfold DDF.Physics.InformationThermodynamicsAndLife.ReservoirFlux.entropyExport
    simp [F]
  let B : SharedHouseholdBudget :=
    { flux := F
      a := 0
      b := 1
      hab := by norm_num
      kappa := 1
      kappa_nonneg := by norm_num
      E_total := 33 / 4
      E_cash := 21 / 4
      E_care := 2
      E_cash_nonneg := by norm_num
      E_care_nonneg := by norm_num
      budget_conservation := by
        rw [hFexport]
        norm_num [F] }
  have hEntJ : J.entropyProd = (3 / 8 : ℝ) * Real.log 4 := by
    rw [J.entropyProd_eq_pairwise]
    have hfun : (∑ z : {z : Fin 2 × Fin 2 // z ∈ J.support},
        (J.path.mass z - J.path.mass ⟨z.1.swap, J.support_symm z.1 z.2⟩) *
          Real.log (J.path.mass z / J.path.mass ⟨z.1.swap, J.support_symm z.1 z.2⟩)) =
        ∑ z ∈ (Finset.univ : Finset (Fin 2 × Fin 2)),
          (mQ z - mQ z.swap) * Real.log (mQ z / mQ z.swap) :=
      Finset.sum_coe_sort (Finset.univ : Finset (Fin 2 × Fin 2))
        (fun z => (mQ z - mQ z.swap) * Real.log (mQ z / mQ z.swap))
    rw [hfun, Fintype.sum_prod_type]
    simp [Fin.sum_univ_two, mQ]
    have hlogInv : Real.log (1 / 4 : ℝ) = -Real.log 4 := by
      rw [one_div, Real.log_inv]
    norm_num [hlogInv]
    ring
  have hExportCov : ∑ k : Fin 1, (steps k).entropyProd ≤ B.flux.entropyExport B.a B.b := by
    simp only [Fin.sum_univ_one, steps, B, hFexport, hEntJ]
    have hlog2 : Real.log 2 ≤ 1 := by
      have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      linarith
    have hlog4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
      ring
    linarith
  have hAct : ∑ k : Fin 1, (steps k).activity ≤ 1 * (B.b - B.a) := by
    simp [steps, JumpStepLaw.activity, JumpStepLaw.mass, J, Q, mQ, B,
      Fin.sum_univ_two]
    norm_num
  have hDist : ∀ k : Fin 1, ∀ z ∈ (steps k).support, dist z.1 z.2 ≤ (1 : ℝ) := by
    intro _ ⟨i, j⟩ _
    fin_cases i <;> fin_cases j <;>
      simp [DDF.FrontierDiscovery.OptimalTransportKantorovichWassersteinDuality.line_dist]
  have hGap : povertyGap s floor (fun i => income i - loss i) = 3 := by
    norm_num [povertyGap, DDF.Economics.InequalityGiniAtkinsonAndPovertyFloors.shortfall,
      s, floor, income, loss]
  have hEqEnv : p_env.equilibrium = 2 := by
    unfold Environment.equilibrium
    norm_num [p_env, squeezeHouseholdEnv]
  have hMin3 : min ((1 + p_env.retention) * p_env.equilibrium)
      (p_env.equilibrium + (1 / 2 : ℝ) / (1 - 1 / 2)) = 3 := by
    rw [hEqEnv]
    norm_num [p_env, squeezeHouseholdEnv]
  have hHmin : B.E_total - ((1 / 2 : ℝ) * 4 + povertyGap s floor (fun i => income i - loss i) +
      min ((1 + p_env.retention) * p_env.equilibrium)
        (p_env.equilibrium + (1 / 2 : ℝ) / (1 - 1 / 2))) = 1 / 4 := by
    rw [hGap, hMin3]
    norm_num [B]
  have hSolv : ProtectedPayoff s floor income loss B.E_cash (1 / 2) 4 := by
    have hiff := DDF.UnifiedReality.MindBioAndFormation.ThermoBioEconCoupling.protected_payoff_iff
      s floor income loss F 0 1 0 (21 / 4) (1 / 2) 4 (by norm_num) (by norm_num)
    have hE : (21 / 4 : ℝ) - 0 * (F.temperature * F.entropyExport 0 1) = B.E_cash := by
      norm_num [B]
    dsimp only at hiff
    rw [hE] at hiff
    rw [hiff, hGap]
    norm_num [B]
  let alloc : Allocation Channel B.E_care :=
    { grant
        | .threat => 2
        | .exploration => 0
        | .relationalNuance => 0
        | .executiveReflection => 0
      nonneg c := by cases c <;> norm_num
      feasible := by
        have hCh : (Finset.univ : Finset Channel) =
            {.threat, .exploration, .relationalNuance, .executiveReflection} := by
          ext c; cases c <;> simp
        rw [hCh]
        simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
          Finset.sum_singleton, reduceCtorEq, or_self, not_false_eq_true]
        norm_num [B] }
  let sup : Support := ⟨.caregiver, 1, 1, 0⟩
  have hLock : p_env.equilibrium ≤ alloc.grant .threat := by
    rw [hEqEnv]
  have hOwnLe : (sup.available : ℝ) ≤ max 0 (B.E_care - p_env.equilibrium) := by
    rw [hEqEnv]; norm_num [sup, B]
  have hW1Pos : 0 < wasserstein1 (p 0) (p (Fin.last 1)) := by
    change 0 < wasserstein1 (p 0) (p 1)
    rw [hW1_eq]; norm_num
  have hRush : B.b - B.a ≤ 2 * B.kappa * B.flux.temperature * wasserstein1 (p 0) (p (Fin.last 1)) ^ 2 /
      (1 ^ 2 * 1 * (B.E_total - ((1 / 2 : ℝ) * 4 + povertyGap s floor (fun i => income i - loss i) +
        min ((1 + p_env.retention) * p_env.equilibrium)
          (p_env.equilibrium + (1 / 2 : ℝ) / (1 - 1 / 2))))) := by
    change B.b - B.a ≤ 2 * B.kappa * B.flux.temperature * wasserstein1 (p 0) (p 1) ^ 2 / _
    rw [hW1_eq, hHmin]
    norm_num [B, F]
  have hCollapse := rushing_redress_past_speed_limit_collapses_household_consent
    p steps (fun k => by fin_cases k; rfl) (fun k => by fin_cases k; rfl)
    zero_lt_one hDist zero_lt_one B (by norm_num [B]) hAct hW1Pos (by norm_num [B])
    hExportCov s floor income loss (by norm_num) (by norm_num) hSolv p_env sup
    (by norm_num : (1 / 2 : ℝ) < 1) alloc hLock (mkHouseholdDecision alloc (1 / 2))
    (fun h => h) (by rw [hEqEnv]; norm_num) hOwnLe
    (by rw [hHmin]; norm_num) hRush
  refine ⟨p, steps, B, sup, alloc, rfl, rfl,
    (by simpa only [Fin.sum_univ_one] using hExportCov), hW1_eq, by norm_num [B], hHmin, ?_, hSolv,
    hCollapse.2.2.1, hCollapse.2.2.2⟩
  rw [hW1_eq, hHmin]
  norm_num [B, F]

/-- **Aumann Belief-Gap Coupling to the Activity-Based Discrete Speed Limit:**
Any common-knowledge report disagreement `|p_rep - q_rep| > e₁ + e₂` on a 1-Lipschitz
score over an arbitrary (possibly proper) common-knowledge component `cell (meet P Q) w`
forces a strictly positive Wasserstein-1 gap `W₁ ≥ |p_rep - q_rep| - e₁ - e₂`
(`common_component_report_gap_le_wasserstein`), imposing a strictly positive entropy
floor on any sparse-support Markov transition chain resolving that disagreement in
finite time `τ`. -/
theorem aumann_belief_gap_speed_limit_coupling
    {X : Type} [Fintype X] [DecidableEq X] [MetricSpace X]
    (μ ν : Prior X) (P Q : Setoid X) (w : X)
    (h : X → ℝ) (hh : IsOneLipschitz h) (p_rep q_rep e₁ e₂ : ℝ)
    (reports : CommonKnowledge P Q (ReportsWithin μ ν P Q h p_rep q_rep e₁ e₂) w)
    (hGapPos : 0 < |p_rep - q_rep| - e₁ - e₂)
    {N : ℕ} (prob : Fin (N + 1) → Probability X)
    (steps : Fin N → JumpStepLaw X)
    (hsrc : ∀ k : Fin N, (steps k).sourceProb = prob k.castSucc)
    (htgt : ∀ k : Fin N, (steps k).targetProb = prob k.succ)
    (hp0 : prob 0 = conditionalLaw μ (meet P Q) w)
    (hpN : prob (Fin.last N) = conditionalLaw ν (meet P Q) w)
    {L a_max τ : ℝ} (hL : 0 < L)
    (hdist : ∀ k : Fin N, ∀ z ∈ (steps k).support, dist z.1 z.2 ≤ L)
    (ha : 0 < a_max) (hτ : 0 < τ)
    (hActBound : ∑ k : Fin N, (steps k).activity ≤ a_max * τ) :
    2 * (|p_rep - q_rep| - e₁ - e₂) ^ 2 / (L ^ 2 * a_max * τ) ≤
      ∑ k : Fin N, (steps k).entropyProd ∧
    0 < ∑ k : Fin N, (steps k).entropyProd := by
  have hAumann := common_component_report_gap_le_wasserstein μ ν P Q w h hh p_rep q_rep e₁ e₂ reports
  have hW1Ge : |p_rep - q_rep| - e₁ - e₂ ≤ wasserstein1 (prob 0) (prob (Fin.last N)) := by
    rw [hp0, hpN]
    linarith
  have hSpeed := (discrete_wasserstein_thermodynamic_speed_limit prob steps hsrc htgt
    hL hdist ha hτ hActBound).2.2
  have hDenPos : 0 < L ^ 2 * a_max * τ := mul_pos (mul_pos (pow_pos hL 2) ha) hτ
  have hSqLe : (|p_rep - q_rep| - e₁ - e₂) ^ 2 ≤ wasserstein1 (prob 0) (prob (Fin.last N)) ^ 2 :=
    pow_le_pow_left₀ hGapPos.le hW1Ge 2
  have hFloor : 2 * (|p_rep - q_rep| - e₁ - e₂) ^ 2 / (L ^ 2 * a_max * τ) ≤
      ∑ k : Fin N, (steps k).entropyProd :=
    (div_le_div_of_nonneg_right (by linarith) hDenPos.le).trans hSpeed
  have hPos : 0 < ∑ k : Fin N, (steps k).entropyProd :=
    lt_of_lt_of_le (div_pos (mul_pos (by norm_num) (pow_pos hGapPos 2)) hDenPos) hFloor
  exact ⟨hFloor, hPos⟩

/-- Constructive proper-component Aumann speed-limit witness on `Fin 3` (`lineMetric 3`):
common-knowledge component `{0, 1} ⊊ Fin 3` strictly excludes state `2` (`2 ∉ cell`),
yet a sparse-support `JumpStepLaw (Fin 3)` supported on `{0, 1} ×ˢ {0, 1}` transitions
between `conditionalLaw μ (meet P Q) 0` and `conditionalLaw ν (meet P Q) 0` and obeys
the exact entropy floor `9 / 32 ≤ (steps 0).entropyProd`. -/
theorem aumann_proper_component_speed_limit_witness :
    ∃ (μ ν : Prior (Fin 3)) (P Q : Setoid (Fin 3))
      (prob : Fin 2 → Probability (Fin 3)) (steps : Fin 1 → JumpStepLaw (Fin 3)),
      (2 : Fin 3) ∉ cell (meet P Q) 0 ∧
      (steps 0).sourceProb = prob 0 ∧
      (steps 0).targetProb = prob 1 ∧
      prob 0 = conditionalLaw μ (meet P Q) 0 ∧
      prob 1 = conditionalLaw ν (meet P Q) 0 ∧
      (9 / 32 : ℝ) ≤ (steps 0).entropyProd := by
  let _ : MetricSpace (Fin 3) :=
    DDF.FrontierDiscovery.OptimalTransportKantorovichWassersteinDuality.lineMetric 3
  let block : Fin 3 → Bool := fun x => x != 2
  let P : Setoid (Fin 3) :=
    { r := fun x y => block x = block y
      iseqv := ⟨fun _ => rfl, fun h => h.symm, fun h1 h2 => h1.trans h2⟩ }
  have hMeet : meet P P = P := by
    rw [DDF.FrontierDiscovery.EpistemicLogicCommonKnowledgeAumannAgreement.meet_eq_sup, sup_idem]
  have hCell : cell (meet P P) 0 = ({0, 1} : Finset (Fin 3)) := by
    rw [hMeet]
    ext x
    fin_cases x <;>
      simp [cell, P, block]
  have hNot2 : (2 : Fin 3) ∉ cell (meet P P) 0 := by
    rw [hCell]; decide
  let μ : Prior (Fin 3) :=
    { weight := fun x => match x with | ⟨0, _⟩ => 3 / 8 | ⟨1, _⟩ => 1 / 8 | ⟨2, _⟩ => 1 / 2
      positive := fun x => by fin_cases x <;> norm_num
      normalized := by rw [Fin.sum_univ_three]; norm_num }
  let ν : Prior (Fin 3) :=
    { weight := fun x => match x with | ⟨0, _⟩ => 3 / 16 | ⟨1, _⟩ => 5 / 16 | ⟨2, _⟩ => 1 / 2
      positive := fun x => by fin_cases x <;> norm_num
      normalized := by rw [Fin.sum_univ_three]; norm_num }
  let supp : Finset (Fin 3 × Fin 3) := ({0, 1} : Finset (Fin 3)) ×ˢ ({0, 1} : Finset (Fin 3))
  have hSuppSymm : ∀ z ∈ supp, z.swap ∈ supp := by
    intro ⟨a, b⟩ h
    simp only [supp, Finset.mem_product] at h ⊢
    exact ⟨h.2, h.1⟩
  let mA : Fin 3 × Fin 3 → ℝ := fun z =>
    if z = (0, 0) then 1 / 4
    else if z = (0, 1) then 1 / 2
    else if z = (1, 0) then 1 / 8
    else if z = (1, 1) then 1 / 8
    else 0
  let pathLaw : PathLaw {z : Fin 3 × Fin 3 // z ∈ supp} :=
    { reverse :=
        { toFun := fun z => ⟨z.1.swap, hSuppSymm z.1 z.2⟩
          invFun := fun z => ⟨z.1.swap, hSuppSymm z.1 z.2⟩
          left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
          right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl }
      involutive := fun ⟨⟨_, _⟩, _⟩ => rfl
      mass := fun z => mA z.1
      positive := fun ⟨⟨a, b⟩, hab⟩ => by
        fin_cases a <;> fin_cases b <;> simp [supp, mA] at hab ⊢
      normalized := by
        rw [Finset.sum_coe_sort supp mA]
        simp [supp, Finset.sum_product, mA]
        norm_num }
  let J : JumpStepLaw (Fin 3) := ⟨supp, hSuppSymm, pathLaw, fun _ => rfl⟩
  let prob : Fin 2 → Probability (Fin 3) := fun k => if k = 0 then J.sourceProb else J.targetProb
  let steps : Fin 1 → JumpStepLaw (Fin 3) := fun _ => J
  have hProb0 : prob 0 = conditionalLaw μ (meet P P) 0 := by
    apply DDF.FrontierDiscovery.OptimalTransportKantorovichWassersteinDuality.Probability.ext
    funext x
    fin_cases x <;>
      simp [prob, JumpStepLaw.sourceProb, JumpStepLaw.mass, J, pathLaw, supp, mA,
        conditionalLaw, hCell,
        DDF.FrontierDiscovery.EpistemicLogicCommonKnowledgeAumannAgreement.mass, μ,
        Fin.sum_univ_three] <;> norm_num
  have hProb1 : prob 1 = conditionalLaw ν (meet P P) 0 := by
    apply DDF.FrontierDiscovery.OptimalTransportKantorovichWassersteinDuality.Probability.ext
    funext x
    fin_cases x <;>
      simp [prob, JumpStepLaw.targetProb, JumpStepLaw.mass, J, pathLaw, supp, mA,
        conditionalLaw, hCell,
        DDF.FrontierDiscovery.EpistemicLogicCommonKnowledgeAumannAgreement.mass, ν,
        Fin.sum_univ_three] <;> norm_num
  let score : Fin 3 → ℝ := fun x => if x = 0 then 1 else 0
  have hLip : IsOneLipschitz score := fun i j => by
    fin_cases i <;> fin_cases j <;>
      simp [score, DDF.FrontierDiscovery.OptimalTransportKantorovichWassersteinDuality.line_dist]
  have hRep : CommonKnowledge P P (ReportsWithin μ ν P P score (3 / 4) (3 / 8) 0 0) 0 := by
    intro x hx
    have hxCell : x ∈ cell (meet P P) 0 :=
      DDF.FrontierDiscovery.EpistemicLogicCommonKnowledgeAumannAgreement.mem_cell.mpr hx
    rw [hCell] at hxCell
    have hCellX : cell P x = ({0, 1} : Finset (Fin 3)) := by
      have h01 : x = 0 ∨ x = 1 := by simpa using hxCell
      rcases h01 with rfl | rfl <;> (ext y; fin_cases y <;> simp [cell, P, block])
    constructor
    · simp only [DDF.FrontierDiscovery.AumannWassersteinDisagreementBound.cellMean, hCellX,
        DDF.FrontierDiscovery.EpistemicLogicCommonKnowledgeAumannAgreement.mass,
        Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1), score, μ]
      norm_num
    · simp only [DDF.FrontierDiscovery.AumannWassersteinDisagreementBound.cellMean, hCellX,
        DDF.FrontierDiscovery.EpistemicLogicCommonKnowledgeAumannAgreement.mass,
        Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1), score, ν]
      norm_num
  have hDist : ∀ k : Fin 1, ∀ z ∈ (steps k).support, dist z.1 z.2 ≤ (1 : ℝ) := by
    intro _ ⟨a, b⟩ hab
    fin_cases a <;> fin_cases b <;>
      simp [steps, J, supp, DDF.FrontierDiscovery.OptimalTransportKantorovichWassersteinDuality.line_dist] at hab ⊢
  have hAct : ∑ k : Fin 1, (steps k).activity ≤ 1 * 1 := by
    simp [steps, JumpStepLaw.activity, JumpStepLaw.mass, J, pathLaw, supp, mA,
      Fin.sum_univ_three]
    norm_num
  have hCouple := aumann_belief_gap_speed_limit_coupling μ ν P P 0 score hLip (3 / 4) (3 / 8) 0 0
    hRep (by norm_num) prob steps (fun k => by fin_cases k; rfl) (fun k => by fin_cases k; rfl)
    hProb0 (by change prob 1 = _; exact hProb1) zero_lt_one hDist zero_lt_one zero_lt_one hAct
  refine ⟨μ, ν, P, P, prob, steps, hNot2, rfl, rfl, hProb0, hProb1, ?_⟩
  have hFl := hCouple.1
  simp only [Fin.sum_univ_one] at hFl
  norm_num at hFl
  exact hFl

/-- Bearer-separated product metric on `Bearer × Fin n`: induced from the product
`max`-metric on `(Bearer → ℝ) × ℝ` via `x ↦ (fun b => if b = x.1 then 2*n+1 else 0, x.2)`.
Within the same bearer the distance is the exact date lag `|t₁ - t₂|`, while
distinct bearers are separated by at least `2 * n + 1` so every per-bearer 1-Lipschitz
date potential extends to a globally 1-Lipschitz potential on `Bearer × Fin n`. -/
@[instance_reducible]
def bearerDateMetric (Bearer : Type) [Fintype Bearer] [DecidableEq Bearer] (n : ℕ) :
    MetricSpace (Bearer × Fin n) :=
  MetricSpace.induced
    (fun x : Bearer × Fin n =>
      ((fun b => if b = x.1 then (2 * (n : ℝ) + 1) else 0), (x.2.val : ℝ)))
    (fun x y h => by
      have h1 := congrFun (congrArg Prod.fst h) x.1
      have h2 := congrArg Prod.snd h
      have hb : x.1 = y.1 := by
        by_contra hne
        simp [hne] at h1
        have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
        linarith
      exact Prod.ext hb (Fin.ext (Nat.cast_injective h2)))
    inferInstance

/-- Empirical bearer-and-date probability law of a nonempty `DatedUnits Bearer n` multiset. -/
def bearerDateLaw {Bearer : Type} [Fintype Bearer] [DecidableEq Bearer] {n : ℕ}
    (m : DatedUnits Bearer n) (hm : 0 < m.card) : Probability (Bearer × Fin n) where
  mass x := (m.count x : ℝ) / (m.card : ℝ)
  nonneg x := by positivity
  total := by
    rw [← Finset.sum_div, ← Nat.cast_sum, Multiset.sum_count_eq_card (by simp)]
    exact div_self (by exact_mod_cast hm.ne')

/-- **Bearer-Preserving Redress Entropy Floor:**
Couples `BearerPreservingOptimalTransportRedress` (`cutDiscrepancy`,
`least_bearer_preserving_delay_cost`) directly into the activity-based discrete
Wasserstein speed limit over `bearerDateMetric Bearer n`:
for any balanced dated redress claims `c` and receipts `r` (`0 < c.card`, `2 ≤ n`),
any `N`-step bearer-preserving sparse-support Markov transition chain
(`∀ k, ∀ z ∈ (steps k).support, z.1.1 = z.2.1`) transporting `bearerDateLaw c hc` to
`bearerDateLaw r hr` in horizon `τ > 0` with activity `≤ a_max * τ` obeys BOTH:
1. the exact per-occurrence bearer-preserving Wasserstein lower bound
   `(cutDiscrepancy c r : ℝ) / c.card ≤ wasserstein1 (bearerDateLaw c hc) (bearerDateLaw r hr)`,
   where `cutDiscrepancy c r` is the exact minimum bearer-preserving delay cost
   (`least_bearer_preserving_delay_cost`), AND
2. the exact thermodynamic entropy production floor
   `2 * ((cutDiscrepancy c r : ℝ) / c.card)^2 / (((n - 1 : ℕ) : ℝ)^2 * a_max * τ) ≤ ∑ k, (steps k).entropyProd`. -/
theorem bearer_preserving_redress_entropy_floor
    {Bearer : Type} [Fintype Bearer] [DecidableEq Bearer] {n : ℕ} (hn : 2 ≤ n)
    (c r : DatedUnits Bearer n) (hc : 0 < c.card) (hr : 0 < r.card)
    (hbal : ∀ b : Bearer, bearerCount c b = bearerCount r b)
    {N : ℕ} (prob : Fin (N + 1) → Probability (Bearer × Fin n))
    (steps : Fin N → JumpStepLaw (Bearer × Fin n))
    (hPres : ∀ k : Fin N, ∀ z ∈ (steps k).support, z.1.1 = z.2.1)
    (hsrc : ∀ k : Fin N, (steps k).sourceProb = prob k.castSucc)
    (htgt : ∀ k : Fin N, (steps k).targetProb = prob k.succ)
    (hp0 : prob 0 = bearerDateLaw c hc)
    (hpN : prob (Fin.last N) = bearerDateLaw r hr)
    {a_max τ : ℝ} (ha : 0 < a_max) (hτ : 0 < τ)
    (hActBound : ∑ k : Fin N, (steps k).activity ≤ a_max * τ) :
    let _ : MetricSpace (Bearer × Fin n) := bearerDateMetric Bearer n
    IsLeast (Set.range (totalDelay (c := c) (r := r))) (cutDiscrepancy c r) ∧
    (cutDiscrepancy c r : ℝ) / (c.card : ℝ) ≤
      wasserstein1 (bearerDateLaw c hc) (bearerDateLaw r hr) ∧
    2 * ((cutDiscrepancy c r : ℝ) / (c.card : ℝ)) ^ 2 /
        (((n - 1 : ℕ) : ℝ) ^ 2 * a_max * τ) ≤
      ∑ k : Fin N, (steps k).entropyProd := by
  let _ : MetricSpace (Bearer × Fin n) := bearerDateMetric Bearer n
  have hCardEq : c.card = r.card := by
    have hsumCard : ∀ m : DatedUnits Bearer n, ∑ b : Bearer, bearerCount m b = m.card := by
      intro m
      induction m using Multiset.induction_on with
      | empty => simp [bearerCount]
      | cons a s ih =>
        have hpt : ∀ b : Bearer, bearerCount (a ::ₘ s) b =
            bearerCount s b + (if a.1 = b then 1 else 0) := fun b => by
          unfold bearerCount
          rw [Multiset.countP_cons]
        simp_rw [hpt, Finset.sum_add_distrib, ih, Multiset.card_cons]
        simp
    rw [← hsumCard c, ← hsumCard r]
    exact Finset.sum_congr rfl fun b _ => hbal b
  -- Construct globally 1-Lipschitz dual potential attaining cutDiscrepancy / c.card
  let bcdf := @DDF.FrontierDiscovery.BearerPreservingOptimalTransportRedress.cdf Bearer _ n
  let sgn : Bearer → ℕ → ℝ := fun b k =>
    if (bcdf r b k : ℤ) ≤ (bcdf c b k : ℤ) then 1 else -1
  let φ : Bearer × Fin n → ℝ := fun x =>
    ∑ k ∈ Finset.range (n - 1), sgn x.1 k * if x.2.val ≤ k then (1 : ℝ) else 0
  have hSgnAbs : ∀ b k, |sgn b k| = 1 := fun b k => by
    unfold sgn; split_ifs <;> norm_num
  have hPhiLip : IsOneLipschitz φ := by
    intro x y
    by_cases hb : x.1 = y.1
    · have hdist : dist x y = |(x.2.val : ℝ) - (y.2.val : ℝ)| := by
        change max (dist (fun b : Bearer => if b = x.1 then (2 * (n : ℝ) + 1) else 0)
            (fun b : Bearer => if b = y.1 then (2 * (n : ℝ) + 1) else 0))
          (dist (x.2.val : ℝ) (y.2.val : ℝ)) = _
        rw [hb, dist_self, max_eq_right dist_nonneg, Real.dist_eq]
      rw [hdist]
      have hsub : φ x - φ y =
          ∑ k ∈ Finset.range (n - 1),
            sgn y.1 k * ((if x.2.val ≤ k then (1 : ℝ) else 0) -
              (if y.2.val ≤ k then (1 : ℝ) else 0)) := by
        dsimp only [φ]
        rw [hb, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ => by ring
      rw [hsub]
      calc
        |∑ k ∈ Finset.range (n - 1),
            sgn y.1 k * ((if x.2.val ≤ k then (1 : ℝ) else 0) -
              (if y.2.val ≤ k then (1 : ℝ) else 0))|
            ≤ ∑ k ∈ Finset.range (n - 1),
                |sgn y.1 k * ((if x.2.val ≤ k then (1 : ℝ) else 0) -
                  (if y.2.val ≤ k then (1 : ℝ) else 0))| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ k ∈ Finset.range (n - 1),
              |(if x.2.val ≤ k then (1 : ℝ) else 0) - (if y.2.val ≤ k then (1 : ℝ) else 0)| := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [abs_mul, hSgnAbs, one_mul]
        _ = |(x.2.val : ℝ) - (y.2.val : ℝ)| := by
            have htel := DDF.Foundations.NonFungibleMatchingAndPhase.cut_telescoping_natCast
              (G := ℝ) (by norm_num : (0 : ℝ) ≤ 1) x.2 y.2
            symm
            simpa only [DDF.Foundations.NonFungibleMatchingAndPhase.unitLeftCut,
              DDF.Foundations.NonFungibleMatchingAndPhase.leftCutIndicator] using htel
    · have hdistGe : 2 * (n : ℝ) + 1 ≤ dist x y := by
        change 2 * (n : ℝ) + 1 ≤
          max (dist (fun b : Bearer => if b = x.1 then (2 * (n : ℝ) + 1) else 0)
            (fun b : Bearer => if b = y.1 then (2 * (n : ℝ) + 1) else 0))
          (dist (x.2.val : ℝ) (y.2.val : ℝ))
        refine le_max_of_le_left ?_
        have hcoord := dist_le_pi_dist
          (fun b : Bearer => if b = x.1 then (2 * (n : ℝ) + 1) else 0)
          (fun b : Bearer => if b = y.1 then (2 * (n : ℝ) + 1) else 0) x.1
        simp [hb] at hcoord
        have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
        rw [abs_of_nonneg (by linarith)] at hcoord
        exact hcoord
      have hbound : ∀ z : Bearer × Fin n, |φ z| ≤ (n : ℝ) := fun z => by
        calc
          |φ z| ≤ ∑ k ∈ Finset.range (n - 1),
              |sgn z.1 k * if z.2.val ≤ k then (1 : ℝ) else 0| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _k ∈ Finset.range (n - 1), (1 : ℝ) := by
              refine Finset.sum_le_sum fun k _ => ?_
              rw [abs_mul, hSgnAbs, one_mul]
              split_ifs <;> norm_num
          _ = ((n - 1 : ℕ) : ℝ) := by simp
          _ ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 1
      have htri : |φ x - φ y| ≤ |φ x| + |φ y| := abs_sub _ _
      linarith [hbound x, hbound y]
  have hCdfSum : ∀ (m : DatedUnits Bearer n) (b : Bearer) (k : ℕ),
      (∑ t : Fin n, (if t.val ≤ k then (1 : ℝ) else 0) * (m.count (b, t) : ℝ)) = (bcdf m b k : ℝ) := by
    intro m b k
    induction m using Multiset.induction_on with
    | empty =>
      simp [bcdf, DDF.FrontierDiscovery.BearerPreservingOptimalTransportRedress.cdf]
    | cons a s ih =>
      have hpt : ∀ t : Fin n,
          (if t.val ≤ k then (1 : ℝ) else 0) * (((a ::ₘ s).count (b, t) : ℕ) : ℝ) =
            (if t.val ≤ k then (1 : ℝ) else 0) * (s.count (b, t) : ℝ) +
              (if t.val ≤ k then (1 : ℝ) else 0) * (if (b, t) = a then (1 : ℝ) else 0) := fun t => by
        rw [Multiset.count_cons]
        split_ifs <;> simp [Nat.cast_add]
      simp_rw [hpt, Finset.sum_add_distrib, ih]
      dsimp only [bcdf]
      unfold DDF.FrontierDiscovery.BearerPreservingOptimalTransportRedress.cdf
      rw [Multiset.countP_cons]
      have hsingle : (∑ t : Fin n, (if t.val ≤ k then (1 : ℝ) else 0) *
          (if (b, t) = a then (1 : ℝ) else 0)) =
          if a.1 = b ∧ a.2.val ≤ k then (1 : ℝ) else 0 := by
        rcases a with ⟨ba, ta⟩
        have hsum_eq : (∑ t : Fin n, (if t.val ≤ k then (1 : ℝ) else 0) *
            (if (b, t) = (ba, ta) then (1 : ℝ) else 0)) =
            ∑ t : Fin n, if t = ta then (if ba = b ∧ ta.val ≤ k then (1 : ℝ) else 0) else 0 := by
          refine Finset.sum_congr rfl fun t _ => ?_
          by_cases ht : t = ta
          · subst ht
            by_cases hba : ba = b
            · subst hba
              by_cases hle : t.val ≤ k <;> simp [hle]
            · have hne : b ≠ ba := Ne.symm hba
              by_cases hle : t.val ≤ k <;> simp [hba, hne, hle]
          · simp [ht]
        rw [hsum_eq]
        simp
      rw [hsingle]
      split_ifs <;> simp [Nat.cast_add]
  have hPhiSum : ∀ m : DatedUnits Bearer n,
      ∑ x : Bearer × Fin n, φ x * (m.count x : ℝ) =
        ∑ b : Bearer, ∑ k ∈ Finset.range (n - 1), sgn b k * (bcdf m b k : ℝ) := by
    intro m
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp_rw [φ, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp_rw [mul_assoc, ← Finset.mul_sum, hCdfSum m b k]
  have hDualVal : dualValue (bearerDateLaw c hc) (bearerDateLaw r hr) φ =
      (cutDiscrepancy c r : ℝ) / (c.card : ℝ) := by
    unfold dualValue bearerDateLaw
    have hsplit : ∑ x : Bearer × Fin n, φ x * ((c.count x : ℝ) / c.card - (r.count x : ℝ) / r.card) =
        ((∑ x : Bearer × Fin n, φ x * (c.count x : ℝ)) -
          ∑ x : Bearer × Fin n, φ x * (r.count x : ℝ)) / (c.card : ℝ) := by
      rw [← hCardEq, sub_div, Finset.sum_div, Finset.sum_div, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ => by ring
    rw [hsplit, hPhiSum c, hPhiSum r, ← Finset.sum_sub_distrib]
    congr 1
    have hterm : ∀ b : Bearer,
        (∑ k ∈ Finset.range (n - 1), sgn b k * (bcdf c b k : ℝ)) -
          (∑ k ∈ Finset.range (n - 1), sgn b k * (bcdf r b k : ℝ)) =
        ∑ k ∈ Finset.range (n - 1), |(bcdf c b k : ℝ) - (bcdf r b k : ℝ)| := by
      intro b
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      dsimp only [sgn]
      split_ifs with hle
      · have hleR : (bcdf r b k : ℝ) ≤ (bcdf c b k : ℝ) := by exact_mod_cast hle
        rw [abs_of_nonneg (sub_nonneg.mpr hleR)]; ring
      · have hltR : (bcdf c b k : ℝ) < (bcdf r b k : ℝ) := by exact_mod_cast (not_le.mp hle)
        rw [abs_of_neg (sub_neg.mpr hltR)]; ring
    simp_rw [hterm]
    have hZeroOut : ∀ b : Bearer, b ∉ bearers c r →
        ∑ k ∈ Finset.range (n - 1), |(bcdf c b k : ℝ) - (bcdf r b k : ℝ)| = 0 := by
      intro b hb
      have hc0 : ∀ k, bcdf c b k = 0 := fun k => by
        dsimp only [bcdf]
        rw [DDF.FrontierDiscovery.BearerPreservingOptimalTransportRedress.cdf, Multiset.countP_eq_zero]
        intro p hp hpb
        apply hb
        exact Multiset.mem_toFinset.mpr
          (Multiset.mem_map.mpr ⟨p, Multiset.mem_add.mpr (Or.inl hp), hpb.1⟩)
      have hr0 : ∀ k, bcdf r b k = 0 := fun k => by
        dsimp only [bcdf]
        rw [DDF.FrontierDiscovery.BearerPreservingOptimalTransportRedress.cdf, Multiset.countP_eq_zero]
        intro p hp hpb
        apply hb
        exact Multiset.mem_toFinset.mpr
          (Multiset.mem_map.mpr ⟨p, Multiset.mem_add.mpr (Or.inr hp), hpb.1⟩)
      refine Finset.sum_eq_zero fun k _ => by simp [hc0 k, hr0 k]
    rw [← Finset.sum_subset (Finset.subset_univ (bearers c r)) (fun b _ hb => hZeroOut b hb)]
    unfold cutDiscrepancy
    dsimp only [bcdf]
    push_cast
    rfl
  have hW1Ge : (cutDiscrepancy c r : ℝ) / (c.card : ℝ) ≤
      wasserstein1 (bearerDateLaw c hc) (bearerDateLaw r hr) := by
    rw [← hDualVal]
    exact (wasserstein1_isGreatest_dual (bearerDateLaw c hc) (bearerDateLaw r hr)).2 ⟨φ, hPhiLip, rfl⟩
  have hLpos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < n - 1 by omega)
  have hDist : ∀ k : Fin N, ∀ z ∈ (steps k).support, dist z.1 z.2 ≤ ((n - 1 : ℕ) : ℝ) := by
    intro k z hz
    have hb : z.1.1 = z.2.1 := hPres k z hz
    have hdist : dist z.1 z.2 = |(z.1.2.val : ℝ) - (z.2.2.val : ℝ)| := by
      change max (dist (fun b : Bearer => if b = z.1.1 then (2 * (n : ℝ) + 1) else 0)
          (fun b : Bearer => if b = z.2.1 then (2 * (n : ℝ) + 1) else 0))
        (dist (z.1.2.val : ℝ) (z.2.2.val : ℝ)) = _
      rw [hb, dist_self, max_eq_right dist_nonneg, Real.dist_eq]
    rw [hdist]
    have h1 : (z.1.2.val : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_pred_of_lt z.1.2.isLt
    have h2 : (z.2.2.val : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_pred_of_lt z.2.2.isLt
    have h1nn : (0 : ℝ) ≤ (z.1.2.val : ℝ) := Nat.cast_nonneg _
    have h2nn : (0 : ℝ) ≤ (z.2.2.val : ℝ) := Nat.cast_nonneg _
    rw [abs_le]
    constructor <;> linarith
  have hSpeed := (discrete_wasserstein_thermodynamic_speed_limit prob steps hsrc htgt
    hLpos hDist ha hτ hActBound).2.2
  rw [hp0, hpN] at hSpeed
  have hCutNN : (0 : ℝ) ≤ (cutDiscrepancy c r : ℝ) / (c.card : ℝ) := by
    have hnn : (0 : ℤ) ≤ cutDiscrepancy c r := by
      unfold cutDiscrepancy
      exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
    exact div_nonneg (by exact_mod_cast hnn) (Nat.cast_nonneg _)
  have hSq : ((cutDiscrepancy c r : ℝ) / (c.card : ℝ)) ^ 2 ≤
      wasserstein1 (bearerDateLaw c hc) (bearerDateLaw r hr) ^ 2 :=
    pow_le_pow_left₀ hCutNN hW1Ge 2
  have hDenPos : 0 < ((n - 1 : ℕ) : ℝ) ^ 2 * a_max * τ :=
    mul_pos (mul_pos (pow_pos hLpos 2) ha) hτ
  have hFloor : 2 * ((cutDiscrepancy c r : ℝ) / (c.card : ℝ)) ^ 2 /
      (((n - 1 : ℕ) : ℝ) ^ 2 * a_max * τ) ≤ ∑ k : Fin N, (steps k).entropyProd :=
    (div_le_div_of_nonneg_right (by linarith) hDenPos.le).trans hSpeed
  exact ⟨least_bearer_preserving_delay_cost c r hbal, hW1Ge, hFloor⟩

/-- **Swapped-Delivery Bearer-Preserving Entropy Separation:**
On `swappedClaims` vs. `swappedReceipts`, anonymous date-projected `wasserstein1`
vanishes identically (`= 0`), yet EVERY bearer-preserving Markov chain transporting
`bearerDateLaw swappedClaims` to `bearerDateLaw swappedReceipts` in horizon `τ > 0`
with activity `≤ a_max * τ` MUST pay strictly positive entropy production
`2 / (a_max * τ) ≤ ∑ k, (steps k).entropyProd`. -/
theorem swapped_bearer_preserving_entropy_floor
    {N : ℕ} (prob : Fin (N + 1) → Probability (Bool × Fin 2))
    (steps : Fin N → JumpStepLaw (Bool × Fin 2))
    (hPres : ∀ k : Fin N, ∀ z ∈ (steps k).support, z.1.1 = z.2.1)
    (hsrc : ∀ k : Fin N, (steps k).sourceProb = prob k.castSucc)
    (htgt : ∀ k : Fin N, (steps k).targetProb = prob k.succ)
    (hp0 : prob 0 = bearerDateLaw swappedClaims (by decide))
    (hpN : prob (Fin.last N) = bearerDateLaw swappedReceipts (by decide))
    {a_max τ : ℝ} (ha : 0 < a_max) (hτ : 0 < τ)
    (hActBound : ∑ k : Fin N, (steps k).activity ≤ a_max * τ) :
    @wasserstein1 (Fin 2) _
      (DDF.FrontierDiscovery.OptimalTransportKantorovichWassersteinDuality.lineMetric 2)
      (dateLaw swappedClaims (by decide)) (dateLaw swappedReceipts (by decide)) = 0 ∧
    IsLeast (Set.range (totalDelay (c := swappedClaims) (r := swappedReceipts))) 2 ∧
    2 / (a_max * τ) ≤ ∑ k : Fin N, (steps k).entropyProd ∧
    0 < ∑ k : Fin N, (steps k).entropyProd := by
  have hbal : ∀ b : Bool, bearerCount swappedClaims b = bearerCount swappedReceipts b := by
    intro b; cases b <;> decide
  have hFloor := bearer_preserving_redress_entropy_floor (by decide : 2 ≤ 2)
    swappedClaims swappedReceipts (by decide) (by decide) hbal
    prob steps hPres hsrc htgt hp0 hpN ha hτ hActBound
  have hCut : cutDiscrepancy swappedClaims swappedReceipts = 2 := by decide
  have hCard : swappedClaims.card = 2 := by decide
  have hEnt : 2 / (a_max * τ) ≤ ∑ k : Fin N, (steps k).entropyProd := by
    have h := hFloor.2.2
    rw [hCut, hCard] at h
    norm_num at h
    exact h
  have hPos : 0 < ∑ k : Fin N, (steps k).entropyProd :=
    lt_of_lt_of_le (div_pos (by norm_num) (mul_pos ha hτ)) hEnt
  exact ⟨swapped_delivery_separation.1, swapped_delivery_separation.2, hEnt, hPos⟩

end OptimalTransportSpeedLimit

section CantillonLinearLogicDilution

/-- Nominal CLL linear debt stock corresponding to bearer balances `balance : ι → ℕ`. -/
def nominalStock {ι : Type*} [Fintype ι] (balance : ι → ℕ) : Multiset (Source ι Unit) :=
  ∑ i : ι, Multiset.replicate (balance i) (.inl i)

theorem nominalStock_count_inl {ι : Type*} [Fintype ι] [DecidableEq ι]
    (balance : ι → ℕ) (i : ι) :
    (nominalStock balance).count (.inl i) = balance i := by
  unfold nominalStock
  rw [Multiset.count_sum']
  have hpt : ∀ j : ι, (Multiset.replicate (balance j) (Sum.inl j : Source ι Unit)).count (.inl i) =
      if j = i then balance i else 0 := by
    intro j
    by_cases h : j = i
    · subst h; simp
    · simp [h, Multiset.count_replicate]
  simp [hpt]

theorem nominalStock_count_inr {ι : Type*} [Fintype ι] [DecidableEq ι]
    (balance : ι → ℕ) (u : Unit) :
    (nominalStock balance).count (.inr u) = 0 := by
  unfold nominalStock
  rw [Multiset.count_sum']
  refine Finset.sum_eq_zero fun j _ => ?_
  simp [Multiset.count_replicate]

/-- Constructive existence of a CLL-derivable post-minting plan for any insider-supported
issuance schedule `mint : ι → ℕ` (`∀ i ∉ insiders, mint i = 0`). -/
theorem insider_minting_plan_exists
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (balance : ι → ℕ) (insiders : Finset ι)
    (mint : ι → ℕ) (hOnly : ∀ i, i ∉ insiders → mint i = 0) :
    let stock := nominalStock balance
    let offers : Multiset (Source ι Unit) := insiders.val.map Sum.inl
    ∃ postPlan : List (Entry ι Unit),
      Ledger stock offers 0 postPlan ∧
      IntegerValid stock offers 0 postPlan ∧
      (∀ i : ι, (demand postPlan).count (.inl i) = balance i + mint i) := by
  intro stock offers
  let targetEntries : Multiset (Entry ι Unit) :=
    ∑ i : ι, Multiset.replicate (balance i + mint i) (Entry.due i)
  obtain ⟨postPlan, hPlanEq⟩ := Quot.exists_rep targetEntries
  have hPostMem : ∀ a ∈ postPlan, ∃ i : ι, a = Entry.due i := by
    intro a ha
    have hmem : a ∈ targetEntries := by
      rw [← hPlanEq]
      exact Multiset.mem_coe.mpr ha
    obtain ⟨i, _, hi⟩ := Multiset.mem_sum.mp hmem
    exact ⟨i, Multiset.eq_of_mem_replicate hi⟩
  have hDeliv0 : deliveries postPlan = 0 := by
    have haux : ∀ l : List (Entry ι Unit), (∀ a ∈ l, ∃ i, a = Entry.due i) → deliveries l = 0 := by
      intro l
      induction l with
      | nil => intro _; rfl
      | cons a rest ih =>
        intro hall
        obtain ⟨i, rfl⟩ := hall a (by simp)
        exact ih (fun b hb => hall b (by simp [hb]))
    exact haux postPlan hPostMem
  have hDemandEq : demand postPlan = nominalStock (fun i => balance i + mint i) := by
    unfold demand nominalStock
    have hPlanCoe : (postPlan : Multiset (Entry ι Unit)) = targetEntries := hPlanEq
    have hmap_sum : ∀ (s : Finset ι) (g : ι → Multiset (Entry ι Unit)),
        (∑ i ∈ s, g i).map DDF.FrontierDiscovery.SubstructuralDeonticLinearLogicOfMoralDebt.need =
          ∑ i ∈ s, (g i).map DDF.FrontierDiscovery.SubstructuralDeonticLinearLogicOfMoralDebt.need := by
      intro s g
      induction s using Finset.cons_induction with
      | empty => simp
      | cons a s ha ih =>
        rw [Finset.sum_cons, Multiset.map_add, ih, Finset.sum_cons]
    rw [hPlanCoe]
    dsimp only [targetEntries]
    rw [hmap_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [Multiset.map_replicate,
      DDF.FrontierDiscovery.SubstructuralDeonticLinearLogicOfMoralDebt.need]
  have hDemandCount : ∀ i : ι, (demand postPlan).count (.inl i) = balance i + mint i := fun i => by
    rw [hDemandEq, nominalStock_count_inl]
  have hDemandInr : ∀ u : Unit, (demand postPlan).count (.inr u) = 0 := fun u => by
    rw [hDemandEq, nominalStock_count_inr]
  have hStockLe : stock ≤ demand postPlan := by
    rw [Multiset.le_iff_count]
    intro s
    cases s with
    | inl i =>
      rw [nominalStock_count_inl, hDemandCount]
      omega
    | inr u =>
      rw [nominalStock_count_inr, hDemandInr]
  have hClosed : ∀ s ∉ offers, (demand postPlan).count s = stock.count s := by
    intro s hs
    cases s with
    | inl i =>
      have hi : i ∉ insiders := fun him => hs (Multiset.mem_map.mpr ⟨i, him, rfl⟩)
      rw [hDemandCount, nominalStock_count_inl, hOnly i hi, add_zero]
    | inr u =>
      rw [hDemandInr, nominalStock_count_inr]
  have hLedger : Ledger stock offers 0 postPlan :=
    (ledger_iff stock offers 0 postPlan).mpr ⟨hDeliv0.symm, hStockLe, hClosed⟩
  have hValid : IntegerValid stock offers 0 postPlan :=
    (ledger_iff_integerValid stock offers 0 postPlan).mp hLedger
  exact ⟨postPlan, hLedger, hValid, hDemandCount⟩

/-- **Cantillon `!`-Dilution Derived Directly From Any Valid CLL Moral Ledger:**
Couples `SubstructuralDeonticLinearLogicOfMoralDebt` (`ledger_iff_integerValid`,
`budget`) with `MonetaryStabilityInflationAndCantillonEffects` (`late_receiver_loss`,
`group_transfer`, `outsider_loss_iff`, `insider_net_gain`, `neutral_iff_pro_rata`):
Given ANY valid CLL plan `q : List (Entry ι Unit)` (`Ledger stock offers 0 q`) with
strictly positive excess nominal demand `0 < ∑ i, ((demand q).count (.inl i) - balance i)`
against bearer balances `balance` and fixed real redress stock `goods > 0`, define
the induced monetary issue `d` directly from `q`'s excess demand
`credit i := ((demand q).count (.inl i) - balance i : ℚ)` (with NO separate `OnlyTo`
hypothesis):
1. **Ledger-derived monotonicity and `d.OnlyTo insiders`:** The CLL integer `budget`
   law proves `balance i ≤ (demand q).count (.inl i)` for every bearer `i` (so
   `(E.inject d).balance i = ((demand q).count (.inl i) : ℚ)`), locks every outsider
   `i ∉ insiders` to `(demand q).count (.inl i) = balance i`, and thereby **derives**
   `d.OnlyTo insiders` purely from `Ledger stock offers 0 q`.
2. **Exact real Cantillon expropriation:** Feeding the ledger-derived `d.OnlyTo insiders`
   into `E.late_receiver_loss`, `E.outsider_loss_iff`, `E.group_transfer`, and
   `E.insider_net_gain` proves that every outsider `i ∉ insiders` loses exact real
   redress `E.purchasingPower i * (d.total / (E.supply + d.total))` (strictly positive
   iff `0 < balance i`) while insiders' aggregate real gain equals outsiders' exact
   aggregate real loss.
3. **Unique cure equivalence:** Against fixed goods `goods`, real redress neutrality
   holds across all bearers if and only if issuance is strictly pro rata. -/
theorem exponential_insider_minting_expropriates_linear_real_redress
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (balance : ι → ℕ) (hBalPos : 0 < ∑ i : ι, balance i)
    (insiders : Finset ι)
    (q : List (Entry ι Unit))
    (hLedger : Ledger (nominalStock balance) (insiders.val.map Sum.inl) 0 q)
    (hExcessPos : 0 < ∑ i : ι, ((demand q).count (.inl i) - balance i))
    (goods : ℚ) (hGoodsPos : 0 < goods) :
    let E : Economy ι ℚ :=
      { balance := fun i => (balance i : ℚ)
        goods := goods
        balance_nonneg := fun i _ => Nat.cast_nonneg (balance i)
        money_pos := by exact_mod_cast hBalPos
        goods_pos := hGoodsPos }
    let d : Issue ι ℚ :=
      { credit := fun i => (((demand q).count (.inl i) - balance i : ℕ) : ℚ)
        credit_nonneg := fun i _ => Nat.cast_nonneg _
        total_pos := by exact_mod_cast hExcessPos }
    -- 1. Ledger-derived balance preservation, outsider lock, and d.OnlyTo insiders
    (∀ i : ι, balance i ≤ (demand q).count (.inl i) ∧
      (E.inject d).balance i = ((demand q).count (.inl i) : ℚ)) ∧
    (∀ i ∉ insiders, (demand q).count (.inl i) = balance i) ∧
    d.OnlyTo insiders ∧
    -- 2. Exact real Cantillon expropriation driven by the ledger-derived d.OnlyTo insiders
    (∀ i ∉ insiders,
      (E.inject d).balance i = E.balance i ∧
      E.purchasingPower i - (E.inject d).purchasingPower i =
        E.purchasingPower i * (d.total / (E.supply + d.total)) ∧
      ((E.inject d).purchasingPower i < E.purchasingPower i ↔ 0 < balance i)) ∧
    (∑ i ∈ insiders, ((E.inject d).purchasingPower i - E.purchasingPower i)) =
      ∑ i ∈ insidersᶜ, (E.purchasingPower i - (E.inject d).purchasingPower i) ∧
    ((∃ i ∉ insiders, 0 < balance i) →
      0 < ∑ i ∈ insiders, ((E.inject d).purchasingPower i - E.purchasingPower i)) ∧
    -- 3. Exact neutrality cure equivalence
    (∀ d' : Issue ι ℚ,
      (∀ i, (E.inject d').purchasingPower i = E.purchasingPower i) ↔
        ∀ i, d'.credit i = d'.total * E.balance i / E.supply) := by
  intro E d
  let stock := nominalStock balance
  let offers : Multiset (Source ι Unit) := insiders.val.map Sum.inl
  have hValid : IntegerValid stock offers 0 q :=
    (ledger_iff_integerValid stock offers 0 q).mp hLedger
  have hWeightCount : ∀ (i : ι) (M : Multiset (Source ι Unit)),
      weight (fun s => if s = (Sum.inl i : Source ι Unit) then (1 : ℤ) else 0) M =
        (M.count (.inl i) : ℤ) := by
    intro i M
    induction M using Multiset.induction_on with
    | empty => simp [weight]
    | cons a s ih =>
      unfold weight at ih ⊢
      by_cases ha : a = .inl i
      · subst ha; simp [ih, add_comm]
      · have hne : (Sum.inl i : Source ι Unit) ≠ a := Ne.symm ha
        simp [ha, hne, ih]
  have hNeedIssue : ∀ s : Source ι Unit,
      DDF.FrontierDiscovery.SubstructuralDeonticLinearLogicOfMoralDebt.need
        (DDF.FrontierDiscovery.SubstructuralDeonticLinearLogicOfMoralDebt.issue s) = s := by
    intro s; cases s <;> rfl
  -- Derive balance i <= (demand q).count (.inl i) for EVERY bearer from CLL budget with wNeg <= 0
  have hBalLe : ∀ i : ι, balance i ≤ (demand q).count (.inl i) := by
    intro i
    let wPos : Entry ι Unit → ℤ := fun e =>
      if DDF.FrontierDiscovery.SubstructuralDeonticLinearLogicOfMoralDebt.need e = .inl i then 1 else 0
    let wNeg : Entry ι Unit → ℤ := fun e => -wPos e
    have hBNeg := budget hValid wNeg (fun s _ => by
      dsimp only [wNeg, wPos]; split_ifs <;> omega)
    have hPosPlan : weight wPos q = ((demand q).count (.inl i) : ℤ) := by
      simpa only [weight, demand, Multiset.map_map, Function.comp_def, wPos] using
        hWeightCount i (demand q)
    have hPosStock : weight (fun s => wPos
        (DDF.FrontierDiscovery.SubstructuralDeonticLinearLogicOfMoralDebt.issue s)) stock =
        (stock.count (.inl i) : ℤ) := by
      simpa only [wPos, hNeedIssue] using hWeightCount i stock
    have hNegPlan : weight wNeg q = -((demand q).count (.inl i) : ℤ) := by
      have hneg : ∀ (M : Multiset (Entry ι Unit)), weight wNeg M = -weight wPos M := by
        intro M
        induction M using Multiset.induction_on with
        | empty => simp [weight]
        | cons a s ih => unfold weight at ih ⊢; simp [wNeg, ih]; ring
      rw [hneg, hPosPlan]
    have hNegStock : weight (fun s => wNeg
        (DDF.FrontierDiscovery.SubstructuralDeonticLinearLogicOfMoralDebt.issue s)) stock =
        -(stock.count (.inl i) : ℤ) := by
      have hneg : ∀ (M : Multiset (Source ι Unit)),
          weight (fun s => wNeg (DDF.FrontierDiscovery.SubstructuralDeonticLinearLogicOfMoralDebt.issue s)) M =
          -weight (fun s => wPos (DDF.FrontierDiscovery.SubstructuralDeonticLinearLogicOfMoralDebt.issue s)) M := by
        intro M
        induction M using Multiset.induction_on with
        | empty => simp [weight]
        | cons a s ih => unfold weight at ih ⊢; simp [wNeg, ih]; ring
      rw [hneg, hPosStock]
    simp only [weight, Multiset.map_zero, Multiset.sum_zero, add_zero] at hBNeg
    change weight wNeg q ≤ weight (fun s => wNeg
      (DDF.FrontierDiscovery.SubstructuralDeonticLinearLogicOfMoralDebt.issue s)) stock at hBNeg
    rw [hNegPlan, hNegStock, nominalStock_count_inl] at hBNeg
    omega
  -- Derive outsider lock directly from CLL budget with wPos (admissible on offers because i ∉ insiders)
  have hOutLock : ∀ i ∉ insiders, (demand q).count (.inl i) = balance i := by
    intro i hi
    have hNotOffer : (Sum.inl i : Source ι Unit) ∉ offers := by
      intro hmem
      obtain ⟨j, hj, heq⟩ := Multiset.mem_map.mp hmem
      exact hi ((Sum.inl.inj heq) ▸ hj)
    let wPos : Entry ι Unit → ℤ := fun e =>
      if DDF.FrontierDiscovery.SubstructuralDeonticLinearLogicOfMoralDebt.need e = .inl i then 1 else 0
    have hBPos := budget hValid wPos (fun s hs => by
      have hne : s ≠ .inl i := fun eq => hNotOffer (eq ▸ hs)
      cases s with
      | inl j =>
        have hji : j ≠ i := fun eq => hne (congrArg Sum.inl eq)
        simp [wPos, DDF.FrontierDiscovery.SubstructuralDeonticLinearLogicOfMoralDebt.issue,
          DDF.FrontierDiscovery.SubstructuralDeonticLinearLogicOfMoralDebt.need, hji]
      | inr u =>
        simp [wPos, DDF.FrontierDiscovery.SubstructuralDeonticLinearLogicOfMoralDebt.issue,
          DDF.FrontierDiscovery.SubstructuralDeonticLinearLogicOfMoralDebt.need])
    have hPosPlan : weight wPos q = ((demand q).count (.inl i) : ℤ) := by
      simpa only [weight, demand, Multiset.map_map, Function.comp_def, wPos] using
        hWeightCount i (demand q)
    have hPosStock : weight (fun s => wPos
        (DDF.FrontierDiscovery.SubstructuralDeonticLinearLogicOfMoralDebt.issue s)) stock =
        (stock.count (.inl i) : ℤ) := by
      simpa only [wPos, hNeedIssue] using hWeightCount i stock
    simp only [weight, Multiset.map_zero, Multiset.sum_zero, add_zero] at hBPos
    change weight wPos q ≤ weight (fun s => wPos
      (DDF.FrontierDiscovery.SubstructuralDeonticLinearLogicOfMoralDebt.issue s)) stock at hBPos
    rw [hPosPlan, hPosStock, nominalStock_count_inl] at hBPos
    have hge := hBalLe i
    omega
  -- Derive d.OnlyTo insiders directly from hOutLock (ledger budget proof)
  have hdOnly : d.OnlyTo insiders := fun i hi => by
    change (((demand q).count (.inl i) - balance i : ℕ) : ℚ) = 0
    rw [hOutLock i hi, Nat.sub_self, Nat.cast_zero]
  have hPostBal : ∀ i : ι, balance i ≤ (demand q).count (.inl i) ∧
      (E.inject d).balance i = ((demand q).count (.inl i) : ℚ) := fun i => by
    refine ⟨hBalLe i, ?_⟩
    change (balance i : ℚ) + (((demand q).count (.inl i) - balance i : ℕ) : ℚ) = _
    rw [← Nat.cast_add, Nat.add_sub_of_le (hBalLe i)]
  -- Cantillon real expropriation driven directly by ledger-derived hdOnly
  have hOutsiders : ∀ i ∉ insiders,
      (E.inject d).balance i = E.balance i ∧
      E.purchasingPower i - (E.inject d).purchasingPower i =
        E.purchasingPower i * (d.total / (E.supply + d.total)) ∧
      ((E.inject d).purchasingPower i < E.purchasingPower i ↔ 0 < balance i) := by
    intro i hi
    have hci : d.credit i = 0 := hdOnly i hi
    refine ⟨by simp [Economy.inject, hci], E.late_receiver_loss d i hci, ?_⟩
    rw [E.outsider_loss_iff d hdOnly hi]
    dsimp only [E]
    exact Nat.cast_pos
  have hTransfer := E.group_transfer d insiders
  have hInsiderGain : (∃ i ∉ insiders, 0 < balance i) →
      0 < ∑ i ∈ insiders, ((E.inject d).purchasingPower i - E.purchasingPower i) := by
    rintro ⟨i, hi, hpos⟩
    exact E.insider_net_gain d hdOnly ⟨i, hi, by dsimp only [E]; exact Nat.cast_pos.mpr hpos⟩
  have hNeutral : ∀ d' : Issue ι ℚ,
      (∀ i, (E.inject d').purchasingPower i = E.purchasingPower i) ↔
        ∀ i, d'.credit i = d'.total * E.balance i / E.supply := fun d' =>
    E.neutral_iff_pro_rata d'
  exact ⟨hPostBal, hOutLock, hdOnly, hOutsiders, hTransfer, hInsiderGain, hNeutral⟩

/-- Constructive 3-bearer witness of Cantillon `!`-dilution on a linear moral
ledger: initial balances `(4, 4, 2)` against `10` goods; insider `{0}` mints `10`
nominal tokens via `!`-offers so `(demand postPlan).count (.inl 0) = 14`. Outsiders
`1` and `2` retain exact nominal balances `4` and `2` yet lose `2` and `1` real goods
respectively (`+3` transferred to insider `0`). -/
theorem cantillon_linear_redress_witness :
    let balance : Fin 3 → ℕ := fun i => match i with | ⟨0, _⟩ => 4 | ⟨1, _⟩ => 4 | ⟨2, _⟩ => 2
    let mint : Fin 3 → ℕ := fun i => match i with | ⟨0, _⟩ => 10 | ⟨1, _⟩ => 0 | ⟨2, _⟩ => 0
    let E : Economy (Fin 3) ℚ :=
      { balance := fun i => (balance i : ℚ)
        goods := 10
        balance_nonneg := fun i _ => Nat.cast_nonneg _
        money_pos := by norm_num [balance, Fin.sum_univ_three]
        goods_pos := by norm_num }
    let d : Issue (Fin 3) ℚ :=
      { credit := fun i => (mint i : ℚ)
        credit_nonneg := fun i _ => Nat.cast_nonneg _
        total_pos := by norm_num [mint, Fin.sum_univ_three] }
    (∃ postPlan : List (Entry (Fin 3) Unit),
      Ledger (nominalStock balance) (({0} : Finset (Fin 3)).val.map Sum.inl) 0 postPlan ∧
      (demand postPlan).count (.inl 0) = 14 ∧
      (demand postPlan).count (.inl 1) = 4 ∧
      (demand postPlan).count (.inl 2) = 2) ∧
    (E.inject d).balance 1 = E.balance 1 ∧
    (E.inject d).balance 2 = E.balance 2 ∧
    E.purchasingPower 1 - (E.inject d).purchasingPower 1 = 2 ∧
    E.purchasingPower 2 - (E.inject d).purchasingPower 2 = 1 ∧
    (E.inject d).purchasingPower 0 - E.purchasingPower 0 = 3 := by
  intro balance mint E d
  obtain ⟨postPlan, hLed, _, hCount⟩ := insider_minting_plan_exists
    balance ({0} : Finset (Fin 3)) mint (fun i hi => by fin_cases i <;> simp_all [mint])
  have hExEq : ∀ i : Fin 3, (demand postPlan).count (.inl i) - balance i = mint i := fun i => by
    rw [hCount i, Nat.add_sub_cancel_left]
  have hExPos : 0 < ∑ i : Fin 3, ((demand postPlan).count (.inl i) - balance i) := by
    simp_rw [hExEq]
    simp [mint, Fin.sum_univ_three]
  have hMain := exponential_insider_minting_expropriates_linear_real_redress
    balance (by simp [balance, Fin.sum_univ_three]) ({0} : Finset (Fin 3))
    postPlan hLed hExPos 10 (by norm_num)
  have h1Not : (1 : Fin 3) ∉ ({0} : Finset (Fin 3)) := by decide
  have h2Not : (2 : Fin 3) ∉ ({0} : Finset (Fin 3)) := by decide
  have h0Count : (demand postPlan).count (.inl 0) = 14 := by
    rw [hCount 0]; norm_num [balance, mint]
  have h1Count : (demand postPlan).count (.inl 1) = 4 := by
    rw [hMain.2.1 1 h1Not]
  have h2Count : (demand postPlan).count (.inl 2) = 2 := by
    rw [hMain.2.1 2 h2Not]
  have hdEq : (⟨fun i => (((demand postPlan).count (.inl i) - balance i : ℕ) : ℚ),
      fun i _ => Nat.cast_nonneg _, by exact_mod_cast hExPos⟩ : Issue (Fin 3) ℚ) = d := by
    dsimp only [d]
    congr 1
    funext i
    simp [hExEq i]
  refine ⟨⟨postPlan, hLed, h0Count, h1Count, h2Count⟩, ?_, ?_, ?_, ?_, ?_⟩
  · have h := (hMain.2.2.2.1 1 h1Not).1
    simpa only [hdEq] using h
  · have h := (hMain.2.2.2.1 2 h2Not).1
    simpa only [hdEq] using h
  · have h := (hMain.2.2.2.1 1 h1Not).2.1
    rw [hdEq] at h
    rw [h]
    norm_num [Economy.purchasingPower, Economy.priceLevel, Economy.supply, Issue.total,
      E, d, balance, mint, Fin.sum_univ_three]
  · have h := (hMain.2.2.2.1 2 h2Not).2.1
    rw [hdEq] at h
    rw [h]
    norm_num [Economy.purchasingPower, Economy.priceLevel, Economy.supply, Issue.total,
      E, d, balance, mint, Fin.sum_univ_three]
  · norm_num [Economy.purchasingPower, Economy.priceLevel, Economy.supply, Economy.inject,
      E, d, balance, mint, Fin.sum_univ_three]

end CantillonLinearLogicDilution

/-! ## Section 5: Six Pruned Transfers (`XFER.W10SBC.*`), Monomorphic Master, Witnesses, and Kernel Audit -/

/-- Six verified `ConstraintTransfer` entries prefixed `"XFER.W10SBC."`, spanning
all four `TransferKind` modes (`.shapes`, `.forbids`, `.leavesOpen`, `.prices`),
each coupling a genuinely load-bearing upstream `DDF.*` theorem into the live pruned
proof body of its exact target consequence. -/
def wave10SheafBraessBorelSpeedLimitTransfers : List ConstraintTransfer :=
  [ { bridgeId := "XFER.W10SBC.SHEAF"
      sourceNode := .r4_regulatoryTarget
      targetNode := .r8_moralObligation
      sourceLawName := (``DDF.UnifiedReality.CombinatoricsAndGraphs.RamanujanHalfCutExpanderRoutingAndHallLenses.crossing_minor).toString
      targetConsequenceName := (``three_domain_sheaf_obstruction_unification).toString
      kind := .shapes
      eliminates := ["Global consistent rational sections or integer preimages across non-laminar stemma crossing triples, and global sections across inconsistent discursive majorities or center-shifted discourse encodings"]
      pricesOrShapes := "The det = -2 crossing minor drives both rational collapse (H0 = 0, finrank H1 = 1) and an integral parity obstruction, alongside cellular sheaf encodings of List-Pettit cyclic majorities and center-shifted discourse graphs."
      leavesOpen := "Aligned laminar tree sheaves and relation-preserving interpretations fixing the grounding center."
      regime := "Finite 1-dimensional cellular sheaves over Q and Z coupled to stemma, ballot, and relational encodings." }
  , { bridgeId := "XFER.W10SBC.BRAESS"
      sourceNode := .r2_causalRole
      targetNode := .r4_regulatoryTarget
      sourceLawName := (``DDF.FrontierDiscovery.GridPhaseSynchronizationAndFaultCurrent.network_fault_dissipation_decomposition).toString
      targetConsequenceName := (``nonzero_injection_equilibrium_forces_positive_dissipation).toString
      kind := .forbids
      eliminates := ["Dissipation-free steady AC power transfer on any symmetric nonnegative coupling network carrying nonzero nodal active-power injection"]
      pricesOrShapes := "Active power injection decomposes identically into bus mismatch plus inter-node dissipation, forcing strictly positive inter-node dissipation on every nonzero-injection AC equilibrium (including small-conductance Braess equilibria before link addition destroys equilibrium at C >= 1)."
      leavesOpen := "Zero-injection fully phase-aligned states where every nodal injection vanishes."
      regime := "Finite symmetric nonnegative AC/Kuramoto oscillator networks with balanced nodal injections." }
  , { bridgeId := "XFER.W10SBC.BORELWALL"
      sourceNode := .r9_ultimateTelos
      targetNode := .r8_moralObligation
      sourceLawName := (``DDF.FrontierDiscovery.AuditedCascadeInfiniteScheduleZeroOneLaw.audited_cascade_consistent_iff_infinite_schedule).toString
      targetConsequenceName := (``borel_cantelli_revelation_vs_lawfulness_wall).toString
      kind := .forbids
      eliminates := ["Any independent randomized physical-rule-suspension schedule simultaneously achieving a positive lawful-order likelihood floor and almost-sure cascade recovery"]
      pricesOrShapes := "First and Second Borel-Cantelli split summable intervention rates (positive lawful floor plus frozen herd) sharply from non-summable rates (almost-sure recovery plus likelihood collapse to 0)."
      leavesOpen := "Correlated non-independent schedules or positive-reserve mixtures bounding hiddenness."
      regime := "Independent Bernoulli schedule law paired with an unbounded PainPanel and binary information cascade." }
  , { bridgeId := "XFER.W10SBC.ARCHIVEWAIT"
      sourceNode := .r1_disposition
      targetNode := .r8_moralObligation
      sourceLawName := (``DDF.FrontierDiscovery.VanishingRateMiracleSummabilityDichotomy.divergent_sum_collapses_to_zero).toString
      targetConsequenceName := (``fading_archive_critical_survival_dichotomy).toString
      kind := .leavesOpen
      eliminates := ["Finite expected first-hit waiting time under scheduleLaw at the critical 1 / (2t) fading rate, or preserving a positive lawful-order likelihood floor under it"]
      pricesOrShapes := "No-hit survival equals centralBinom n / 4^n <= 1 / sqrt(n + 1), yielding Pr(firstHitTime < top) = 1 together with E[firstHitTime] = top and PainPanel likelihood collapse to 0."
      leavesOpen := "Arbitrarily long finite waiting horizons before first recovery under guaranteed eventual hitting."
      regime := "Critical inverse-time archive rate delta(k) = 1 / (2 * (k + 1)) on scheduleLaw and PainPanel." }
  , { bridgeId := "XFER.W10SBC.SPEEDLIMIT"
      sourceNode := .informationalQuantumSubstrate
      targetNode := .r8_moralObligation
      sourceLawName := (``DDF.FrontierDiscovery.ObservedCurrentTURAndRedundantResetHeat.full_current_optimum).toString
      targetConsequenceName := (``discrete_wasserstein_thermodynamic_speed_limit).toString
      kind := .prices
      eliminates := ["Zero-dissipation or arbitrarily fast finite-activity Wasserstein-1 transport across distinct distributions over sparse-support Markov jump chains"]
      pricesOrShapes := "Every N-step sparse-support Markov displacement W1 with max supported jump length L and activity bound a_max * tau satisfies 2 * W1^2 <= L^2 * A_total * S_total and S_total >= 2 * W1^2 / (L^2 * a_max * tau)."
      leavesOpen := "Extending horizon tau, raising allowable dynamical activity a_max, or reducing transport displacement W1."
      regime := "Finite metric sparse-support Markov jump chains coupled to Kantorovich-Rubinstein duality." }
  , { bridgeId := "XFER.W10SBC.CANTILLON"
      sourceNode := .r8_moralObligation
      targetNode := .r7_consciousWelfare
      sourceLawName := (``DDF.Economics.MonetaryStabilityInflationAndCantillonEffects.Economy.late_receiver_loss).toString
      targetConsequenceName := (``exponential_insider_minting_expropriates_linear_real_redress).toString
      kind := .prices
      eliminates := ["Treating unchanged nominal linear-logic token balances as immune to real expropriation when insiders hold exponential minting rights"]
      pricesOrShapes := "For any valid CLL insider !-minting plan, CLL budget laws derive d.OnlyTo insiders and lock outsider nominal counts while confiscating exact real share d.total / (E.supply + d.total) from every positive-balance outsider, cured iff issuance is pro rata."
      leavesOpen := "Proportional issuance or real-stock expansion matching newly minted face value."
      regime := "Conserved linear moral debt ledger clearing against a fixed finite physical redress stock." } ]

/-- Metadata verification of `wave10SheafBraessBorelSpeedLimitTransfers`:
unique bridge IDs, exact length `6`, `"XFER.W10SBC."` prefix, and full 4-mode
`TransferKind` coverage. -/
theorem wave10SheafBraessBorelSpeedLimitTransfers_verified :
    (wave10SheafBraessBorelSpeedLimitTransfers.map ConstraintTransfer.bridgeId).Nodup ∧
    wave10SheafBraessBorelSpeedLimitTransfers.length = 6 ∧
    wave10SheafBraessBorelSpeedLimitTransfers.map ConstraintTransfer.bridgeId =
      ["SHEAF", "BRAESS", "BORELWALL", "ARCHIVEWAIT", "SPEEDLIMIT", "CANTILLON"].map
        ("XFER.W10SBC." ++ ·) ∧
    ∀ k : TransferKind,
      (wave10SheafBraessBorelSpeedLimitTransfers.map ConstraintTransfer.kind).contains k := by
  refine ⟨by decide, rfl, rfl, ?_⟩
  intro k
  cases k <;> decide

/-- Monomorphic (`levelParams = []`) result bundle for Sheaf Cohomology, AC Braess,
Borel-Cantelli, Optimal-Transport Speed Limit, and Cantillon Dilution. -/
structure Wave10SheafBraessBorelSpeedLimitResults : Prop where
  sheafRankNullityHodge : type_of% (@CellularSheaf.sheaf_rank_nullity_and_harmonic_ker)
  threeDomainSheafUnification : type_of% (@three_domain_sheaf_obstruction_unification)
  scalarExpanderMono : type_of% (@adding_edge_monotone_spectralGap)
  braessSpectralBoost : type_of% (@braess_graphs_spectralGap_strict_increase)
  braessWeightedSpectralGap : type_of% (@braess_weighted_spectralGap_exact)
  braessWeightedSpectralMono : type_of% (@braess_weighted_spectralGap_monotone)
  nonzeroInjectionPositiveDissipation :
    type_of% (@nonzero_injection_equilibrium_forces_positive_dissipation.{0})
  acGridBraessParadox : type_of% (@ac_grid_braess_paradox_link_addition_destroys_equilibrium)
  borelCantelliDichotomy : type_of% (@scheduleLaw_borel_cantelli_dichotomy)
  borelCantelliWall : type_of% (@borel_cantelli_revelation_vs_lawfulness_wall.{0, 0})
  firstHitTailSum : type_of% (@scheduleLaw_firstHitTime_tail_sum)
  fadingArchiveDichotomy : type_of% (@fading_archive_critical_survival_dichotomy.{0, 0})
  coinPanelStepRatio : type_of% (@coinPainPanel_stepRatio_eq)
  discreteOTSpeedLimit : type_of% (@discrete_wasserstein_thermodynamic_speed_limit)
  rushingCollapsesConsent : type_of% (@rushing_redress_past_speed_limit_collapses_household_consent)
  householdSpeedWitness : type_of% (@household_speed_limit_collapse_witness)
  aumannSpeedCoupling : type_of% (@aumann_belief_gap_speed_limit_coupling)
  aumannProperComponentWitness : type_of% (@aumann_proper_component_speed_limit_witness)
  bearerPreservingEntropyFloor : type_of% (@bearer_preserving_redress_entropy_floor)
  swappedBearerEntropyFloor : type_of% (@swapped_bearer_preserving_entropy_floor)
  cantillonPlanExists : type_of% (@insider_minting_plan_exists.{0})
  cantillonLinearDilution : type_of% (@exponential_insider_minting_expropriates_linear_real_redress.{0})
  cantillonWitness : type_of% (@cantillon_linear_redress_witness)
  transfersVerified : type_of% (@wave10SheafBraessBorelSpeedLimitTransfers_verified)

/-- Universe-monomorphic master theorem (`levelParams = []`) for this convergence frontier. -/
theorem wave10_sheaf_braess_borel_cantelli_and_speed_limit_master :
    Wave10SheafBraessBorelSpeedLimitResults where
  sheafRankNullityHodge := @CellularSheaf.sheaf_rank_nullity_and_harmonic_ker
  threeDomainSheafUnification := @three_domain_sheaf_obstruction_unification
  scalarExpanderMono := @adding_edge_monotone_spectralGap
  braessSpectralBoost := @braess_graphs_spectralGap_strict_increase
  braessWeightedSpectralGap := @braess_weighted_spectralGap_exact
  braessWeightedSpectralMono := @braess_weighted_spectralGap_monotone
  nonzeroInjectionPositiveDissipation := @nonzero_injection_equilibrium_forces_positive_dissipation.{0}
  acGridBraessParadox := @ac_grid_braess_paradox_link_addition_destroys_equilibrium
  borelCantelliDichotomy := @scheduleLaw_borel_cantelli_dichotomy
  borelCantelliWall := @borel_cantelli_revelation_vs_lawfulness_wall.{0, 0}
  firstHitTailSum := @scheduleLaw_firstHitTime_tail_sum
  fadingArchiveDichotomy := @fading_archive_critical_survival_dichotomy.{0, 0}
  coinPanelStepRatio := @coinPainPanel_stepRatio_eq
  discreteOTSpeedLimit := @discrete_wasserstein_thermodynamic_speed_limit
  rushingCollapsesConsent := @rushing_redress_past_speed_limit_collapses_household_consent
  householdSpeedWitness := @household_speed_limit_collapse_witness
  aumannSpeedCoupling := @aumann_belief_gap_speed_limit_coupling
  aumannProperComponentWitness := @aumann_proper_component_speed_limit_witness
  bearerPreservingEntropyFloor := @bearer_preserving_redress_entropy_floor
  swappedBearerEntropyFloor := @swapped_bearer_preserving_entropy_floor
  cantillonPlanExists := @insider_minting_plan_exists.{0}
  cantillonLinearDilution := @exponential_insider_minting_expropriates_linear_real_redress.{0}
  cantillonWitness := @cantillon_linear_redress_witness
  transfersVerified := @wave10SheafBraessBorelSpeedLimitTransfers_verified

-- Constructive non-vacuity witnesses
#ddf_witness CellularSheaf.sheaf_rank_nullity_and_harmonic_ker :
    (Module.finrank ℚ stemmaCrossingSheaf.H0 : ℤ) -
      (Module.finrank ℚ stemmaCrossingSheaf.H1 : ℤ) = (3 : ℤ) - 4 ∧
    LinearMap.ker stemmaCrossingSheaf.laplacian = stemmaCrossingSheaf.H0 := by
  have h := stemmaCrossingSheaf.sheaf_rank_nullity_and_harmonic_ker
  exact ⟨by simpa only [Fintype.card_fin, Nat.cast_ofNat] using h.2.1, h.2.2.1⟩

#ddf_witness discrete_wasserstein_thermodynamic_speed_limit :
    ∃ (p : Fin 2 → Probability (Fin 2)) (steps : Fin 1 → JumpStepLaw (Fin 2)),
      (steps 0).sourceProb = p 0 ∧
      (steps 0).targetProb = p 1 ∧
      @wasserstein1 (Fin 2) _
        (DDF.FrontierDiscovery.OptimalTransportKantorovichWassersteinDuality.lineMetric 2)
        (p 0) (p 1) = 3 / 8 ∧
      2 * (@wasserstein1 (Fin 2) _
        (DDF.FrontierDiscovery.OptimalTransportKantorovichWassersteinDuality.lineMetric 2)
        (p 0) (p 1)) ^ 2 ≤ (steps 0).activity * (steps 0).entropyProd := by
  let _ : MetricSpace (Fin 2) :=
    DDF.FrontierDiscovery.OptimalTransportKantorovichWassersteinDuality.lineMetric 2
  let mQ : Fin 2 × Fin 2 → ℝ := fun z =>
    if z = (0, 0) then 1 / 4
    else if z = (0, 1) then 1 / 2
    else if z = (1, 0) then 1 / 8
    else 1 / 8
  let Q : PathLaw {z : Fin 2 × Fin 2 // z ∈ (Finset.univ : Finset (Fin 2 × Fin 2))} :=
    { reverse :=
        { toFun := fun z => ⟨z.1.swap, Finset.mem_univ _⟩
          invFun := fun z => ⟨z.1.swap, Finset.mem_univ _⟩
          left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
          right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl }
      involutive := fun ⟨⟨_, _⟩, _⟩ => rfl
      mass := fun z => mQ z.1
      positive := fun ⟨⟨i, j⟩, _⟩ => by fin_cases i <;> fin_cases j <;> simp [mQ]
      normalized := by
        rw [Finset.sum_coe_sort (Finset.univ : Finset (Fin 2 × Fin 2)) mQ,
          Fintype.sum_prod_type]
        simp [Fin.sum_univ_two, mQ]
        norm_num }
  let J : JumpStepLaw (Fin 2) := ⟨Finset.univ, fun _ _ => Finset.mem_univ _, Q, fun _ => rfl⟩
  let p : Fin 2 → Probability (Fin 2) := fun k => if k = 0 then J.sourceProb else J.targetProb
  let steps : Fin 1 → JumpStepLaw (Fin 2) := fun _ => J
  have hdist : ∀ k : Fin 1, ∀ z ∈ (steps k).support, dist z.1 z.2 ≤ (1 : ℝ) := by
    intro _ ⟨i, j⟩ _
    fin_cases i <;> fin_cases j <;>
      simp [DDF.FrontierDiscovery.OptimalTransportKantorovichWassersteinDuality.line_dist]
  have hAct : ∑ k : Fin 1, (steps k).activity ≤ 1 * 1 := by
    simp [steps, JumpStepLaw.activity, JumpStepLaw.mass, J, Q, mQ,
      Fin.sum_univ_two]
    norm_num
  have hSp := (discrete_wasserstein_thermodynamic_speed_limit p steps
    (fun k => by fin_cases k; rfl) (fun k => by fin_cases k; rfl)
    zero_lt_one hdist zero_lt_one zero_lt_one hAct).2.1
  have hp0_0 : (p 0).mass 0 = 3 / 4 := by
    simp [p, JumpStepLaw.sourceProb, JumpStepLaw.mass, J, Q, mQ, Fin.sum_univ_two]; norm_num
  have hp0_1 : (p 0).mass 1 = 1 / 4 := by
    simp [p, JumpStepLaw.sourceProb, JumpStepLaw.mass, J, Q, mQ, Fin.sum_univ_two]; norm_num
  have hp1_0 : (p 1).mass 0 = 3 / 8 := by
    simp [p, JumpStepLaw.targetProb, JumpStepLaw.mass, J, Q, mQ, Fin.sum_univ_two]; norm_num
  have hp1_1 : (p 1).mass 1 = 5 / 8 := by
    simp [p, JumpStepLaw.targetProb, JumpStepLaw.mass, J, Q, mQ, Fin.sum_univ_two]; norm_num
  have hW1 : wasserstein1 (p 0) (p 1) = 3 / 8 := by
    apply le_antisymm
    · obtain ⟨ψ, hψ, hdual⟩ := kantorovich_rubinstein_strong_duality (p 0) (p 1)
      rw [← hdual]
      unfold dualValue
      rw [Fin.sum_univ_two, hp0_0, hp0_1, hp1_0, hp1_1]
      have hlip : |ψ 0 - ψ 1| ≤ 1 := by
        simpa [DDF.FrontierDiscovery.OptimalTransportKantorovichWassersteinDuality.line_dist] using hψ 0 1
      linarith [(le_abs_self _).trans hlip]
    · let φ : Fin 2 → ℝ := fun i => if i = 0 then 1 else 0
      have hφ : IsOneLipschitz φ := fun i j => by
        fin_cases i <;> fin_cases j <;>
          simp [φ, DDF.FrontierDiscovery.OptimalTransportKantorovichWassersteinDuality.line_dist]
      have hge := (wasserstein1_isGreatest_dual (p 0) (p 1)).2 ⟨φ, hφ, rfl⟩
      have hval : dualValue (p 0) (p 1) φ = 3 / 8 := by
        unfold dualValue
        rw [Fin.sum_univ_two, hp0_0, hp0_1, hp1_0, hp1_1]
        norm_num [φ]
      linarith
  refine ⟨p, steps, rfl, rfl, hW1, ?_⟩
  have hlast : Fin.last 1 = (1 : Fin 2) := rfl
  rw [hlast] at hSp
  simpa only [Fin.sum_univ_one, one_pow, one_mul] using hSp

#ddf_witness wave10_sheaf_braess_borel_cantelli_and_speed_limit_master :
    Module.finrank ℚ stemmaCrossingSheaf.H1 = 1 ∧
    weightedSpectralGap (braessShortcutK 0) < weightedSpectralGap (braessShortcutK (1 / 40)) ∧
    scheduleLaw fadingArchiveRate fadingArchiveRate_bounds {ω | firstHitTime ω < ⊤} = 1 ∧
    (∫⁻ ω, firstHitTime ω ∂scheduleLaw fadingArchiveRate fadingArchiveRate_bounds) = ⊤ ∧
    (∃ (desGeo desArch bio : Measure (ℕ → Bool)),
      IsProbabilityMeasure desGeo ∧ IsProbabilityMeasure desArch ∧ IsProbabilityMeasure bio ∧
      (∀ n, 0 < bio.real (coinPainPanel.history n)) ∧
      (∀ n, 0 < desGeo.real (coinPainPanel.history n)) ∧
      (∀ n, 0 < desArch.real (coinPainPanel.history n)) ∧
      (∃ (hBio : ∀ n, 0 < bio.real (coinPainPanel.history n)),
        PositiveLawfulFloor coinPainPanel desGeo bio hBio ∧
        Tendsto (fun n => likelihoodRatio desArch bio (coinPainPanel.history n) (hBio n))
          atTop (𝓝 0))) ∧
    wave10SheafBraessBorelSpeedLimitTransfers.length = 6 := by
  have hM := wave10_sheaf_braess_borel_cantelli_and_speed_limit_master
  have hGeoPanel := hM.coinPanelStepRatio geoHalfRate geoHalfRate_bounds
  have hArchPanel := hM.coinPanelStepRatio fadingArchiveRate fadingArchiveRate_bounds
  let hBioB : ∀ _ : ℕ, (0 : ℝ) ≤ 1 / 2 ∧ (1 / 2 : ℝ) < 1 := fun _ => by norm_num
  let hDesGeoB : ∀ i : ℕ, 0 ≤ (1 - geoHalfRate i) / 2 ∧ (1 - geoHalfRate i) / 2 < 1 := fun i =>
    ⟨by linarith [(geoHalfRate_bounds i).2], by linarith [(geoHalfRate_bounds i).1]⟩
  let hDesArchB : ∀ i : ℕ, 0 ≤ (1 - fadingArchiveRate i) / 2 ∧ (1 - fadingArchiveRate i) / 2 < 1 := fun i =>
    ⟨by linarith [(fadingArchiveRate_bounds i).2], by linarith [(fadingArchiveRate_bounds i).1]⟩
  let bio := scheduleLaw (fun _ => (1 / 2 : ℝ)) hBioB
  let desGeo := scheduleLaw (fun i => (1 - geoHalfRate i) / 2) hDesGeoB
  let desArch := scheduleLaw (fun i => (1 - fadingArchiveRate i) / 2) hDesArchB
  let acc : Accuracy := ⟨3 / 4, by norm_num, by norm_num⟩
  have hGeoWall := hM.borelCantelliWall coinPainPanel desGeo bio geoHalfRate geoHalfRate_bounds
    hGeoPanel.1 (fun i _ => hGeoPanel.2.2 i) acc true
  have hGeoFloor : PositiveLawfulFloor coinPainPanel desGeo bio hGeoPanel.1 :=
    (hGeoWall.1 geoHalfRate_summable).1
  have hArchDich := hM.fadingArchiveDichotomy coinPainPanel desArch bio
    hArchPanel.1 (fun i _ => (hArchPanel.2.2 i).le)
  exact ⟨hM.threeDomainSheafUnification.1.2.2.2.2.2.1,
    hM.acGridBraessParadox.2.2.2.2.2.2 (1 / 40) (by norm_num),
    hArchDich.2.2.1,
    hArchDich.2.2.2.1,
    ⟨desGeo, desArch, bio, inferInstance, inferInstance, inferInstance,
      hGeoPanel.1, hGeoPanel.2.1, hArchPanel.2.1, ⟨hGeoPanel.1, hGeoFloor, hArchDich.2.2.2.2.2.2⟩⟩,
    hM.transfersVerified.2.1⟩

end

open DDF.Meta.KernelHygieneAndVacuityAudit in
#ddf_audit_frontier_module {
  label := "Sheaf Cohomology, AC Braess Paradox, Borel-Cantelli, and Speed Limit"
  master := some ``wave10_sheaf_braess_borel_cantelli_and_speed_limit_master
  requireMasterWitness := true
  auditNonVacuous := true
  checkAllLocalStructures := true
  checkStructureFieldsLive := [``CellularSheaf, ``JumpStepLaw]
  transfers := AuditTransfer.ofList wave10SheafBraessBorelSpeedLimitTransfers
  extraCouplings := [
    (``DDF.UnifiedReality.MetaphysicsAndTheology.FourPillarsAndSharedBudgetCoupling.shared_budget_squeeze_forces_care_and_consent_collapse,
      ``rushing_redress_past_speed_limit_collapses_household_consent)
  ]
  reachabilityMode := .directPruned
  bridgeIdPrefix := "XFER.W10SBC."
  requireImportedSources := true
  requireLocalTargets := true
  requireAllFourKinds := true
  expectedTransferCount := some 6
}

open Lean DDF.Meta.KernelHygieneAndVacuityAudit in
run_cmd do
  let env := (← getEnv).setExporting false
  let hhTgt := ``rushing_redress_past_speed_limit_collapses_household_consent
  let some (.thmInfo hhInfo) := env.find? hhTgt
    | throwError "Missing household collapse theorem {hhTgt}"
  unless (pruneDeadLetsAndElims env hhInfo.value).getUsedConstants.contains
      ``discrete_wasserstein_thermodynamic_speed_limit do
    throwError "Household collapse theorem {hhTgt} pruned proof body does not directly use discrete_wasserstein_thermodynamic_speed_limit"

end DDF.UnifiedReality.CombinatoricsAndGraphs.SheafCohomologyBraessBorelCantelliAndSpeedLimit
