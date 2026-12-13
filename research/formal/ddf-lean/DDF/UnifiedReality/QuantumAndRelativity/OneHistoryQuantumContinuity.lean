/- Discipline: Systems Theology | Elijah Faviel -/
import DDF.UnifiedReality.QuantumAndRelativity.QuantumRecordRegion
import DDF.UnifiedReality.QuantumAndRelativity.QuantumRecordAgreement
import DDF.UnifiedReality.QuantumAndRelativity.QuantumRecordNoise
import DDF.UnifiedReality.QuantumAndRelativity.QuantumHistorySelection
import DDF.UnifiedReality.QuantumAndRelativity.QuantumHistoryDynamics
import DDF.FrontierDiscovery.HallMarriageNonFungibleAllocationBoundary
import DDF.UnifiedReality.JusticeAndInstitutions.HallCoverInquiryAndMinimax
import DDF.UnifiedReality.MetaphysicsAndTheology.RelativityEternityIncarnationAndRivals
import DDF.Meta.KernelHygieneAndVacuityAudit
import Mathlib.Algebra.Group.Action.Prod

/-!
# One-History Quantum Continuity, Minimal Four-Port Realization, and Adaptive Access Frontier

This module consolidates the six
interdisciplinary mathematical bridges linking single-history quantum records, non-fungible
cross-time continuity, adaptive observation, equivariant public choice, relabeling networks,
partial readouts, and Born-law distortion costs, and resolves three open mathematical frontiers:

1. **Exact Four-Port Minimal Compression and Real-vs-Complex Separation (Part I):**
   Compresses the eight-port qubit realization of `DDF.UnifiedReality.QuantumAndRelativity.QuantumRecordRegion.Region` in half to an
   exact four-port real qubit device on `Bool × Bool` with four labeled Kraus rows of rank at most
   one (`rank ≤ 1`, one row per joint outcome `(f, g)`, using pure square-root algebra and zero
   trigonometric functions) via `OrthoBlock`. For the pure preparation `qubitState false`,
   reference `Z`, and real-row qubit devices with scalar residual `R = Unit`, proves that every
   device with at most three nonzero Kraus rows (and in particular at most three ports) saturates
   at least one of the two Cauchy-Schwarz inequalities, establishing `4` nonzero real rank-1 ports
   as the exact real minimum on every strict interior point of `Region`. Proves that any complex
   device with at most one port forces trivial disagreement `d = 0 ∨ d = 1`, establishing an exact
   `2`-port complex vs. `4`-port real minimality separation at the strict interior center
   `(1/2, 1/2, 1/2, 1/2)` for `qubitState false`, `Z`, and `R = Unit` (note that relaxing to the
   maximally mixed qubit or `R = Bool` permits `2` real ports at the center), while also proving
   that full four-outcome support unconditionally requires at least four ports for any complex
   device and residual Hilbert space.
2. **Cross-Time Continuity, Partial Survival, Dynamic Access, Public Choice, Relabeling Networks,
   and Partial Readouts (Part II, Bridges I through V):**
   Promotes the Hall-marriage continuity criterion, forced-link Hall-tight certification (under
   explicit feasibility), and the five-person panel, extending it to uncertain partial survival on
   a guaranteed-survivor cohort (`PartialAccount`, `partial_required_iff_surviving_tight`, and
   `partial_survival_dissolves_bottleneck` exposing both witnesses leaving person `0` unmatched).
   Resolves the raw-state vs. accessible-observation separation on a single concrete non-empty
   two-world carrier from `one_bearer_two_readouts` equipped with explicit channels on the
   same `M.life.stateAt` (query-1 disclosure, permanent hiding despite unreachable-past rule
   differences, and second-query disclosure), alongside a general `[Nonempty W]` channel separation
   lemma. Promotes masked equivariant public choice, unique credentials, two-coloring exchange
   networks with anchor extension and the forgetful triangle, and the exact partial-readout
   visibility frontier `0 ≤ v ≤ 1 - a + 2 * √(a - e) * √e`.
3. **History Rejection Cost, Sharpened Quantum-Noise Bounds, and Hall-Minimax Bridge (Part II,
   Bridge VI):**
   Promotes exact total-variation rejection floors, calibrated Born rejection costs, and hidden
   refinement criteria. Sharpens the linear `2 * (a + b)` imperfect-reader bound to the exact
   quantum quadratic bound `2 * e - e ^ 2` (strictly tighter whenever `e = a + b > 0`), the
   all-range pinch-invariant incoherent bound `min e (2 - e)` across `0 ≤ e ≤ 2` (strictly
   improving on `2 * e - e ^ 2` for `0 < e < 1` and `1 < e < 2`, coinciding at `e ∈ {0, 1, 2}`),
   and the coherent phase-arm ceiling `1 - (1 - a - b) ^ 2 / (1 - r)`. Couples Born-law rejection
   cost directly to `RepairArena` fiber deficiency and Sion minimax failure: zero worst-fiber
   deficiency forces zero Born distortion; strictly positive Born loss holds iff a Hall-deficient
   outcome carries strictly positive Born mass (with an explicit zero-loss witness at
   `worstFiberDeficiency = 1` on `|true⟩⟨true|`); and two distinct canonical positive-deficiency
   witnesses realize `1 / 2` minimal Born total-variation distortion (`slotEligibility` on balanced
   `qubitState false`) vs. `1 / 3` zero-query minimax randomized failure (`threeWorldRepairArena`).

## For Mathematical & Formal-Methods Researchers
This module resolves three sharp quantitative frontiers over quantum measurement
devices, non-fungible bipartite continuity, and adaptive interactive observation.
In Part I, `four_port_real_exact_realizability_iff` and
`four_real_rank1_ports_minimal_on_strict_interior` compress the 8-port realization
of `QuantumRecordRegion.Region` to an exact 4-port real rank-1 qubit construction
using purely algebraic square-root identities (`OrthoBlock`) and prove that `4`
real rank-1 ports are strictly minimal on every interior point (contrasting with
`2` complex ports at the center `(1/2, 1/2, 1/2, 1/2)`). In Part II, the six
bridges unify Hall-marriage cross-time continuity and partial survival
(`partial_required_iff_surviving_tight`), dynamic adaptive observation histories
(`histRun`) separating raw state from accessible disclosure, equivariant public
choice, relabeling networks, partial-readout visibility
(`0 ≤ v ≤ 1 - a + 2 * √(a - e) * √e`), sharpened quadratic and pinch-invariant
quantum noise bounds (`2 * e - e^2` and `min e (2 - e)`), and exact coupling
between Born-law total-variation rejection cost and Hall fiber deficiency
(`born_cost_vs_hall_minimax_bridge`).

## For Systems Theologians & Biblical Scholars
Within **systems theology**, this module
anchors the physics and epistemology of personal continuity inside one single
lawful quantum history rather than branching many-worlds fragmentation. It proves
mathematically that bearer identity across time is governed by strict non-fungible
matching (Hall continuity) rather than generic statistical interchangeability,
that what is hidden at a finite query horizon can be lawfully disclosed at a
later query without falsifying the underlying state, and that attempting to
reject coherent history outcomes carries exact, quantifiable Born-law distortion
costs.

### Scriptural Resonances
> Note: Scriptural references below identify structural and theological resonances
> with the formal invariants proved in this module; Lean verifies mathematical
> consequences of explicit axioms and does not derive biblical exegesis from ZFC.

- **Ecclesiastes 3:15** (*"God seeks what has been driven away"*): Resonates with
  single-history Hall-marriage continuity (`partial_required_iff_surviving_tight`),
  where concrete past bearers are tracked non-fungibly across transformations.
- **Malachi 3:16** (*"a book of remembrance was written before him"*): Resonates
  with coherent quantum record regions (`Region`) and Born-calibrated history
  consistency, where faithful records preserve exact agreement bounds rather than
  arbitrary post-hoc revision.
- **Matthew 10:26** (*"nothing is covered that will not be revealed, or hidden
  that will not be known"*): Resonates with the adaptive-query disclosure bridge
  separating temporary raw-state hiding from lawful later-query disclosure on one
  underlying state.
- **1 Corinthians 15:35-44** (*"What is sown is perishable; what is raised is
  imperishable"*): Resonates with non-fungible cross-time personal continuity
  across radical state transitions without reducing a person to a fungible copy.
-/

namespace DDF.UnifiedReality.QuantumAndRelativity.OneHistoryQuantumContinuity

open scoped BigOperators Matrix ComplexOrder
open Matrix Finset
open DDF.Physics.QuantumCore
open DDF.Physics.QuantumDecoherenceAndMeasurement (qubitState)
open DDF.UnifiedReality.QuantumAndRelativity.QuantumPersonalRecords (plus_entry)
open DDF.UnifiedReality.QuantumAndRelativity.QuantumRecordAgreement
open DDF.UnifiedReality.QuantumAndRelativity.QuantumHistorySelection
  (Z flip Related selector_iff balanced_symmetry balanced_probability)
open DDF.UnifiedReality.QuantumAndRelativity.QuantumHistoryDynamics (pinch)
open DDF.UnifiedReality.QuantumAndRelativity.QuantumRecordNoise
  (reference weight weight_total quadratic_bound incoherent_bound)
open DDF.UnifiedReality.QuantumAndRelativity.QuantumRecordRegion (Region phased signGate necessary)
open DDF.FrontierDiscovery.HallMarriageNonFungibleAllocationBoundary (Feasible feasible_iff_hall)
open DDF.Foundations.NonFungibleMatchingAndPhase
  (HallFeasible HallCondition hallDeficiency subsetDeficiency hallDeficiency_le_iff
   subsetDeficiency_le_hallDeficiency hallDeficiency_eq_zero_iff_hall)
open DDF.Foundations.FiniteProbabilityAndTilting (FiniteLaw)
open DDF.UnifiedReality.JusticeAndInstitutions.RecognitionAndRobustBearerRedress
  (RepairArena PublicRepairPolicyExists commonEligible worstFiberDeficiency
   robust_public_repair_iff_fiber_hall threeWorldRepairArena uniformThreeSlotLaw)
open DDF.UnifiedReality.JusticeAndInstitutions.HallCoverInquiryAndMinimax
  (GlobalDepth failure fractionalHallCover threeWorld_subsetArena_bridge)
open DDF.Theology.IncarnationTwoNaturesLogicalConsistency
  (incarnation FiniteGrowth chalcedonian_logical_consistency)
open DDF.Theology.ClassicalAttributesCoherence (Agency OmniscientAt)
open DDF.Foundations.ModalAndOntology (KripkeFrame)
open DDF.UnifiedReality.QuantumAndRelativity.RelativisticProvidenceAndEternity
  (TemporalEternity KnowsNow)
open DDF.UnifiedReality.MetaphysicsAndTheology.RelativityEternityIncarnationAndRivals
  (one_bearer_two_readouts)
open DDF.Reality.TypedBridgeConstitution

noncomputable section

/-! ## Section 1: Minimal Four-Port Compression and Real-vs-Complex Separation -/

/-- The canonical four classical joint outcomes `(f, g) ∈ Bool × Bool`. -/
abbrev FourPort := Bool × Bool

/-- A qubit instrument (`S = Bool`, `R = Unit`) whose `1 × 2` Kraus rows (each of rank at most one)
are real-valued. -/
def RealRowDevice {W : Type*} [Fintype W] (M : Device Bool Unit W) : Prop :=
  ∃ row : W → Bool → ℝ, ∀ w b, M.K w () b = (row w b : ℂ)

set_option genSizeOfSpec false in
set_option genInjectivity false in
/-- Pure-algebraic two-port orthogonal real amplitude block `(u₁, u₂)` and `(t₁, t₂)`. -/
structure OrthoBlock where
  u₁ : ℝ
  u₂ : ℝ
  t₁ : ℝ
  t₂ : ℝ

private theorem orthoBlock_exists {p q k : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hk : k ^ 2 ≤ p * q) :
    ∃ B : OrthoBlock,
      B.u₁ ^ 2 + B.u₂ ^ 2 = p ∧
      B.t₁ ^ 2 + B.t₂ ^ 2 = q ∧
      B.u₁ * B.t₁ + B.u₂ * B.t₂ = 0 ∧
      B.u₁ * B.t₁ - B.u₂ * B.t₂ = k := by
  rcases (mul_nonneg hp hq).eq_or_lt with hzero | hpos
  · have hk0 : k = 0 := by nlinarith [sq_nonneg k]
    refine ⟨⟨Real.sqrt p, 0, 0, Real.sqrt q⟩, ?_, ?_, ?_, ?_⟩
    · simp [Real.sq_sqrt hp]
    · simp [Real.sq_sqrt hq]
    · ring
    · simp [hk0]
  · let m := Real.sqrt (p * q)
    let s := Real.sqrt (p * q - k ^ 2)
    let sgn : ℝ := if 0 ≤ k then -1 else 1
    have hm_pos : 0 < m := Real.sqrt_pos.mpr hpos
    have hm_sq : m ^ 2 = p * q := Real.sq_sqrt hpos.le
    have hs_nn : 0 ≤ s := Real.sqrt_nonneg _
    have hs_sq : s ^ 2 = p * q - k ^ 2 := Real.sq_sqrt (sub_nonneg.mpr hk)
    have hs_le_m : s ≤ m := by
      have hsq : s ^ 2 ≤ m ^ 2 := by nlinarith [sq_nonneg k]
      nlinarith
    have hms_nonneg : 0 ≤ (m - s) / (2 * m) := div_nonneg (sub_nonneg.mpr hs_le_m) (by positivity)
    have hmp_nonneg : 0 ≤ (m + s) / (2 * m) := div_nonneg (by linarith) (by positivity)
    let c := Real.sqrt ((m + s) / (2 * m))
    let sn := sgn * Real.sqrt ((m - s) / (2 * m))
    have hc_sq : c ^ 2 = (m + s) / (2 * m) := Real.sq_sqrt hmp_nonneg
    have hsgn_sq : sgn ^ 2 = 1 := by
      dsimp only [sgn]
      split_ifs <;> norm_num
    have hsn_sq : sn ^ 2 = (m - s) / (2 * m) := by
      dsimp only [sn]
      rw [mul_pow, hsgn_sq, one_mul, Real.sq_sqrt hms_nonneg]
    have hunit : c ^ 2 + sn ^ 2 = 1 := by
      rw [hc_sq, hsn_sq]
      field_simp [hm_pos.ne']
      ring
    have hprod_sqrt : Real.sqrt p * Real.sqrt q = m := by
      have hsq : (Real.sqrt p * Real.sqrt q) ^ 2 = m ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hp, Real.sq_sqrt hq, hm_sq]
      have hnn : 0 ≤ Real.sqrt p * Real.sqrt q := by positivity
      nlinarith
    have hcs_abs : Real.sqrt ((m + s) / (2 * m)) * Real.sqrt ((m - s) / (2 * m)) =
        |k| / (2 * m) := by
      have hsq :
          (Real.sqrt ((m + s) / (2 * m)) * Real.sqrt ((m - s) / (2 * m))) ^ 2 =
            (|k| / (2 * m)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hmp_nonneg, Real.sq_sqrt hms_nonneg, div_pow, sq_abs]
        field_simp [hm_pos.ne']
        nlinarith [hm_sq, hs_sq]
      have hnn1 : 0 ≤ Real.sqrt ((m + s) / (2 * m)) * Real.sqrt ((m - s) / (2 * m)) := by
        positivity
      have hnn2 : 0 ≤ |k| / (2 * m) := by positivity
      nlinarith
    refine ⟨⟨Real.sqrt p * c, Real.sqrt p * sn, Real.sqrt q * (-sn), Real.sqrt q * c⟩,
      ?_, ?_, ?_, ?_⟩
    · calc
        (Real.sqrt p * c) ^ 2 + (Real.sqrt p * sn) ^ 2 =
            Real.sqrt p ^ 2 * (c ^ 2 + sn ^ 2) := by ring
        _ = p * 1 := by rw [Real.sq_sqrt hp, hunit]
        _ = p := mul_one p
    · calc
        (Real.sqrt q * -sn) ^ 2 + (Real.sqrt q * c) ^ 2 =
            Real.sqrt q ^ 2 * (c ^ 2 + sn ^ 2) := by ring
        _ = q * 1 := by rw [Real.sq_sqrt hq, hunit]
        _ = q := mul_one q
    · ring
    · have hsign_k : -sgn * |k| = k := by
        dsimp only [sgn]
        by_cases hk0 : 0 ≤ k
        · simp [hk0, abs_of_nonneg hk0]
        · simp [hk0, abs_of_neg (lt_of_not_ge hk0)]
      calc
        Real.sqrt p * c * (Real.sqrt q * -sn) - Real.sqrt p * sn * (Real.sqrt q * c)
          = -2 * (Real.sqrt p * Real.sqrt q) * sgn *
              (Real.sqrt ((m + s) / (2 * m)) * Real.sqrt ((m - s) / (2 * m))) := by
              dsimp only [c, sn]
              ring
        _ = -2 * m * sgn * (|k| / (2 * m)) := by rw [hprod_sqrt, hcs_abs]
        _ = -sgn * |k| := by field_simp [hm_pos.ne']
        _ = k := hsign_k

/-- Hadamard `+` coordinate of the four-port real realization on `Bool × Bool`. -/
def fourPortU (A D : OrthoBlock) : FourPort → ℝ
  | (false, false) => A.u₁
  | (true, true) => A.u₂
  | (false, true) => D.u₁
  | (true, false) => D.u₂

/-- Hadamard `-` coordinate of the four-port real realization on `Bool × Bool`. -/
def fourPortT (A D : OrthoBlock) : FourPort → ℝ
  | (false, false) => A.t₁
  | (true, true) => A.t₂
  | (false, true) => D.t₁
  | (true, false) => D.t₂

/-- Computational-basis real Kraus row on `Bool × Bool` induced by two orthogonal blocks `A, D`. -/
def fourPortRow (A D : OrthoBlock) (w : FourPort) (b : Bool) : ℝ :=
  (fourPortU A D w + if b then -fourPortT A D w else fourPortT A D w) / Real.sqrt 2

private theorem real_row_ordinary_prob {W : Type*} [Fintype W]
    (M : Device Bool Unit W) (row : W → Bool → ℝ)
    (hrow : ∀ w b, M.K w () b = (row w b : ℂ)) (w : W) :
    M.prob (qubitState false) w = (row w false + row w true) ^ 2 / 2 :=
  DDF.UnifiedReality.QuantumAndRelativity.QuantumRecordNoise.Tight.real_row_prob M w (row w) (hrow w)

private theorem real_row_phased_prob {W : Type*} [Fintype W]
    (M : Device Bool Unit W) (row : W → Bool → ℝ)
    (hrow : ∀ w b, M.K w () b = (row w b : ℂ)) (w : W) :
    (phased M Z).prob (qubitState false) w = (row w false - row w true) ^ 2 / 2 := by
  let u : Bool → ℝ := fun b => if b then -row w b else row w b
  have hu (b : Bool) : (phased M Z).K w () b = (u b : ℂ) := by
    cases b <;> simp [phased, signGate, Z,
      DDF.Physics.QuantumStatesAndObservables.coordinateMeasurement, Matrix.mul_apply, hrow, u]
  rw [DDF.UnifiedReality.QuantumAndRelativity.QuantumRecordNoise.Tight.real_row_prob (phased M Z) w u hu]
  simp [u, sub_eq_add_neg]

private theorem real_row_reference_prob {W : Type*} [Fintype W]
    (M : Device Bool Unit W) (row : W → Bool → ℝ)
    (hrow : ∀ w b, M.K w () b = (row w b : ℂ)) (w : W) (b : Bool) :
    reference M (qubitState false) Z w b = (row w b) ^ 2 / 2 := by
  let L := (Device.measure Z).follow (fun _ => M)
  have hL (a : Bool) : L.K (b, w) () a = ((if b = a then row w b else 0 : ℝ) : ℂ) := by
    cases a <;> cases b <;> simp [L, Device.follow, Device.measure, hrow, Z,
      DDF.Physics.QuantumStatesAndObservables.coordinateMeasurement, Matrix.mul_apply]
  change L.prob (qubitState false) (b, w) = _
  rw [DDF.UnifiedReality.QuantumAndRelativity.QuantumRecordNoise.Tight.real_row_prob L (b, w) (fun a => if b = a then row w b else 0) hL]
  cases b <;> simp

/-- Matrix-valued Kraus row for the four-port real realization on `Bool × Bool`. -/
def fourPortAmp (A D : OrthoBlock) (w : FourPort) : Matrix Unit Bool ℂ :=
  fun _ b => (fourPortRow A D w b : ℂ)

private theorem fourPortAmp_apply (A D : OrthoBlock) (w : FourPort) (i : Unit) (b : Bool) :
    fourPortAmp A D w i b = (fourPortRow A D w b : ℂ) := rfl

private theorem fourPortDevice_complete_aux (A D : OrthoBlock)
    (hu : (A.u₁ ^ 2 + A.u₂ ^ 2) + (D.u₁ ^ 2 + D.u₂ ^ 2) = 1)
    (ht : (A.t₁ ^ 2 + A.t₂ ^ 2) + (D.t₁ ^ 2 + D.t₂ ^ 2) = 1)
    (horth : (A.u₁ * A.t₁ + A.u₂ * A.t₂) + (D.u₁ * D.t₁ + D.u₂ * D.t₂) = 0) :
    ∑ w : FourPort, (fourPortAmp A D w)ᴴ * fourPortAmp A D w = 1 := by
  have hsq2 : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have h2ne : (Real.sqrt 2 : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
  have huC : ((A.u₁ : ℂ) ^ 2 + (A.u₂ : ℂ) ^ 2) + ((D.u₁ : ℂ) ^ 2 + (D.u₂ : ℂ) ^ 2) = 1 := by
    exact_mod_cast hu
  have htC : ((A.t₁ : ℂ) ^ 2 + (A.t₂ : ℂ) ^ 2) + ((D.t₁ : ℂ) ^ 2 + (D.t₂ : ℂ) ^ 2) = 1 := by
    exact_mod_cast ht
  have hoC : ((A.u₁ : ℂ) * A.t₁ + A.u₂ * A.t₂) + (D.u₁ * D.t₁ + D.u₂ * D.t₂) = 0 := by
    exact_mod_cast horth
  ext i j
  cases i <;> cases j
  · simp [FourPort, Matrix.sum_apply, Fintype.sum_prod_type, Matrix.mul_apply,
      fourPortAmp_apply, fourPortRow, fourPortU, fourPortT]
    field_simp [h2ne]
    rw [hsq2]
    linear_combination huC + htC + 2 * hoC
  · simp [FourPort, Matrix.sum_apply, Fintype.sum_prod_type, Matrix.mul_apply,
      fourPortAmp_apply, fourPortRow, fourPortU, fourPortT]
    field_simp [h2ne]
    linear_combination huC - htC
  · simp [FourPort, Matrix.sum_apply, Fintype.sum_prod_type, Matrix.mul_apply,
      fourPortAmp_apply, fourPortRow, fourPortU, fourPortT]
    field_simp [h2ne]
    linear_combination huC - htC
  · simp [FourPort, Matrix.sum_apply, Fintype.sum_prod_type, Matrix.mul_apply,
      fourPortAmp_apply, fourPortRow, fourPortU, fourPortT]
    field_simp [h2ne]
    rw [hsq2]
    linear_combination huC + htC - 2 * hoC

/-- Exact four-port real qubit instrument built from two orthogonal blocks (four labeled rows of
rank at most one). -/
def makeFourPortDevice (A D : OrthoBlock)
    (hu : (A.u₁ ^ 2 + A.u₂ ^ 2) + (D.u₁ ^ 2 + D.u₂ ^ 2) = 1)
    (ht : (A.t₁ ^ 2 + A.t₂ ^ 2) + (D.t₁ ^ 2 + D.t₂ ^ 2) = 1)
    (horth : (A.u₁ * A.t₁ + A.u₂ * A.t₂) + (D.u₁ * D.t₁ + D.u₂ * D.t₂) = 0) :
    Device Bool Unit FourPort where
  K := fourPortAmp A D
  complete := fourPortDevice_complete_aux A D hu ht horth

/-- **Exact Four-Port Real Realizability Theorem (8 -> 4 Compression):**
every four-rate tuple `(a, b, d, r)` in `DDF.UnifiedReality.QuantumAndRelativity.QuantumRecordRegion.Region` is realized on pure
preparation `qubitState false` and reference `Z` by a real qubit instrument on `Bool × Bool` with
scalar residual `R = Unit` and four labeled Kraus rows of rank at most one (`rank ≤ 1`, one row
per joint `(f, g)` outcome, with zero extra hidden ports and zero trigonometric constructions).
Boundary tuples such as `(0, 0, 0, 0)` force the unequal-output rows to vanish, whereas for
`qubitState false`, `Z`, and `R = Unit` strict interior tuples require all four rows to be nonzero
(exact rank one). -/
theorem four_port_real_exact_realizability_iff (a b d r : ℝ) :
    (∃ M : Device Bool Unit FourPort,
      RealRowDevice M ∧
      M.errorRate (qubitState false) Z Prod.fst = a ∧
      M.errorRate (qubitState false) Z Prod.snd = b ∧
      M.disagreement (qubitState false) Prod.fst Prod.snd = d ∧
      (phased M Z).disagreement (qubitState false) Prod.fst Prod.snd = r) ↔
    Region a b d r := by
  constructor
  · rintro ⟨M, _, rfl, rfl, rfl, rfl⟩
    exact necessary M (qubitState false) Z Prod.fst Prod.snd
  · rintro ⟨hd, hr, hagree, hdis⟩
    obtain ⟨A, hAu, hAt, hAo, hAk⟩ :=
      orthoBlock_exists (sub_nonneg.mpr hd.2) (sub_nonneg.mpr hr.2) hagree
    obtain ⟨D, hDu, hDt, hDo, hDk⟩ :=
      orthoBlock_exists hd.1 hr.1 hdis
    have hu : (A.u₁ ^ 2 + A.u₂ ^ 2) + (D.u₁ ^ 2 + D.u₂ ^ 2) = 1 := by linarith
    have ht : (A.t₁ ^ 2 + A.t₂ ^ 2) + (D.t₁ ^ 2 + D.t₂ ^ 2) = 1 := by linarith
    have horth : (A.u₁ * A.t₁ + A.u₂ * A.t₂) + (D.u₁ * D.t₁ + D.u₂ * D.t₂) = 0 := by linarith
    let M := makeFourPortDevice A D hu ht horth
    have hrow : ∀ w b, M.K w () b = (fourPortRow A D w b : ℂ) := fun _ _ => rfl
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    have h2ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
    refine ⟨M, ⟨fourPortRow A D, hrow⟩, ?_, ?_, ?_, ?_⟩
    · change (∑ w : FourPort, reference M (qubitState false) Z w (!(Prod.fst w))) = a
      simp only [real_row_reference_prob M (fourPortRow A D) hrow,
        FourPort, Fintype.sum_prod_type, Fintype.sum_bool, fourPortRow, fourPortU, fourPortT]
      simp only [Bool.not_false, Bool.not_true, ↓reduceIte, Bool.false_eq_true]
      field_simp [h2ne]
      rw [hsq2]
      linarith
    · change (∑ w : FourPort, reference M (qubitState false) Z w (!(Prod.snd w))) = b
      simp only [real_row_reference_prob M (fourPortRow A D) hrow,
        FourPort, Fintype.sum_prod_type, Fintype.sum_bool, fourPortRow, fourPortU, fourPortT]
      simp only [Bool.not_false, Bool.not_true, ↓reduceIte, Bool.false_eq_true]
      field_simp [h2ne]
      rw [hsq2]
      linarith
    · simp only [Device.disagreement, real_row_ordinary_prob M (fourPortRow A D) hrow,
        FourPort, Fintype.sum_prod_type, Fintype.sum_bool, fourPortRow, fourPortU, fourPortT]
      simp only [↓reduceIte, Bool.false_eq_true, Bool.true_eq_false]
      field_simp [h2ne]
      rw [hsq2]
      linarith
    · simp only [Device.disagreement, real_row_phased_prob M (fourPortRow A D) hrow,
        FourPort, Fintype.sum_prod_type, Fintype.sum_bool, fourPortRow, fourPortU, fourPortT]
      simp only [↓reduceIte, Bool.false_eq_true, Bool.true_eq_false]
      field_simp [h2ne]
      rw [hsq2]
      linarith

/-- Unqualified four-port compression of `DDF.UnifiedReality.QuantumAndRelativity.QuantumRecordRegion.realizable_iff` from `8` ports to `4`. -/
theorem four_port_exact_realizability_iff (a b d r : ℝ) :
    (∃ M : Device Bool Unit FourPort,
      M.errorRate (qubitState false) Z Prod.fst = a ∧
      M.errorRate (qubitState false) Z Prod.snd = b ∧
      M.disagreement (qubitState false) Prod.fst Prod.snd = d ∧
      (phased M Z).disagreement (qubitState false) Prod.fst Prod.snd = r) ↔
    Region a b d r := by
  constructor
  · rintro ⟨M, rfl, rfl, rfl, rfl⟩
    exact necessary M (qubitState false) Z Prod.fst Prod.snd
  · intro h
    obtain ⟨M, _, ha, hb, hd, hr⟩ := (four_port_real_exact_realizability_iff a b d r).mpr h
    exact ⟨M, ha, hb, hd, hr⟩

private theorem sum_signed_sq_eq_of_card_le_one {W : Type*} [DecidableEq W]
    (S : Finset W) (hS : S.card ≤ 1) (u t : W → ℝ) (f : W → Bool) :
    (∑ w ∈ S, if f w then -(u w * t w) else u w * t w) ^ 2 =
      (∑ w ∈ S, u w ^ 2) * (∑ w ∈ S, t w ^ 2) := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hS with h0 | h1
  · rw [Finset.card_eq_zero.mp h0]
    simp
  · obtain ⟨w₀, rfl⟩ := Finset.card_eq_one.mp h1
    simp only [Finset.sum_singleton]
    cases f w₀ <;> simp <;> ring

open scoped Classical in
/-- **Nonzero-Row Boundary Obstruction for Real Rank-at-Most-1 Devices (`qubitState false`, `Z`, `R = Unit`):**
for pure preparation `qubitState false`, reference `Z`, every finite outcome type `W`, pair of
binary readouts `f, g : W → Bool`, and real-row qubit device `M : Device Bool Unit W` having at
most three nonzero Kraus rows, pigeonhole forces either the agree sector or the disagree sector to
carry at most one nonzero row, saturating at least one of the two quadratic boundary inequalities
of `Region` (relaxing `qubitState false` to the maximally mixed qubit or `R = Unit` to `R = Bool`
permits two real rows to hit strict interior points such as `(1/2, 1/2, 1/2, 1/2)`). -/
theorem three_nonzero_real_rows_boundary_obstruction {W : Type*} [Fintype W]
    (M : Device Bool Unit W) (hreal : RealRowDevice M)
    (hnz : (Finset.univ.filter (fun w : W => M.K w ≠ 0)).card ≤ 3)
    (f g : W → Bool) :
    let a := M.errorRate (qubitState false) Z f
    let b := M.errorRate (qubitState false) Z g
    let d := M.disagreement (qubitState false) f g
    let r := (phased M Z).disagreement (qubitState false) f g
    (1 - a - b) ^ 2 = (1 - d) * (1 - r) ∨ (b - a) ^ 2 = d * r := by
  classical
  dsimp only
  obtain ⟨row, hrow⟩ := hreal
  let u : W → ℝ := fun w => (row w false + row w true) / Real.sqrt 2
  let t : W → ℝ := fun w => (row w false - row w true) / Real.sqrt 2
  let s : W → ℝ := fun w => if f w then -(u w * t w) else u w * t w
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hzero_row (w : W) (hz : M.K w = 0) : u w = 0 ∧ t w = 0 ∧ s w = 0 := by
    have hrf : row w false = 0 := by
      have h0 : (row w false : ℂ) = 0 := by
        rw [← hrow w false, hz]
        rfl
      exact Complex.ofReal_eq_zero.mp h0
    have hrt : row w true = 0 := by
      have h0 : (row w true : ℂ) = 0 := by
        rw [← hrow w true, hz]
        rfl
      exact Complex.ofReal_eq_zero.mp h0
    have hu0 : u w = 0 := by simp [u, hrf, hrt]
    have ht0 : t w = 0 := by simp [t, hrf, hrt]
    have hs0 : s w = 0 := by cases f w <;> simp [s, hu0, ht0]
    exact ⟨hu0, ht0, hs0⟩
  have hu_prob (w : W) : M.prob (qubitState false) w = u w ^ 2 := by
    rw [real_row_ordinary_prob M row hrow w]
    dsimp only [u]
    rw [div_pow, hsq2]
  have ht_prob (w : W) : (phased M Z).prob (qubitState false) w = t w ^ 2 := by
    rw [real_row_phased_prob M row hrow w]
    dsimp only [t]
    rw [div_pow, hsq2]
  have href_f (w : W) : reference M (qubitState false) Z w false = (u w + t w) ^ 2 / 4 := by
    rw [real_row_reference_prob M row hrow w false]
    dsimp only [u, t]
    have h2ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
    field_simp [h2ne]
    rw [hsq2]
    ring
  have href_t (w : W) : reference M (qubitState false) Z w true = (u w - t w) ^ 2 / 4 := by
    rw [real_row_reference_prob M row hrow w true]
    dsimp only [u, t]
    have h2ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
    field_simp [h2ne]
    rw [hsq2]
    ring
  let NZ : Finset W := Finset.univ.filter (fun w => M.K w ≠ 0)
  let A : Finset W := Finset.univ.filter (fun w => f w = g w)
  let D : Finset W := Finset.univ.filter (fun w => f w ≠ g w)
  let Anz : Finset W := NZ.filter (fun w => f w = g w)
  let Dnz : Finset W := NZ.filter (fun w => f w ≠ g w)
  have hpart : Anz.card + Dnz.card = NZ.card := by
    have hsum := Finset.sum_filter_add_sum_filter_not NZ
      (fun w => f w = g w) (fun _ => (1 : ℕ))
    simpa only [Anz, Dnz, Finset.sum_const, smul_eq_mul, mul_one] using hsum
  have hsum_A_eq {F : W → ℝ} (hFz : ∀ w, M.K w = 0 → F w = 0) :
      ∑ w ∈ A, F w = ∑ w ∈ Anz, F w := by
    rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun w _ => ?_
    by_cases hk : M.K w = 0
    · by_cases hfg : f w = g w <;> simp [hk, hfg, hFz w hk]
    · by_cases hfg : f w = g w <;> simp [hk, hfg]
  have hsum_D_eq {F : W → ℝ} (hFz : ∀ w, M.K w = 0 → F w = 0) :
      ∑ w ∈ D, F w = ∑ w ∈ Dnz, F w := by
    rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun w _ => ?_
    by_cases hk : M.K w = 0
    · by_cases hfg : f w = g w <;> simp [hk, hfg, hFz w hk]
    · by_cases hfg : f w = g w <;> simp [hk, hfg]
  have hd_eq : M.disagreement (qubitState false) f g = ∑ w ∈ Dnz, u w ^ 2 := by
    rw [← hsum_D_eq (fun w hk => by simp [(hzero_row w hk).1])]
    unfold Device.disagreement
    simp_rw [hu_prob]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun w _ => ?_
    by_cases h : f w = g w <;> simp [h]
  have h1d_eq : 1 - M.disagreement (qubitState false) f g = ∑ w ∈ Anz, u w ^ 2 := by
    rw [← hsum_A_eq (fun w hk => by simp [(hzero_row w hk).1])]
    have htot := M.total (qubitState false)
    simp_rw [hu_prob] at htot
    have hd_full : M.disagreement (qubitState false) f g = ∑ w ∈ D, u w ^ 2 := by
      rw [hd_eq, hsum_D_eq (fun w hk => by simp [(hzero_row w hk).1])]
    rw [← htot, hd_full]
    have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset W)
      (fun w => f w = g w) (fun w => u w ^ 2)
    change (∑ w ∈ A, u w ^ 2) + (∑ w ∈ D, u w ^ 2) = ∑ w, u w ^ 2 at hsplit
    linarith
  have hr_eq : (phased M Z).disagreement (qubitState false) f g = ∑ w ∈ Dnz, t w ^ 2 := by
    rw [← hsum_D_eq (fun w hk => by simp [(hzero_row w hk).2.1])]
    unfold Device.disagreement
    simp_rw [ht_prob]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun w _ => ?_
    by_cases h : f w = g w <;> simp [h]
  have h1r_eq : 1 - (phased M Z).disagreement (qubitState false) f g = ∑ w ∈ Anz, t w ^ 2 := by
    rw [← hsum_A_eq (fun w hk => by simp [(hzero_row w hk).2.1])]
    have htot := (phased M Z).total (qubitState false)
    simp_rw [ht_prob] at htot
    have hr_full : (phased M Z).disagreement (qubitState false) f g = ∑ w ∈ D, t w ^ 2 := by
      rw [hr_eq, hsum_D_eq (fun w hk => by simp [(hzero_row w hk).2.1])]
    rw [← htot, hr_full]
    have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset W)
      (fun w => f w = g w) (fun w => t w ^ 2)
    change (∑ w ∈ A, t w ^ 2) + (∑ w ∈ D, t w ^ 2) = ∑ w, t w ^ 2 at hsplit
    linarith
  have hab_eq : 1 - M.errorRate (qubitState false) Z f - M.errorRate (qubitState false) Z g =
      ∑ w ∈ Anz, s w := by
    rw [← hsum_A_eq (fun w hk => (hzero_row w hk).2.2)]
    have hwt := weight_total M (qubitState false) Z
    rw [← hwt, sub_sub]
    change (∑ w, weight M (qubitState false) Z w) -
        ((∑ w, reference M (qubitState false) Z w (!(f w))) +
         (∑ w, reference M (qubitState false) Z w (!(g w)))) = ∑ w ∈ A, s w
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Finset.sum_filter]
    refine Finset.sum_congr rfl fun w _ => ?_
    unfold weight
    cases hf : f w <;> cases hg : g w <;> simp [s, hf, href_f, href_t] <;> ring
  have hba_eq : M.errorRate (qubitState false) Z g - M.errorRate (qubitState false) Z f =
      ∑ w ∈ Dnz, s w := by
    rw [← hsum_D_eq (fun w hk => (hzero_row w hk).2.2)]
    change (∑ w, reference M (qubitState false) Z w (!(g w))) -
        (∑ w, reference M (qubitState false) Z w (!(f w))) = ∑ w ∈ D, s w
    rw [← Finset.sum_sub_distrib, Finset.sum_filter]
    refine Finset.sum_congr rfl fun w _ => ?_
    cases hf : f w <;> cases hg : g w <;> simp [s, hf, href_f, href_t] <;> ring
  have hNZle : NZ.card ≤ 3 := by
    convert hnz
  have hpigeon : Anz.card ≤ 1 ∨ Dnz.card ≤ 1 := by omega
  rcases hpigeon with hA | hD
  · left
    rw [hab_eq, h1d_eq, h1r_eq]
    exact sum_signed_sq_eq_of_card_le_one Anz hA u t f
  · right
    rw [hba_eq, hd_eq, hr_eq]
    exact sum_signed_sq_eq_of_card_le_one Dnz hD u t f

/-- **Three-Port Real Rank-at-Most-1 Boundary Obstruction (`qubitState false`, `Z`, `R = Unit`):**
for pure preparation `qubitState false`, reference `Z`, every finite outcome type `W` with
`Fintype.card W ≤ 3`, every pair of binary readouts `f, g : W → Bool`, and every real-row qubit
device `M : Device Bool Unit W`, pigeonhole forces either the agree sector or the disagree sector
to carry at most one port, saturating at least one of the two quadratic boundary inequalities of
`Region`. -/
theorem three_port_real_rank1_boundary_obstruction {W : Type*} [Fintype W]
    (hcard : Fintype.card W ≤ 3) (M : Device Bool Unit W) (hreal : RealRowDevice M)
    (f g : W → Bool) :
    let a := M.errorRate (qubitState false) Z f
    let b := M.errorRate (qubitState false) Z g
    let d := M.disagreement (qubitState false) f g
    let r := (phased M Z).disagreement (qubitState false) f g
    (1 - a - b) ^ 2 = (1 - d) * (1 - r) ∨ (b - a) ^ 2 = d * r := by
  refine three_nonzero_real_rows_boundary_obstruction M hreal ?_ f g
  exact Nat.le_trans (Finset.card_filter_le _ _) (by rw [Finset.card_univ]; exact hcard)

/-- **Strict-Interior Minimality of Four Nonzero Real Rank-1 Ports (`qubitState false`, `Z`, `R = Unit`):**
on every strict interior point of `Region`, a four-port real device (`R = Unit`) exists whose four
rows are all strictly nonzero (exact rank one), whereas for pure preparation `qubitState false`,
reference `Z`, and scalar residual `R = Unit`, no real-row qubit device with fewer than four
nonzero rows (and in particular no device with fewer than four ports) can realize that point.
Relaxing either to the maximally mixed qubit or to `R = Bool` permits `2` real ports at the center
`(1/2, 1/2, 1/2, 1/2)`. -/
theorem four_real_rank1_ports_minimal_on_strict_interior {a b d r : ℝ}
    (hreg : Region a b d r)
    (h1 : (1 - a - b) ^ 2 < (1 - d) * (1 - r))
    (h2 : (b - a) ^ 2 < d * r) :
    (∃ M : Device Bool Unit FourPort,
      RealRowDevice M ∧
      (∀ w : FourPort, M.K w ≠ 0) ∧
      M.errorRate (qubitState false) Z Prod.fst = a ∧
      M.errorRate (qubitState false) Z Prod.snd = b ∧
      M.disagreement (qubitState false) Prod.fst Prod.snd = d ∧
      (phased M Z).disagreement (qubitState false) Prod.fst Prod.snd = r) ∧
    ∀ {W : Type*} [Fintype W], Fintype.card W < 4 →
      ∀ (M : Device Bool Unit W), RealRowDevice M → ∀ (f g : W → Bool),
        ¬ (M.errorRate (qubitState false) Z f = a ∧
           M.errorRate (qubitState false) Z g = b ∧
           M.disagreement (qubitState false) f g = d ∧
           (phased M Z).disagreement (qubitState false) f g = r) := by
  classical
  obtain ⟨M, hreal, ha, hb, hd, hr⟩ := (four_port_real_exact_realizability_iff a b d r).mpr hreg
  have hallnz : ∀ w : FourPort, M.K w ≠ 0 := by
    intro w₀ hz
    have hsub : Finset.univ.filter (fun w : FourPort => M.K w ≠ 0) ⊆ Finset.univ.erase w₀ := by
      intro w hw
      have hne : w ≠ w₀ := by
        rintro rfl
        exact (Finset.mem_filter.mp hw).2 hz
      exact Finset.mem_erase.mpr ⟨hne, Finset.mem_univ w⟩
    have hcard3 : (Finset.univ.filter (fun w : FourPort => M.K w ≠ 0)).card ≤ 3 := by
      have h1' := Finset.card_le_card hsub
      have h2' : (Finset.univ.erase w₀ : Finset FourPort).card = 3 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ w₀)]
        decide
      omega
    have hob := three_nonzero_real_rows_boundary_obstruction M hreal
      (by convert hcard3) Prod.fst Prod.snd
    rw [ha, hb, hd, hr] at hob
    rcases hob with heq | heq <;> linarith
  refine ⟨⟨M, hreal, hallnz, ha, hb, hd, hr⟩, ?_⟩
  intro W _ hlt M' hreal' f g ⟨ha', hb', hd', hr'⟩
  have hob := three_port_real_rank1_boundary_obstruction (by omega) M' hreal' f g
  rw [ha', hb', hd', hr'] at hob
  rcases hob with heq | heq <;> linarith

/-- **One-Port Complex Disagreement Obstruction:**
for any finite complex Hilbert space `S`, residual space `R`, mixed density `ρ`, and device `M`
with at most one port (`Fintype.card W ≤ 1`), every pair of binary readouts `f, g : W → Bool`
forces trivial disagreement `d = 0 ∨ d = 1`. -/
theorem one_port_disagreement_trivial {S R W : Type*}
    [Fintype S] [DecidableEq S] [Fintype R] [Fintype W]
    (hcard : Fintype.card W ≤ 1) (M : Device S R W) (ρ : Density S) (f g : W → Bool) :
    M.disagreement ρ f g = 0 ∨ M.disagreement ρ f g = 1 := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hcard with h0 | h1
  · exfalso
    have hemp : (Finset.univ : Finset W) = ∅ := Finset.card_eq_zero.mp h0
    have htot := M.total ρ
    rw [hemp, Finset.sum_empty] at htot
    norm_num at htot
  · obtain ⟨w₀, hw₀⟩ := Finset.card_eq_one.mp h1
    have htot := M.total ρ
    rw [hw₀, Finset.sum_singleton] at htot
    unfold Device.disagreement
    rw [hw₀, Finset.sum_singleton, htot]
    by_cases h : f w₀ = g w₀
    · left
      simp [h]
    · right
      simp [h]

/-- Matrix Kraus rows of the two-port complex rank-1 device at `(1/2, 1/2, 1/2, 1/2)`. -/
def complexCenterK (w : Bool) : Matrix Unit Bool ℂ :=
  fun _ b => if w = b then (1 + Complex.I) / 2 else (1 - Complex.I) / 2

private theorem complexCenterK_apply (w : Bool) (i : Unit) (b : Bool) :
    complexCenterK w i b = if w = b then (1 + Complex.I) / 2 else (1 - Complex.I) / 2 := rfl

/-- Explicit two-port complex rank-1 qubit device hitting the strict interior center `(1/2, 1/2, 1/2, 1/2)`. -/
def complexCenterDevice : Device Bool Unit Bool where
  K := complexCenterK
  complete := by
    ext i j
    cases i <;> cases j <;>
      simp [Matrix.sum_apply, Matrix.mul_apply, complexCenterK_apply, Complex.conj_I] <;>
      ring_nf <;> simp [Complex.I_sq, map_ofNat] <;> norm_num

private theorem complex_row_prob {L : Type*} [Fintype L] (N : Device Bool Unit L) (w : L) :
    N.prob (qubitState false) w =
      (((star (N.K w () false) + star (N.K w () true)) *
        (N.K w () false + N.K w () true)) / 2).re := by
  unfold Device.prob Device.effect Density.expect
  have htr : ((qubitState false).matrix * ((N.K w)ᴴ * N.K w)).trace =
      ((star (N.K w () false) + star (N.K w () true)) *
        (N.K w () false + N.K w () true)) / 2 := by
    simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, plus_entry]
    ring
  rw [htr]

/-- **Exact Real-vs-Complex Port-Complexity Separation at the Strict Interior Center:**
for pure preparation `qubitState false`, reference `Z`, and scalar residual `R = Unit`, at
`(1/2, 1/2, 1/2, 1/2)` complex relative phase achieves the exact minimal port count `2`
(witnessed by `complexCenterDevice`, while no complex device with fewer than `2` ports can realize
`d = 1 / 2`), whereas real rank-at-most-1 qubit devices (`R = Unit`) have exact minimal port count
`4` (relaxing to the maximally mixed qubit or `R = Bool` permits `2` real ports at the center). -/
theorem complex_phase_two_port_interior_separation.{u} :
    Fintype.card Bool = 2 ∧
    complexCenterDevice.errorRate (qubitState false) Z (fun _ => false) = 1 / 2 ∧
    complexCenterDevice.errorRate (qubitState false) Z id = 1 / 2 ∧
    complexCenterDevice.disagreement (qubitState false) (fun _ => false) id = 1 / 2 ∧
    (phased complexCenterDevice Z).disagreement (qubitState false) (fun _ => false) id = 1 / 2 ∧
    Region (1 / 2) (1 / 2) (1 / 2) (1 / 2) ∧
    (1 - (1 / 2 : ℝ) - 1 / 2) ^ 2 < (1 - 1 / 2) * (1 - 1 / 2) ∧
    ((1 / 2 : ℝ) - 1 / 2) ^ 2 < (1 / 2) * (1 / 2) ∧
    (∀ {W : Type u} [Fintype W], Fintype.card W < 2 →
      ∀ (M : Device Bool Unit W) (f g : W → Bool),
        ¬ (M.errorRate (qubitState false) Z f = 1 / 2 ∧
           M.errorRate (qubitState false) Z g = 1 / 2 ∧
           M.disagreement (qubitState false) f g = 1 / 2 ∧
           (phased M Z).disagreement (qubitState false) f g = 1 / 2)) ∧
    ∀ {W : Type u} [Fintype W], Fintype.card W < 4 →
      ∀ (M : Device Bool Unit W), RealRowDevice M → ∀ (f g : W → Bool),
        ¬ (M.errorRate (qubitState false) Z f = 1 / 2 ∧
           M.errorRate (qubitState false) Z g = 1 / 2 ∧
           M.disagreement (qubitState false) f g = 1 / 2 ∧
           (phased M Z).disagreement (qubitState false) f g = 1 / 2) := by
  have hreg : Region (1 / 2) (1 / 2) (1 / 2) (1 / 2) := by
    unfold Region
    norm_num
  have h1 : (1 - (1 / 2 : ℝ) - 1 / 2) ^ 2 < (1 - 1 / 2) * (1 - 1 / 2) := by norm_num
  have h2 : ((1 / 2 : ℝ) - 1 / 2) ^ 2 < (1 / 2) * (1 / 2) := by norm_num
  have href (w b : Bool) : reference complexCenterDevice (qubitState false) Z w b = 1 / 4 := by
    let L := (Device.measure Z).follow (fun _ => complexCenterDevice)
    have hL (a : Bool) : L.K (b, w) () a = if b = a then complexCenterK w () b else 0 := by
      cases w <;> cases b <;> cases a <;>
        simp [L, Device.follow, Device.measure, complexCenterDevice, complexCenterK_apply, Z,
          DDF.Physics.QuantumStatesAndObservables.coordinateMeasurement, Matrix.mul_apply]
    change L.prob (qubitState false) (b, w) = 1 / 4
    rw [complex_row_prob L (b, w), hL false, hL true]
    cases w <;> cases b <;> simp [complexCenterK_apply] <;> norm_num
  have ha : complexCenterDevice.errorRate (qubitState false) Z (fun _ => false) = 1 / 2 := by
    change (∑ w : Bool, reference complexCenterDevice (qubitState false) Z w true) = 1 / 2
    simp [href]
    norm_num
  have hb : complexCenterDevice.errorRate (qubitState false) Z id = 1 / 2 := by
    change (∑ w : Bool, reference complexCenterDevice (qubitState false) Z w (!w)) = 1 / 2
    simp [href]
    norm_num
  have hd : complexCenterDevice.disagreement (qubitState false) (fun _ => false) id = 1 / 2 := by
    simp only [Device.disagreement, Fintype.sum_bool, id_eq, Bool.false_eq_true, ↓reduceIte,
      add_zero]
    rw [complex_row_prob]
    simp [complexCenterDevice, complexCenterK_apply]
    norm_num
  have hr : (phased complexCenterDevice Z).disagreement (qubitState false) (fun _ => false) id =
      1 / 2 := by
    have hph (a : Bool) : (phased complexCenterDevice Z).K true () a =
        if a then -complexCenterK true () a else complexCenterK true () a := by
      cases a <;>
        simp [phased, signGate, complexCenterDevice, complexCenterK_apply, Z,
          DDF.Physics.QuantumStatesAndObservables.coordinateMeasurement, Matrix.mul_apply]
    simp only [Device.disagreement, Fintype.sum_bool, id_eq, Bool.false_eq_true, ↓reduceIte,
      add_zero]
    rw [complex_row_prob, hph false, hph true]
    simp [complexCenterK_apply]
    norm_num
  have hcomplex_min : ∀ {W : Type u} [Fintype W], Fintype.card W < 2 →
      ∀ (M : Device Bool Unit W) (f g : W → Bool),
        ¬ (M.errorRate (qubitState false) Z f = 1 / 2 ∧
           M.errorRate (qubitState false) Z g = 1 / 2 ∧
           M.disagreement (qubitState false) f g = 1 / 2 ∧
           (phased M Z).disagreement (qubitState false) f g = 1 / 2) := by
    intro W _ hlt M f g ⟨_, _, hd', _⟩
    rcases one_port_disagreement_trivial (by omega) M (qubitState false) f g with h0 | h1' <;>
      linarith
  exact ⟨Fintype.card_bool, ha, hb, hd, hr, hreg, h1, h2, hcomplex_min,
    (four_real_rank1_ports_minimal_on_strict_interior hreg h1 h2).2⟩

/-- **Combined Four-Port Compression, Three-Port Real Obstruction, and Complex Center Minimality:**
for pure preparation `qubitState false`, reference `Z`, and scalar residual `R = Unit`, unites
exact four-port real realizability (four labeled rows of rank at most one on `Bool × Bool`), the
three-port real boundary obstruction, and exact `2`-port complex vs. `4`-port real minimality at
the strict interior center `(1/2, 1/2, 1/2, 1/2)` (relaxing to the maximally mixed qubit or
`R = Bool` permits `2` real ports at the center). -/
theorem four_port_realization_obstruction_and_complex_separation :
    (∀ a b d r : ℝ,
      (∃ M : Device Bool Unit FourPort,
        RealRowDevice M ∧
        M.errorRate (qubitState false) Z Prod.fst = a ∧
        M.errorRate (qubitState false) Z Prod.snd = b ∧
        M.disagreement (qubitState false) Prod.fst Prod.snd = d ∧
        (phased M Z).disagreement (qubitState false) Prod.fst Prod.snd = r) ↔
      Region a b d r) ∧
    (∀ {W : Type} [Fintype W], Fintype.card W ≤ 3 →
      ∀ (M : Device Bool Unit W), RealRowDevice M → ∀ (f g : W → Bool),
        let a := M.errorRate (qubitState false) Z f
        let b := M.errorRate (qubitState false) Z g
        let d := M.disagreement (qubitState false) f g
        let r := (phased M Z).disagreement (qubitState false) f g
        (1 - a - b) ^ 2 = (1 - d) * (1 - r) ∨ (b - a) ^ 2 = d * r) ∧
    (Fintype.card Bool = 2 ∧
      complexCenterDevice.errorRate (qubitState false) Z (fun _ => false) = 1 / 2 ∧
      complexCenterDevice.errorRate (qubitState false) Z id = 1 / 2 ∧
      complexCenterDevice.disagreement (qubitState false) (fun _ => false) id = 1 / 2 ∧
      (phased complexCenterDevice Z).disagreement (qubitState false) (fun _ => false) id = 1 / 2 ∧
      (∀ {W : Type} [Fintype W], Fintype.card W < 2 →
        ∀ (M : Device Bool Unit W) (f g : W → Bool),
          ¬ (M.errorRate (qubitState false) Z f = 1 / 2 ∧
             M.errorRate (qubitState false) Z g = 1 / 2 ∧
             M.disagreement (qubitState false) f g = 1 / 2 ∧
             (phased M Z).disagreement (qubitState false) f g = 1 / 2)) ∧
      (∀ {W : Type} [Fintype W], Fintype.card W < 4 →
        ∀ (M : Device Bool Unit W), RealRowDevice M → ∀ (f g : W → Bool),
          ¬ (M.errorRate (qubitState false) Z f = 1 / 2 ∧
             M.errorRate (qubitState false) Z g = 1 / 2 ∧
             M.disagreement (qubitState false) f g = 1 / 2 ∧
             (phased M Z).disagreement (qubitState false) f g = 1 / 2))) := by
  have hcc := @complex_phase_two_port_interior_separation.{0}
  refine ⟨fun a b d r => ⟨?_, (four_port_real_exact_realizability_iff a b d r).mpr⟩,
    fun hcard M hreal f g => three_port_real_rank1_boundary_obstruction hcard M hreal f g,
    ⟨hcc.1, hcc.2.1, hcc.2.2.1, hcc.2.2.2.1, hcc.2.2.2.2.1,
      hcc.2.2.2.2.2.2.2.2.1, hcc.2.2.2.2.2.2.2.2.2⟩⟩
  rintro ⟨M, _, rfl, rfl, rfl, rfl⟩
  exact necessary M (qubitState false) Z Prod.fst Prod.snd

/-- **Unconditional Full-Support Port Lower Bound:**
for any finite complex Hilbert space `S`, residual space `R`, mixed density `ρ`, and device `M`,
assigning strictly positive probability to all four joint `(f, g)` outcomes requires at least
four ports. -/
theorem four_outcome_support_requires_four_ports {S R W : Type*}
    [Fintype S] [DecidableEq S] [Fintype R] [Fintype W]
    (M : Device S R W) (ρ : Density S) (f g : W → Bool)
    (hsupp : ∀ x y : Bool, 0 < ∑ w : W, if f w = x ∧ g w = y then M.prob ρ w else 0) :
    4 ≤ Fintype.card W := by
  have hsurj : Function.Surjective (fun w : W => (f w, g w)) := by
    rintro ⟨x, y⟩
    by_contra hnone
    push Not at hnone
    have hzero : (∑ w : W, if f w = x ∧ g w = y then M.prob ρ w else 0) = 0 := by
      refine Finset.sum_eq_zero fun w _ => ?_
      have hne : ¬ (f w = x ∧ g w = y) := fun ⟨hx, hy⟩ => hnone w (Prod.ext hx hy)
      simp [hne]
    exact (hsupp x y).ne' hzero
  have hle := Fintype.card_le_of_surjective (fun w : W => (f w, g w)) hsurj
  simpa using hle

/-! ## Section 2: Bridge I, Cross-Time Continuity and Partial-Survival Hall Bottlenecks -/

/-- Numerical identity as an equivalence relation on `A ⊕ B` separating earlier and later
populations, requiring survival of every earlier individual, and respecting eligibility `E`. -/
structure Account {A B : Type*} (E : A → Finset B) (I : Setoid (A ⊕ B)) : Prop where
  earlier : ∀ i j, I.r (.inl i) (.inl j) → i = j
  later : ∀ u v, I.r (.inr u) (.inr v) → u = v
  survival : ∀ i, ∃ u, I.r (.inl i) (.inr u)
  evidence : ∀ i u, I.r (.inl i) (.inr u) → u ∈ E i

/-- Equivalence relation on `A ⊕ B` induced by a cross-time assignment `f : A → B`. -/
def byMap {A B : Type*} (f : A → B) : Setoid (A ⊕ B) :=
  Setoid.ker (Sum.elim f id)

theorem account_byMap {A B : Type*} {E : A → Finset B} {f : A → B}
    (inj : Function.Injective f) (ok : ∀ i, f i ∈ E i) : Account E (byMap f) := by
  refine ⟨fun _ _ h => inj h, fun _ _ h => h, fun i => ⟨f i, rfl⟩, ?_⟩
  intro i u h
  exact (show f i = u from h) ▸ ok i

theorem account_assignment {A B : Type*} {E : A → Finset B} {I : Setoid (A ⊕ B)}
    (h : Account E I) :
    ∃ f : A → B, Function.Injective f ∧ (∀ i, f i ∈ E i) ∧
      ∀ i u, I.r (.inl i) (.inr u) ↔ f i = u := by
  choose f hf using h.survival
  refine ⟨f, ?_, fun i => h.evidence _ _ (hf i), fun i u => ⟨?_, ?_⟩⟩
  · intro i j same
    exact h.earlier _ _ (I.trans (hf i) (I.symm (same.symm ▸ hf j)))
  · exact fun r => h.later _ _ (I.trans (I.symm (hf i)) r)
  · rintro rfl
    exact hf i

/-- **Bridge I Existence Criterion:** a globally consistent cross-time identity account exists iff
every finite earlier group has at least as many permitted later candidates (Hall condition). -/
theorem continuity_accounts_iff {A B : Type*} [DecidableEq B] (E : A → Finset B) :
    (∃ I, Account E I) ↔ ∀ S : Finset A, S.card ≤ (S.biUnion E).card := by
  rw [← feasible_iff_hall]
  constructor
  · rintro ⟨_, h⟩
    obtain ⟨f, inj, ok, _⟩ := account_assignment h
    exact ⟨f, inj, ok⟩
  · rintro ⟨f, inj, ok⟩
    exact ⟨byMap f, account_byMap inj ok⟩

/-- Eligibility graph obtained by deleting the proposed link `(a, b)`. -/
def cutLink {A B : Type*} [DecidableEq A] [DecidableEq B]
    (E : A → Finset B) (a : A) (b : B) (i : A) : Finset B :=
  (E i).filter (fun j => i ≠ a ∨ j ≠ b)

/-- A link `(a, b)` is forced if it holds in every valid global account for `E`.
On an infeasible graph (for example, one with an empty eligibility row), this holds vacuously;
characterizing forced links by Hall-tight certificates therefore requires an explicit feasibility
premise (`∃ I, Account E I`). -/
def RequiredLink {A B : Type*} (E : A → Finset B) (a : A) (b : B) : Prop :=
  ∀ I, Account E I → I.r (.inl a) (.inr b)

/-- Deleting `(a, b)` guarantees post-deletion infeasibility (`¬ Feasible (cutLink E a b)`) iff
`(a, b)` is forced in every account (and destroys feasibility whenever `E` is initially feasible;
on an initially infeasible graph such as `E () = ∅`, both sides hold vacuously). -/
theorem continuity_delete_iff {A B : Type*} [DecidableEq A] [DecidableEq B]
    (E : A → Finset B) (a : A) (b : B) :
    RequiredLink E a b ↔ ¬ Feasible (cutLink E a b) := by
  constructor
  · rintro h ⟨f, inj, ok⟩
    have eq : f a = b := h (byMap f) (account_byMap inj (fun i => (mem_filter.mp (ok i)).1))
    exact ((mem_filter.mp (ok a)).2.resolve_left (not_not.mpr rfl)) eq
  · intro veto I h
    obtain ⟨f, inj, ok, link⟩ := account_assignment h
    apply (link a b).mpr
    by_contra ne
    refine veto ⟨f, inj, fun i => mem_filter.mpr ⟨ok i, ?_⟩⟩
    by_cases hi : i = a
    · exact Or.inr (hi ▸ ne)
    · exact Or.inl hi

/-- A finite Hall-tight certificate explaining why `(a, b)` is forced in every global account. -/
def TightCertificate {A B : Type*} [DecidableEq B]
    (E : A → Finset B) (a : A) (b : B) (S : Finset A) : Prop :=
  (S.biUnion E).card = S.card ∧ b ∈ S.biUnion E ∧ ∀ i ∈ S, b ∈ E i → i = a

/-- **Bridge I Forced-Link Characterization:** under the explicit feasibility premise
`existsAccount : ∃ I, Account E I` (which is necessary, since an infeasible graph such as one with
an empty eligibility row makes `RequiredLink E a b` hold vacuously without any tight certificate),
`(a, b)` is forced across all accounts iff some finite Hall-tight group `S` uniquely allocates `b`
to `a`. -/
theorem continuity_required_iff_tight {A B : Type*} [DecidableEq A] [DecidableEq B]
    {E : A → Finset B} (existsAccount : ∃ I, Account E I) (a : A) (b : B) :
    RequiredLink E a b ↔ ∃ S, TightCertificate E a b S := by
  classical
  rw [continuity_delete_iff, feasible_iff_hall]
  constructor
  · intro fail
    push Not at fail
    obtain ⟨S, deficit⟩ := fail
    have enough := (continuity_accounts_iff E).mp existsAccount S
    have keep : (S.biUnion E).erase b ⊆ S.biUnion (cutLink E a b) := by
      intro v hv
      obtain ⟨ne, member⟩ := mem_erase.mp hv
      obtain ⟨i, hi, row⟩ := mem_biUnion.mp member
      exact mem_biUnion.mpr ⟨i, hi, mem_filter.mpr ⟨row, Or.inr ne⟩⟩
    have included : b ∈ S.biUnion E := by
      by_contra absent
      rw [erase_eq_of_notMem absent] at keep
      exact deficit.not_ge (enough.trans (card_le_card keep))
    have unused : b ∉ S.biUnion (cutLink E a b) := by
      intro hit
      have sub : S.biUnion E ⊆ S.biUnion (cutLink E a b) := by
        intro v hv
        by_cases h : v = b
        · exact h.symm ▸ hit
        · exact keep (mem_erase.mpr ⟨h, hv⟩)
      exact deficit.not_ge (enough.trans (card_le_card sub))
    have count := card_erase_add_one included
    have weak := card_le_card keep
    refine ⟨S, by omega, included, ?_⟩
    intro i hi row
    by_contra ne
    exact unused (mem_biUnion.mpr ⟨i, hi, mem_filter.mpr ⟨row, Or.inl ne⟩⟩)
  · rintro ⟨S, tight, included, only⟩ enough
    have sub : S.biUnion (cutLink E a b) ⊆ (S.biUnion E).erase b := by
      intro v hv
      obtain ⟨i, hi, row⟩ := mem_biUnion.mp hv
      obtain ⟨orig, changed⟩ := mem_filter.mp row
      refine mem_erase.mpr ⟨?_, mem_biUnion.mpr ⟨i, hi, orig⟩⟩
      intro same
      subst v
      exact (changed.resolve_right (not_not.mpr rfl)) (only i hi orig)
    have count := card_erase_add_one included
    have weak := card_le_card sub
    specialize enough S
    omega

/-- **Combined Bridge I Account Existence and Forced-Link Certification:**
unites Hall's marriage criterion for existence of a globally consistent cross-time identity account
with the Hall-tight certificate characterization of forced links under explicit feasibility
(`∃ I, Account E I`). -/
theorem continuity_accounts_and_forced_links_iff {A B : Type*} [DecidableEq A] [DecidableEq B]
    (E : A → Finset B) :
    ((∃ I, Account E I) ↔ ∀ S : Finset A, S.card ≤ (S.biUnion E).card) ∧
    ((∃ I, Account E I) → ∀ a b, RequiredLink E a b ↔ ∃ S, TightCertificate E a b S) := by
  refine ⟨?_, fun hEx a b => continuity_required_iff_tight hEx a b⟩
  rw [← feasible_iff_hall]
  constructor
  · rintro ⟨_, h⟩
    obtain ⟨f, inj, ok, _⟩ := account_assignment h
    exact ⟨f, inj, ok⟩
  · rintro ⟨f, inj, ok⟩
    exact ⟨byMap f, account_byMap inj ok⟩

/-- Five-person panel where individuals `0` and `1` alter individual `2`'s forced successor while
leaving individual `2`'s own local candidate list `{1, 2}` unchanged. -/
def panel (p : Bool) : Fin 5 → Finset (Fin 6) :=
  let k : Fin 6 := if p then 2 else 1
  ![{0, k}, {0, k}, {1, 2}, {1, 2, 3, 4, 5}, {1, 2, 3, 4, 5}]

/-- Concrete injective assignments witnessing feasibility of `panel p` (mapping `Fin 5` into
`Fin 6`, leaving slot `5` unused). -/
def panelLink (p swapFirst : Bool) : Fin 5 → Fin 6 :=
  let k : Fin 6 := if p then 2 else 1
  ![if swapFirst then k else 0, if swapFirst then 0 else k, if p then 1 else 2, 3, 4]

theorem live_panel (p swapFirst : Bool) : Account (panel p) (byMap (panelLink p swapFirst)) := by
  apply account_byMap
  · exact (show ∀ q r, ∀ i j, panelLink q r i = panelLink q r j → i = j from by decide) p swapFirst
  · exact (show ∀ q r i, panelLink q r i ∈ panel q i from by decide) p swapFirst

theorem panel_both_sides_ambiguous :
    (∀ p i, 2 ≤ (panel p i).card) ∧
    (∀ p b, ∃ i j, i ≠ j ∧ b ∈ panel p i ∧ b ∈ panel p j) := by decide

theorem panel_third_forced (p : Bool) : RequiredLink (panel p) 2 (if p then 1 else 2) := by
  apply (continuity_required_iff_tight ⟨_, live_panel p false⟩ _ _).mpr
  refine ⟨{0, 1, 2}, ?_⟩
  cases p <;> unfold TightCertificate <;> decide

theorem panel_others_open (p : Bool) :
    ¬ RequiredLink (panel p) 0 0 ∧ ∃ I, Account (panel p) I ∧ I.r (.inl 0) (.inr 0) := by
  refine ⟨fun sure => ?_, byMap (panelLink p false), live_panel p false, ?_⟩
  · have bad : panelLink p true 0 = 0 := sure _ (live_panel p true)
    cases p <;> revert bad <;> decide
  · exact (show panelLink p false 0 = 0 from rfl)

theorem panel_own_row_cannot_decide :
    ¬ ∃ read : Finset (Fin 6) → Fin 6, ∀ p, RequiredLink (panel p) 2 (read (panel p 2)) := by
  rintro ⟨read, ok⟩
  have one : panelLink false false 2 = read (panel false 2) := ok false _ (live_panel false false)
  have two : panelLink true false 2 = read (panel true 2) := ok true _ (live_panel true false)
  exact (show (2 : Fin 6) ≠ 1 from by decide) (one.trans two.symm)

/-! ### Partial-Survival Extension (Uncertain Continuation) -/

/-- Cross-time identity account requiring survival for every member of the cohort
`survived : Finset A` of *guaranteed* survivors (earlier individuals outside `survived` are
permitted either to remain unmatched or to continue consistently with `E`). -/
structure PartialAccount {A B : Type*} (E : A → Finset B) (survived : Finset A)
    (I : Setoid (A ⊕ B)) : Prop where
  earlier : ∀ i j, I.r (.inl i) (.inl j) → i = j
  later : ∀ u v, I.r (.inr u) (.inr v) → u = v
  survival : ∀ i ∈ survived, ∃ u, I.r (.inl i) (.inr u)
  evidence : ∀ i u, I.r (.inl i) (.inr u) → u ∈ E i

/-- Equivalence relation on `A ⊕ B` matching the guaranteed-survivor cohort `survived` along `f`
and leaving all individuals outside `survived` unmatched. -/
def byPartialMap {A B : Type*} [DecidableEq A] (survived : Finset A) (f : ↥survived → B) :
    Setoid (A ⊕ B) :=
  Setoid.ker (fun x : A ⊕ B =>
    match x with
    | Sum.inl i => if h : i ∈ survived then (Sum.inr (f ⟨i, h⟩) : A ⊕ B) else Sum.inl i
    | Sum.inr u => Sum.inr u)

theorem partial_account_byMap {A B : Type*} [DecidableEq A] {E : A → Finset B}
    {survived : Finset A} {f : ↥survived → B}
    (inj : Function.Injective f) (ok : ∀ x : ↥survived, f x ∈ E x.val) :
    PartialAccount E survived (byPartialMap survived f) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i j h
    change (if hi : i ∈ survived then Sum.inr (f ⟨i, hi⟩) else Sum.inl i) =
      (if hj : j ∈ survived then Sum.inr (f ⟨j, hj⟩) else Sum.inl j) at h
    by_cases hi : i ∈ survived <;> by_cases hj : j ∈ survived <;>
      simp only [hi, hj, ↓reduceDIte] at h
    · exact congrArg Subtype.val (inj (Sum.inr.inj h))
    · exact (Sum.inr_ne_inl h).elim
    · exact (Sum.inl_ne_inr h).elim
    · exact Sum.inl.inj h
  · intro u v h
    exact Sum.inr.inj h
  · intro i hi
    refine ⟨f ⟨i, hi⟩, ?_⟩
    change (if h : i ∈ survived then Sum.inr (f ⟨i, h⟩) else Sum.inl i) = Sum.inr (f ⟨i, hi⟩)
    simp [hi]
  · intro i u h
    change (if hi : i ∈ survived then Sum.inr (f ⟨i, hi⟩) else Sum.inl i) = Sum.inr u at h
    by_cases hi : i ∈ survived <;> simp only [hi, ↓reduceDIte] at h
    · exact (Sum.inr.inj h) ▸ ok ⟨i, hi⟩
    · exact (Sum.inl_ne_inr h).elim

theorem partial_account_assignment {A B : Type*} {E : A → Finset B} {survived : Finset A}
    {I : Setoid (A ⊕ B)} (h : PartialAccount E survived I) :
    ∃ f : ↥survived → B, Function.Injective f ∧ (∀ x, f x ∈ E x.val) ∧
      ∀ (x : ↥survived) (u : B), I.r (.inl x.val) (.inr u) ↔ f x = u := by
  have hsurv : ∀ x : ↥survived, ∃ u, I.r (.inl x.val) (.inr u) := fun x => h.survival x.val x.property
  choose f hf using hsurv
  refine ⟨f, ?_, fun x => h.evidence _ _ (hf x), fun x u => ⟨?_, ?_⟩⟩
  · intro x y same
    exact Subtype.ext (h.earlier _ _ (I.trans (hf x) (I.symm (same.symm ▸ hf y))))
  · exact fun r => h.later _ _ (I.trans (I.symm (hf x)) r)
  · rintro rfl
    exact hf x

/-- **Partial-Survival Feasibility Criterion:** a partial-survival account on cohort `survived`
exists iff Hall's marriage condition holds on every subset `S ⊆ survived`. -/
theorem partial_accounts_iff {A B : Type*} [DecidableEq A] [DecidableEq B]
    (E : A → Finset B) (survived : Finset A) :
    (∃ I, PartialAccount E survived I) ↔ ∀ S ⊆ survived, S.card ≤ (S.biUnion E).card := by
  have hhall : Feasible (fun x : ↥survived => E x.val) ↔
      ∀ S ⊆ survived, S.card ≤ (S.biUnion E).card := by
    rw [feasible_iff_hall]
    constructor
    · intro h S hS
      let emb : ↥S ↪ ↥survived :=
        ⟨fun x => ⟨x.val, hS x.property⟩,
          fun _ _ hxy => Subtype.ext (congrArg (Subtype.val : ↥survived → A) hxy)⟩
      let T : Finset ↥survived := S.attach.map emb
      have hcardT : T.card = S.card := by simp [T]
      have hbiT : T.biUnion (fun x : ↥survived => E x.val) = S.biUnion E := by
        ext u
        constructor
        · intro hu
          obtain ⟨x, hxT, hux⟩ := Finset.mem_biUnion.mp hu
          obtain ⟨y, _, rfl⟩ := Finset.mem_map.mp hxT
          exact Finset.mem_biUnion.mpr ⟨y.val, y.property, hux⟩
        · intro hu
          obtain ⟨i, hiS, hui⟩ := Finset.mem_biUnion.mp hu
          exact Finset.mem_biUnion.mpr ⟨emb ⟨i, hiS⟩,
            Finset.mem_map.mpr ⟨⟨i, hiS⟩, Finset.mem_attach _ _, rfl⟩, hui⟩
      simpa only [hcardT, hbiT] using h T
    · intro h T
      let S : Finset A := T.map ⟨Subtype.val, Subtype.val_injective⟩
      have hsub : S ⊆ survived := by
        intro i hi
        obtain ⟨x, _, rfl⟩ := Finset.mem_map.mp hi
        exact x.property
      have hcardS : S.card = T.card := by simp [S]
      have hbiS : S.biUnion E = T.biUnion (fun x : ↥survived => E x.val) := by
        ext u
        simp [S]
      simpa only [hcardS, hbiS] using h S hsub
  rw [← hhall]
  constructor
  · rintro ⟨_, h⟩
    obtain ⟨f, inj, ok, _⟩ := partial_account_assignment h
    exact ⟨f, inj, ok⟩
  · rintro ⟨f, inj, ok⟩
    exact ⟨byPartialMap survived f, partial_account_byMap inj ok⟩

/-- Link `(a, b)` is forced under the guaranteed-survivor cohort `survived` if it holds in every
partial account on `survived`. -/
def PartialRequired {A B : Type*} (E : A → Finset B) (survived : Finset A) (a : A) (b : B) : Prop :=
  ∀ I, PartialAccount E survived I → I.r (.inl a) (.inr b)

/-- **Partial-Survival Forced-Link Characterization:** under the explicit feasibility premise
`existsPartial : ∃ I, PartialAccount E survived I` for the guaranteed-survivor cohort `survived`,
link `(a, b)` is forced across all partial accounts iff there is a Hall-tight certificate
`S ⊆ survived`. -/
theorem partial_required_iff_surviving_tight {A B : Type*} [DecidableEq A] [DecidableEq B]
    {E : A → Finset B} {survived : Finset A}
    (existsPartial : ∃ I, PartialAccount E survived I) (a : A) (b : B) :
    PartialRequired E survived a b ↔ ∃ S ⊆ survived, TightCertificate E a b S := by
  let E' : ↥survived → Finset B := fun x => E x.val
  have hEx' : ∃ I', Account E' I' := by
    obtain ⟨I, hI⟩ := existsPartial
    obtain ⟨f, inj, ok, _⟩ := partial_account_assignment hI
    exact ⟨byMap f, account_byMap inj ok⟩
  constructor
  · intro hreq
    have ha : a ∈ survived := by
      by_contra hnot
      obtain ⟨I, hI⟩ := existsPartial
      obtain ⟨f, inj, ok, _⟩ := partial_account_assignment hI
      have hrel := hreq (byPartialMap survived f) (partial_account_byMap inj ok)
      change (if h : a ∈ survived then Sum.inr (f ⟨a, h⟩) else Sum.inl a) = Sum.inr b at hrel
      simp [hnot] at hrel
    have hreq' : RequiredLink E' ⟨a, ha⟩ b := by
      intro I' hI'
      obtain ⟨f, inj, ok, hlink⟩ := account_assignment hI'
      have hrel := hreq (byPartialMap survived f) (partial_account_byMap inj ok)
      change (if h : a ∈ survived then Sum.inr (f ⟨a, h⟩) else Sum.inl a) = Sum.inr b at hrel
      simp only [ha, ↓reduceDIte, Sum.inr.injEq] at hrel
      exact (hlink ⟨a, ha⟩ b).mpr hrel
    obtain ⟨T, hTcard, hTmem, hTuniq⟩ := (continuity_required_iff_tight hEx' ⟨a, ha⟩ b).mp hreq'
    let S : Finset A := T.map ⟨Subtype.val, Subtype.val_injective⟩
    have hSsub : S ⊆ survived := by
      intro i hi
      obtain ⟨x, _, rfl⟩ := Finset.mem_map.mp hi
      exact x.property
    have hSbi : S.biUnion E = T.biUnion E' := by
      ext u
      simp [S, E']
    refine ⟨S, hSsub, ?_, ?_, ?_⟩
    · rw [hSbi, hTcard, Finset.card_map]
    · rwa [hSbi]
    · intro i hi hbi
      obtain ⟨x, hxT, rfl⟩ := Finset.mem_map.mp hi
      exact congrArg Subtype.val (hTuniq x hxT hbi)
  · rintro ⟨S, hSsub, hScard, hSmem, hSuniq⟩ I hI
    obtain ⟨i₀, hi₀S, hbi₀⟩ := Finset.mem_biUnion.mp hSmem
    have haS : a ∈ S := hSuniq i₀ hi₀S hbi₀ ▸ hi₀S
    have ha : a ∈ survived := hSsub haS
    obtain ⟨f, inj, ok, hlink⟩ := partial_account_assignment hI
    let emb : ↥S ↪ ↥survived :=
      ⟨fun x => ⟨x.val, hSsub x.property⟩,
        fun _ _ hxy => Subtype.ext (congrArg (Subtype.val : ↥survived → A) hxy)⟩
    let T : Finset ↥survived := S.attach.map emb
    have hTbi : T.biUnion E' = S.biUnion E := by
      ext u
      constructor
      · intro hu
        obtain ⟨x, hxT, hux⟩ := Finset.mem_biUnion.mp hu
        obtain ⟨y, _, rfl⟩ := Finset.mem_map.mp hxT
        exact Finset.mem_biUnion.mpr ⟨y.val, y.property, hux⟩
      · intro hu
        obtain ⟨i, hiS, hui⟩ := Finset.mem_biUnion.mp hu
        exact Finset.mem_biUnion.mpr ⟨emb ⟨i, hiS⟩,
          Finset.mem_map.mpr ⟨⟨i, hiS⟩, Finset.mem_attach _ _, rfl⟩, hui⟩
    have hcert' : TightCertificate E' ⟨a, ha⟩ b T := by
      refine ⟨?_, ?_, ?_⟩
      · rw [hTbi, hScard]
        simp [T]
      · rwa [hTbi]
      · intro x hxT hbx
        obtain ⟨y, _, rfl⟩ := Finset.mem_map.mp hxT
        exact Subtype.ext (hSuniq y.val y.property hbx)
    have hreq' : RequiredLink E' ⟨a, ha⟩ b :=
      (continuity_required_iff_tight hEx' ⟨a, ha⟩ b).mpr ⟨T, hcert'⟩
    have hfab : f ⟨a, ha⟩ = b := hreq' (byMap f) (account_byMap inj ok)
    exact (hlink ⟨a, ha⟩ b).mpr hfab

/-- **Partial Survival Dissolves the Hall Bottleneck:**
when the guaranteed-survivor cohort is restricted to `survived = {1, 2, 3, 4}` in `panel false`
(dropping person `0` from the tight Hall group `{0, 1, 2}`), person `2`'s forced successor
dissolves: there exist two consistent partial accounts `I₁, I₂` that both leave person `0`
unmatched while assigning `2 ↦ 1` and `2 ↦ 2` respectively, so neither link is forced. -/
theorem partial_survival_dissolves_bottleneck :
    let survived : Finset (Fin 5) := {1, 2, 3, 4}
    (∃ I₁ I₂, PartialAccount (panel false) survived I₁ ∧ PartialAccount (panel false) survived I₂ ∧
      (¬ ∃ j, I₁.r (.inl 0) (.inr j)) ∧ (¬ ∃ j, I₂.r (.inl 0) (.inr j)) ∧
      I₁.r (.inl 2) (.inr 1) ∧ I₂.r (.inl 2) (.inr 2)) ∧
    ¬ PartialRequired (panel false) survived 2 2 ∧
    ¬ PartialRequired (panel false) survived 2 1 := by
  dsimp only
  let survived : Finset (Fin 5) := {1, 2, 3, 4}
  let g₁ : Fin 5 → Fin 6 := ![5, 0, 1, 3, 4]
  let g₂ : Fin 5 → Fin 6 := ![5, 0, 2, 3, 4]
  have h1_inj_all : ∀ a b : Fin 5, a ∈ survived → b ∈ survived → g₁ a = g₁ b → a = b := by decide
  have h1_ok_all : ∀ a : Fin 5, a ∈ survived → g₁ a ∈ panel false a := by decide
  have h2_inj_all : ∀ a b : Fin 5, a ∈ survived → b ∈ survived → g₂ a = g₂ b → a = b := by decide
  have h2_ok_all : ∀ a : Fin 5, a ∈ survived → g₂ a ∈ panel false a := by decide
  have h1_inj : Function.Injective (fun x : ↥survived => g₁ x.val) :=
    fun x y h => Subtype.ext (h1_inj_all x.val y.val x.property y.property h)
  have h1_ok : ∀ x : ↥survived, g₁ x.val ∈ panel false x.val :=
    fun x => h1_ok_all x.val x.property
  have h2_inj : Function.Injective (fun x : ↥survived => g₂ x.val) :=
    fun x y h => Subtype.ext (h2_inj_all x.val y.val x.property y.property h)
  have h2_ok : ∀ x : ↥survived, g₂ x.val ∈ panel false x.val :=
    fun x => h2_ok_all x.val x.property
  let I₁ := byPartialMap survived (fun x : ↥survived => g₁ x.val)
  let I₂ := byPartialMap survived (fun x : ↥survived => g₂ x.val)
  have hI₁ : PartialAccount (panel false) survived I₁ := partial_account_byMap h1_inj h1_ok
  have hI₂ : PartialAccount (panel false) survived I₂ := partial_account_byMap h2_inj h2_ok
  have h0not : (0 : Fin 5) ∉ survived := by decide
  have h0_unmatched₁ : ¬ ∃ j, I₁.r (.inl 0) (.inr j) := by
    rintro ⟨j, hj⟩
    change (if h : (0 : Fin 5) ∈ survived then Sum.inr (g₁ 0) else Sum.inl 0) = Sum.inr j at hj
    simp only [h0not, ↓reduceDIte] at hj
    exact Sum.inl_ne_inr hj
  have h0_unmatched₂ : ¬ ∃ j, I₂.r (.inl 0) (.inr j) := by
    rintro ⟨j, hj⟩
    change (if h : (0 : Fin 5) ∈ survived then Sum.inr (g₂ 0) else Sum.inl 0) = Sum.inr j at hj
    simp only [h0not, ↓reduceDIte] at hj
    exact Sum.inl_ne_inr hj
  have h2mem : (2 : Fin 5) ∈ survived := by decide
  have hr₁ : I₁.r (.inl 2) (.inr 1) := by
    change (if h : (2 : Fin 5) ∈ survived then Sum.inr (g₁ 2) else Sum.inl 2) = Sum.inr 1
    simp [h2mem, g₁]
  have hr₂ : I₂.r (.inl 2) (.inr 2) := by
    change (if h : (2 : Fin 5) ∈ survived then Sum.inr (g₂ 2) else Sum.inl 2) = Sum.inr 2
    simp [h2mem, g₂]
  refine ⟨⟨I₁, I₂, hI₁, hI₂, h0_unmatched₁, h0_unmatched₂, hr₁, hr₂⟩, ?_, ?_⟩
  · intro hreq
    have hbad := hreq I₁ hI₁
    exact (by decide : (1 : Fin 6) ≠ 2) (hI₁.later 1 2 (I₁.trans (I₁.symm hr₁) hbad))
  · intro hreq
    have hbad := hreq I₂ hI₂
    exact (by decide : (2 : Fin 6) ≠ 1) (hI₂.later 2 1 (I₂.trans (I₂.symm hr₂) hbad))

/-! ## Section 3: Bridge II, Dynamic Adaptive Access and Raw-State Separation -/

/-- Adaptive interactive observation history of length `n` (newest pair first). -/
def histRun {W Q O R : Type*} (choose : List (Q × O) → Q)
    (act : W → List (Q × O) → Q → R) (read : R → O) (w : W) : ℕ → List (Q × O)
  | 0 => []
  | n + 1 =>
    let h := histRun choose act read w n
    let q := choose h
    (q, read (act w h q)) :: h

/-- Worlds `x` and `y` produce identical interactive traces under every adaptive policy up to depth `n`. -/
def SameThrough {W Q O R : Type*} (act : W → List (Q × O) → Q → R) (read : R → O)
    (x y : W) (n : ℕ) : Prop :=
  ∀ choose m, m ≤ n → histRun choose act read x m = histRun choose act read y m

private theorem histRun_length {W Q O R : Type*} (choose : List (Q × O) → Q)
    (act : W → List (Q × O) → Q → R) (read : R → O) (x : W) (n : ℕ) :
    (histRun choose act read x n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [histRun, ih]

private theorem histRun_switch_at {W Q O R : Type*} (choose : List (Q × O) → Q)
    (act : W → List (Q × O) → Q → R) (read : R → O) (x : W) (k : ℕ) (q : Q)
    (m : ℕ) (bound : m ≤ k) :
    histRun (fun h => if h.length = k then q else choose h) act read x m =
      histRun choose act read x m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have ne : m ≠ k := by omega
    simp only [histRun, ih (by omega), histRun_length, ite_eq_right ne]

/-- **Bridge II Reachable-History Indistinguishability Criterion:**
two worlds are adaptively indistinguishable through depth `n` iff their visible next replies
agree on every history reachable in `x` of length strictly less than `n`. -/
theorem dynamic_access_reachable_iff {W Q O R : Type*}
    (act : W → List (Q × O) → Q → R) (read : R → O) (x y : W) (n : ℕ) :
    SameThrough act read x y n ↔
      ∀ choose k, k < n → ∀ q,
        let h := histRun choose act read x k
        read (act x h q) = read (act y h q) := by
  constructor
  · intro same choose k small q
    let alt := fun h : List (Q × O) => if h.length = k then q else choose h
    have old := same alt k small.le
    have next := same alt (k + 1) small
    rw [histRun, histRun, ← old] at next
    have sw : histRun alt act read x k = histRun choose act read x k :=
      histRun_switch_at choose act read x k q k le_rfl
    rw [sw] at next
    have pick : alt (histRun choose act read x k) = q := by
      simp [alt, histRun_length]
    rw [pick] at next
    exact congrArg Prod.snd (List.cons.inj next).1
  · intro localLaw choose m bound
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [histRun, histRun, ← ih (by omega)]
      have eq := localLaw choose m bound (choose (histRun choose act read x m))
      dsimp only at eq
      rw [eq]

/-- Characterization of the exact first depth `n + 1` at which adaptive indistinguishability breaks. -/
theorem dynamic_access_first_leak {W Q O R : Type*}
    (act : W → List (Q × O) → Q → R) (read : R → O) (x y : W) (n : ℕ) :
    ¬ SameThrough act read x y (n + 1) ∧ SameThrough act read x y n ↔
      SameThrough act read x y n ∧ ∃ choose q,
        let h := histRun choose act read x n
        read (act x h q) ≠ read (act y h q) := by
  classical
  constructor
  · rintro ⟨fail, same⟩
    refine ⟨same, ?_⟩
    by_contra! no
    apply fail
    rw [dynamic_access_reachable_iff]
    intro choose k hk q
    by_cases now : k = n
    · subst k
      exact Classical.byContradiction (no choose q)
    · exact (dynamic_access_reachable_iff act read x y n).mp same choose k (by omega) q
  · rintro ⟨same, choose, q, leak⟩
    exact ⟨fun h => leak ((dynamic_access_reachable_iff act read x y (n + 1)).mp h choose n
      (Nat.lt_succ_self n) q), same⟩

/-- Raw transition rule differing only on an unreachable past containing a prior `true` reply. -/
def sleeping (w : Bool) (h : List (Unit × Bool)) (_ : Unit) : Bool :=
  match h with
  | [] => false
  | (_, v) :: _ => v && w

theorem dynamic_access_impossible_past :
    sleeping true [((), true)] () ≠ sleeping false [((), true)] () ∧
    ∀ n, SameThrough sleeping id true false n := by
  refine ⟨by decide, ?_⟩
  have sleep (choose : List (Unit × Bool) → Unit) (k : ℕ) (q : Unit) :
      sleeping true (histRun choose sleeping id true k) q = false := by
    induction k generalizing q with
    | zero => rfl
    | succ k ih =>
      rw [histRun]
      change (sleeping true _ _ && true) = false
      rw [ih]
      rfl
  intro n
  rw [dynamic_access_reachable_iff]
  intro choose k _ q
  dsimp only [id]
  rw [sleep choose k q]
  cases histRun choose sleeping id true k <;> simp [sleeping]

/-- Two worlds giving identical replies to every first query but revealing the hidden bit at step 2. -/
def delayed (w : Bool) (h : List (Unit × Bool)) (_ : Unit) : Bool :=
  if h.isEmpty then false else w

theorem dynamic_access_first_response_insufficient :
    SameThrough delayed id true false 1 ∧ ¬ SameThrough delayed id true false 2 := by
  have same : SameThrough delayed id true false 1 := by
    rw [dynamic_access_reachable_iff]
    intro choose k hk q
    have : k = 0 := by omega
    subst k
    rfl
  exact ⟨same, ((dynamic_access_first_leak delayed id true false 1).mpr
    ⟨same, fun _ => (), (), by decide⟩).1⟩

/-- Unrestricted date-revealing interactive channel acting directly on a temporal carrier's
`stateAt` map. -/
def carrierDirectChannel {W T : Type*} (stateAt : W → T → W × T) (date : W → ℤ)
    (w : W) (_h : List (T × ℤ)) (u : T) : ℤ :=
  date (stateAt w u).1

/-- Observation-restricted interactive channel acting on `stateAt`: its raw transition rule reads
`date (stateAt w u).1` whenever the preceding visible reply was `1`, yet every reachable run
starting from `[]` emits `0` forever. -/
def carrierSleepingChannel {W T : Type*} (stateAt : W → T → W × T) (date : W → ℤ)
    (w : W) (h : List (T × ℤ)) (u : T) : ℤ :=
  match h with
  | [] => 0
  | (_, v) :: _ => if v = 1 then date (stateAt w u).1 else 0

/-- Delayed interactive channel acting on `stateAt`: returns `0` on the first query and reveals
`date (stateAt w u).1` on subsequent queries. -/
def carrierDelayedChannel {W T : Type*} (stateAt : W → T → W × T) (date : W → ℤ)
    (w : W) (h : List (T × ℤ)) (u : T) : ℤ :=
  if h.isEmpty then 0 else date (stateAt w u).1

private theorem carrierDirectChannel_reveals_query1 {W T : Type*}
    (stateAt : W → T → W × T) (date : W → ℤ) (s : T)
    (hworld : ∀ w u, (stateAt w u).1 = w) {w₀ w₁ : W} (hdiff : date w₀ ≠ date w₁) :
    ¬ SameThrough (carrierDirectChannel stateAt date) id w₀ w₁ 1 := by
  intro hsame
  have eq := (dynamic_access_reachable_iff (carrierDirectChannel stateAt date) id w₀ w₁ 1).mp
    hsame (fun _ => s) 0 Nat.zero_lt_one s
  dsimp only [id, carrierDirectChannel] at eq
  rw [hworld w₀ s, hworld w₁ s] at eq
  exact hdiff eq

private theorem carrierSleepingChannel_hides_forever {W T : Type*}
    (stateAt : W → T → W × T) (date : W → ℤ) (s : T)
    (hworld : ∀ w u, (stateAt w u).1 = w) {w₀ w₁ : W} (hdiff : date w₀ ≠ date w₁) :
    carrierSleepingChannel stateAt date w₀ [(s, 1)] s ≠
      carrierSleepingChannel stateAt date w₁ [(s, 1)] s ∧
    ∀ n, SameThrough (carrierSleepingChannel stateAt date) id w₀ w₁ n := by
  have hzero (w : W) (choose : List (T × ℤ) → T) (k : ℕ) (q : T) :
      carrierSleepingChannel stateAt date w
        (histRun choose (carrierSleepingChannel stateAt date) id w k) q = 0 := by
    induction k generalizing q with
    | zero => rfl
    | succ k ih =>
      rw [histRun]
      change (if carrierSleepingChannel stateAt date w
          (histRun choose (carrierSleepingChannel stateAt date) id w k) _ = 1
        then date (stateAt w q).1 else 0) = 0
      rw [ih]
      simp
  refine ⟨?_, ?_⟩
  · simp [carrierSleepingChannel, hworld, hdiff]
  · intro n
    rw [dynamic_access_reachable_iff]
    intro choose k _ q
    dsimp only [id]
    rw [hzero w₀ choose k q]
    cases hrun : histRun choose (carrierSleepingChannel stateAt date) id w₀ k with
    | nil => rfl
    | cons hd tl =>
      have hhd : hd.2 = 0 := by
        cases k with
        | zero => simp [histRun] at hrun
        | succ k' =>
          simp only [histRun, List.cons.injEq] at hrun
          rw [← hrun.1]
          exact hzero w₀ choose k' _
      simp [carrierSleepingChannel, hhd]

private theorem carrierDelayedChannel_second_query {W T : Type*}
    (stateAt : W → T → W × T) (date : W → ℤ) (s : T)
    (hworld : ∀ w u, (stateAt w u).1 = w) {w₀ w₁ : W} (hdiff : date w₀ ≠ date w₁) :
    SameThrough (carrierDelayedChannel stateAt date) id w₀ w₁ 1 ∧
    ¬ SameThrough (carrierDelayedChannel stateAt date) id w₀ w₁ 2 := by
  have same1 : SameThrough (carrierDelayedChannel stateAt date) id w₀ w₁ 1 := by
    rw [dynamic_access_reachable_iff]
    intro choose k hk q
    have hk0 : k = 0 := by omega
    subst hk0
    rfl
  refine ⟨same1, ((dynamic_access_first_leak (carrierDelayedChannel stateAt date) id w₀ w₁ 1).mpr
    ⟨same1, fun _ => s, s, ?_⟩).1⟩
  dsimp only [id, histRun, carrierDelayedChannel]
  simp [hworld, hdiff]

/-- Concrete non-empty two-world agency on `Bool` where every world can actualize every world. -/
def twoWorldAgency : Agency Bool Bool where
  frame := KripkeFrame.universal Bool
  execute := fun _ m => some m
  sound := fun _ => trivial

/-- Concrete omniscient information frame on `Bool`. -/
def twoWorldInfo : KripkeFrame Bool where
  access w v := v = w

/-- Non-constant date function on the concrete two-world carrier `Bool`. -/
def twoWorldDate : Bool → ℤ := fun w => if w then 1 else 0

private theorem twoWorldAgency_omnipotent (w : Bool) : twoWorldAgency.OmnipotentAt w := by
  intro P ⟨v, _, hv⟩
  exact ⟨v, v, rfl, hv⟩

private theorem twoWorldInfo_omniscient (w : Bool) : OmniscientAt twoWorldInfo w := by
  intro P
  exact ⟨fun h => h w rfl, fun hw v hv => hv ▸ hw⟩

/-- **General Non-Empty Carrier Channel Separation:**
on any non-empty temporal carrier `M` from `one_bearer_two_readouts`, raw-state projections decode
every date function `date : W → ℤ`, while for any two worlds with distinct dates, explicit
channels on the same `M.life.stateAt` separate immediate query-1 disclosure (`carrierDirectChannel`),
permanent horizon-uniform hiding despite unreachable-past rule differences (`carrierSleepingChannel`),
and second-query disclosure (`carrierDelayedChannel`). -/
theorem wave5_general_carrier_channel_separation
    {W Move T : Type*} [LinearOrder T] [Nonempty W]
    (A : Agency W Move) (I : KripkeFrame W) (delay : ℕ)
    (power : ∀ w, A.OmnipotentAt w) (knowledge : ∀ w, OmniscientAt I w)
    {s t : T} (later : s < t) :
    ∃ M : TemporalEternity A I T (W × T),
      (incarnation delay).Realizes .christ ∧
      (incarnation delay).HasVia .christ .human FiniteGrowth ∧
      (∃ w : W, KnowsNow (M.life.stateAt w)) ∧
      (∀ w, KnowsNow (M.life.stateAt w)) ∧
      (∀ date : W → ℤ, ∃ read : W × T → ℤ, ∀ w u, read (M.life.stateAt w u) = date w) ∧
      (∀ (date : W → ℤ) (w₀ w₁ : W), date w₀ ≠ date w₁ →
        ¬ SameThrough (carrierDirectChannel M.life.stateAt date) id w₀ w₁ 1 ∧
        (carrierSleepingChannel M.life.stateAt date w₀ [(s, 1)] s ≠
          carrierSleepingChannel M.life.stateAt date w₁ [(s, 1)] s ∧
          ∀ n, SameThrough (carrierSleepingChannel M.life.stateAt date) id w₀ w₁ n) ∧
        (SameThrough (carrierDelayedChannel M.life.stateAt date) id w₀ w₁ 1 ∧
          ¬ SameThrough (carrierDelayedChannel M.life.stateAt date) id w₀ w₁ 2)) := by
  obtain ⟨_, M, facts⟩ := one_bearer_two_readouts A I delay power knowledge later
  have subject := (chalcedonian_logical_consistency delay).2.1
  have hnow : ∀ w, KnowsNow (M.life.stateAt w) := fun w => by
    obtain ⟨_, _, _, _, _, _, _, now, _⟩ := facts w
    exact now
  have hworld : ∀ w u, (M.life.stateAt w u).1 = w := fun w u => by
    obtain ⟨_, _, _, _, world, _⟩ := facts w
    exact (world u).2
  obtain ⟨w_ex⟩ := ‹Nonempty W›
  refine ⟨M, subject, ((incarnation delay).qualified_predications subject).2.2.1,
    ⟨w_ex, hnow w_ex⟩, hnow,
    fun date => ⟨fun x => date x.1, fun w u => congrArg date (hworld w u)⟩,
    fun date w₀ w₁ hdiff =>
      ⟨carrierDirectChannel_reveals_query1 M.life.stateAt date s hworld hdiff,
       carrierSleepingChannel_hides_forever M.life.stateAt date s hworld hdiff,
       carrierDelayedChannel_second_query M.life.stateAt date s hworld hdiff⟩⟩

/-- **Concrete Same-Carrier Raw Temporal State vs. Accessible Observation Separation:**
on a single non-empty concrete two-world Chalcedonian temporal carrier `M` produced by
`one_bearer_two_readouts` (`W = Bool`, `T = ℤ`), raw-state projections decode `twoWorldDate`, yet
specified interactive channels on that exact same `M.life.stateAt` separate immediate query-1
disclosure (`carrierDirectChannel`), permanent adaptive invisibility despite unreachable-past rule
differences (`carrierSleepingChannel`), and second-query disclosure (`carrierDelayedChannel`). -/
theorem wave5_raw_state_vs_accessible_observation_separation (delay : ℕ) :
    ∃ M : TemporalEternity twoWorldAgency twoWorldInfo ℤ (Bool × ℤ),
      (incarnation delay).Realizes .christ ∧
      (incarnation delay).HasVia .christ .human FiniteGrowth ∧
      (∀ w : Bool, KnowsNow (M.life.stateAt w)) ∧
      twoWorldDate false ≠ twoWorldDate true ∧
      (∃ read : Bool × ℤ → ℤ, ∀ w u, read (M.life.stateAt w u) = twoWorldDate w) ∧
      ¬ SameThrough (carrierDirectChannel M.life.stateAt twoWorldDate) id false true 1 ∧
      (carrierSleepingChannel M.life.stateAt twoWorldDate false [(0, 1)] 0 ≠
        carrierSleepingChannel M.life.stateAt twoWorldDate true [(0, 1)] 0 ∧
        ∀ n, SameThrough (carrierSleepingChannel M.life.stateAt twoWorldDate) id false true n) ∧
      (SameThrough (carrierDelayedChannel M.life.stateAt twoWorldDate) id false true 1 ∧
        ¬ SameThrough (carrierDelayedChannel M.life.stateAt twoWorldDate) id false true 2) := by
  obtain ⟨_, M, facts⟩ := one_bearer_two_readouts twoWorldAgency twoWorldInfo delay
    twoWorldAgency_omnipotent twoWorldInfo_omniscient (by decide : (0 : ℤ) < 1)
  have subject := (chalcedonian_logical_consistency delay).2.1
  have hnow : ∀ w : Bool, KnowsNow (M.life.stateAt w) := fun w => by
    obtain ⟨_, _, _, _, _, _, _, now, _⟩ := facts w
    exact now
  have hworld : ∀ w u, (M.life.stateAt w u).1 = w := fun w u => by
    obtain ⟨_, _, _, _, world, _⟩ := facts w
    exact (world u).2
  have hdiff : twoWorldDate false ≠ twoWorldDate true := by decide
  refine ⟨M, subject, ((incarnation delay).qualified_predications subject).2.2.1,
    hnow, hdiff,
    ⟨fun x => twoWorldDate x.1, fun w u => congrArg twoWorldDate (hworld w u)⟩,
    carrierDirectChannel_reveals_query1 M.life.stateAt twoWorldDate 0 hworld hdiff,
    carrierSleepingChannel_hides_forever M.life.stateAt twoWorldDate 0 hworld hdiff,
    carrierDelayedChannel_second_query M.life.stateAt twoWorldDate 0 hworld hdiff⟩

/-! ## Section 4: Bridge III, Lawful Public Choice and Unique Credentials -/

/-- Action `a` is safe given report `v` if it is permitted in every world compatible with `v`. -/
def safeAction {W V A : Type*} (can : W → V → Prop) (permit : W → A → Prop) (v : V) (a : A) : Prop :=
  ∀ w, can w v → permit w a

/-- **Bridge III Masked Equivariant Action Criterion:**
an equivariant deterministic action rule safe across all worlds compatible with each report exists
iff every report admits a safe action fixed by its entire stabilizer. -/
theorem public_choice_common_action_iff (G : Type*) [Group G] {W V A : Type*}
    [MulAction G W] [MulAction G V] [MulAction G A]
    (can : W → V → Prop) (permit : W → A → Prop)
    (reports : ∀ (g : G) w v, can w v → can (g • w) (g • v))
    (law : ∀ (g : G) w a, permit w a → permit (g • w) (g • a)) :
    (∃ act : V → A, (∀ w v, can w v → permit w (act v)) ∧
      ∀ (g : G) v, act (g • v) = g • act v) ↔
    ∀ v, ∃ a, (∀ w, can w v → permit w a) ∧ ∀ g : G, g • v = v → g • a = a := by
  have transport : ∀ (g : G) v a, safeAction can permit v a →
      safeAction can permit (g • v) (g • a) := by
    intro g v a ok w seen
    have prior := reports g⁻¹ w _ seen
    rw [inv_smul_smul] at prior
    simpa only [smul_inv_smul] using law g _ a (ok _ prior)
  refine Iff.trans ?_ (selector_iff G (safeAction can permit) transport)
  exact ⟨fun ⟨f, h, e⟩ => ⟨f, fun v w => h w v, e⟩, fun ⟨f, h, e⟩ => ⟨f, fun w v => h v w, e⟩⟩

/-- A unique equivariant credential is automatically fixed by every stabilizer symmetry. -/
theorem unique_bearer_fixed (G : Type*) [Group G] {S Person : Type*}
    [MulAction G S] [MulAction G Person]
    (worthy : S → Person → Prop) (one : ∀ s, ∃! p, worthy s p)
    (respects : ∀ (g : G) s p, worthy s p → worthy (g • s) (g • p))
    {s : S} {p : Person} (hp : worthy s p) (g : G) (hs : g • s = s) :
    g • p = p :=
  (one s).unique (hs ▸ respects g s p hp) hp

/-- Pairing an equivariant action selector with a uniquely worthy executor neither adds nor removes
symmetry obstructions. -/
theorem credential_equivariant_iff (G : Type*) [Group G] {S A Person : Type*}
    [MulAction G S] [MulAction G A] [MulAction G Person]
    (worthy : S → Person → Prop) (allowed : S → A → Prop)
    (one : ∀ s, ∃! p, worthy s p)
    (respects : ∀ (g : G) s p, worthy s p → worthy (g • s) (g • p)) :
    (∃ f : S → Person × A, (∀ s, worthy s (f s).1 ∧ allowed s (f s).2) ∧
      ∀ (g : G) s, f (g • s) = g • f s) ↔
    (∃ f : S → A, (∀ s, allowed s (f s)) ∧ ∀ (g : G) s, f (g • s) = g • f s) := by
  constructor
  · rintro ⟨f, valid, cov⟩
    exact ⟨fun s => (f s).2, fun s => (valid s).2, fun g s => congrArg Prod.snd (cov g s)⟩
  · rintro ⟨f, valid, cov⟩
    choose who ok using fun s => (one s).exists
    refine ⟨fun s => (who s, f s), fun s => ⟨ok s, valid s⟩, fun g s => ?_⟩
    exact Prod.ext ((one _).unique (ok _) (respects g s _ (ok s))) (cov g s)

/-- **Bridge III Named-Actor Equivariant Choice Criterion:**
combining unique equivariant credentials with partial-report masking reduces existence of a
named-actor equivariant policy to the per-report stabilizer fixed-point condition. -/
theorem public_choice_named_actor_iff (G : Type*) [Group G] {W V A P : Type*}
    [MulAction G W] [MulAction G V] [MulAction G A] [MulAction G P]
    (can : W → V → Prop) (permit : W → A → Prop)
    (worthy : V → P → Prop) (one : ∀ v, ∃! p, worthy v p)
    (respects : ∀ (g : G) v p, worthy v p → worthy (g • v) (g • p))
    (reports : ∀ (g : G) w v, can w v → can (g • w) (g • v))
    (law : ∀ (g : G) w a, permit w a → permit (g • w) (g • a)) :
    (∃ f : V → P × A, (∀ v, worthy v (f v).1 ∧ safeAction can permit v (f v).2) ∧
      ∀ (g : G) v, f (g • v) = g • f v) ↔
    ∀ v, ∃ a, safeAction can permit v a ∧ ∀ g : G, g • v = v → g • a = a := by
  rw [credential_equivariant_iff G worthy (safeAction can permit) one respects]
  refine Iff.trans ?_ (public_choice_common_action_iff G can permit reports law)
  exact ⟨fun ⟨f, h, e⟩ => ⟨f, fun w v => h v w, e⟩, fun ⟨f, h, e⟩ => ⟨f, fun v w => h w v, e⟩⟩

/-- Pairwise compatible worlds can still forbid any common safe action across three rivals. -/
theorem pairwise_actions_fail :
    (∀ i j : Fin 3, ∃ k : Fin 3, k ≠ i ∧ k ≠ j) ∧
      ¬ ∃ k : Fin 3, safeAction (fun _ _ => True) (fun i a => a ≠ i) () k :=
  ⟨by decide, fun ⟨k, h⟩ => h k trivial rfl⟩

/-! ## Section 5: Bridge IV, Exchange Relabeling Networks and Forgetful Obstructions -/

/-- Parity-tracked walk along an exchange relation `edge` between record descriptions. -/
inductive ExchangeWalk {V : Type*} (edge : V → V → Prop) : V → V → Bool → Prop where
  | stay (x) : ExchangeWalk edge x x false
  | cross {x y} : edge x y → ExchangeWalk edge x y true
  | rev {x y p} : ExchangeWalk edge x y p → ExchangeWalk edge y x p
  | join {x y z p q} : ExchangeWalk edge x y p → ExchangeWalk edge y z q →
      ExchangeWalk edge x z (p ^^ q)

/-- Connected components generated by `ExchangeWalk`. -/
def exchangeConnected {V : Type*} (edge : V → V → Prop) : Setoid V where
  r x y := ∃ p, ExchangeWalk edge x y p
  iseqv := ⟨fun x => ⟨false, .stay x⟩, fun ⟨p, h⟩ => ⟨p, .rev h⟩,
    fun ⟨p, h⟩ ⟨q, k⟩ => ⟨p ^^ q, .join h k⟩⟩

/-- A deterministic binary selector `f` respects every exchange edge by flipping its bit. -/
def RespectsExchange {V : Type*} (edge : V → V → Prop) (f : V → Bool) : Prop :=
  ∀ x y, edge x y → f y = !(f x)

theorem exchangeWalk_along {V : Type*} (edge : V → V → Prop) {f : V → Bool}
    (ok : RespectsExchange edge f) {x y : V} {p : Bool} (walk : ExchangeWalk edge x y p) :
    f y = (f x ^^ p) := by
  induction walk with
  | stay => simp
  | cross h => simpa using ok _ _ h
  | @rev x y p _ ih =>
    rw [ih]
    cases p <;> cases f x <;> rfl
  | @join x y z p q _ _ ih ij =>
    rw [ij, ih]
    cases p <;> cases q <;> cases f x <;> rfl

/-- **Bridge IV Exchange Orientation Criterion:**
an exchange-flipping selector exists on `edge` iff no record lies on an odd-parity closed walk. -/
theorem exchange_orientation_iff {V : Type*} (edge : V → V → Prop) :
    (∃ f, RespectsExchange edge f) ↔ ∀ x, ¬ ExchangeWalk edge x x true := by
  classical
  constructor
  · rintro ⟨f, ok⟩ x walk
    have bad := exchangeWalk_along edge ok walk
    cases e : f x <;> rw [e] at bad <;> contradiction
  · intro no
    let cls := fun x => Quotient.mk (exchangeConnected edge) x
    let base := fun x => (cls x).out
    have paths : ∀ x, ∃ p, ExchangeWalk edge (base x) x p :=
      fun x => Quotient.exact (Quotient.out_eq (cls x))
    choose f hf using paths
    refine ⟨f, ?_⟩
    intro x y xy
    have same : cls x = cls y := Quotient.sound (s := exchangeConnected edge) ⟨true, .cross xy⟩
    have fixed : base x = base y := congrArg Quotient.out same
    have hy := hf y
    rw [← fixed] at hy
    have loop := ExchangeWalk.join (ExchangeWalk.join (hf x) (.cross xy)) (.rev hy)
    cases ex : f x <;> cases ey : f y <;> try rfl
    all_goals
      rw [ex, ey] at loop
      exact (no _ loop).elim

/-- Combines the balanced qubit flip symmetry with the graph-parity criterion on side records. -/
theorem exchange_balanced_tags {V : Type*} (edge : V → V → Prop) :
    Related (qubitState false) (qubitState false) (Device.measure Z) (Device.measure Z) flip ∧
    (∀ b, (Device.measure Z).prob (qubitState false) b = 1 / 2) ∧
    ((∃ pick : V → Bool, ∀ v w, edge v w → pick w = flip (pick v)) ↔
      ∀ x, ¬ ExchangeWalk edge x x true) :=
  ⟨balanced_symmetry, balanced_probability, exchange_orientation_iff edge⟩

/-- Complete graph on `Fin 3` admits no exchange-respecting binary orientation. -/
theorem exchange_triangle :
    let E := fun i j : Fin 3 => i ≠ j
    (∀ i j, E i j → i ≠ j) ∧ ¬ ∃ f, RespectsExchange E f := by
  intro E
  refine ⟨fun _ _ e => e, ?_⟩
  rw [exchange_orientation_iff]
  intro clean
  have a : ExchangeWalk E 0 1 true := .cross (by decide)
  have b : ExchangeWalk E 1 2 true := .cross (by decide)
  have c : ExchangeWalk E 2 0 true := .cross (by decide)
  exact clean 0 ((a.join b).join c)

/-- Every consistent orientation is paired with its flipped complement. -/
theorem exchange_reverse_also {V : Type*} (edge : V → V → Prop) {f : V → Bool}
    (ok : RespectsExchange edge f) (v : V) :
    RespectsExchange edge (fun x => !(f x)) ∧ (fun x => !(f x)) v ≠ f v := by
  constructor
  · intro i j e
    exact congrArg Bool.not (ok i j e)
  · change (!(f v)) ≠ f v
    cases f v <;> decide

/-- Distinct ordered pairs in `Fin 3 × Fin 3` before forgetting the second coordinate. -/
abbrev OrderedPair := {p : Fin 3 × Fin 3 // p.1 ≠ p.2}

/-- Coordinate swap involution on `OrderedPair`. -/
def exchangePair (p : OrderedPair) : OrderedPair :=
  ⟨(p.val.2, p.val.1), p.property.symm⟩

/-- **Forgetful Triangle Obstruction:**
forgetting the second coordinate collapses distinct ordered pairs that share a first coordinate
(such as `(0, 1)` and `(0, 2)`), turning an orientable fixed-point-free involution on six ordered
pairs into a non-orientable 3-cycle even though every pair stays distinct from its own swap partner
(`p.val.1 ≠ (exchangePair p).val.1`). -/
theorem forgetful_triangle :
    Function.Involutive exchangePair ∧
    (∀ p : OrderedPair, p.val.1 ≠ (exchangePair p).val.1) ∧
    (∃ f : OrderedPair → Bool, ∀ p, f (exchangePair p) = !(f p)) ∧
    ¬ ∃ g : Fin 3 → Bool, ∀ p : OrderedPair, g (exchangePair p).val.1 = !(g p.val.1) := by
  refine ⟨fun _ => rfl, fun p => p.property, ⟨fun p => decide (p.val.1 < p.val.2), ?_⟩, ?_⟩
  · intro p
    rcases lt_or_gt_of_ne p.property with lt | gt
    · simp [exchangePair, lt, lt.asymm]
    · simp [exchangePair, gt, gt.asymm]
  · rintro ⟨g, ok⟩
    exact exchange_triangle.2 ⟨g, fun x y h => ok ⟨(x, y), h⟩⟩

/-- Orientation `f` extends a set of pinned anchor constraints `pin`. -/
def ExtendsAnchors {V : Type*} (edge : V → V → Prop) (pin : V → Bool → Prop) (f : V → Bool) :
    Prop :=
  RespectsExchange edge f ∧ ∀ x b, pin x b → f x = b

/-- Anchor constraints agree by walk parity across every path in `edge`. -/
def AnchorsAgree {V : Type*} (edge : V → V → Prop) (pin : V → Bool → Prop) : Prop :=
  ∀ x y a b p, pin x a → pin y b → ExchangeWalk edge x y p → b = (a ^^ p)

/-- Record `x` lies in a connected component containing at least one anchor. -/
def AnchorReached {V : Type*} (edge : V → V → Prop) (pin : V → Bool → Prop) (x : V) : Prop :=
  ∃ y b, (exchangeConnected edge).r x y ∧ pin y b

private theorem exchangeConnected_iff {V : Type*} (edge : V → V → Prop) {x y : V}
    (h : edge x y) (z : V) :
    (exchangeConnected edge).r x z ↔ (exchangeConnected edge).r y z := by
  have t : (exchangeConnected edge).r x y := ⟨true, .cross h⟩
  exact ⟨fun r => (exchangeConnected edge).trans ((exchangeConnected edge).symm t) r,
    fun r => (exchangeConnected edge).trans t r⟩

/-- **Anchor Extension Criterion:** pinned anchors extend to an exchange-respecting orientation
iff `edge` has no odd closed walks and all anchors agree by walk parity. -/
theorem exchange_extend_iff {V : Type*} (edge : V → V → Prop) (pin : V → Bool → Prop) :
    (∃ f, ExtendsAnchors edge pin f) ↔
      (∀ x, ¬ ExchangeWalk edge x x true) ∧ AnchorsAgree edge pin := by
  classical
  constructor
  · rintro ⟨f, ok, hits⟩
    refine ⟨(exchange_orientation_iff edge).mp ⟨f, ok⟩, ?_⟩
    intro x y a b p ha hb path
    rw [← hits _ _ ha, ← hits _ _ hb]
    exact exchangeWalk_along edge ok path
  · rintro ⟨clean, consistent⟩
    obtain ⟨f, ok⟩ := (exchange_orientation_iff edge).mpr clean
    let need (x : V) := ∃ y b, (exchangeConnected edge).r x y ∧ pin y b ∧ f y ≠ b
    refine ⟨fun x => if need x then !(f x) else f x, ?_, ?_⟩
    · intro x y h
      have eq : need x ↔ need y := by
        unfold need
        simp only [exchangeConnected_iff edge h]
      simp only [← eq, ok x y h]
      split <;> rfl
    · intro x a ha
      change (if need x then !(f x) else f x) = a
      by_cases hn : need x
      · rw [ite_eq_left hn]
        obtain ⟨y, b, ⟨p, walk⟩, hb, ne⟩ := hn
        have change : f x ≠ a := by
          intro eq
          apply ne
          rw [exchangeWalk_along edge ok walk, eq, consistent x y a b p ha hb walk]
        cases e : f x <;> cases a <;> first | rfl | exact (change e).elim
      · rw [ite_eq_right hn]
        exact Classical.byContradiction fun conflict =>
          hn ⟨x, a, (exchangeConnected edge).refl x, ha, conflict⟩

/-- **Unique Anchor Extension Criterion:** pinned anchors determine a unique orientation iff they
are parity-consistent on an odd-cycle-free graph and meet every connected component. -/
theorem exchange_unique_extension_iff {V : Type*} (edge : V → V → Prop) (pin : V → Bool → Prop) :
    (∃! f, ExtendsAnchors edge pin f) ↔
      ((∀ x, ¬ ExchangeWalk edge x x true) ∧ AnchorsAgree edge pin) ∧
        ∀ x, AnchorReached edge pin x := by
  classical
  constructor
  · rintro ⟨f, valid, unique⟩
    refine ⟨(exchange_extend_iff edge pin).mp ⟨f, valid⟩, ?_⟩
    intro x
    by_contra unhit
    let g (y : V) := if (exchangeConnected edge).r y x then !(f y) else f y
    have also : ExtendsAnchors edge pin g := by
      constructor
      · intro i j e
        unfold g
        rw [exchangeConnected_iff edge e x, valid.1 i j e]
        split <;> rfl
      · intro i b hi
        have apart : ¬ (exchangeConnected edge).r i x :=
          fun r => unhit ⟨i, b, (exchangeConnected edge).symm r, hi⟩
        exact (ite_eq_right apart).trans (valid.2 i b hi)
    have impossible : g x = f x := congrFun (unique g also) x
    unfold g at impossible
    rw [ite_eq_left ((exchangeConnected edge).refl x)] at impossible
    cases eq : f x <;> rw [eq] at impossible <;> contradiction
  · rintro ⟨can, reach⟩
    obtain ⟨f, valid⟩ := (exchange_extend_iff edge pin).mpr can
    refine ⟨f, valid, ?_⟩
    intro g other
    funext x
    obtain ⟨y, b, ⟨_, path⟩, hb⟩ := reach x
    rw [exchangeWalk_along edge other.1 (.rev path), exchangeWalk_along edge valid.1 (.rev path),
      other.2 _ _ hb, valid.2 _ _ hb]

/-- Joining Bridge II and Bridge IV: flipping a selector across two worlds on a finite adaptive
history requires a reachable reply difference strictly before horizon `n`. -/
theorem selection_requires_leak {W Q O R : Type*}
    (act : W → List (Q × O) → Q → R) (read : R → O)
    (choose : List (Q × O) → Q) (pick : List (Q × O) → Bool)
    (x y : W) (n : ℕ)
    (exchange : pick (histRun choose act read y n) = !(pick (histRun choose act read x n))) :
    ∃ k < n, let h := histRun choose act read x k
      read (act x h (choose h)) ≠ read (act y h (choose h)) := by
  classical
  by_contra! no
  have agree (m : ℕ) (le : m ≤ n) :
      histRun choose act read x m = histRun choose act read y m := by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [histRun, histRun, ← ih (by omega)]
      let h := histRun choose act read x m
      have eq : read (act x h (choose h)) = read (act y h (choose h)) :=
        Classical.byContradiction (no m le)
      rw [eq]
  rw [← agree n le_rfl] at exchange
  cases e : pick (histRun choose act read x n) <;> rw [e] at exchange <;> contradiction

/-! ## Section 6: Bridge V, Partial Readouts and Two-Arm Visibility Frontier -/

/-- Two-arm pure conditional tag states normalized in `ℂ^E`. -/
def NormalizedTags {E : Type*} [Fintype E] (t : Bool → E → ℂ) : Prop :=
  ∀ b, t b ⬝ᵥ star (t b) = 1

/-- Complex inner overlap between the two conditional arm tags. -/
def tagOverlap {E : Type*} [Fintype E] (t : Bool → E → ℂ) : ℂ :=
  t false ⬝ᵥ star (t true)

/-- Unconditional two-arm interferometric fringe visibility `‖⟨t_false | t_true⟩‖`. -/
def tagVisibility {E : Type*} [Fintype E] (t : Bool → E → ℂ) : ℝ :=
  ‖tagOverlap t‖

/-- Born probability law induced on outcomes `W` after tracing out residual space `R`. -/
def tagLaw {W R : Type*} [Fintype R] (x : W × R → ℂ) (w : W) : ℝ :=
  ∑ r, ‖x (w, r)‖ ^ 2

/-- Bhattacharyya affinity `∑ w, √(p w) * √(q w)` between two finite laws. -/
def lawAffinity {W : Type*} [Fintype W] (p q : W → ℝ) : ℝ :=
  ∑ w, Real.sqrt (p w) * Real.sqrt (q w)

/-- Total variation distance `(∑ w, |p w - q w|) / 2` between two finite laws. -/
def lawVariation {W : Type*} [Fintype W] (p q : W → ℝ) : ℝ :=
  (∑ w, |p w - q w|) / 2

/-- A finite real probability distribution summing to `1`. -/
def FiniteProbLaw {W : Type*} [Fintype W] (p : W → ℝ) : Prop :=
  (∀ w, 0 ≤ p w) ∧ ∑ w, p w = 1

/-- Stinespring dilation readout of a finite Kraus device `M` on conditional tags `t`. -/
def deviceReadout {E R W : Type*} [Fintype E] [DecidableEq E] [Fintype R] [Fintype W]
    (M : Device E R W) (t : Bool → E → ℂ) (b : Bool) : W × R → ℂ :=
  M.dilation *ᵥ t b

private theorem complex_mul_star_eq_norm_sq (x : ℂ) :
    x * star x = ((‖x‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

private theorem dotProduct_star_eq_sum_norm_sq {E : Type*} [Fintype E] (x : E → ℂ) :
    x ⬝ᵥ star x = ((∑ i, ‖x i‖ ^ 2 : ℝ) : ℂ) := by
  simp only [dotProduct, Pi.star_apply, complex_mul_star_eq_norm_sq, Complex.ofReal_sum]

private theorem complex_cs {E : Type*} [Fintype E] (x y : E → ℂ) :
    ‖x ⬝ᵥ star y‖ ≤ Real.sqrt (∑ i, ‖x i‖ ^ 2) * Real.sqrt (∑ i, ‖y i‖ ^ 2) := by
  unfold dotProduct
  refine (norm_sum_le _ _).trans ?_
  simp only [Pi.star_apply, norm_mul, norm_star]
  exact Real.sum_mul_le_sqrt_mul_sqrt univ _ _

private theorem isometry_preserves_overlap {E R : Type*} [Fintype E] [DecidableEq E] [Fintype R]
    (U : Matrix R E ℂ) (h : Uᴴ * U = 1) (x y : E → ℂ) :
    (U *ᵥ x) ⬝ᵥ star (U *ᵥ y) = x ⬝ᵥ star y := by
  rw [dotProduct_comm, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, h,
    one_mulVec, dotProduct_comm]

theorem tagLaw_probability {W R : Type*} [Fintype W] [Fintype R]
    {x : W × R → ℂ} (hx : x ⬝ᵥ star x = 1) : FiniteProbLaw (tagLaw x) := by
  refine ⟨fun w => sum_nonneg fun r _ => sq_nonneg _, ?_⟩
  apply Complex.ofReal_injective
  rw [dotProduct_star_eq_sum_norm_sq, Fintype.sum_prod_type] at hx
  rw [Complex.ofReal_one]
  exact hx

theorem tag_report_bound {W R : Type*} [Fintype W] [Fintype R] (t : Bool → W × R → ℂ) :
    tagVisibility t ≤ lawAffinity (tagLaw (t false)) (tagLaw (t true)) := by
  unfold tagVisibility tagOverlap dotProduct
  rw [Fintype.sum_prod_type]
  refine (norm_sum_le _ _).trans (sum_le_sum fun w _ => ?_)
  exact complex_cs (fun r => t false (w, r)) (fun r => t true (w, r))

theorem deviceReadout_invariant {E R W : Type*} [Fintype E] [DecidableEq E] [Fintype R] [Fintype W]
    (M : Device E R W) {t : Bool → E → ℂ} (h : NormalizedTags t) :
    NormalizedTags (deviceReadout M t) ∧ tagVisibility (deviceReadout M t) = tagVisibility t := by
  unfold NormalizedTags tagVisibility tagOverlap deviceReadout
  simp only [isometry_preserves_overlap _ M.isometry, and_true]
  exact h

/-- Pure-real two-level residual qubit with prescribed inner overlap `s ∈ [0, 1]`. -/
def envKet (s : ℝ) (b : Bool) (i : Bool) : ℂ :=
  match b, i with
  | false, false => 1
  | false, true => 0
  | true, false => (s : ℂ)
  | true, true => (Real.sqrt (1 - s ^ 2) : ℂ)

private theorem envKet_overlap {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (a b : Bool) :
    envKet s a ⬝ᵥ star (envKet s b) = if a = b then 1 else (s : ℂ) := by
  have h1s : 0 ≤ 1 - s ^ 2 := by nlinarith [hs.1, hs.2]
  have hsq : (Real.sqrt (1 - s ^ 2) : ℂ) * (Real.sqrt (1 - s ^ 2) : ℂ) = (1 - s ^ 2 : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt h1s
  cases a <;> cases b <;> simp [dotProduct, envKet]
  · linear_combination hsq

/-- Lift two single-arm calibration laws `p` with residual qubit overlap `s` into `W × Bool → ℂ`. -/
def liftTagLaw {W : Type*} (p : Bool → W → ℝ) (s : ℝ) (b : Bool) (wr : W × Bool) : ℂ :=
  (Real.sqrt (p b wr.1) : ℂ) * envKet s b wr.2

private theorem liftTagLaw_row_inner {W : Type*} (p : Bool → W → ℝ)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (a b : Bool) (w : W) :
    (fun i => liftTagLaw p s a (w, i)) ⬝ᵥ star (fun i => liftTagLaw p s b (w, i)) =
      ((Real.sqrt (p a w) * Real.sqrt (p b w) : ℝ) : ℂ) *
        (if a = b then 1 else (s : ℂ)) := by
  rw [← envKet_overlap hs a b]
  simp only [dotProduct, liftTagLaw, Pi.star_apply, star_mul, Complex.star_def,
    Complex.conj_ofReal, Complex.ofReal_mul, mul_sum]
  exact sum_congr rfl fun _ _ => by ring

private theorem lawAffinity_nonneg {W : Type*} [Fintype W] (p q : W → ℝ) :
    0 ≤ lawAffinity p q :=
  sum_nonneg fun _ _ => mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

/-- **Exact Two-Arm Calibration Visibility Interval:**
given fixed single-arm calibration laws `p false, p true`, attainable visibilities fill the exact
closed interval `[0, lawAffinity (p false) (p true)]`, realized with a single residual qubit. -/
theorem two_arm_calibration_iff {W : Type*} [Fintype W]
    (p : Bool → W → ℝ) (hp : ∀ b, FiniteProbLaw (p b)) (v : ℝ) :
    (∃ t : Bool → W × Bool → ℂ, NormalizedTags t ∧
      (∀ b, tagLaw (t b) = p b) ∧ tagVisibility t = v) ↔
      0 ≤ v ∧ v ≤ lawAffinity (p false) (p true) := by
  constructor
  · rintro ⟨t, _, same, rfl⟩
    refine ⟨norm_nonneg _, ?_⟩
    simpa only [same] using tag_report_bound t
  · rintro ⟨hv, bound⟩
    let f := lawAffinity (p false) (p true)
    have ratio : ∃ s ∈ Set.Icc (0 : ℝ) 1, f * s = v := by
      rcases (lawAffinity_nonneg (p false) (p true)).eq_or_lt with h | h
      · exact ⟨0, ⟨le_rfl, zero_le_one⟩, by rw [mul_zero]; exact le_antisymm hv (bound.trans h.ge)⟩
      · exact ⟨v / f, ⟨div_nonneg hv h.le, (div_le_one h).mpr bound⟩, mul_div_cancel₀ v h.ne'⟩
    obtain ⟨s, hs, eq⟩ := ratio
    have hlaw (b : Bool) : tagLaw (liftTagLaw p s b) = p b := by
      funext w
      have h := liftTagLaw_row_inner p hs b b w
      rw [dotProduct_star_eq_sum_norm_sq, Real.mul_self_sqrt ((hp b).1 w),
        ite_eq_left rfl, mul_one] at h
      exact Complex.ofReal_injective h
    have hnorm : NormalizedTags (liftTagLaw p s) := by
      intro b
      rw [dotProduct_star_eq_sum_norm_sq, Fintype.sum_prod_type]
      change ((∑ w, tagLaw (liftTagLaw p s b) w : ℝ) : ℂ) = 1
      rw [hlaw, (hp b).2, Complex.ofReal_one]
    have hvis : tagVisibility (liftTagLaw p s) = f * s := by
      have e : tagOverlap (liftTagLaw p s) = ((f * s : ℝ) : ℂ) := by
        unfold tagOverlap f lawAffinity dotProduct
        rw [Fintype.sum_prod_type, sum_mul, Complex.ofReal_sum]
        refine sum_congr rfl fun w _ => ?_
        rw [Complex.ofReal_mul]
        exact (liftTagLaw_row_inner p hs false true w).trans (by rw [ite_eq_right Bool.false_ne_true])
      rw [tagVisibility, e, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg (lawAffinity_nonneg _ _) hs.1)]
    exact ⟨liftTagLaw p s, hnorm, hlaw, hvis.trans eq⟩

/-- Three-outcome reply alphabet: silence (`none`) or a binary arm claim (`some b`). -/
abbrev PartialReply := Option Bool

/-- Total answer coverage (fraction of non-silent trials averaged over equally likely arms). -/
def readoutCoverage (p q : PartialReply → ℝ) : ℝ :=
  1 - (p none + q none) / 2

/-- Total unconditional wrong-answer mass over all trials. -/
def readoutErrors (p q : PartialReply → ℝ) : ℝ :=
  (p (some true) + q (some false)) / 2

/-- Sharp unconditional visibility ceiling as a function of coverage `a` and wrong-answer mass `e`. -/
def readoutCeiling (a e : ℝ) : ℝ :=
  1 - a + 2 * Real.sqrt (a - e) * Real.sqrt e

theorem readout_rate_bounds {p q : PartialReply → ℝ}
    (hp : FiniteProbLaw p) (hq : FiniteProbLaw q) :
    0 ≤ readoutErrors p q ∧ readoutErrors p q ≤ readoutCoverage p q ∧ readoutCoverage p q ≤ 1 ∧
      readoutCoverage p q - readoutErrors p q = (p (some false) + q (some true)) / 2 := by
  have sumL := hp.2
  have sumR := hq.2
  rw [Fintype.sum_option, Fintype.sum_bool] at sumL sumR
  unfold readoutCoverage readoutErrors
  have lp := hp.1 (some true)
  have lq := hq.1 (some true)
  have rp := hp.1 (some false)
  have rq := hq.1 (some false)
  have np := hp.1 none
  have nq := hq.1 none
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

private theorem sqrt_mul_le_avg {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) :
    Real.sqrt r * Real.sqrt s ≤ (r + s) / 2 := by
  nlinarith [Real.sq_sqrt hr, Real.sq_sqrt hs, sq_nonneg (Real.sqrt r - Real.sqrt s)]

private theorem paired_sqrt_cauchy {r s u z : ℝ}
    (hr : 0 ≤ r) (hs : 0 ≤ s) (hu : 0 ≤ u) (hz : 0 ≤ z) :
    Real.sqrt r * Real.sqrt u + Real.sqrt s * Real.sqrt z ≤
      2 * Real.sqrt ((r + s) / 2) * Real.sqrt ((u + z) / 2) := by
  have a : 0 ≤ (r + s) / 2 := by positivity
  have b : 0 ≤ (u + z) / 2 := by positivity
  have iden :
      (Real.sqrt r * Real.sqrt u + Real.sqrt s * Real.sqrt z) ^ 2 +
      (Real.sqrt r * Real.sqrt z - Real.sqrt s * Real.sqrt u) ^ 2 =
      (2 * Real.sqrt ((r + s) / 2) * Real.sqrt ((u + z) / 2)) ^ 2 := by
    calc
      _ = (Real.sqrt r ^ 2 + Real.sqrt s ^ 2) * (Real.sqrt u ^ 2 + Real.sqrt z ^ 2) := by ring
      _ = _ := by
        rw [Real.sq_sqrt hr, Real.sq_sqrt hs, Real.sq_sqrt hu, Real.sq_sqrt hz,
          mul_pow, mul_pow, Real.sq_sqrt a, Real.sq_sqrt b]
        ring
  exact (sq_le_sq₀ (by positivity) (by positivity)).mp (by
    rw [← iden]
    exact le_add_of_nonneg_right (sq_nonneg _))

theorem affinity_le_readoutCeiling {p q : PartialReply → ℝ}
    (hp : FiniteProbLaw p) (hq : FiniteProbLaw q) :
    lawAffinity p q ≤ readoutCeiling (readoutCoverage p q) (readoutErrors p q) := by
  have blank := sqrt_mul_le_avg (hp.1 none) (hq.1 none)
  have answers := paired_sqrt_cauchy (hp.1 (some false)) (hq.1 (some true))
    (hq.1 (some false)) (hp.1 (some true))
  unfold lawAffinity readoutCeiling
  rw [Fintype.sum_option, Fintype.sum_bool, (readout_rate_bounds hp hq).2.2.2]
  unfold readoutCoverage readoutErrors
  rw [add_comm (q (some false)) (p (some true))] at answers
  linarith

/-- **Bridge V Universal Partial-Readout Bound:**
for every finite quantum instrument producing silence or a binary arm claim, unconditional two-arm
visibility cannot exceed `1 - a + 2 * √(a - e) * √e`. -/
theorem partial_readout_for_any_instrument {E R : Type*} [Fintype E] [Fintype R] [DecidableEq E]
    (M : Device E R PartialReply) {t : Bool → E → ℂ} (h : NormalizedTags t) :
    let p := tagLaw (deviceReadout M t false)
    let q := tagLaw (deviceReadout M t true)
    tagVisibility t ≤ readoutCeiling (readoutCoverage p q) (readoutErrors p q) := by
  obtain ⟨n, eq⟩ := deviceReadout_invariant M h
  exact eq ▸ (tag_report_bound _).trans
    (affinity_le_readoutCeiling (tagLaw_probability (n false)) (tagLaw_probability (n true)))

/-- Symmetric three-output calibration law realizing coverage `a` and wrong-answer mass `e`. -/
def symmetricReplyLaw (a e : ℝ) (b : Bool) : PartialReply → ℝ
  | none => 1 - a
  | some guess => if b = guess then a - e else e

private theorem symmetricReplyLaw_valid {a e : ℝ} (he : 0 ≤ e) (ha : e ≤ a) (hu : a ≤ 1)
    (b : Bool) : FiniteProbLaw (symmetricReplyLaw a e b) := by
  constructor
  · rintro (_ | g)
    · exact sub_nonneg.mpr hu
    · simp only [symmetricReplyLaw]
      split
      · exact sub_nonneg.mpr ha
      · exact he
  · rw [Fintype.sum_option, Fintype.sum_bool]
    cases b <;> simp [symmetricReplyLaw]

private theorem symmetricReplyLaw_summary (a e : ℝ) (hu : a ≤ 1) :
    readoutCoverage (symmetricReplyLaw a e false) (symmetricReplyLaw a e true) = a ∧
    readoutErrors (symmetricReplyLaw a e false) (symmetricReplyLaw a e true) = e ∧
    lawAffinity (symmetricReplyLaw a e false) (symmetricReplyLaw a e true) =
      readoutCeiling a e := by
  unfold readoutCoverage readoutErrors lawAffinity readoutCeiling
  rw [Fintype.sum_option, Fintype.sum_bool]
  simp only [symmetricReplyLaw, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte]
  rw [Real.mul_self_sqrt (sub_nonneg.mpr hu)]
  exact ⟨by ring, by ring, by ring⟩

/-- Feasibility predicate for triple `(coverage, errors, visibility)` over `PartialReply × Bool`. -/
def PartialReadoutAttainable (a e v : ℝ) : Prop :=
  ∃ t : Bool → PartialReply × Bool → ℂ, NormalizedTags t ∧
    readoutCoverage (tagLaw (t false)) (tagLaw (t true)) = a ∧
    readoutErrors (tagLaw (t false)) (tagLaw (t true)) = e ∧ tagVisibility t = v

/-- **Bridge V Sharp Partial-Readout Region:**
`(a, e, v)` is physically attainable iff `0 ≤ e ≤ a ≤ 1` and `0 ≤ v ≤ 1 - a + 2 * √(a - e) * √e`. -/
theorem partial_readout_attainable_iff (a e v : ℝ) :
    PartialReadoutAttainable a e v ↔
      0 ≤ e ∧ e ≤ a ∧ a ≤ 1 ∧ 0 ≤ v ∧ v ≤ readoutCeiling a e := by
  constructor
  · rintro ⟨t, h, rfl, rfl, rfl⟩
    have left := tagLaw_probability (h false)
    have right := tagLaw_probability (h true)
    obtain ⟨he, ha, hu, _⟩ := readout_rate_bounds left right
    exact ⟨he, ha, hu, norm_nonneg _,
      (tag_report_bound t).trans (affinity_le_readoutCeiling left right)⟩
  · rintro ⟨he, ha, hu, hv, top⟩
    obtain ⟨c, r, ap⟩ := symmetricReplyLaw_summary a e hu
    obtain ⟨t, norm, hits, vis⟩ := (two_arm_calibration_iff (symmetricReplyLaw a e)
      (symmetricReplyLaw_valid he ha hu) v).mpr ⟨hv, by rwa [ap]⟩
    exact ⟨t, norm, by rw [hits, hits, c], by rw [hits, hits, r], vis⟩

theorem partial_readout_perfect_when_answered (a v : ℝ) :
    PartialReadoutAttainable a 0 v ↔ 0 ≤ a ∧ 0 ≤ v ∧ a + v ≤ 1 := by
  rw [partial_readout_attainable_iff]
  simp only [readoutCeiling, Real.sqrt_zero, mul_zero, add_zero]
  constructor
  · rintro ⟨_, ha, _, hv, h⟩
    exact ⟨ha, hv, by linarith⟩
  · rintro ⟨ha, hv, h⟩
    exact ⟨le_rfl, ha, by linarith, hv, by linarith⟩

theorem partial_readout_rare_and_exact :
    PartialReadoutAttainable (1 / 10) 0 (9 / 10) ∧
    ¬ PartialReadoutAttainable (1 / 10) 0 (91 / 100) := by
  norm_num [partial_readout_perfect_when_answered]

theorem partial_readout_same_name_full_visibility :
    ∃ t : Bool → PartialReply × Bool → ℂ, NormalizedTags t ∧
      (∀ b, tagLaw (t b) (some true) = 1) ∧ tagVisibility t = 1 := by
  let p : Bool → PartialReply → ℝ := fun _ w => if w = some true then 1 else 0
  have valid (b) : FiniteProbLaw (p b) := by
    constructor
    · intro w
      dsimp only [p]
      split <;> norm_num
    · simp [p]
  have overlap : lawAffinity (p false) (p true) = 1 := by
    simp [lawAffinity, Fintype.sum_option, p]
  obtain ⟨t, ht, hits, h⟩ := (two_arm_calibration_iff p valid 1).mpr ⟨zero_le_one, overlap.ge⟩
  exact ⟨t, ht, fun b => by rw [hits]; simp [p], h⟩

/-! ## Section 7: Bridge VI, History Rejection Cost, Sharpened Quantum Bounds, and Hall-Minimax Bridge -/

open scoped Classical in
/-- Probability mass discarded at outcome `w` when `ok w` fails. -/
def removedMass {W : Type*} (p : W → ℝ) (ok : W → Prop) (w : W) : ℝ :=
  if ok w then 0 else p w

/-- Total rejected probability mass `∑ w, removedMass p ok w`. -/
def rejectionLoss {W : Type*} [Fintype W] (p : W → ℝ) (ok : W → Prop) : ℝ :=
  ∑ w, removedMass p ok w

/-- Probability law `q` supported exclusively on acceptable outcomes `ok`. -/
def AdmissibleLaw {W : Type*} [Fintype W] (q : W → ℝ) (ok : W → Prop) : Prop :=
  FiniteProbLaw q ∧ ∀ w, ¬ ok w → q w = 0

theorem history_cost_distance_floor {W : Type*} [Fintype W] {p q : W → ℝ} {ok : W → Prop}
    (hp : FiniteProbLaw p) (hq : AdmissibleLaw q ok) :
    rejectionLoss p ok ≤ lawVariation p q := by
  classical
  have point (w : W) : 2 * removedMass p ok w ≤ |p w - q w| + (p w - q w) := by
    by_cases good : ok w
    · simp only [removedMass, ite_eq_left good]
      linarith [neg_le_abs (p w - q w)]
    · simp only [removedMass, ite_eq_right good, hq.2 w good, sub_zero, abs_of_nonneg (hp.1 w)]
      linarith
  have all := sum_le_sum (s := univ) fun w _ => point w
  rw [← mul_sum, sum_add_distrib, sum_sub_distrib, hp.2, hq.1.2] at all
  unfold rejectionLoss lawVariation
  linarith

theorem history_cost_best_change {W : Type*} [Fintype W] {p : W → ℝ} {ok : W → Prop}
    (hp : FiniteProbLaw p) (live : ∃ w, ok w) :
    IsLeast {r | ∃ q, AdmissibleLaw q ok ∧ lawVariation p q = r} (rejectionLoss p ok) := by
  classical
  obtain ⟨a, ha⟩ := live
  let boost (w : W) := if w = a then rejectionLoss p ok else 0
  have positive : 0 ≤ rejectionLoss p ok := sum_nonneg fun w _ => by
    unfold removedMass
    split
    · exact le_rfl
    · exact hp.1 w
  have add : (∑ w, boost w) = rejectionLoss p ok := by simp [boost]
  let q (w : W) := p w - removedMass p ok w + boost w
  have bad (w : W) (h : ¬ ok w) : q w = 0 := by
    have diff : w ≠ a := by rintro rfl; contradiction
    simp [q, removedMass, h, boost, diff]
  have extra (w : W) : 0 ≤ boost w := by
    dsimp only [boost]
    split
    · exact positive
    · exact le_rfl
  have hq : AdmissibleLaw q ok := by
    refine ⟨⟨?_, ?_⟩, bad⟩
    · intro w
      by_cases good : ok w
      · simp only [q, removedMass, ite_eq_left good, sub_zero]
        exact add_nonneg (hp.1 _) (extra _)
      · exact (bad w good).ge
    · dsimp only [q]
      rw [sum_add_distrib, sum_sub_distrib, hp.2, add]
      change 1 - rejectionLoss p ok + rejectionLoss p ok = 1
      ring
  have value (w : W) : |p w - q w| = removedMass p ok w + boost w := by
    by_cases good : ok w
    · simp only [q, removedMass, ite_eq_left good, sub_zero, zero_add, sub_add_cancel_left,
        abs_neg, abs_of_nonneg (extra w)]
    · have diff : w ≠ a := by rintro rfl; contradiction
      simp [bad w good, removedMass, good, boost, diff, abs_of_nonneg (hp.1 w)]
  refine ⟨⟨q, hq, ?_⟩, ?_⟩
  · unfold lawVariation
    simp_rw [value]
    rw [sum_add_distrib, add]
    change (rejectionLoss p ok + rejectionLoss p ok) / 2 = rejectionLoss p ok
    ring
  · rintro _ ⟨r, hr, rfl⟩
    exact history_cost_distance_floor hp hr

theorem history_cost_no_loss_iff {W : Type*} [Fintype W] {p : W → ℝ}
    (hp : FiniteProbLaw p) (ok : W → Prop) :
    rejectionLoss p ok = 0 ↔ ∀ w, 0 < p w → ok w := by
  classical
  have nn (w : W) : 0 ≤ removedMass p ok w := by
    unfold removedMass
    split
    · exact le_rfl
    · exact hp.1 w
  unfold rejectionLoss
  rw [sum_eq_zero_iff_of_nonneg (fun w _ => nn w)]
  constructor
  · intro zero w pos
    by_contra bad
    have eq := zero w (mem_univ _)
    exact pos.ne' (by simpa [removedMass, bad] using eq)
  · intro all w _
    by_cases h : ok w
    · simp [removedMass, h]
    · have eq := le_antisymm (le_of_not_gt (fun hit => h (all w hit))) (hp.1 w)
      simp [removedMass, h, eq]

/-- Outcome `w` admits a consistent identity account under each person's readout `read i w`. -/
def admitsAccount {W T A B : Type*} (E : T → A → Finset B) (read : A → W → T) (w : W) : Prop :=
  ∃ I, Account (fun i => E (read i w) i) I

/-- Value `t` satisfies Hall's marriage condition across all finite earlier groups. -/
def hallEnough {T A B : Type*} [DecidableEq B] (E : T → A → Finset B) (t : T) : Prop :=
  ∀ s : Finset A, s.card ≤ (s.biUnion (E t)).card

theorem calibrated_record_admits_iff {S R W T A B : Type*}
    [Fintype S] [DecidableEq S] [Fintype R] [Fintype W]
    [Fintype T] [DecidableEq T] [DecidableEq B]
    {D : Device S R W} {P : ProjectiveMeasurement S T} {read : A → W → T}
    (ρ : Density S) (cal : ∀ i, D.Calibrated (read i) P)
    (E : T → A → Finset B) (d : A) (w : W) (pos : 0 < D.prob ρ w) :
    admitsAccount E read w ↔ hallEnough E (read d w) := by
  have equal (i : A) : read i w = read d w := by
    by_contra diff
    exact pos.ne' ((D.zero_iff _ _).mpr (by rw [(cal i).agreement (cal d) diff, Matrix.zero_mul]))
  have eq : (fun i => E (read i w) i) = E (read d w) := by
    funext i
    rw [equal i]
  unfold admitsAccount
  rw [eq]
  exact continuity_accounts_iff _

private theorem pushed_rejectionLoss {W T : Type*} [Fintype W] [Fintype T] [DecidableEq T]
    (p : W → ℝ) (q : T → ℝ) (r : W → T)
    (marginal : ∀ t, (∑ w, if r w = t then p w else 0) = q t) (ok : T → Prop) :
    rejectionLoss p (fun w => ok (r w)) = rejectionLoss q ok := by
  classical
  have one (t) : removedMass q ok t =
      ∑ w, if r w = t then removedMass p (fun u => ok (r u)) w else 0 := by
    unfold removedMass
    rw [← marginal t]
    split
    · rename_i h
      symm
      apply sum_eq_zero
      intro w _
      split
      · rename_i hw
        simp [hw, h]
      · rfl
    · rename_i h
      refine sum_congr rfl fun w _ => ?_
      split
      · rename_i hw
        simp [hw, h]
      · rfl
  unfold rejectionLoss
  simp_rw [one]
  rw [sum_comm]
  simp

/-- **Bridge VI Device-Independent Born Rejection Cost:**
under calibrated readouts of sharp measurement `P`, the rejected probability mass equals the exact
Born weight of Hall-deficient outcomes of `P`, independent of internal Kraus refinements. -/
theorem history_cost_born_cost {S R W T A B : Type*}
    [Fintype S] [DecidableEq S] [Fintype R] [Fintype W]
    [Fintype T] [DecidableEq T] [DecidableEq B]
    {D : Device S R W} {P : ProjectiveMeasurement S T} {read : A → W → T}
    (ρ : Density S) (cal : ∀ i, D.Calibrated (read i) P)
    (E : T → A → Finset B) (d : A) :
    rejectionLoss (D.prob ρ) (admitsAccount E read) =
      rejectionLoss (fun t => ρ.expect (P.proj t)) (hallEnough E) := by
  classical
  refine Eq.trans ?_
    (pushed_rejectionLoss (D.prob ρ) _ (read d) ((cal d).born_marginal ρ) (hallEnough E))
  apply sum_congr rfl
  intro w _
  rcases (D.nonneg ρ w).eq_or_lt with zero | pos
  · simp [removedMass, ← zero]
  · simp only [removedMass, calibrated_record_admits_iff ρ cal E d w pos]

/-- Exact least total-variation distortion required to restrict to Hall-admissible calibrated records. -/
theorem history_cost_least_cost {S R W T A B : Type*}
    [Fintype S] [DecidableEq S] [Fintype R] [Fintype W]
    [Fintype T] [DecidableEq T] [DecidableEq B]
    {D : Device S R W} {P : ProjectiveMeasurement S T} {read : A → W → T}
    (ρ : Density S) (cal : ∀ i, D.Calibrated (read i) P)
    (E : T → A → Finset B) (d : A) (live : ∃ w, admitsAccount E read w) :
    IsLeast {r | ∃ q, AdmissibleLaw q (admitsAccount E read) ∧ lawVariation (D.prob ρ) q = r}
      (rejectionLoss (fun t => ρ.expect (P.proj t)) (hallEnough E)) := by
  rw [← history_cost_born_cost ρ cal E d]
  exact history_cost_best_change ⟨D.nonneg ρ, D.total ρ⟩ live

/-! ### Sharpened Quantum-Noise, Incoherent, and Coherent Phase-Arm Rejection Bounds -/

/-- Pointwise sensitivity of rejection loss when replacing binary reader `g` by `f`. -/
theorem imperfect_readers_loss_le_disagreement {S R W : Type*}
    [Fintype S] [DecidableEq S] [Fintype R] [Fintype W]
    (M : Device S R W) (ρ : Density S) (f g : W → Bool) (test : Bool → Bool → Prop) :
    |rejectionLoss (M.prob ρ) (fun w => test (f w) (g w)) -
     rejectionLoss (M.prob ρ) (fun w => test (f w) (f w))| ≤ M.disagreement ρ f g := by
  classical
  unfold rejectionLoss Device.disagreement
  rw [← sum_sub_distrib]
  refine le_trans (abs_sum_le_sum_abs _ _) (sum_le_sum fun w _ => ?_)
  by_cases h : f w = g w
  · simp [removedMass, h]
  · rw [ite_eq_right h]
    unfold removedMass
    split <;> split <;> simp [abs_of_nonneg (M.nonneg ρ w), M.nonneg ρ w]

/-- **Sharpened Quantum Quadratic Rejection Sensitivity Bound:**
strengthens the linear bound `2 * (a + b)` to `2 * e - e ^ 2` via `DDF.UnifiedReality.QuantumAndRelativity.QuantumRecordNoise.quadratic_bound`,
strictly tighter whenever the combined reference error `e = a + b` is positive. -/
theorem imperfect_readers_sharpened_quadratic_bound {S R W : Type*}
    [Fintype S] [DecidableEq S] [Fintype R] [Fintype W]
    (M : Device S R W) (ρ : Density S) (P : ProjectiveMeasurement S Bool)
    (f g : W → Bool) (test : Bool → Bool → Prop) :
    let e := M.errorRate ρ P f + M.errorRate ρ P g
    |rejectionLoss (M.prob ρ) (fun w => test (f w) (g w)) -
     rejectionLoss (M.prob ρ) (fun w => test (f w) (f w))| ≤ M.disagreement ρ f g ∧
    M.disagreement ρ f g ≤ 2 * e - e ^ 2 ∧
    (0 < e → 2 * e - e ^ 2 < 2 * e) := by
  dsimp only
  have h1 := imperfect_readers_loss_le_disagreement M ρ f g test
  have h2 := quadratic_bound M ρ P f g
  refine ⟨h1, by linarith, fun he => by nlinarith⟩

private theorem errorRate_not_eq_one_sub {S R W : Type*}
    [Fintype S] [DecidableEq S] [Fintype R] [Fintype W]
    (M : Device S R W) (ρ : Density S) (P : ProjectiveMeasurement S Bool) (f : W → Bool) :
    M.errorRate ρ P (fun w => !(f w)) = 1 - M.errorRate ρ P f := by
  have htot := weight_total M ρ P
  have hsum : M.errorRate ρ P f + M.errorRate ρ P (fun w => !(f w)) =
      ∑ w, weight M ρ P w := by
    change (∑ w, reference M ρ P w (!(f w))) +
      (∑ w, reference M ρ P w (!(!(f w)))) = ∑ w, weight M ρ P w
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w _ => ?_
    unfold weight
    cases f w <;> simp [add_comm]
  linarith

private theorem errorRate_bounds {S R W : Type*}
    [Fintype S] [DecidableEq S] [Fintype R] [Fintype W]
    (M : Device S R W) (ρ : Density S) (P : ProjectiveMeasurement S Bool) (f : W → Bool) :
    0 ≤ M.errorRate ρ P f ∧ M.errorRate ρ P f ≤ 1 := by
  have hnn : ∀ g : W → Bool, 0 ≤ M.errorRate ρ P g := fun g =>
    Finset.sum_nonneg fun w _ => Device.nonneg _ _ _
  have hnot := hnn (fun w => !(f w))
  rw [errorRate_not_eq_one_sub] at hnot
  exact ⟨hnn f, by linarith⟩

private theorem disagreement_not {S R W : Type*}
    [Fintype S] [DecidableEq S] [Fintype R] [Fintype W]
    (M : Device S R W) (ρ : Density S) (f g : W → Bool) :
    M.disagreement ρ (fun w => !(f w)) (fun w => !(g w)) = M.disagreement ρ f g := by
  unfold Device.disagreement
  refine Finset.sum_congr rfl fun w _ => ?_
  dsimp only
  by_cases h : f w = g w <;> simp [h]

/-- **All-Range Incoherent Tightening (`min e (2 - e)`):**
when the input density `ρ` is invariant under the reference pinch `pinch P ρ.matrix = ρ.matrix`,
the direct bound `d ≤ a + b` alone improves on `2 * e - e ^ 2` only for `0 < e < 1` (at `e = 2`,
`2 * e - e ^ 2 = 0 < 2`). Reversing both readers gives the complementary ceiling `d ≤ 2 - (a + b)`,
yielding the exact all-range incoherent ceiling `d ≤ min e (2 - e)` across all `0 ≤ e ≤ 2`
(attained throughout `[0, 2]` by `imperfect_readers_incoherent_bound_sharp`), which stays at or
below `2 * e - e ^ 2` on the entire range `0 ≤ e ≤ 2` (coinciding at `e ∈ {0, 1, 2}`) and strictly
improves on `2 * e - e ^ 2` whenever `0 < e < 1` or `1 < e < 2`. -/
theorem imperfect_readers_incoherent_bound {S R W : Type*}
    [Fintype S] [DecidableEq S] [Fintype R] [Fintype W]
    (M : Device S R W) (ρ : Density S) (P : ProjectiveMeasurement S Bool)
    (fixed : pinch P ρ.matrix = ρ.matrix) (f g : W → Bool) (test : Bool → Bool → Prop) :
    let e := M.errorRate ρ P f + M.errorRate ρ P g
    M.disagreement ρ f g ≤ min e (2 - e) ∧
    |rejectionLoss (M.prob ρ) (fun w => test (f w) (g w)) -
     rejectionLoss (M.prob ρ) (fun w => test (f w) (f w))| ≤ min e (2 - e) ∧
    min e (2 - e) ≤ 2 * e - e ^ 2 ∧
    ((0 < e ∧ e < 1) ∨ (1 < e ∧ e < 2) → min e (2 - e) < 2 * e - e ^ 2) := by
  dsimp only
  have hlo : M.disagreement ρ f g ≤ M.errorRate ρ P f + M.errorRate ρ P g :=
    incoherent_bound M ρ P f g fixed
  have hhi_raw := incoherent_bound M ρ P (fun w => !(f w)) (fun w => !(g w)) fixed
  rw [disagreement_not, errorRate_not_eq_one_sub M ρ P f, errorRate_not_eq_one_sub M ρ P g] at hhi_raw
  have hhi : M.disagreement ρ f g ≤ 2 - (M.errorRate ρ P f + M.errorRate ρ P g) := by
    linarith
  have hmin : M.disagreement ρ f g ≤
      min (M.errorRate ρ P f + M.errorRate ρ P g) (2 - (M.errorRate ρ P f + M.errorRate ρ P g)) :=
    le_min hlo hhi
  have hf := errorRate_bounds M ρ P f
  have hg := errorRate_bounds M ρ P g
  have he0 : 0 ≤ M.errorRate ρ P f + M.errorRate ρ P g := by linarith
  have he2 : M.errorRate ρ P f + M.errorRate ρ P g ≤ 2 := by linarith
  refine ⟨hmin, (imperfect_readers_loss_le_disagreement M ρ f g test).trans hmin, ?_, ?_⟩
  · rcases le_total (M.errorRate ρ P f + M.errorRate ρ P g) 1 with h1 | h1
    · rw [min_eq_left (by linarith)]
      nlinarith
    · rw [min_eq_right (by linarith)]
      nlinarith
  · rintro (⟨h0, h1⟩ | ⟨h1, h2⟩)
    · rw [min_eq_left (by linarith)]
      nlinarith
    · rw [min_eq_right (by linarith)]
      nlinarith

/-- Diagonal (`Z`-incoherent) qubit density operator `(1 - p) |false⟩⟨false| + p |true⟩⟨true|`. -/
def diagQubitState (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : Density Bool where
  matrix := ((1 - p : ℝ) : ℂ) • Z.proj false + ((p : ℝ) : ℂ) • Z.proj true
  positive := by
    have hZ (b : Bool) : (Z.proj b).PosSemidef := by
      have h := posSemidef_conjTranspose_mul_self (Z.proj b)
      rwa [(Z.hermitian b).eq, Z.idempotent b] at h
    have hc0 : (0 : ℂ) ≤ ((1 - p : ℝ) : ℂ) :=
      Complex.nonneg_iff.mpr ⟨sub_nonneg.mpr hp1, rfl⟩
    have hc1 : (0 : ℂ) ≤ ((p : ℝ) : ℂ) :=
      Complex.nonneg_iff.mpr ⟨hp0, rfl⟩
    exact ((hZ false).smul hc0).add ((hZ true).smul hc1)
  trace_one := by
    have htr0 : (Z.proj false).trace = 1 := by
      simp [Z, DDF.Physics.QuantumStatesAndObservables.coordinateMeasurement,
        Matrix.trace, Matrix.diag]
    have htr1 : (Z.proj true).trace = 1 := by
      simp [Z, DDF.Physics.QuantumStatesAndObservables.coordinateMeasurement,
        Matrix.trace, Matrix.diag]
    rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, htr0, htr1]
    simp only [smul_eq_mul, mul_one, Complex.ofReal_sub, Complex.ofReal_one]
    ring

private theorem diagQubitState_pinch_invariant {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    pinch Z (diagQubitState p hp0 hp1).matrix = (diagQubitState p hp0 hp1).matrix := by
  unfold pinch diagQubitState
  rw [Fintype.sum_bool]
  simp only [Matrix.mul_add, Matrix.mul_smul, Matrix.smul_mul,
    Z.idempotent, Z.orthogonal false true Bool.false_ne_true,
    Z.orthogonal true false Bool.false_ne_true.symm, smul_zero, add_zero, zero_add]
  rw [add_comm]

private theorem diagQubitState_expect_Z {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (b : Bool) :
    (diagQubitState p hp0 hp1).expect (Z.proj b) = if b then p else 1 - p := by
  have htr (a : Bool) : (Z.proj a).trace = 1 := by
    cases a <;>
      simp [Z, DDF.Physics.QuantumStatesAndObservables.coordinateMeasurement,
        Matrix.trace, Matrix.diag]
  unfold Density.expect diagQubitState
  cases b
  · simp only [Matrix.add_mul, Matrix.smul_mul, Z.idempotent,
      Z.orthogonal true false Bool.false_ne_true.symm, smul_zero, add_zero, Matrix.trace_smul,
      htr false, smul_eq_mul, mul_one, Complex.ofReal_re, Bool.false_eq_true, ↓reduceIte]
  · simp only [Matrix.add_mul, Matrix.smul_mul, Z.idempotent,
      Z.orthogonal false true Bool.false_ne_true, smul_zero, zero_add, Matrix.trace_smul,
      htr true, smul_eq_mul, mul_one, Complex.ofReal_re, ↓reduceIte]

private theorem measureZ_prob_diag {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (w : Bool) :
    (Device.measure Z).prob (diagQubitState p hp0 hp1) w = if w then p else 1 - p := by
  unfold Device.prob Device.effect Device.measure
  rw [(Z.hermitian w).eq, Z.idempotent w]
  exact diagQubitState_expect_Z hp0 hp1 w

private theorem measureZ_reference_diag {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (w b : Bool) :
    reference (Device.measure Z) (diagQubitState p hp0 hp1) Z w b =
      if w = b then (if w then p else 1 - p) else 0 := by
  unfold reference Device.prob Device.effect Device.follow Device.measure
  cases w <;> cases b
  · simp only [Z.idempotent, (Z.hermitian false).eq, ↓reduceIte, Bool.false_eq_true]
    exact diagQubitState_expect_Z hp0 hp1 false
  · simp [Z.orthogonal false true Bool.false_ne_true, Density.expect]
  · simp [Z.orthogonal true false Bool.false_ne_true.symm, Density.expect]
  · simp only [Z.idempotent, (Z.hermitian true).eq, ↓reduceIte]
    exact diagQubitState_expect_Z hp0 hp1 true

/-- **Exact Attainment of the All-Range Incoherent Bound (`min e (2 - e)`):**
for every combined reference error `e ∈ [0, 2]`, there exist a `Z`-pinch-invariant diagonal qubit
density `ρ`, binary readers `f, g : Bool → Bool`, and predicate `test : Bool → Bool → Prop` on
`Device.measure Z` whose combined error rate equals `e` and whose disagreement and rejection-loss
shift both attain the exact ceiling `min e (2 - e)` (reversing both readers above `e = 1`). -/
theorem imperfect_readers_incoherent_bound_sharp {e : ℝ} (he : e ∈ Set.Icc (0 : ℝ) 2) :
    ∃ (ρ : Density Bool) (f g : Bool → Bool) (test : Bool → Bool → Prop),
      pinch Z ρ.matrix = ρ.matrix ∧
      (Device.measure Z).errorRate ρ Z f + (Device.measure Z).errorRate ρ Z g = e ∧
      (Device.measure Z).disagreement ρ f g = min e (2 - e) ∧
      |rejectionLoss ((Device.measure Z).prob ρ) (fun w => test (f w) (g w)) -
       rejectionLoss ((Device.measure Z).prob ρ) (fun w => test (f w) (f w))| =
        min e (2 - e) := by
  have hloss_eq (ρ : Density Bool) (f g : Bool → Bool) :
      rejectionLoss ((Device.measure Z).prob ρ) (fun w => f w = g w) =
        (Device.measure Z).disagreement ρ f g := by
    unfold rejectionLoss removedMass Device.disagreement
    refine Finset.sum_congr rfl fun w _ => ?_
    by_cases h : f w = g w <;> simp [h]
  have hloss_self (ρ : Density Bool) (f : Bool → Bool) :
      rejectionLoss ((Device.measure Z).prob ρ) (fun w => f w = f w) = 0 := by
    unfold rejectionLoss removedMass
    simp
  have hbase (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
      let ρ := diagQubitState p hp0 hp1
      (Device.measure Z).errorRate ρ Z id = 0 ∧
      (Device.measure Z).errorRate ρ Z (fun _ => false) = p ∧
      (Device.measure Z).disagreement ρ id (fun _ => false) = p := by
    dsimp only
    refine ⟨?_, ?_, ?_⟩
    · change (∑ w : Bool, reference (Device.measure Z) (diagQubitState p hp0 hp1) Z w (!w)) = 0
      simp [measureZ_reference_diag]
    · change (∑ w : Bool, reference (Device.measure Z) (diagQubitState p hp0 hp1) Z w true) = p
      simp [measureZ_reference_diag]
    · simp [Device.disagreement, measureZ_prob_diag]
  rcases le_total e 1 with h1 | h1
  · let ρ := diagQubitState e he.1 h1
    obtain ⟨ha, hb, hd⟩ := hbase e he.1 h1
    have hmin : min e (2 - e) = e := min_eq_left (by linarith)
    refine ⟨ρ, id, fun _ => false, Eq, diagQubitState_pinch_invariant he.1 h1,
      by linarith, by rw [hmin]; exact hd, ?_⟩
    rw [hloss_eq, hloss_self, hd, sub_zero, abs_of_nonneg he.1, hmin]
  · have hp0 : 0 ≤ 2 - e := sub_nonneg.mpr he.2
    have hp1 : 2 - e ≤ 1 := by linarith
    let ρ := diagQubitState (2 - e) hp0 hp1
    obtain ⟨ha, hb, hd⟩ := hbase (2 - e) hp0 hp1
    have hmin : min e (2 - e) = 2 - e := min_eq_right (by linarith)
    have ha' : (Device.measure Z).errorRate ρ Z (fun w => !id w) = 1 := by
      rw [errorRate_not_eq_one_sub, ha]
      ring
    have hb' : (Device.measure Z).errorRate ρ Z (fun _ => !false) = e - 1 := by
      rw [errorRate_not_eq_one_sub, hb]
      ring
    have hd' : (Device.measure Z).disagreement ρ (fun w => !id w) (fun _ => !false) = 2 - e := by
      rw [disagreement_not]
      exact hd
    refine ⟨ρ, fun w => !id w, fun _ => !false, Eq, diagQubitState_pinch_invariant hp0 hp1,
      by linarith, by rw [hmin]; exact hd', ?_⟩
    rw [hloss_eq, hloss_self, hd', sub_zero, abs_of_nonneg hp0, hmin]

/-- **Combined Sharpened Quadratic and All-Range Incoherent Rejection Sensitivity Bounds:**
unites the general quantum quadratic ceiling `2 * e - e ^ 2` (strictly tighter than `2 * e` for
`0 < e`) with the pinch-invariant all-range incoherent ceiling `min e (2 - e)` across `0 ≤ e ≤ 2`
(which stays at or below `2 * e - e ^ 2` throughout `0 ≤ e ≤ 2` and strictly improves on it for
`0 < e < 1` and `1 < e < 2`). -/
theorem imperfect_readers_quadratic_and_incoherent_bounds {S R W : Type*}
    [Fintype S] [DecidableEq S] [Fintype R] [Fintype W]
    (M : Device S R W) (ρ : Density S) (P : ProjectiveMeasurement S Bool)
    (f g : W → Bool) (test : Bool → Bool → Prop) :
    let e := M.errorRate ρ P f + M.errorRate ρ P g
    (|rejectionLoss (M.prob ρ) (fun w => test (f w) (g w)) -
      rejectionLoss (M.prob ρ) (fun w => test (f w) (f w))| ≤ M.disagreement ρ f g ∧
     M.disagreement ρ f g ≤ 2 * e - e ^ 2 ∧
     (0 < e → 2 * e - e ^ 2 < 2 * e)) ∧
    (pinch P ρ.matrix = ρ.matrix →
      M.disagreement ρ f g ≤ min e (2 - e) ∧
      |rejectionLoss (M.prob ρ) (fun w => test (f w) (g w)) -
       rejectionLoss (M.prob ρ) (fun w => test (f w) (f w))| ≤ min e (2 - e) ∧
      min e (2 - e) ≤ 2 * e - e ^ 2 ∧
      ((0 < e ∧ e < 1) ∨ (1 < e ∧ e < 2) → min e (2 - e) < 2 * e - e ^ 2)) := by
  dsimp only
  have h1 := imperfect_readers_loss_le_disagreement M ρ f g test
  have h2 := quadratic_bound M ρ P f g
  exact ⟨⟨h1, by linarith, fun he => by nlinarith⟩,
    fun fixed => imperfect_readers_incoherent_bound M ρ P fixed f g test⟩

/-- **Coherent Phase-Arm Region Ceiling:**
incorporating the coherent relative-sign protocol `phased M P` tightens the rejection sensitivity
bound inside `Region a b d r` to `1 - (1 - a - b) ^ 2 / (1 - r)` whenever `r < 1`. -/
theorem imperfect_readers_phase_region_bound {S R W : Type*}
    [Fintype S] [DecidableEq S] [Fintype R] [Fintype W]
    (M : Device S R W) (ρ : Density S) (P : ProjectiveMeasurement S Bool)
    (f g : W → Bool) (test : Bool → Bool → Prop) :
    let a := M.errorRate ρ P f
    let b := M.errorRate ρ P g
    let d := M.disagreement ρ f g
    let r := (phased M P).disagreement ρ f g
    Region a b d r ∧
    |rejectionLoss (M.prob ρ) (fun w => test (f w) (g w)) -
     rejectionLoss (M.prob ρ) (fun w => test (f w) (f w))| ≤ d ∧
    (r < 1 →
      |rejectionLoss (M.prob ρ) (fun w => test (f w) (g w)) -
       rejectionLoss (M.prob ρ) (fun w => test (f w) (f w))| ≤
        1 - (1 - a - b) ^ 2 / (1 - r)) := by
  dsimp only
  have hreg := necessary M ρ P f g
  have hdiff := imperfect_readers_loss_le_disagreement M ρ f g test
  refine ⟨hreg, hdiff, fun hr => ?_⟩
  have hpos : 0 < 1 - (phased M P).disagreement ρ f g := sub_pos.mpr hr
  have hdiv : (1 - M.errorRate ρ P f - M.errorRate ρ P g) ^ 2 /
      (1 - (phased M P).disagreement ρ f g) ≤ 1 - M.disagreement ρ f g := by
    rw [div_le_iff₀ hpos]
    exact hreg.2.2.1
  linarith

/-- Two-person slot eligibility table: outcome `false` collapses both claimants onto slot `0`;
outcome `true` provides two distinct slots `{1, 2}`. -/
def slotEligibility (b : Bool) (_ : Bool) : Finset (Fin 3) :=
  if b then {1, 2} else {0}

theorem slots_both_locally_possible : ∀ b i, (slotEligibility b i).Nonempty := by
  intro b i
  cases b
  · exact ⟨0, by simp [slotEligibility]⟩
  · exact ⟨1, by simp [slotEligibility]⟩

theorem slots_admits_iff (b : Bool) : admitsAccount slotEligibility (fun _ => id) b ↔ b = true := by
  constructor
  · rintro ⟨I, h⟩
    obtain ⟨f, inj, ok, _⟩ := account_assignment h
    cases b
    · have l : f false = 0 := mem_singleton.mp (ok false)
      have r : f true = 0 := mem_singleton.mp (ok true)
      exact (Bool.false_ne_true (inj (l.trans r.symm))).elim
    · rfl
  · rintro rfl
    let f : Bool → Fin 3 := fun i => if i then 2 else 1
    exact ⟨byMap f, account_byMap
      (show Function.Injective f from by intro i j; cases i <;> cases j <;> decide)
      (by intro i; cases i <;> decide)⟩

theorem history_cost_balanced_price :
    let p := (Device.measure Z).prob (qubitState false)
    (∀ b, p b = 1 / 2) ∧
    IsLeast {r | ∃ q, AdmissibleLaw q (admitsAccount slotEligibility (fun _ => id)) ∧
      lawVariation p q = r} (1 / 2) := by
  intro p
  refine ⟨balanced_probability, ?_⟩
  have live : ∃ b, admitsAccount slotEligibility (fun _ => id) b :=
    ⟨true, (slots_admits_iff true).mpr rfl⟩
  have valid : FiniteProbLaw p :=
    ⟨(Device.measure Z).nonneg (qubitState false), (Device.measure Z).total (qubitState false)⟩
  have half : rejectionLoss p (admitsAccount slotEligibility (fun _ => id)) = 1 / 2 := by
    simp only [rejectionLoss, Fintype.sum_bool, removedMass, slots_admits_iff, ↓reduceIte,
      Bool.false_eq_true]
    simp [p, balanced_probability]
  rw [← half]
  exact history_cost_best_change valid live

theorem history_cost_calibrated_price {R W : Type*} [Fintype R] [Fintype W]
    {M : Device Bool R W} {f : Bool → W → Bool}
    (cal : ∀ i, M.Calibrated (f i) Z) :
    let p := M.prob (qubitState false)
    rejectionLoss p (admitsAccount slotEligibility f) = 1 / 2 ∧
    IsLeast {r | ∃ q, AdmissibleLaw q (admitsAccount slotEligibility f) ∧
      lawVariation p q = r} (1 / 2) := by
  intro p
  have left : rejectionLoss p (admitsAccount slotEligibility f) = 1 / 2 := by
    have ref : ∀ _ : Bool, (Device.measure Z).Calibrated id Z :=
      fun _ => Device.measure_calibrated Z
    have identical := history_cost_born_cost (qubitState false) cal slotEligibility false
    have base := history_cost_born_cost (read := fun _ : Bool => id)
      (qubitState false) ref slotEligibility false
    rw [← base] at identical
    rw [show p = M.prob (qubitState false) from rfl, identical]
    simp only [rejectionLoss, Fintype.sum_bool, removedMass, slots_admits_iff, ↓reduceIte,
      Bool.false_eq_true]
    simp [balanced_probability]
  have live : ∃ w, admitsAccount slotEligibility f w := by
    by_contra! none
    have full : rejectionLoss p (admitsAccount slotEligibility f) = 1 := by
      unfold rejectionLoss removedMass
      simp only [none, ↓reduceIte]
      exact M.total _
    linarith
  refine ⟨left, ?_⟩
  rw [← left]
  exact history_cost_best_change ⟨M.nonneg _, M.total _⟩ live

/-- Joint distribution `mass` over records `W` and hidden states `H` reproducing marginal `p`
exclusively on compatible pairs. -/
def RefinesLaw {W H : Type*} [Fintype H] (p : W → ℝ) (compatible : W → H → Prop)
    (mass : W → H → ℝ) : Prop :=
  (∀ w h, 0 ≤ mass w h) ∧ (∀ w, ∑ h, mass w h = p w) ∧
    ∀ w h, ¬ compatible w h → mass w h = 0

/-- **Bridge VI Refinement Existence Criterion:**
a marginal-preserving compatible hidden refinement exists iff the rejected probability mass is `0`. -/
theorem history_cost_refinement_iff {W H : Type*} [Fintype W] [Fintype H]
    {p : W → ℝ} (hp : FiniteProbLaw p) (compatible : W → H → Prop) :
    (∃ mass, RefinesLaw p compatible mass) ↔
      rejectionLoss p (fun w => ∃ h, compatible w h) = 0 := by
  classical
  rw [history_cost_no_loss_iff hp]
  constructor
  · rintro ⟨m, _, marginal, respect⟩ w pos
    by_contra! empty
    have zero : ∑ h, m w h = 0 := sum_eq_zero fun h _ => respect w h (empty h)
    exact pos.ne' ((marginal w).symm.trans zero)
  · intro fibers
    let m (w : W) (h : H) : ℝ :=
      if pos : 0 < p w then if h = (fibers w pos).choose then p w else 0 else 0
    refine ⟨m, ?_, ?_, ?_⟩
    · intro w h
      dsimp only [m]
      split
      · split
        · exact hp.1 w
        · exact le_rfl
      · exact le_rfl
    · intro w
      by_cases pos : 0 < p w
      · simp [m, pos]
      · have zero := le_antisymm (le_of_not_gt pos) (hp.1 w)
        simp [m, zero]
    · intro w h no
      by_cases pos : 0 < p w
      · have neq : h ≠ (fibers w pos).choose := fun eq =>
          no (eq.symm ▸ (fibers w pos).choose_spec)
        simp [m, pos, neq]
      · simp [m, pos]

/-- Per-outcome compatibility is strictly weaker than a single unconditioned account before observation. -/
theorem after_is_weaker_than_before :
    (∀ b, ∃ I, Account (panel b) I) ∧
    (∀ b, 0 < (Device.measure Z).prob (qubitState false) b) ∧
    ¬ ∃ I, ∀ b, Account (panel b) I := by
  refine ⟨fun b => ⟨_, live_panel b false⟩, fun b => by rw [balanced_probability]; norm_num, ?_⟩
  rintro ⟨I, h⟩
  have p : I.r (.inl 2) (.inr 2) := panel_third_forced false I (h false)
  have q : I.r (.inl 2) (.inr 1) := panel_third_forced true I (h true)
  exact (show (2 : Fin 6) ≠ 1 from by decide) ((h true).later _ _ (I.trans (I.symm p) q))

private theorem projective_born_law {S T : Type*} [Fintype S] [DecidableEq S] [Fintype T]
    (ρ : Density S) (P : ProjectiveMeasurement S T) :
    FiniteProbLaw (fun t => ρ.expect (P.proj t)) := by
  refine ⟨fun t => ?_, ?_⟩
  · have hpos : (P.proj t).PosSemidef := by
      have heq : P.proj t = (P.proj t)ᴴ * P.proj t := by
        rw [(P.hermitian t).eq, P.idempotent t]
      rw [heq]
      exact posSemidef_conjTranspose_mul_self (P.proj t)
    exact ρ.expect_nonneg hpos
  · rw [← Density.expect_sum, P.complete, Density.expect_one]

/-- **Positive Born Rejection Loss Criterion:**
under calibrated readouts of sharp measurement `P`, the Born rejection loss is strictly positive
if and only if there exists a Hall-deficient outcome `t` (`0 < hallDeficiency (E t)`) carrying
strictly positive Born mass (`0 < ρ.expect (P.proj t)`). Moreover, every deficient outcome
lower-bounds the total rejection loss by its Born mass. -/
theorem born_loss_pos_iff_deficient_born_mass {S R W T A B : Type*}
    [Fintype S] [DecidableEq S] [Fintype R] [Fintype W]
    [Fintype T] [DecidableEq T] [Fintype A] [DecidableEq B]
    {D : Device S R W} {P : ProjectiveMeasurement S T} {read : A → W → T}
    (ρ : Density S) (cal : ∀ i, D.Calibrated (read i) P)
    (E : T → A → Finset B) (d : A) :
    (0 < rejectionLoss (D.prob ρ) (admitsAccount E read) ↔
      ∃ t, 0 < ρ.expect (P.proj t) ∧ 0 < hallDeficiency (E t)) ∧
    ∀ t, 0 < hallDeficiency (E t) →
      ρ.expect (P.proj t) ≤ rejectionLoss (D.prob ρ) (admitsAccount E read) := by
  classical
  rw [history_cost_born_cost ρ cal E d]
  have hborn := projective_born_law ρ P
  have hrem_nn (u : T) : 0 ≤ removedMass (fun t => ρ.expect (P.proj t)) (hallEnough E) u := by
    unfold removedMass
    split
    · exact le_rfl
    · exact hborn.1 u
  have hloss_nn : 0 ≤ rejectionLoss (fun t => ρ.expect (P.proj t)) (hallEnough E) :=
    Finset.sum_nonneg fun u _ => hrem_nn u
  have hdef_iff (t : T) : 0 < hallDeficiency (E t) ↔ ¬ hallEnough E t := by
    rw [Nat.pos_iff_ne_zero, ne_eq, hallDeficiency_eq_zero_iff_hall]
    rfl
  constructor
  · rw [lt_iff_le_and_ne, and_iff_right hloss_nn, ne_comm, ne_eq,
      history_cost_no_loss_iff hborn]
    push Not
    exact exists_congr fun t => and_congr_right fun _ => (hdef_iff t).symm
  · intro t ht
    have hnot : ¬ hallEnough E t := (hdef_iff t).mp ht
    have hsingle := Finset.single_le_sum (f := removedMass (fun u => ρ.expect (P.proj u)) (hallEnough E))
      (fun u _ => hrem_nn u) (Finset.mem_univ t)
    simpa [removedMass, hnot, rejectionLoss] using hsingle

private theorem slotEligibility_deficiency_false :
    hallDeficiency (slotEligibility false) = 1 := by
  apply le_antisymm
  · rw [hallDeficiency_le_iff]
    intro S
    unfold subsetDeficiency
    rcases S.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
    · exact Nat.zero_le _
    · have h0 : (0 : Fin 3) ∈ S.biUnion (slotEligibility false) :=
        Finset.mem_biUnion.mpr ⟨i, hi, by simp [slotEligibility]⟩
      have hpos : 1 ≤ (S.biUnion (slotEligibility false)).card := Finset.one_le_card.mpr ⟨0, h0⟩
      have hle2 : S.card ≤ 2 := (Finset.card_le_univ S).trans_eq (by decide)
      omega
  · have hge := subsetDeficiency_le_hallDeficiency (slotEligibility false) Finset.univ
    have hbi : (Finset.univ : Finset Bool).biUnion (slotEligibility false) = {0} := by decide
    have hval : subsetDeficiency (slotEligibility false) Finset.univ = 1 := by
      unfold subsetDeficiency
      rw [hbi]
      decide
    rw [hval] at hge
    exact hge

private theorem slotEligibility_deficiency_true :
    hallDeficiency (slotEligibility true) = 0 := by
  rw [← Nat.le_zero, hallDeficiency_le_iff]
  intro S
  unfold subsetDeficiency
  rcases S.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
  · exact Nat.zero_le _
  · have h12 : ({1, 2} : Finset (Fin 3)) ⊆ S.biUnion (slotEligibility true) := by
      intro r hr
      exact Finset.mem_biUnion.mpr ⟨i, hi, by simpa [slotEligibility] using hr⟩
    have hge2 : 2 ≤ (S.biUnion (slotEligibility true)).card :=
      (by decide : ({1, 2} : Finset (Fin 3)).card = 2) ▸ Finset.card_le_card h12
    have hle2 : S.card ≤ 2 := (Finset.card_le_univ S).trans_eq (by decide)
    omega

/-- Pure computational-basis eigenstate `|true⟩⟨true|` for `Z`. -/
def zTrueState : Density Bool where
  matrix := Z.proj true
  positive := by
    have h := posSemidef_conjTranspose_mul_self (Z.proj true)
    rwa [(Z.hermitian true).eq, Z.idempotent true] at h
  trace_one := by
    simp [Z, DDF.Physics.QuantumStatesAndObservables.coordinateMeasurement,
      Matrix.trace, Matrix.diag]

/-- Two-world repair arena built from `slotEligibility` with identity observation map `obs = id`. -/
def slotRepairArena : RepairArena Bool Bool Bool (Fin 3) where
  obs := id
  eligible := slotEligibility

/-- **Positive Hall Deficiency Can Have Zero Born Cost:**
positive Hall deficiency alone does not force positive Born rejection loss unless a deficient
outcome receives strictly positive Born mass. On `slotRepairArena` with `obs = id`, the worst-fiber
Hall deficiency is `1` (at outcome `false`), yet preparing `|true⟩⟨true|` (`zTrueState`) assigns
zero Born mass to `false` and incurs exact zero rejection loss under calibrated `Z` readout. -/
theorem hall_deficiency_zero_born_mass_no_loss :
    worstFiberDeficiency slotRepairArena = 1 ∧
    zTrueState.expect (Z.proj false) = 0 ∧
    rejectionLoss ((Device.measure Z).prob zTrueState)
      (admitsAccount (commonEligible slotRepairArena) (fun _ => id)) = 0 := by
  have hcommon : commonEligible slotRepairArena = slotEligibility := by
    funext o b
    ext r
    simp [commonEligible, slotRepairArena]
  have hdef : worstFiberDeficiency slotRepairArena = 1 := by
    unfold worstFiberDeficiency DDF.UnifiedReality.JusticeAndInstitutions.RecognitionAndRobustBearerRedress.reachableObs
      DDF.UnifiedReality.JusticeAndInstitutions.RecognitionAndRobustBearerRedress.fiberDeficiency
    have himg : (Finset.univ : Finset Bool).image slotRepairArena.obs = {false, true} := by decide
    rw [himg, Finset.sup_insert, Finset.sup_singleton, hcommon,
      slotEligibility_deficiency_false, slotEligibility_deficiency_true]
    rfl
  have hz0 : zTrueState.expect (Z.proj false) = 0 := by
    unfold Density.expect zTrueState
    rw [Z.orthogonal true false (by decide)]
    simp
  have hloss : rejectionLoss ((Device.measure Z).prob zTrueState)
      (admitsAccount (commonEligible slotRepairArena) (fun _ => id)) = 0 := by
    rw [hcommon,
      history_cost_born_cost zTrueState (fun _ => Device.measure_calibrated Z) slotEligibility false,
      history_cost_no_loss_iff (projective_born_law zTrueState Z)]
    intro b hb
    cases b
    · linarith
    · change HallCondition (slotEligibility true)
      rw [← hallDeficiency_eq_zero_iff_hall]
      exact slotEligibility_deficiency_true
  exact ⟨hdef, hz0, hloss⟩

/-- **Born Rejection Cost vs. Hall Fiber-Deficiency and Sion Minimax Bridge:**
1. Whenever a finite `RepairArena` has zero worst-fiber Hall deficiency (`worstFiberDeficiency A = 0`),
   every calibrated quantum readout supported on reachable archive observations incurs exact zero
   Born-law distortion (`rejectionLoss = 0`).
2. Strictly positive Born rejection loss requires strictly positive Born mass on a Hall-deficient
   outcome (characterized sharply by `born_loss_pos_iff_deficient_born_mass`; positive deficiency
   alone can still incur zero Born loss when deficient outcomes carry zero Born mass, as proved by
   `hall_deficiency_zero_born_mass_no_loss`).
3. Two distinct canonical positive-deficiency witnesses quantify deterministic vs. randomized costs:
   - In the balanced `qubitState false` / `Z` experiment on `slotEligibility` (`hallDeficiency = 1`
     at outcome `false`, which carries Born mass `1 / 2`), deterministic single-history admissibility
     incurs exact minimal Born-law total-variation distortion `1 / 2`.
   - In the separate three-world archive experiment `threeWorldRepairArena`
     (`worstFiberDeficiency = 1`, `fractionalHallCover = 3 / 2`), zero-query Sion minimax
     randomized failure equals `1 / 3` (attained by `uniformThreeSlotLaw`), while `1` binary query
     bit suffices for deterministic zero-cost recovery. -/
theorem born_cost_vs_hall_minimax_bridge
    {W O B R S R' W' : Type}
    [Fintype W] [Nonempty W] [Fintype O] [DecidableEq O]
    [Fintype B] [Nonempty B] [Fintype R] [DecidableEq R]
    [Fintype S] [DecidableEq S] [Fintype R'] [Fintype W']
    (A : RepairArena W O B R) (hzero : worstFiberDeficiency A = 0)
    (D : Device S R' W') (ρ : Density S) (P : ProjectiveMeasurement S O)
    (hreach : ∀ o, 0 < ρ.expect (P.proj o) → ∃ w, A.obs w = o)
    (read : B → W' → O) (cal : ∀ b, D.Calibrated (read b) P) :
    rejectionLoss (D.prob ρ) (admitsAccount (commonEligible A) read) = 0 ∧
    (hallDeficiency (slotEligibility false) = 1 ∧
      hallDeficiency (slotEligibility true) = 0 ∧
      IsLeast {r | ∃ q, AdmissibleLaw q (admitsAccount slotEligibility (fun _ => id)) ∧
        lawVariation ((Device.measure Z).prob (qubitState false)) q = r} (1 / 2)) ∧
    (worstFiberDeficiency threeWorldRepairArena = 1 ∧
      fractionalHallCover threeWorldRepairArena Finset.univ = 3 / 2 ∧
      (∀ w : Fin 3, failure threeWorldRepairArena uniformThreeSlotLaw w = 1 / 3) ∧
      (∀ μ : FiniteLaw ℝ (Fin 2 → Fin 4), ∃ w : Fin 3, 1 / 3 ≤ failure threeWorldRepairArena μ w) ∧
      GlobalDepth threeWorldRepairArena 1 ∧ ¬ GlobalDepth threeWorldRepairArena 0) := by
  obtain ⟨b₀⟩ := ‹Nonempty B›
  have hpol : PublicRepairPolicyExists A :=
    (robust_public_repair_iff_fiber_hall A).2.2.mpr hzero
  have hhall : ∀ o, (∃ w, A.obs w = o) → HallCondition (commonEligible A o) :=
    (robust_public_repair_iff_fiber_hall A).1.mp hpol
  have hborn_prob : FiniteProbLaw (fun o => ρ.expect (P.proj o)) :=
    projective_born_law ρ P
  have hzero_loss : rejectionLoss (D.prob ρ) (admitsAccount (commonEligible A) read) = 0 := by
    rw [history_cost_born_cost ρ cal (commonEligible A) b₀, history_cost_no_loss_iff hborn_prob]
    intro o ho
    exact hhall o (hreach o ho)
  obtain ⟨_, _, _, _, hfrac3, _, _, hdef3_eq, _, hunif3, hlower3, hd1_3, hnd0_3⟩ :=
    threeWorld_subsetArena_bridge
  have hdef3 : worstFiberDeficiency threeWorldRepairArena = 1 := by
    rw [hdef3_eq]
    decide
  exact ⟨hzero_loss,
    ⟨slotEligibility_deficiency_false, slotEligibility_deficiency_true, history_cost_balanced_price.2⟩,
    ⟨hdef3, hfrac3, hunif3, hlower3, hd1_3, hnd0_3⟩⟩

/-! ## Section 8: Pruned Transfer Atlas, Monomorphic Master, Witness, and Audit Gate -/

/-- Four verified direct-pruned cross-layer transfers spanning all four `TransferKind` modes. -/
def oneHistoryQuantumContinuityTransfers : List ConstraintTransfer :=
  [ ConstraintTransfer.ofNames "XFER.OHQC.FOURPORT"
      .informationalQuantumSubstrate .r4_regulatoryTarget
      ``DDF.UnifiedReality.QuantumAndRelativity.QuantumRecordRegion.necessary
      ``four_port_realization_obstruction_and_complex_separation .shapes
      ["Needing eight real ports or hidden auxiliary ports to realize the four-rate quantum region"]
      "For pure qubit preparation qubitState false, reference Z, and scalar-residual devices (R = Unit), every four-rate tuple in Region is realized by a pure-algebraic four-port real device on Bool x Bool with four labeled rows of rank at most one, at most three real-row ports always saturate a quadratic boundary, and at the strict interior center (1/2, 1/2, 1/2, 1/2) exact minimal port counts separate at 2 complex ports vs. 4 real ports (relaxing to the maximally mixed qubit or R = Bool permits 2 real ports at the center)."
      "Minimal complex port count on arbitrary strict interior points of Region away from the center (1/2, 1/2, 1/2, 1/2)."
      "Pure qubit preparation qubitState false with Z reference, scalar residual R = Unit, ordinary disagreement, and coherent sign-gate phase arm."
  , ConstraintTransfer.ofNames "XFER.OHQC.SHARPNOISE"
      .informationalQuantumSubstrate .r6_organismicGoal
      ``DDF.UnifiedReality.QuantumAndRelativity.QuantumRecordNoise.quadratic_bound
      ``imperfect_readers_quadratic_and_incoherent_bounds .prices
      ["Treating linear 2*(a+b) disagreement sensitivity as sharp for noisy quantum readers"]
      "Replacing a second binary reader changes rejection loss by at most M.disagreement <= 2*e - e^2 where e = a + b (strictly tighter than 2*e for e > 0), and under pinch-invariant incoherence tightens across all 0 <= e <= 2 to min(e, 2 - e), strictly improving on 2*e - e^2 for 0 < e < 1 and 1 < e < 2."
      "The exact residual phase structure inside a device that stays strictly below the quadratic ceiling."
      "Any finite Hilbert space, mixed density matrix, projective binary reference, and Kraus instrument."
  , ConstraintTransfer.ofNames "XFER.OHQC.HALLCOST"
      .r4_regulatoryTarget .r8_moralObligation
      ``DDF.FrontierDiscovery.HallMarriageNonFungibleAllocationBoundary.feasible_iff_hall
      ``continuity_accounts_and_forced_links_iff .forbids
      ["Postulating a globally consistent cross-time identity account when a finite group lacks enough later candidates"]
      "A consistent cross-time identity account exists iff every finite earlier subset satisfies Hall's marriage inequality, and whenever at least one account exists, a link is forced across all accounts iff a finite Hall-tight group certifies it."
      "Which concrete cross-time pairing is actual when multiple Hall-feasible accounts remain open or partial survival dissolves a tight bottleneck."
      "Arbitrary earlier and later individual sets with decidable equality and finite per-person eligibility neighborhoods."
  , ConstraintTransfer.ofNames "XFER.OHQC.ACCESSSEP"
      .layer0Ground .r7_consciousWelfare
      ``DDF.UnifiedReality.MetaphysicsAndTheology.RelativityEternityIncarnationAndRivals.one_bearer_two_readouts
      ``wave5_raw_state_vs_accessible_observation_separation .leavesOpen
      ["Inferring agent-accessible disclosure of a hidden date solely from mathematical decodability of a raw temporal state tuple"]
      "On a single concrete non-empty two-world Chalcedonian temporal carrier M from one_bearer_two_readouts, raw-state projections decode the date, an unrestricted channel on M reveals it on query 1, an observation-restricted channel on M with unreachable-past rule differences hides it at every finite adaptive horizon, and a delayed channel on M agrees on query 1 before leaking on query 2."
      "Which concrete cognitive access channel connects an underlying temporal state to conscious human observation."
      "Concrete non-empty two-world linearly ordered temporal eternity carrier paired with explicit adaptive interactive query channels." ]

/-- Catalog verification theorem for the four `XFER.OHQC.*` transfers. -/
theorem one_history_quantum_continuity_catalog_verified :
    ConstraintTransfer.CatalogOk "XFER.OHQC." 4 oneHistoryQuantumContinuityTransfers :=
  ConstraintTransfer.catalogOk_of_bool (by decide +kernel)

/-- Projection and compiler-generated congruence/recursor lemmas bundled separately from the
core mathematical theorems so `masterCoverExempt := []` remains empty. -/
private def OneHistoryAutoGeneratedAndProjectionLemmas : Prop :=
  type_of% @Account.earlier.{0, 0} ∧
  type_of% @Account.later.{0, 0} ∧
  type_of% @Account.survival.{0, 0} ∧
  type_of% @Account.evidence.{0, 0} ∧
  type_of% @PartialAccount.earlier.{0, 0} ∧
  type_of% @PartialAccount.later.{0, 0} ∧
  type_of% @PartialAccount.survival.{0, 0} ∧
  type_of% @PartialAccount.evidence.{0, 0} ∧
  type_of% @cutLink.congr_simp.{0, 0} ∧
  type_of% @hallEnough.congr_simp.{0, 0, 0} ∧
  type_of% @diagQubitState.congr_simp ∧
  type_of% @ExchangeWalk.brecOn.{0}

/-- Bundled universe-monomorphic proposition covering every public theorem in this module. -/
def OneHistoryQuantumContinuityResults : Prop :=
  type_of% four_port_real_exact_realizability_iff ∧
  type_of% four_port_exact_realizability_iff ∧
  type_of% @three_port_real_rank1_boundary_obstruction.{0} ∧
  type_of% @four_real_rank1_ports_minimal_on_strict_interior.{0} ∧
  type_of% @complex_phase_two_port_interior_separation.{0} ∧
  type_of% @four_outcome_support_requires_four_ports.{0, 0, 0} ∧
  type_of% @account_byMap.{0, 0} ∧
  type_of% @account_assignment.{0, 0} ∧
  type_of% @continuity_accounts_iff.{0, 0} ∧
  type_of% @continuity_delete_iff.{0, 0} ∧
  type_of% @continuity_required_iff_tight.{0, 0} ∧
  type_of% live_panel ∧
  type_of% panel_both_sides_ambiguous ∧
  type_of% panel_third_forced ∧
  type_of% panel_others_open ∧
  type_of% panel_own_row_cannot_decide ∧
  type_of% @partial_account_byMap.{0, 0} ∧
  type_of% @partial_account_assignment.{0, 0} ∧
  type_of% @partial_accounts_iff.{0, 0} ∧
  type_of% @partial_required_iff_surviving_tight.{0, 0} ∧
  type_of% partial_survival_dissolves_bottleneck ∧
  type_of% @dynamic_access_reachable_iff.{0, 0, 0, 0} ∧
  type_of% @dynamic_access_first_leak.{0, 0, 0, 0} ∧
  type_of% dynamic_access_impossible_past ∧
  type_of% dynamic_access_first_response_insufficient ∧
  type_of% wave5_raw_state_vs_accessible_observation_separation ∧
  type_of% @public_choice_common_action_iff.{0, 0, 0, 0} ∧
  type_of% @unique_bearer_fixed.{0, 0, 0} ∧
  type_of% @credential_equivariant_iff.{0, 0, 0, 0} ∧
  type_of% @public_choice_named_actor_iff.{0, 0, 0, 0, 0} ∧
  type_of% pairwise_actions_fail ∧
  type_of% @exchangeWalk_along.{0} ∧
  type_of% @exchange_orientation_iff.{0} ∧
  type_of% @exchange_balanced_tags.{0} ∧
  type_of% exchange_triangle ∧
  type_of% @exchange_reverse_also.{0} ∧
  type_of% forgetful_triangle ∧
  type_of% @exchange_extend_iff.{0} ∧
  type_of% @exchange_unique_extension_iff.{0} ∧
  type_of% @selection_requires_leak.{0, 0, 0, 0} ∧
  type_of% @tagLaw_probability.{0, 0} ∧
  type_of% @tag_report_bound.{0, 0} ∧
  type_of% @deviceReadout_invariant.{0, 0, 0} ∧
  type_of% @two_arm_calibration_iff.{0} ∧
  type_of% @readout_rate_bounds ∧
  type_of% @affinity_le_readoutCeiling ∧
  type_of% @partial_readout_for_any_instrument.{0, 0} ∧
  type_of% partial_readout_attainable_iff ∧
  type_of% partial_readout_perfect_when_answered ∧
  type_of% partial_readout_rare_and_exact ∧
  type_of% partial_readout_same_name_full_visibility ∧
  type_of% @history_cost_distance_floor.{0} ∧
  type_of% @history_cost_best_change.{0} ∧
  type_of% @history_cost_no_loss_iff.{0} ∧
  type_of% @calibrated_record_admits_iff.{0, 0, 0, 0, 0, 0} ∧
  type_of% @history_cost_born_cost.{0, 0, 0, 0, 0, 0} ∧
  type_of% @history_cost_least_cost.{0, 0, 0, 0, 0, 0} ∧
  type_of% @imperfect_readers_loss_le_disagreement.{0, 0, 0} ∧
  type_of% @imperfect_readers_sharpened_quadratic_bound.{0, 0, 0} ∧
  type_of% @imperfect_readers_incoherent_bound.{0, 0, 0} ∧
  type_of% @imperfect_readers_phase_region_bound.{0, 0, 0} ∧
  type_of% slots_both_locally_possible ∧
  type_of% slots_admits_iff ∧
  type_of% history_cost_balanced_price ∧
  type_of% @history_cost_calibrated_price.{0, 0} ∧
  type_of% @history_cost_refinement_iff.{0, 0} ∧
  type_of% after_is_weaker_than_before ∧
  type_of% @born_cost_vs_hall_minimax_bridge ∧
  type_of% @three_nonzero_real_rows_boundary_obstruction.{0} ∧
  type_of% @one_port_disagreement_trivial.{0, 0, 0} ∧
  type_of% four_port_realization_obstruction_and_complex_separation ∧
  type_of% @continuity_accounts_and_forced_links_iff.{0, 0} ∧
  type_of% @wave5_general_carrier_channel_separation.{0, 0, 0} ∧
  type_of% @imperfect_readers_quadratic_and_incoherent_bounds.{0, 0, 0} ∧
  type_of% @born_loss_pos_iff_deficient_born_mass.{0, 0, 0, 0, 0, 0} ∧
  type_of% hall_deficiency_zero_born_mass_no_loss ∧
  type_of% @imperfect_readers_incoherent_bound_sharp ∧
  type_of% one_history_quantum_continuity_catalog_verified ∧
  OneHistoryAutoGeneratedAndProjectionLemmas

/-- **Universe-Monomorphic Master Theorem:** unites the exact four-port real compression,
three-port real obstruction, exact two-port complex vs. four-port real center separation (for
`qubitState false`, `Z`, and `R = Unit`), all six one-history bridges with partial-survival and
same-carrier raw-vs-accessible separations, sharpened quadratic and exact all-range incoherent
quantum rejection sensitivity bounds, and the Born-cost vs. Hall-minimax bridge. -/
theorem one_history_quantum_continuity_and_four_port_master :
    OneHistoryQuantumContinuityResults :=
  ⟨four_port_real_exact_realizability_iff,
   four_port_exact_realizability_iff,
   @three_port_real_rank1_boundary_obstruction.{0},
   @four_real_rank1_ports_minimal_on_strict_interior.{0},
   @complex_phase_two_port_interior_separation.{0},
   @four_outcome_support_requires_four_ports.{0, 0, 0},
   @account_byMap.{0, 0},
   @account_assignment.{0, 0},
   @continuity_accounts_iff.{0, 0},
   @continuity_delete_iff.{0, 0},
   @continuity_required_iff_tight.{0, 0},
   live_panel,
   panel_both_sides_ambiguous,
   panel_third_forced,
   panel_others_open,
   panel_own_row_cannot_decide,
   @partial_account_byMap.{0, 0},
   @partial_account_assignment.{0, 0},
   @partial_accounts_iff.{0, 0},
   @partial_required_iff_surviving_tight.{0, 0},
   partial_survival_dissolves_bottleneck,
   @dynamic_access_reachable_iff.{0, 0, 0, 0},
   @dynamic_access_first_leak.{0, 0, 0, 0},
   dynamic_access_impossible_past,
   dynamic_access_first_response_insufficient,
   wave5_raw_state_vs_accessible_observation_separation,
   @public_choice_common_action_iff.{0, 0, 0, 0},
   @unique_bearer_fixed.{0, 0, 0},
   @credential_equivariant_iff.{0, 0, 0, 0},
   @public_choice_named_actor_iff.{0, 0, 0, 0, 0},
   pairwise_actions_fail,
   @exchangeWalk_along.{0},
   @exchange_orientation_iff.{0},
   @exchange_balanced_tags.{0},
   exchange_triangle,
   @exchange_reverse_also.{0},
   forgetful_triangle,
   @exchange_extend_iff.{0},
   @exchange_unique_extension_iff.{0},
   @selection_requires_leak.{0, 0, 0, 0},
   @tagLaw_probability.{0, 0},
   @tag_report_bound.{0, 0},
   @deviceReadout_invariant.{0, 0, 0},
   @two_arm_calibration_iff.{0},
   @readout_rate_bounds,
   @affinity_le_readoutCeiling,
   @partial_readout_for_any_instrument.{0, 0},
   partial_readout_attainable_iff,
   partial_readout_perfect_when_answered,
   partial_readout_rare_and_exact,
   partial_readout_same_name_full_visibility,
   @history_cost_distance_floor.{0},
   @history_cost_best_change.{0},
   @history_cost_no_loss_iff.{0},
   @calibrated_record_admits_iff.{0, 0, 0, 0, 0, 0},
   @history_cost_born_cost.{0, 0, 0, 0, 0, 0},
   @history_cost_least_cost.{0, 0, 0, 0, 0, 0},
   @imperfect_readers_loss_le_disagreement.{0, 0, 0},
   @imperfect_readers_sharpened_quadratic_bound.{0, 0, 0},
   @imperfect_readers_incoherent_bound.{0, 0, 0},
   @imperfect_readers_phase_region_bound.{0, 0, 0},
   slots_both_locally_possible,
   slots_admits_iff,
   history_cost_balanced_price,
   @history_cost_calibrated_price.{0, 0},
   @history_cost_refinement_iff.{0, 0},
   after_is_weaker_than_before,
   @born_cost_vs_hall_minimax_bridge,
   @three_nonzero_real_rows_boundary_obstruction.{0},
   @one_port_disagreement_trivial.{0, 0, 0},
   four_port_realization_obstruction_and_complex_separation,
   @continuity_accounts_and_forced_links_iff.{0, 0},
   @wave5_general_carrier_channel_separation.{0, 0, 0},
   @imperfect_readers_quadratic_and_incoherent_bounds.{0, 0, 0},
   @born_loss_pos_iff_deficient_born_mass.{0, 0, 0, 0, 0, 0},
   hall_deficiency_zero_born_mass_no_loss,
   @imperfect_readers_incoherent_bound_sharp,
   one_history_quantum_continuity_catalog_verified,
   ⟨@Account.earlier.{0, 0},
    @Account.later.{0, 0},
    @Account.survival.{0, 0},
    @Account.evidence.{0, 0},
    @PartialAccount.earlier.{0, 0},
    @PartialAccount.later.{0, 0},
    @PartialAccount.survival.{0, 0},
    @PartialAccount.evidence.{0, 0},
    @cutLink.congr_simp.{0, 0},
    @hallEnough.congr_simp.{0, 0, 0},
    @diagQubitState.congr_simp,
    @ExchangeWalk.brecOn.{0}⟩⟩

#ddf_witness one_history_quantum_continuity_and_four_port_master :
    (∃ M : Device Bool Unit FourPort,
      RealRowDevice M ∧
      M.errorRate (qubitState false) Z Prod.fst = 1 / 2 ∧
      M.errorRate (qubitState false) Z Prod.snd = 1 / 2 ∧
      M.disagreement (qubitState false) Prod.fst Prod.snd = 1 / 2 ∧
      (phased M Z).disagreement (qubitState false) Prod.fst Prod.snd = 1 / 2) ∧
    (complexCenterDevice.disagreement (qubitState false) (fun _ => false) id = 1 / 2 ∧
      (phased complexCenterDevice Z).disagreement (qubitState false) (fun _ => false) id = 1 / 2) ∧
    (RequiredLink (panel false) 2 2 ∧
      ¬ PartialRequired (panel false) ({1, 2, 3, 4} : Finset (Fin 5)) 2 2) ∧
    (SameThrough delayed id true false 1 ∧ ¬ SameThrough delayed id true false 2) ∧
    (PartialReadoutAttainable (1 / 10) 0 (9 / 10) ∧
      ¬ PartialReadoutAttainable (1 / 10) 0 (91 / 100)) ∧
    (IsLeast {r | ∃ q, AdmissibleLaw q (admitsAccount slotEligibility (fun _ => id)) ∧
      lawVariation ((Device.measure Z).prob (qubitState false)) q = r} (1 / 2) ∧
      worstFiberDeficiency threeWorldRepairArena = 1 ∧
      ∀ w : Fin 3, failure threeWorldRepairArena uniformThreeSlotLaw w = 1 / 3) := by
  have hm := one_history_quantum_continuity_and_four_port_master
  have h4 := hm.1 (1 / 2) (1 / 2) (1 / 2) (1 / 2)
  have hreg : Region (1 / 2) (1 / 2) (1 / 2) (1 / 2) := by
    unfold Region
    norm_num
  have hcc := hm.2.2.2.2.1
  have htf := hm.2.2.2.2.2.2.2.2.2.2.2.2.2.1 false
  have hps := hm.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hdel := hm.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hrare := hm.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hbp := hm.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨_, _, _, _, _, _, _, hdef3_eq, _, hunif3, _, _, _⟩ := threeWorld_subsetArena_bridge
  have hdef3 : worstFiberDeficiency threeWorldRepairArena = 1 := by
    rw [hdef3_eq]
    decide
  exact ⟨h4.mpr hreg, ⟨hcc.2.2.2.1, hcc.2.2.2.2.1⟩, ⟨htf, hps.2.1⟩, hdel, hrare,
    ⟨hbp.2, hdef3, hunif3⟩⟩

private def oneHistoryQuantumContinuityCouplings : List (Lean.Name × Lean.Name) :=
  [ (``DDF.UnifiedReality.QuantumAndRelativity.QuantumRecordNoise.incoherent_bound,
      ``imperfect_readers_incoherent_bound)
  , (``DDF.UnifiedReality.QuantumAndRelativity.QuantumRecordRegion.necessary,
      ``imperfect_readers_phase_region_bound)
  , (``DDF.UnifiedReality.QuantumAndRelativity.QuantumHistorySelection.selector_iff,
      ``public_choice_common_action_iff)
  , (``DDF.UnifiedReality.QuantumAndRelativity.QuantumHistorySelection.balanced_symmetry,
      ``exchange_balanced_tags)
  , (``DDF.UnifiedReality.QuantumAndRelativity.QuantumRecordAgreement.Device.isometry,
      ``deviceReadout_invariant)
  , (``DDF.UnifiedReality.QuantumAndRelativity.QuantumRecordAgreement.Device.Calibrated.born_marginal,
      ``history_cost_born_cost)
  , (``DDF.UnifiedReality.JusticeAndInstitutions.RecognitionAndRobustBearerRedress.robust_public_repair_iff_fiber_hall,
      ``born_cost_vs_hall_minimax_bridge)
  , (``DDF.UnifiedReality.JusticeAndInstitutions.HallCoverInquiryAndMinimax.threeWorld_subsetArena_bridge,
      ``born_cost_vs_hall_minimax_bridge) ]

end

end DDF.UnifiedReality.QuantumAndRelativity.OneHistoryQuantumContinuity

open DDF.UnifiedReality.QuantumAndRelativity.OneHistoryQuantumContinuity in
open DDF.Meta.KernelHygieneAndVacuityAudit (ModuleAuditConfig) in
#ddf_audit_frontier_module
  ({ label := "One-History Quantum Continuity and Four-Port Compression Frontier"
     master := some ``one_history_quantum_continuity_and_four_port_master
     bridgeIdPrefix := "XFER.OHQC."
     expectedTransferCount := some 4
     requireAllFourKinds := true
     requireUniqueTargets := true
     reachabilityMode := .directPruned
     auditNonVacuous := true
     auditPrivateTheorems := true
     checkAllLocalStructures := true
     requireMasterWitness := true
     requireMasterCoversPublic := true
     masterCoverExempt := []
     nonVacuousExempt := []
     extraCouplings := oneHistoryQuantumContinuityCouplings } : ModuleAuditConfig).withTransfers
       oneHistoryQuantumContinuityTransfers
