import DDF.Foundations.DiscreteAffineDynamics
import DDF.Foundations.OrderAndLattices
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Order.Interval.Set.Basic

/-!
# Safe-vs-Just Corridors, Robust Repair Under Causal Ambiguity, Non-Total Aesthetic Orders, and Sabbath Conservation

This standalone mathematical module formalizes four coupled structural boundaries in
ecological-humanitarian gating, causal-interventional repair, evaluative order theory,
and temporal leisure-service conservation over exact rational arithmetic (`ℚ`) and
finite combinatorics:

## Section 1: Safe-vs-Just Corridor, Coevolutionary Tipping Drift, IPC 3.1 Area-Famine Masking, and Indicator-Sacrifice

1. **Safe-Yet-Unjust Corridor and Coevolutionary Tipping Trap
   (`safe_just_corridor_and_coevolutionary_tipping_trap`, `admissible_crossover_time`)**:
   Given ordered ceilings `bJust < bSafe0` and an inward-drifting coevolutionary tipping
   boundary `tippingBoundary c t = bSafe0 - drift * t` (`drift > 0`), with admissible
   safe-and-just ceiling `admissibleCeiling c t = min bJust (tippingBoundary c t)`:
   - At `t = 0`, the open corridor `(bJust, tippingBoundary c 0)` is strictly nonempty
     (witnessed by `(bJust + bSafe0) / 2`), and every operating point inside it is
     biophysically safe yet humanly unjust (`¬ HumanlyJust` and `¬ SafeAndJust`).
   - For every static operating point `x` certified strictly safe at `t = 0`
     (`x < tippingBoundary c 0`), there exists a finite time `T : ℕ` such that for all
     `t ≥ T`, `tippingBoundary c t < x` and `admissibleCeiling c t < x`, proving that
     static safety certification inevitably enters an irreversible tipping trap under
     persistent inward coevolutionary drift.
   - Beyond a finite crossover horizon `T_cross`, the tipping cliff overtakes even the
     justice ceiling (`tippingBoundary c t < bJust`).

2. **IPC 3.1 Three-Conjunct Area-Famine Masking and Antibiotic Indicator-Sacrifice
   (`ipc_area_famine_masks_arbitrarily_many_catastrophe_households`,
   `ipc_area_famine_epsilon_margin_masking`,
   `area_famine_gate_denies_relief_to_arbitrary_catastrophe`,
   `aggregate_volume_cap_admits_indicated_care_sacrifice`)**:
   - Under the IPC 3.1 area-Famine rule requiring `(catastropheCount / N ≥ 1/5)`,
     `(malnutritionRate ≥ 3/10)`, and `(mortalityPer10k ≥ 2)`, for every `K : ℕ` there
     exist valid area configurations with `catastropheCount = K` where `AreaFamine`
     evaluates to `false` via each of three independent masking pathways:
     (i) denominator dilution (`N = 5 * K + 1 > 5 * K`),
     (ii) acute malnutrition sitting just below `3/10`, and
     (iii) crude mortality sitting just below `2`. Consequently, area-level Famine
     classifications cannot safely gate emergency household-level life-saving relief.
   - Analogously, an aggregate antibiotic-volume cap `indicated + nonIndicated ≤ cap`
     can be met identically by withholding clinically indicated care while leaving
     `100%` of non-indicated overuse intact, proving that aggregate volume caps require
     disaggregated clinical-adequacy floors.

## Section 2: Robust Repair Under Causal Underdetermination and Shared-Reservoir Coupled-Flow Starvation

1. **Robust Intervention Dominance Over Delay Under Causal Ambiguity
   (`robust_repair_strictly_dominates_delay_under_causal_ambiguity`,
   `causal_underdetermination_robust_repair_witness`,
   `waiting_can_dominate_when_no_robust_action_exists`)**:
   - Whenever an ambiguity set `M_E` of evidence-consistent causal models is nontrivial
     (`|M_E| ≥ 2`, i.e., `∃ M₁ ∈ M_E, ∃ M₂ ∈ M_E, M₁ ≠ M₂`), an epistemically robust
     action `a` (preserving invariants and loss `≤ L_rep` across every `M ∈ M_E`)
     strictly dominates delaying `k ≥ 1` periods at per-period ongoing harm `h_delay > 0`
     under every model `M ∈ M_E`, under every affine/Bayesian weighting over finite
     subsets of `M_E`, and under minimax worst-case loss. Causal non-uniqueness never
     justifies delaying an epistemically robust repair.
   - A sharp boundary witness demonstrates conversely that when no single robust action
     exists across `M_E` and model-mismatch damage exceeds `2 * k * h_delay`, waiting to
     resolve causal ambiguity can strictly reduce both uniform Bayesian expected loss and
     minimax worst-case loss.

2. **Shared-Reservoir Coupled-Flow Starvation
   (`local_conductance_gain_starves_parallel_vessel_under_fixed_inflow`,
   `local_conductance_gain_breaches_parallel_floor`,
   `expanding_shared_inflow_restores_both_vessels_iff`)**:
   - In a conserved two-vessel parallel network with fixed reservoir inflow `Q > 0` and
     positive conductances `g₁, g₂ > 0`, flow splits as `q₁ = Q * g₁ / (g₁ + g₂)` and
     `q₂ = Q * g₂ / (g₁ + g₂)` with `q₁ + q₂ = Q`.
   - Any purely local repair increasing `g₁` to `g₁' > g₁` while holding `Q` and `g₂`
     fixed strictly increases `q₁` and strictly decreases `q₂` by the exact equal
     conservation transfer `Q * g₂ * (g₁' - g₁) / ((g₁' + g₂) * (g₁ + g₂))`, and large
     enough local gains drive `q₂` below any initially satisfied positive viability floor
     `qMin`.
   - Preserving `q₂` under `g₁ ↦ g₁'` is equivalent to expanding shared reservoir inflow
     to at least `Q' ≥ Q * (g₁' + g₂) / (g₁ + g₂)`.

## Section 3: Humean Corrigible Non-Total Aesthetic Partial Order

- Modeling critic perception profiles with objective structural-error counts
  (`missedRelations : Work → ℕ`) and two orthogonal blameless sensibilities
  (`contrapuntal` vs `lyrical`), the Humean error-elimination refinement operator
  `errorEliminate` (restricting to `∀ w, missedRelations w = 0`) is deflationary,
  monotone, and idempotent.
- `error_eliminated_aesthetic_order_remains_non_total` proves in full generality that
  eliminating `100%` of structural perception errors leaves the Pareto dominance order
  strictly non-total and unrepresentable by any faithful scalar ranking whenever two
  error-free blameless sensibilities trade off across two works.
- `humean_aesthetic_partial_order_concrete_witness` exhibits a concrete three-work
  `PartialOrder` (`humeanRefinedPartialOrder`) showing simultaneously: strict rejection
  of defective readings, refutation of pure relativism (objective superiority over a
  flawed work is unblocked by error elimination), and a nonempty incomparable
  Pareto-maximal frontier.

## Section 4: Sabbath Leisure-Externality Conservation Law and Unified Synthesis

- Modeling `n ≥ 1` participants over `T ≥ 1` time slots with roles
  `{staffedLeisure, unstaffedRest, activeService}` under the staffed-leisure externality
  constraint (`(∃ i, assign i t = .staffedLeisure) → (∃ j, assign j t = .activeService)`):
  - `no_universal_simultaneous_staffed_leisure`: in no slot `t` can every participant
    simultaneously enjoy `staffedLeisure`.
  - `staffed_leisure_caps_simultaneous_rest_count` and
    `total_rest_slots_conservation_bound`: any slot with staffed leisure caps
    simultaneous rest at `n - 1` participants, bounding total rest slots across `T`
    staffed slots by `T * (n - 1)`.
  - `single_slot_staffed_leisure_forces_unexempted_service_stratum`: at `T = 1`, any
    nonempty staffed-leisure group forces at least one participant into zero rest slots.
  - `staggered_or_unstaffed_sabbath_guarantees_every_participant_rest` and
    `universal_simultaneous_staffed_leisure_infeasible_staggered_feasible`: exact
    feasibility is constructively restored by either (a) simultaneous universal
    `unstaffedRest` in `T = 1` slot for every `n ≥ 1`, or (b) staggered rotation over
    `T ≥ 2` slots for every `n ≥ 2` (with exact symmetric `1` service slot and `n - 1`
    staffed-leisure slots per participant when `T = n ≥ 2`).

## Explicit Modeling Boundaries

- **Linear coevolutionary drift**: `tippingBoundary` models inward drift at a constant
  positive rate `drift > 0` over discrete ticks `t : ℕ`; nonlinear feedback acceleration
  or active restorative interventions that raise `bSafe` lie outside the static-policy
  drift model.
- **Additive delay harm**: Section 2.1 assumes constant per-period delay harm `h_delay > 0`
  added uniformly across `M ∈ M_E`; state-dependent or negative waiting costs would
  alter the dominance margin.
- **Linear parallel conductance**: Section 2.2 models steady-state linear resistive/hydraulic
  flow splitting under fixed total inflow `Q`; nonlinear head-loss laws and elastic
  reservoir storage are external to this conserved splitter model.
- **Unit-staff externality floor**: Section 4 imposes a minimum of one active server per
  staffed-leisure slot; higher staffing ratios `s ≥ 2` tighten the per-slot rest cap
  further from `n - 1` to `n - s`.
- **Exact rational arithmetic and axiom discipline**: All algebraic, order-theoretic, and
  combinatorial proofs use `ℚ`, `ℕ`, and `Fin`, with complete proofs, zero custom axioms,
  and only the standard Lean 4 axioms `{propext, Classical.choice, Quot.sound}`.
-/

namespace DDF.FrontierDiscovery.SafeJustCorridorRobustRepairAndSabbathConservation

open scoped BigOperators

/-! ## Section 1: Safe-vs-Just Corridor, Coevolutionary Drift, IPC 3.1 Masking, and Indicator-Sacrifice -/

section SafeJustAndMasking

/-- Ecological-social corridor with static human-justice ceiling `bJust`,
initial biophysical tipping boundary `bSafe0` strictly above `bJust`, and
positive coevolutionary inward drift rate `drift > 0`. -/
structure CoevolutionaryCorridor where
  bJust : ℚ
  bSafe0 : ℚ
  drift : ℚ
  just_lt_safe0 : bJust < bSafe0
  drift_pos : 0 < drift

/-- Time-evolving biophysical tipping boundary `B_safe(t) = B_safe(0) - δ * t`
moving inward under adaptive trait or ecological drift. -/
def tippingBoundary (c : CoevolutionaryCorridor) (t : ℕ) : ℚ :=
  c.bSafe0 - c.drift * (t : ℚ)

/-- Safe-and-just admissible ceiling `Admissible(t) = min B_just (B_safe t)`. -/
def admissibleCeiling (c : CoevolutionaryCorridor) (t : ℕ) : ℚ :=
  min c.bJust (tippingBoundary c t)

/-- Operating state `x` is strictly inside the biophysical tipping boundary at tick `t`. -/
def BiophysicalSafe (c : CoevolutionaryCorridor) (t : ℕ) (x : ℚ) : Prop :=
  x < tippingBoundary c t

/-- Operating state `x` respects the human-justice ceiling `B_just`. -/
def HumanlyJust (c : CoevolutionaryCorridor) (x : ℚ) : Prop :=
  x ≤ c.bJust

/-- Operating state `x` lies within the combined safe-and-just admissible ceiling at tick `t`. -/
def SafeAndJust (c : CoevolutionaryCorridor) (t : ℕ) (x : ℚ) : Prop :=
  x ≤ admissibleCeiling c t

/-- Open safe-yet-unjust corridor `(B_just, B_safe 0)` at initial time `t = 0`. -/
def safeYetUnjustCorridor (c : CoevolutionaryCorridor) : Set ℚ :=
  Set.Ioo c.bJust (tippingBoundary c 0)

theorem tippingBoundary_zero (c : CoevolutionaryCorridor) :
    tippingBoundary c 0 = c.bSafe0 := by
  simp only [tippingBoundary, Nat.cast_zero, mul_zero, sub_zero]

theorem tippingBoundary_strictAnti (c : CoevolutionaryCorridor) {t₁ t₂ : ℕ} (h : t₁ < t₂) :
    tippingBoundary c t₂ < tippingBoundary c t₁ := by
  have hq : (t₁ : ℚ) < (t₂ : ℚ) := Nat.cast_lt.mpr h
  have hmul : c.drift * (t₁ : ℚ) < c.drift * (t₂ : ℚ) :=
    mul_lt_mul_of_pos_left hq c.drift_pos
  unfold tippingBoundary
  linarith

theorem admissibleCeiling_zero (c : CoevolutionaryCorridor) :
    admissibleCeiling c 0 = c.bJust := by
  unfold admissibleCeiling
  rw [tippingBoundary_zero]
  exact min_eq_left c.just_lt_safe0.le

theorem admissibleCeiling_antitone (c : CoevolutionaryCorridor) {t₁ t₂ : ℕ} (h : t₁ ≤ t₂) :
    admissibleCeiling c t₂ ≤ admissibleCeiling c t₁ := by
  have hq : (t₁ : ℚ) ≤ (t₂ : ℚ) := Nat.cast_le.mpr h
  have hmul : c.drift * (t₁ : ℚ) ≤ c.drift * (t₂ : ℚ) :=
    mul_le_mul_of_nonneg_left hq c.drift_pos.le
  have htip : tippingBoundary c t₂ ≤ tippingBoundary c t₁ := by
    unfold tippingBoundary
    linarith
  unfold admissibleCeiling
  exact le_min (min_le_left c.bJust (tippingBoundary c t₂))
    (le_trans (min_le_right c.bJust (tippingBoundary c t₂)) htip)

theorem safeAndJust_iff (c : CoevolutionaryCorridor) (t : ℕ) (x : ℚ) :
    SafeAndJust c t x ↔ HumanlyJust c x ∧ x ≤ tippingBoundary c t := by
  unfold SafeAndJust HumanlyJust admissibleCeiling
  exact le_min_iff

/-- Finite crossover horizon: after a finite tick `T_cross`, coevolutionary drift drives
the biophysical tipping boundary strictly below the static justice ceiling `bJust`, so
the tipping boundary itself becomes the sole binding admissible ceiling. -/
theorem admissible_crossover_time (c : CoevolutionaryCorridor) :
    ∃ T_cross : ℕ, ∀ t : ℕ, T_cross ≤ t →
      tippingBoundary c t < c.bJust ∧
      admissibleCeiling c t = tippingBoundary c t ∧
      admissibleCeiling c t < c.bJust := by
  obtain ⟨T_cross, hT⟩ := DDF.Foundations.DiscreteAffineDynamics.linear_drift_exceeds_bound
    (u := fun t : ℕ => -tippingBoundary c t) (x₀ := -c.bSafe0) c.drift_pos
    (fun n => le_of_eq (by unfold tippingBoundary; ring)) (-c.bJust)
  refine ⟨T_cross, fun t ht => ?_⟩
  have htip : tippingBoundary c t < c.bJust := by linarith [hT t ht]
  have hadm : admissibleCeiling c t = tippingBoundary c t := min_eq_right htip.le
  exact ⟨htip, hadm, by rw [hadm]; exact htip⟩

/-- **Safe-Yet-Unjust Corridor and Coevolutionary Tipping Trap.**
For any coevolutionary corridor `c` with `bJust < bSafe0` and `drift > 0`:
1. At `t = 0`, the open corridor `(bJust, tippingBoundary c 0)` is strictly nonempty
   and every state `x` inside it is biophysically safe at `t = 0` yet humanly unjust
   and inadmissible under `admissibleCeiling c 0`.
2. For every static operating point `x` certified strictly safe at `t = 0`
   (`x < tippingBoundary c 0`), there exists a finite positive time `T : ℕ` (`0 < T`)
   such that for all `t ≥ T`, `tippingBoundary c t < x` and `admissibleCeiling c t < x`,
   proving that statically certified policies irreversibly enter the tipping zone under
   drift. -/
theorem safe_just_corridor_and_coevolutionary_tipping_trap (c : CoevolutionaryCorridor) :
    (safeYetUnjustCorridor c).Nonempty ∧
    (∀ x ∈ safeYetUnjustCorridor c,
      BiophysicalSafe c 0 x ∧ ¬ HumanlyJust c x ∧ ¬ SafeAndJust c 0 x) ∧
    (∀ x : ℚ, BiophysicalSafe c 0 x →
      ∃ T : ℕ, 0 < T ∧ ∀ t : ℕ, T ≤ t →
        tippingBoundary c t < x ∧
        ¬ BiophysicalSafe c t x ∧
        admissibleCeiling c t < x ∧
        ¬ SafeAndJust c t x) := by
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨(c.bJust + c.bSafe0) / 2, ?_⟩
    change c.bJust < (c.bJust + c.bSafe0) / 2 ∧
      (c.bJust + c.bSafe0) / 2 < tippingBoundary c 0
    rw [tippingBoundary_zero]
    exact ⟨by linarith [c.just_lt_safe0], by linarith [c.just_lt_safe0]⟩
  · intro x hx
    obtain ⟨hlo, hhi⟩ := hx
    refine ⟨hhi, ?_, ?_⟩
    · intro hj
      unfold HumanlyJust at hj
      linarith
    · intro hsj
      unfold SafeAndJust at hsj
      rw [admissibleCeiling_zero] at hsj
      linarith
  · intro x hx
    obtain ⟨T, hT⟩ := DDF.Foundations.DiscreteAffineDynamics.linear_drift_exceeds_bound
      (u := fun t : ℕ => -tippingBoundary c t) (x₀ := -c.bSafe0) c.drift_pos
      (fun n => le_of_eq (by unfold tippingBoundary; ring)) (-x)
    have hTpos : 0 < T := by
      by_contra h0
      have hT0 : T = 0 := by omega
      subst hT0
      have hcontra : -x < -tippingBoundary c 0 := hT 0 le_rfl
      unfold BiophysicalSafe at hx
      linarith
    refine ⟨T, hTpos, fun t ht => ?_⟩
    have htip : tippingBoundary c t < x := by linarith [hT t ht]
    have hnotSafe : ¬ BiophysicalSafe c t x := by
      intro hs
      unfold BiophysicalSafe at hs
      linarith
    have hadm : admissibleCeiling c t < x :=
      lt_of_le_of_lt (min_le_right c.bJust (tippingBoundary c t)) htip
    have hnotSJ : ¬ SafeAndJust c t x := by
      intro hsj
      unfold SafeAndJust at hsj
      linarith
    exact ⟨htip, hnotSafe, hadm, hnotSJ⟩

/-- IPC 3.1 area assessment configuration for a zone of `totalHouseholds > 0` households,
with `catastropheCount ≤ totalHouseholds` households in IPC Phase 5 (Catastrophe),
acute malnutrition prevalence `malnutritionRate ∈ [0, 1]`, and crude mortality rate
`mortalityPer10k ≥ 0` (deaths per 10,000 persons per day). -/
structure IPCAreaConfig where
  totalHouseholds : ℕ
  catastropheCount : ℕ
  malnutritionRate : ℚ
  mortalityPer10k : ℚ
  households_pos : 0 < totalHouseholds
  catastrophe_le_total : catastropheCount ≤ totalHouseholds
  malnutrition_nonneg : 0 ≤ malnutritionRate
  malnutrition_le_one : malnutritionRate ≤ 1
  mortality_nonneg : 0 ≤ mortalityPer10k

/-- Share of area households experiencing IPC Phase 5 Catastrophe. -/
def catastropheShare (cfg : IPCAreaConfig) : ℚ :=
  (cfg.catastropheCount : ℚ) / (cfg.totalHouseholds : ℚ)

/-- IPC 3.1 three-conjunct area-Famine predicate:
`(catastropheCount / N ≥ 1/5) ∧ (malnutritionRate ≥ 3/10) ∧ (mortalityPer10k ≥ 2)`. -/
def AreaFamine (cfg : IPCAreaConfig) : Prop :=
  (1 / 5 : ℚ) ≤ catastropheShare cfg ∧
  (3 / 10 : ℚ) ≤ cfg.malnutritionRate ∧
  (2 : ℚ) ≤ cfg.mortalityPer10k

/-- Computable Boolean classifier matching `AreaFamine`. -/
def areaFamineBool (cfg : IPCAreaConfig) : Bool :=
  decide ((1 / 5 : ℚ) ≤ catastropheShare cfg) &&
  decide ((3 / 10 : ℚ) ≤ cfg.malnutritionRate) &&
  decide ((2 : ℚ) ≤ cfg.mortalityPer10k)

theorem areaFamineBool_eq_true_iff (cfg : IPCAreaConfig) :
    areaFamineBool cfg = true ↔ AreaFamine cfg := by
  unfold areaFamineBool AreaFamine
  rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq,
    decide_eq_true_eq, and_assoc]

theorem areaFamineBool_eq_false_iff (cfg : IPCAreaConfig) :
    areaFamineBool cfg = false ↔ ¬ AreaFamine cfg := by
  rw [Bool.eq_false_iff]
  constructor
  · intro hne h
    exact hne ((areaFamineBool_eq_true_iff cfg).mpr h)
  · intro hnot ht
    exact hnot ((areaFamineBool_eq_true_iff cfg).mp ht)

/-- General denominator-dilution obstruction: whenever total area household count
strictly exceeds `5 * catastropheCount`, the Phase 5 share sits strictly below `1 / 5`
and `AreaFamine` fails regardless of acute malnutrition or mortality severity. -/
theorem denominator_dilution_falsifies_areaFamine (cfg : IPCAreaConfig)
    (hdil : 5 * cfg.catastropheCount < cfg.totalHouseholds) :
    catastropheShare cfg < 1 / 5 ∧ ¬ AreaFamine cfg ∧ areaFamineBool cfg = false := by
  have hNpos : (0 : ℚ) < (cfg.totalHouseholds : ℚ) := Nat.cast_pos.mpr cfg.households_pos
  have hdilq : ((5 * cfg.catastropheCount : ℕ) : ℚ) < (cfg.totalHouseholds : ℚ) :=
    Nat.cast_lt.mpr hdil
  push_cast at hdilq
  have hshare : catastropheShare cfg < 1 / 5 := by
    unfold catastropheShare
    rw [div_lt_iff₀ hNpos]
    linarith
  have hnot : ¬ AreaFamine cfg := by
    intro ⟨h1, _, _⟩
    linarith
  exact ⟨hshare, hnot, (areaFamineBool_eq_false_iff cfg).mpr hnot⟩

/-- **IPC 3.1 Three-Conjunct Area-Famine Masking Theorem.**
For EVERY `K : ℕ` (arbitrarily many households in IPC Phase 5 Catastrophe), there exist
valid area configurations with `catastropheCount = K` where `AreaFamine` is `false` via:
1. denominator dilution (`totalHouseholds > 5 * K`) even with `100%` acute malnutrition
   and extreme mortality (`10` per 10k/day);
2. acute malnutrition just below threshold (`29/100 < 3/10`) even when `100%` of
   households (for `K ≥ 1`) are in Phase 5 Catastrophe and mortality is `10` per 10k/day;
3. crude mortality just below threshold (`19/10 < 2`) even when `100%` of households
   (for `K ≥ 1`) are in Phase 5 Catastrophe and malnutrition is `100%`. -/
theorem ipc_area_famine_masks_arbitrarily_many_catastrophe_households (K : ℕ) :
    (∃ cfg : IPCAreaConfig,
      cfg.catastropheCount = K ∧
      5 * K < cfg.totalHouseholds ∧
      (3 / 10 : ℚ) ≤ cfg.malnutritionRate ∧
      (2 : ℚ) ≤ cfg.mortalityPer10k ∧
      ¬ AreaFamine cfg ∧
      areaFamineBool cfg = false) ∧
    (∃ cfg : IPCAreaConfig,
      cfg.catastropheCount = K ∧
      (1 ≤ K → catastropheShare cfg = 1 ∧ (1 / 5 : ℚ) ≤ catastropheShare cfg) ∧
      cfg.malnutritionRate < (3 / 10 : ℚ) ∧
      (2 : ℚ) ≤ cfg.mortalityPer10k ∧
      ¬ AreaFamine cfg ∧
      areaFamineBool cfg = false) ∧
    (∃ cfg : IPCAreaConfig,
      cfg.catastropheCount = K ∧
      (1 ≤ K → catastropheShare cfg = 1 ∧ (1 / 5 : ℚ) ≤ catastropheShare cfg) ∧
      (3 / 10 : ℚ) ≤ cfg.malnutritionRate ∧
      cfg.mortalityPer10k < (2 : ℚ) ∧
      ¬ AreaFamine cfg ∧
      areaFamineBool cfg = false) := by
  refine ⟨?_, ?_, ?_⟩
  · let cfgDil : IPCAreaConfig :=
      { totalHouseholds := 5 * K + 1
        catastropheCount := K
        malnutritionRate := 1
        mortalityPer10k := 10
        households_pos := by omega
        catastrophe_le_total := by omega
        malnutrition_nonneg := by norm_num
        malnutrition_le_one := by norm_num
        mortality_nonneg := by norm_num }
    have hdil : 5 * cfgDil.catastropheCount < cfgDil.totalHouseholds := by
      change 5 * K < 5 * K + 1
      omega
    have hfail := denominator_dilution_falsifies_areaFamine cfgDil hdil
    exact ⟨cfgDil, rfl, hdil,
      by change (3 / 10 : ℚ) ≤ 1; norm_num,
      by change (2 : ℚ) ≤ 10; norm_num,
      hfail.2.1, hfail.2.2⟩
  · let cfgMal : IPCAreaConfig :=
      { totalHouseholds := max K 1
        catastropheCount := K
        malnutritionRate := 29 / 100
        mortalityPer10k := 10
        households_pos := lt_of_lt_of_le Nat.zero_lt_one (Nat.le_max_right K 1)
        catastrophe_le_total := Nat.le_max_left K 1
        malnutrition_nonneg := by norm_num
        malnutrition_le_one := by norm_num
        mortality_nonneg := by norm_num }
    have hnot : ¬ AreaFamine cfgMal := by
      intro ⟨_, hmal, _⟩
      change (3 / 10 : ℚ) ≤ 29 / 100 at hmal
      norm_num at hmal
    refine ⟨cfgMal, rfl, ?_,
      by change (29 / 100 : ℚ) < 3 / 10; norm_num,
      by change (2 : ℚ) ≤ 10; norm_num,
      hnot, (areaFamineBool_eq_false_iff cfgMal).mpr hnot⟩
    intro hK
    have hshare : catastropheShare cfgMal = 1 := by
      unfold catastropheShare
      change (K : ℚ) / ((max K 1 : ℕ) : ℚ) = 1
      rw [Nat.max_eq_left hK]
      exact div_self (Nat.cast_ne_zero.mpr (by omega))
    exact ⟨hshare, by rw [hshare]; norm_num⟩
  · let cfgMort : IPCAreaConfig :=
      { totalHouseholds := max K 1
        catastropheCount := K
        malnutritionRate := 1
        mortalityPer10k := 19 / 10
        households_pos := lt_of_lt_of_le Nat.zero_lt_one (Nat.le_max_right K 1)
        catastrophe_le_total := Nat.le_max_left K 1
        malnutrition_nonneg := by norm_num
        malnutrition_le_one := by norm_num
        mortality_nonneg := by norm_num }
    have hnot : ¬ AreaFamine cfgMort := by
      intro ⟨_, _, hmort⟩
      change (2 : ℚ) ≤ 19 / 10 at hmort
      norm_num at hmort
    refine ⟨cfgMort, rfl, ?_,
      by change (3 / 10 : ℚ) ≤ 1; norm_num,
      by change (19 / 10 : ℚ) < 2; norm_num,
      hnot, (areaFamineBool_eq_false_iff cfgMort).mpr hnot⟩
    intro hK
    have hshare : catastropheShare cfgMort = 1 := by
      unfold catastropheShare
      change (K : ℚ) / ((max K 1 : ℕ) : ℚ) = 1
      rw [Nat.max_eq_left hK]
      exact div_self (Nat.cast_ne_zero.mpr (by omega))
    exact ⟨hshare, by rw [hshare]; norm_num⟩

/-- Arbitrarily tight margin masking: for any `K ≥ 1` and any positive shortfall `ε > 0`
(`ε ≤ 3/10`), placing either acute malnutrition at `3/10 - ε` or mortality at `2 - ε`
while `100%` of the `K` households are in Phase 5 Catastrophe still yields
`AreaFamine = false`. -/
theorem ipc_area_famine_epsilon_margin_masking (K : ℕ) (hK : 1 ≤ K)
    {ε : ℚ} (hε0 : 0 < ε) (hε_mal : ε ≤ 3 / 10) :
    (∃ cfg : IPCAreaConfig,
      cfg.catastropheCount = K ∧
      catastropheShare cfg = 1 ∧
      cfg.malnutritionRate = 3 / 10 - ε ∧
      (2 : ℚ) ≤ cfg.mortalityPer10k ∧
      ¬ AreaFamine cfg ∧
      areaFamineBool cfg = false) ∧
    (∃ cfg : IPCAreaConfig,
      cfg.catastropheCount = K ∧
      catastropheShare cfg = 1 ∧
      (3 / 10 : ℚ) ≤ cfg.malnutritionRate ∧
      cfg.mortalityPer10k = 2 - ε ∧
      ¬ AreaFamine cfg ∧
      areaFamineBool cfg = false) := by
  have hKpos : 0 < K := by omega
  have hK_ne : (K : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hKpos.ne'
  refine ⟨?_, ?_⟩
  · let cfg : IPCAreaConfig :=
      { totalHouseholds := K
        catastropheCount := K
        malnutritionRate := 3 / 10 - ε
        mortalityPer10k := 10
        households_pos := hKpos
        catastrophe_le_total := le_rfl
        malnutrition_nonneg := by linarith
        malnutrition_le_one := by linarith
        mortality_nonneg := by norm_num }
    have hnot : ¬ AreaFamine cfg := by
      intro ⟨_, hmal, _⟩
      change (3 / 10 : ℚ) ≤ 3 / 10 - ε at hmal
      linarith
    exact ⟨cfg, rfl,
      by unfold catastropheShare; change (K : ℚ) / (K : ℚ) = 1; exact div_self hK_ne,
      rfl, by change (2 : ℚ) ≤ 10; norm_num, hnot,
      (areaFamineBool_eq_false_iff cfg).mpr hnot⟩
  · let cfg : IPCAreaConfig :=
      { totalHouseholds := K
        catastropheCount := K
        malnutritionRate := 1
        mortalityPer10k := 2 - ε
        households_pos := hKpos
        catastrophe_le_total := le_rfl
        malnutrition_nonneg := by norm_num
        malnutrition_le_one := by norm_num
        mortality_nonneg := by linarith }
    have hnot : ¬ AreaFamine cfg := by
      intro ⟨_, _, hmort⟩
      change (2 : ℚ) ≤ 2 - ε at hmort
      linarith
    exact ⟨cfg, rfl,
      by unfold catastropheShare; change (K : ℚ) / (K : ℚ) = 1; exact div_self hK_ne,
      by change (3 / 10 : ℚ) ≤ 1; norm_num, rfl, hnot,
      (areaFamineBool_eq_false_iff cfg).mpr hnot⟩

/-- Any relief-allocation rule that gates emergency household aid on `AreaFamine`
necessarily denies all aid (`0`) to arbitrarily large populations `K` of Phase 5
Catastrophe households. -/
theorem area_famine_gate_denies_relief_to_arbitrary_catastrophe
    (grantRelief : IPCAreaConfig → ℕ)
    (hgated : ∀ cfg : IPCAreaConfig, ¬ AreaFamine cfg → grantRelief cfg = 0) (K : ℕ) :
    ∃ cfg : IPCAreaConfig,
      cfg.catastropheCount = K ∧ ¬ AreaFamine cfg ∧ grantRelief cfg = 0 := by
  obtain ⟨⟨cfg, hK, _, _, _, hnot, _⟩, _, _⟩ :=
    ipc_area_famine_masks_arbitrarily_many_catastrophe_households K
  exact ⟨cfg, hK, hnot, hgated cfg hnot⟩

/-- Disaggregated antibiotic dispensing profile splitting total volume into
clinically indicated care and non-indicated overuse. -/
structure AntibioticProfile where
  indicated : ℚ
  nonIndicated : ℚ
  indicated_nonneg : 0 ≤ indicated
  nonIndicated_nonneg : 0 ≤ nonIndicated

/-- Aggregate antibiotic volume metric `indicated + nonIndicated`. -/
def totalAntibioticVolume (p : AntibioticProfile) : ℚ :=
  p.indicated + p.nonIndicated

/-- Coarse aggregate volume-cap contract `indicated + nonIndicated ≤ cap`. -/
def MeetsVolumeCap (cap : ℚ) (p : AntibioticProfile) : Prop :=
  totalAntibioticVolume p ≤ cap

/-- Disaggregated clinical adequacy floor: every unit of clinical `need` is delivered. -/
def PreservesIndicatedCare (need : ℚ) (p : AntibioticProfile) : Prop :=
  need ≤ p.indicated

/-- Disaggregated stewardship target: zero non-indicated overuse. -/
def EliminatesNonIndicatedOveruse (p : AntibioticProfile) : Prop :=
  p.nonIndicated = 0

/-- **Aggregate Antibiotic-Volume Indicator-Sacrifice Violation.**
Whenever clinical need `need > 0` and non-indicated overuse `overuse > 0` each fit
within an aggregate volume cap `cap` (`need ≤ cap`, `overuse ≤ cap`) while their baseline
sum exceeds the cap (`cap < need + overuse`):
1. Genuine stewardship `(need, 0)` satisfies `MeetsVolumeCap cap`, preserves all
   indicated care, and eliminates all non-indicated overuse.
2. Perverse indicator-sacrifice `(cap - overuse, overuse)` also satisfies
   `MeetsVolumeCap cap` at exact cap saturation while strictly withholding clinically
   indicated care (shortfall `need + overuse - cap > 0`) and leaving `100%` of
   non-indicated overuse intact.
3. At `need = cap`, any purely volume-based audit cannot distinguish full clinical
   stewardship `(cap, 0)` from care-withholding sacrifice `(cap - overuse, overuse)`
   because both have identical aggregate volume `cap`. -/
theorem aggregate_volume_cap_admits_indicated_care_sacrifice
    {need overuse cap : ℚ}
    (hneed : 0 < need) (hoveruse : 0 < overuse)
    (hneed_le : need ≤ cap) (hoveruse_le : overuse ≤ cap)
    (hexceed : cap < need + overuse) :
    (∃ pSteward : AntibioticProfile,
      MeetsVolumeCap cap pSteward ∧
      PreservesIndicatedCare need pSteward ∧
      EliminatesNonIndicatedOveruse pSteward) ∧
    (∃ pSacrifice : AntibioticProfile,
      MeetsVolumeCap cap pSacrifice ∧
      totalAntibioticVolume pSacrifice = cap ∧
      pSacrifice.indicated < need ∧
      ¬ PreservesIndicatedCare need pSacrifice ∧
      need - pSacrifice.indicated = need + overuse - cap ∧
      pSacrifice.nonIndicated = overuse ∧
      ¬ EliminatesNonIndicatedOveruse pSacrifice) ∧
    (need = cap →
      ∀ audit : AntibioticProfile → Prop,
        (∀ p₁ p₂, totalAntibioticVolume p₁ = totalAntibioticVolume p₂ → (audit p₁ ↔ audit p₂)) →
        ∃ pSteward pSacrifice : AntibioticProfile,
          PreservesIndicatedCare need pSteward ∧
          EliminatesNonIndicatedOveruse pSteward ∧
          ¬ PreservesIndicatedCare need pSacrifice ∧
          pSacrifice.nonIndicated = overuse ∧
          (audit pSteward ↔ audit pSacrifice)) := by
  let pSteward : AntibioticProfile := ⟨need, 0, hneed.le, le_rfl⟩
  obtain ⟨u, hsum, _, hu0, hu0_lt, _⟩ :=
    DDF.Foundations.OrderAndLattices.weighted_linear_composite_violates_box_floor
      (ι := Fin 2) (K := ℚ) (Fintype.card_fin 2).ge
      (fun _ => (1 : ℚ)) (fun _ => zero_lt_one) (0 : Fin 2)
      need (need + overuse - cap) cap (sub_pos.mpr hexceed)
  simp only [Fin.sum_univ_two, one_mul] at hsum
  have hu0_eq : u 0 = cap - overuse := by linarith
  have hu1_eq : u 1 = overuse := by linarith
  let pSacrifice : AntibioticProfile := ⟨u 0, u 1, by linarith, by linarith⟩
  have hStewCap : MeetsVolumeCap cap pSteward := by
    change need + 0 ≤ cap
    linarith
  have hStewCare : PreservesIndicatedCare need pSteward := le_rfl
  have hStewOver : EliminatesNonIndicatedOveruse pSteward := rfl
  have hSacVol : totalAntibioticVolume pSacrifice = cap := hsum
  have hSacCap : MeetsVolumeCap cap pSacrifice := le_of_eq hSacVol
  have hSacIndLt : pSacrifice.indicated < need := hu0_lt
  have hSacNoCare : ¬ PreservesIndicatedCare need pSacrifice := fun h => hu0_lt.not_ge h
  have hSacShortfall : need - pSacrifice.indicated = need + overuse - cap := by
    change need - u 0 = need + overuse - cap
    linarith
  have hSacOver : pSacrifice.nonIndicated = overuse := hu1_eq
  have hSacNoElim : ¬ EliminatesNonIndicatedOveruse pSacrifice := by
    intro h
    change u 1 = 0 at h
    linarith
  refine ⟨⟨pSteward, hStewCap, hStewCare, hStewOver⟩,
    ⟨pSacrifice, hSacCap, hSacVol, hSacIndLt, hSacNoCare, hSacShortfall, hSacOver, hSacNoElim⟩, ?_⟩
  intro hEq audit haudit
  have hVolEq : totalAntibioticVolume pSteward = totalAntibioticVolume pSacrifice := by
    rw [hSacVol]
    change need + 0 = cap
    linarith
  exact ⟨pSteward, pSacrifice, hStewCare, hStewOver, hSacNoCare, hSacOver,
    haudit pSteward pSacrifice hVolEq⟩

end SafeJustAndMasking

/-! ## Section 2: Robust Repair Under Causal Underdetermination and Coupled-Flow Starvation -/

section RobustRepairAndCoupledFlow

/-- Interventional decision framework over causal models, actions, and outcomes:
`doOp M a` is the interventional outcome of action `a` under causal model `M`,
`invariants` encodes required safety/structural invariants, and `loss` measures harm. -/
structure CausalRepairProblem (CausalModel Action Outcome : Type*) where
  doOp : CausalModel → Action → Outcome
  invariants : Outcome → Prop
  loss : Outcome → ℚ

/-- Action `a` is epistemically robust over an ambiguity set `M_E` at loss ceiling
`L_rep` iff under every evidence-consistent causal model `M ∈ M_E`, executing `a`
satisfies all invariants and keeps loss at or below `L_rep`. -/
def IsEpistemicallyRobust {CausalModel Action Outcome : Type*}
    (P : CausalRepairProblem CausalModel Action Outcome)
    (M_E : Set CausalModel) (a : Action) (L_rep : ℚ) : Prop :=
  (∀ M ∈ M_E, P.invariants (P.doOp M a)) ∧
  (∀ M ∈ M_E, P.loss (P.doOp M a) ≤ L_rep)

/-- Strict uniform dominance of immediate action `a` over `wait` across every model
in the ambiguity set `M_E`. -/
def StrictlyDominatesOn {CausalModel Action Outcome : Type*}
    (P : CausalRepairProblem CausalModel Action Outcome)
    (M_E : Set CausalModel) (a wait : Action) : Prop :=
  ∀ M ∈ M_E, P.loss (P.doOp M a) < P.loss (P.doOp M wait)

/-- **Robust Repair Strictly Dominates Delay Under Causal Ambiguity.**
Even when the evidence-consistent ambiguity set `M_E` is strictly nontrivial (`|M_E| ≥ 2`,
housing distinct models `M₁ ≠ M₂`), if `a` is epistemically robust on `M_E` and waiting
`k ≥ 1` periods incurs additive ongoing harm `k * h_delay` (`h_delay > 0`) in every
consistent model, then immediate robust repair `a`:
1. preserves all invariants and the loss ceiling `L_rep` across every `M ∈ M_E` despite
   persisting causal non-uniqueness (`M_E.Nontrivial`),
2. strictly dominates `wait` pointwise across every `M ∈ M_E` by the exact positive
   regret gap `k * h_delay`,
3. strictly reduces expected loss by `k * h_delay` under EVERY normalized weighting
   (every finite Bayesian prior) supported on `M_E`, and
4. strictly reduces minimax worst-case loss over every nonempty finite subset of `M_E`. -/
theorem robust_repair_strictly_dominates_delay_under_causal_ambiguity
    {CausalModel Action Outcome : Type*}
    (P : CausalRepairProblem CausalModel Action Outcome)
    (M_E : Set CausalModel)
    (hAmbig : M_E.Nontrivial)
    (a wait : Action) (L_rep h_delay : ℚ) (k : ℕ)
    (hk : 1 ≤ k) (hh : 0 < h_delay)
    (hRobust : IsEpistemicallyRobust P M_E a L_rep)
    (hDelay : ∀ M ∈ M_E, P.loss (P.doOp M wait) = P.loss (P.doOp M a) + (k : ℚ) * h_delay) :
    M_E.Nontrivial ∧
    M_E.Nonempty ∧
    (∀ M ∈ M_E, P.invariants (P.doOp M a) ∧ P.loss (P.doOp M a) ≤ L_rep) ∧
    StrictlyDominatesOn P M_E a wait ∧
    (∀ M ∈ M_E, P.loss (P.doOp M wait) - P.loss (P.doOp M a) = (k : ℚ) * h_delay ∧
      0 < (k : ℚ) * h_delay) ∧
    (∀ {m : ℕ} (M : Fin m → CausalModel) (w : Fin m → ℚ),
      (∀ i : Fin m, M i ∈ M_E) →
      (∑ i : Fin m, w i) = 1 →
      (∑ i : Fin m, w i * P.loss (P.doOp (M i) a)) <
        (∑ i : Fin m, w i * P.loss (P.doOp (M i) wait))) ∧
    (∀ {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (M : ι → CausalModel),
      (∀ i ∈ s, M i ∈ M_E) →
      s.sup' hs (fun i => P.loss (P.doOp (M i) a)) <
        s.sup' hs (fun i => P.loss (P.doOp (M i) wait))) := by
  have hk_pos : (0 : ℚ) < (k : ℚ) := Nat.cast_pos.mpr (by omega)
  have hkh_pos : 0 < (k : ℚ) * h_delay := mul_pos hk_pos hh
  have hdom : StrictlyDominatesOn P M_E a wait := by
    intro M hM
    have heq := hDelay M hM
    linarith
  refine ⟨hAmbig, hAmbig.nonempty,
    fun M hM => ⟨hRobust.1 M hM, hRobust.2 M hM⟩,
    hdom,
    fun M hM => ⟨by linarith [hDelay M hM], hkh_pos⟩,
    ?_, ?_⟩
  · intro m M w hM hsum1
    have hstep :
        (∑ i : Fin m, w i * P.loss (P.doOp (M i) wait)) =
          (∑ i : Fin m, w i * P.loss (P.doOp (M i) a)) + (k : ℚ) * h_delay := by
      have hterm : ∀ i : Fin m,
          w i * P.loss (P.doOp (M i) wait) =
            w i * P.loss (P.doOp (M i) a) + w i * ((k : ℚ) * h_delay) := by
        intro i
        rw [hDelay (M i) (hM i)]
        ring
      calc
        ∑ i : Fin m, w i * P.loss (P.doOp (M i) wait)
            = ∑ i : Fin m, (w i * P.loss (P.doOp (M i) a) + w i * ((k : ℚ) * h_delay)) :=
              Finset.sum_congr rfl fun i _ => hterm i
        _ = (∑ i : Fin m, w i * P.loss (P.doOp (M i) a)) +
              (∑ i : Fin m, w i * ((k : ℚ) * h_delay)) :=
              Finset.sum_add_distrib
        _ = (∑ i : Fin m, w i * P.loss (P.doOp (M i) a)) +
              (∑ i : Fin m, w i) * ((k : ℚ) * h_delay) := by
              rw [← Finset.sum_mul]
        _ = (∑ i : Fin m, w i * P.loss (P.doOp (M i) a)) + (k : ℚ) * h_delay := by
              rw [hsum1, one_mul]
    linarith
  · intro _ s hs M hM
    rw [Finset.sup'_lt_iff hs]
    intro i hi
    have hle_sup : P.loss (P.doOp (M i) wait) ≤
        s.sup' hs (fun j => P.loss (P.doOp (M j) wait)) :=
      (Finset.le_sup'_iff hs).mpr ⟨i, hi, le_rfl⟩
    exact lt_of_lt_of_le (hdom (M i) (hM i hi)) hle_sup

/-- Non-vacuity witness: two distinct observationally equivalent causal models
(`false ≠ true` sharing identical passive evidence) allow an epistemically robust
immediate repair that strictly dominates delaying `k ≥ 1` steps across both models. -/
theorem causal_underdetermination_robust_repair_witness
    {h_delay : ℚ} (hh : 0 < h_delay) {k : ℕ} (hk : 1 ≤ k) :
    ∃ (P : CausalRepairProblem Bool Bool (ℚ × Bool)) (M_E : Set Bool),
      M_E.Nontrivial ∧
      IsEpistemicallyRobust P M_E false 3 ∧
      StrictlyDominatesOn P M_E false true := by
  let P : CausalRepairProblem Bool Bool (ℚ × Bool) :=
    { doOp := fun M a =>
        match M, a with
        | false, false => (3, true)
        | true, false => (2, true)
        | false, true => (3 + (k : ℚ) * h_delay, true)
        | true, true => (2 + (k : ℚ) * h_delay, true)
      invariants := fun o => o.2 = true
      loss := fun o => o.1 }
  let M_E : Set Bool := Set.univ
  have hAmbig : M_E.Nontrivial := ⟨false, trivial, true, trivial, by decide⟩
  have hRobust : IsEpistemicallyRobust P M_E false 3 := by
    refine ⟨?_, ?_⟩
    · intro M _
      cases M <;> rfl
    · intro M _
      cases M
      · change (3 : ℚ) ≤ 3; norm_num
      · change (2 : ℚ) ≤ 3; norm_num
  have hDelay : ∀ M ∈ M_E,
      P.loss (P.doOp M true) = P.loss (P.doOp M false) + (k : ℚ) * h_delay := by
    intro M _
    cases M <;> rfl
  obtain ⟨_, _, _, hDom, _, _, _⟩ :=
    robust_repair_strictly_dominates_delay_under_causal_ambiguity.{0, 0, 0, 0}
      P M_E hAmbig false true 3 h_delay k hk hh hRobust hDelay
  exact ⟨P, M_E, hAmbig, hRobust, hDom⟩

/-- Sharp boundary showing why epistemic robustness is essential: when no single action
is simultaneously low-loss across two observationally equivalent models `false, true`
(each model penalizes the mismatched action by `Δ`), and resolving ambiguity after `k`
steps saves more than the delay cost (`(k : ℚ) * h_delay < Δ / 2`), waiting strictly
dominates committing blindly to either non-robust action under both uniform Bayesian
expected loss and minimax worst-case loss. -/
theorem waiting_can_dominate_when_no_robust_action_exists
    {Δ h_delay : ℚ} {k : ℕ} (hk : 1 ≤ k) (hh : 0 < h_delay)
    (hVOI : (k : ℚ) * h_delay < Δ / 2) :
    let lossAct0 : Bool → ℚ := fun M => match M with | false => 0 | true => Δ
    let lossAct1 : Bool → ℚ := fun M => match M with | false => Δ | true => 0
    let lossWaitResolve : Bool → ℚ := fun _ => (k : ℚ) * h_delay
    ((1 / 2 : ℚ) * lossWaitResolve false + (1 / 2 : ℚ) * lossWaitResolve true <
      (1 / 2 : ℚ) * lossAct0 false + (1 / 2 : ℚ) * lossAct0 true) ∧
    ((1 / 2 : ℚ) * lossWaitResolve false + (1 / 2 : ℚ) * lossWaitResolve true <
      (1 / 2 : ℚ) * lossAct1 false + (1 / 2 : ℚ) * lossAct1 true) ∧
    (max (lossWaitResolve false) (lossWaitResolve true) <
      max (lossAct0 false) (lossAct0 true)) ∧
    (max (lossWaitResolve false) (lossWaitResolve true) <
      max (lossAct1 false) (lossAct1 true)) := by
  have hk_pos : (0 : ℚ) < (k : ℚ) := Nat.cast_pos.mpr (by omega)
  have hkh_pos : 0 < (k : ℚ) * h_delay := mul_pos hk_pos hh
  have hΔ_pos : 0 < Δ := by linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · change (1 / 2 : ℚ) * ((k : ℚ) * h_delay) + (1 / 2 : ℚ) * ((k : ℚ) * h_delay) <
      (1 / 2 : ℚ) * 0 + (1 / 2 : ℚ) * Δ
    linarith
  · change (1 / 2 : ℚ) * ((k : ℚ) * h_delay) + (1 / 2 : ℚ) * ((k : ℚ) * h_delay) <
      (1 / 2 : ℚ) * Δ + (1 / 2 : ℚ) * 0
    linarith
  · change max ((k : ℚ) * h_delay) ((k : ℚ) * h_delay) < max 0 Δ
    rw [max_self, max_eq_right hΔ_pos.le]
    linarith
  · change max ((k : ℚ) * h_delay) ((k : ℚ) * h_delay) < max Δ 0
    rw [max_self, max_eq_left hΔ_pos.le]
    linarith

/-- Steady-state flow through Vessel 1 in a conserved two-vessel parallel network
with fixed total inflow `Q` and vessel conductances `g₁, g₂`. -/
def vesselFlow1 (Q g₁ g₂ : ℚ) : ℚ :=
  Q * g₁ / (g₁ + g₂)

/-- Steady-state flow through Vessel 2 in a conserved two-vessel parallel network
with fixed total inflow `Q` and vessel conductances `g₁, g₂`. -/
def vesselFlow2 (Q g₁ g₂ : ℚ) : ℚ :=
  Q * g₂ / (g₁ + g₂)

/-- Exact parallel flow conservation: `q₁ + q₂ = Q` whenever `g₁ + g₂ ≠ 0`. -/
theorem parallel_vessel_flow_conservation {Q g₁ g₂ : ℚ} (hsum : g₁ + g₂ ≠ 0) :
    vesselFlow1 Q g₁ g₂ + vesselFlow2 Q g₁ g₂ = Q := by
  unfold vesselFlow1 vesselFlow2
  rw [← add_div, ← mul_add, mul_div_cancel_right₀ Q hsum]

theorem parallel_vessel_flow_pos {Q g₁ g₂ : ℚ} (hQ : 0 < Q) (hg₁ : 0 < g₁) (hg₂ : 0 < g₂) :
    0 < vesselFlow1 Q g₁ g₂ ∧ 0 < vesselFlow2 Q g₁ g₂ := by
  have hsum : 0 < g₁ + g₂ := by linarith
  exact ⟨div_pos (mul_pos hQ hg₁) hsum, div_pos (mul_pos hQ hg₂) hsum⟩

/-- Exact zero-sum transfer formula: changing Vessel 1 conductance from `g₁` to `g₁'`
under fixed supply `Q` and fixed `g₂` shifts flow between the two vessels by exactly
`Q * g₂ * (g₁' - g₁) / ((g₁' + g₂) * (g₁ + g₂))`. -/
theorem parallel_vessel_flow_shift_exact {Q g₁ g₁' g₂ : ℚ}
    (hg₁ : 0 < g₁) (hg₁' : 0 < g₁') (hg₂ : 0 < g₂) :
    vesselFlow1 Q g₁' g₂ - vesselFlow1 Q g₁ g₂ =
      Q * g₂ * (g₁' - g₁) / ((g₁' + g₂) * (g₁ + g₂)) ∧
    vesselFlow2 Q g₁ g₂ - vesselFlow2 Q g₁' g₂ =
      Q * g₂ * (g₁' - g₁) / ((g₁' + g₂) * (g₁ + g₂)) ∧
    vesselFlow1 Q g₁' g₂ - vesselFlow1 Q g₁ g₂ =
      -(vesselFlow2 Q g₁' g₂ - vesselFlow2 Q g₁ g₂) := by
  have h1 : g₁ + g₂ ≠ 0 := by linarith
  have h1' : g₁' + g₂ ≠ 0 := by linarith
  have hden : (g₁' + g₂) * (g₁ + g₂) ≠ 0 := mul_ne_zero h1' h1
  have hshift1 :
      vesselFlow1 Q g₁' g₂ - vesselFlow1 Q g₁ g₂ =
        Q * g₂ * (g₁' - g₁) / ((g₁' + g₂) * (g₁ + g₂)) := by
    unfold vesselFlow1
    rw [eq_div_iff hden]
    calc
      (Q * g₁' / (g₁' + g₂) - Q * g₁ / (g₁ + g₂)) * ((g₁' + g₂) * (g₁ + g₂))
          = (Q * g₁' / (g₁' + g₂)) * (g₁' + g₂) * (g₁ + g₂) -
            (Q * g₁ / (g₁ + g₂)) * (g₁ + g₂) * (g₁' + g₂) := by ring
      _ = Q * g₁' * (g₁ + g₂) - Q * g₁ * (g₁' + g₂) := by
            rw [div_mul_cancel₀ _ h1', div_mul_cancel₀ _ h1]
      _ = Q * g₂ * (g₁' - g₁) := by ring
  have hcons := parallel_vessel_flow_conservation (Q := Q) h1
  have hcons' := parallel_vessel_flow_conservation (Q := Q) h1'
  have hzeroSum :
      vesselFlow1 Q g₁' g₂ - vesselFlow1 Q g₁ g₂ =
        -(vesselFlow2 Q g₁' g₂ - vesselFlow2 Q g₁ g₂) := by
    linarith
  have hshift2 :
      vesselFlow2 Q g₁ g₂ - vesselFlow2 Q g₁' g₂ =
        Q * g₂ * (g₁' - g₁) / ((g₁' + g₂) * (g₁ + g₂)) := by
    linarith
  exact ⟨hshift1, hshift2, hzeroSum⟩

/-- **Shared-Reservoir Coupled-Flow Starvation Theorem.**
Under fixed reservoir inflow `Q > 0` and positive conductances `g₁, g₂ > 0`, any
purely local repair increasing Vessel 1 conductance (`g₁' > g₁`) while keeping `Q` and
`g₂` fixed preserves `q₁ + q₂ = Q`, strictly increases Vessel 1 flow `q₁`, strictly
decreases Vessel 2 flow `q₂` (starving the parallel vessel), and extracts every unit of
Vessel 1's gain one-for-one from Vessel 2. -/
theorem local_conductance_gain_starves_parallel_vessel_under_fixed_inflow
    {Q g₁ g₁' g₂ : ℚ}
    (hQ : 0 < Q) (hg₁ : 0 < g₁) (hg₂ : 0 < g₂) (hgain : g₁ < g₁') :
    vesselFlow1 Q g₁ g₂ + vesselFlow2 Q g₁ g₂ = Q ∧
    vesselFlow1 Q g₁' g₂ + vesselFlow2 Q g₁' g₂ = Q ∧
    vesselFlow1 Q g₁ g₂ < vesselFlow1 Q g₁' g₂ ∧
    vesselFlow2 Q g₁' g₂ < vesselFlow2 Q g₁ g₂ ∧
    vesselFlow1 Q g₁' g₂ - vesselFlow1 Q g₁ g₂ =
      vesselFlow2 Q g₁ g₂ - vesselFlow2 Q g₁' g₂ := by
  have hg₁' : 0 < g₁' := lt_trans hg₁ hgain
  have h1 : g₁ + g₂ ≠ 0 := by linarith
  have h1' : g₁' + g₂ ≠ 0 := by linarith
  have hden_pos : 0 < (g₁' + g₂) * (g₁ + g₂) := mul_pos (by linarith) (by linarith)
  have hnum_pos : 0 < Q * g₂ * (g₁' - g₁) :=
    mul_pos (mul_pos hQ hg₂) (sub_pos.mpr hgain)
  have hdelta_pos : 0 < Q * g₂ * (g₁' - g₁) / ((g₁' + g₂) * (g₁ + g₂)) :=
    div_pos hnum_pos hden_pos
  obtain ⟨hshift1, hshift2, _⟩ := parallel_vessel_flow_shift_exact (Q := Q) hg₁ hg₁' hg₂
  exact ⟨parallel_vessel_flow_conservation h1,
    parallel_vessel_flow_conservation h1',
    by linarith,
    by linarith,
    by linarith⟩

/-- Viability-floor breach by local conductance expansion: for any positive Vessel 2
survival floor `qMin` initially satisfied (`qMin < vesselFlow2 Q g₁ g₂`), there exists
a purely local Vessel 1 conductance upgrade `g₁' > g₁` that strictly improves Vessel 1
while driving Vessel 2 strictly below `qMin`. -/
theorem local_conductance_gain_breaches_parallel_floor
    {Q g₁ g₂ qMin : ℚ}
    (hQ : 0 < Q) (hg₁ : 0 < g₁) (hg₂ : 0 < g₂) (hqMin : 0 < qMin)
    (hviable : qMin < vesselFlow2 Q g₁ g₂) :
    ∃ g₁' : ℚ,
      g₁ < g₁' ∧
      vesselFlow1 Q g₁ g₂ < vesselFlow1 Q g₁' g₂ ∧
      vesselFlow2 Q g₁' g₂ < qMin ∧
      qMin < vesselFlow2 Q g₁ g₂ := by
  have hstep_pos : 0 < Q * g₂ / qMin := div_pos (mul_pos hQ hg₂) hqMin
  have hgain : g₁ < g₁ + Q * g₂ / qMin := by linarith
  have hstarve :=
    local_conductance_gain_starves_parallel_vessel_under_fixed_inflow hQ hg₁ hg₂ hgain
  refine ⟨g₁ + Q * g₂ / qMin, hgain, hstarve.2.2.1, ?_, hviable⟩
  unfold vesselFlow2
  have hden : 0 < g₁ + Q * g₂ / qMin + g₂ := by linarith
  rw [div_lt_iff₀ hden]
  have hcancel : qMin * (Q * g₂ / qMin) = Q * g₂ := mul_div_cancel₀ (Q * g₂) hqMin.ne'
  have hexp :
      qMin * (g₁ + Q * g₂ / qMin + g₂) =
        qMin * (g₁ + g₂) + qMin * (Q * g₂ / qMin) := by
    ring
  have hpos_extra : 0 < qMin * (g₁ + g₂) := mul_pos hqMin (by linarith)
  rw [hexp, hcancel]
  linarith

/-- Exact cross-coupling conservation audit criterion: raising Vessel 1 conductance from
`g₁` to `g₁'` avoids starving Vessel 2 if and only if total shared reservoir inflow
expands to at least `Q * (g₁' + g₂) / (g₁ + g₂)`. -/
theorem expanding_shared_inflow_restores_both_vessels_iff
    {Q Q' g₁ g₁' g₂ : ℚ} (hg₁ : 0 < g₁) (hg₁' : 0 < g₁') (hg₂ : 0 < g₂) :
    vesselFlow2 Q g₁ g₂ ≤ vesselFlow2 Q' g₁' g₂ ↔
      Q * (g₁' + g₂) / (g₁ + g₂) ≤ Q' := by
  unfold vesselFlow2
  have h1 : 0 < g₁ + g₂ := by linarith
  have h1' : 0 < g₁' + g₂ := by linarith
  have hmul : Q' * g₂ / (g₁' + g₂) * (g₁ + g₂) = Q' * g₂ * (g₁ + g₂) / (g₁' + g₂) := by
    ring
  rw [div_le_iff₀ h1, hmul, le_div_iff₀ h1', div_le_iff₀ h1]
  have heq1 : Q * g₂ * (g₁' + g₂) = Q * (g₁' + g₂) * g₂ := by ring
  have heq2 : Q' * g₂ * (g₁ + g₂) = Q' * (g₁ + g₂) * g₂ := by ring
  rw [heq1, heq2]
  constructor
  · intro h
    exact le_of_mul_le_mul_right h hg₂
  · intro h
    exact mul_le_mul_of_nonneg_right h hg₂.le

end RobustRepairAndCoupledFlow

/-! ## Section 3: Humean Corrigible Non-Total Aesthetic Partial Order -/

section HumeanAestheticOrder

/-- Two orthogonal blameless aesthetic sensibilities (e.g., contrapuntal density
versus lyrical simplicity). -/
inductive AestheticSensibility where
  | contrapuntal
  | lyrical
  deriving DecidableEq, Repr

/-- An evaluator perception profile over works: records the evaluator's blameless
sensibility, an objective count of missed structural relations per work (`0` = error-free),
and the evaluator's work rating. -/
structure PerceptionProfile (Work : Type*) where
  sensibility : AestheticSensibility
  missedRelations : Work → ℕ
  rating : Work → ℚ

/-- Objective structural competence: the evaluator misses zero structural relations on
every work. -/
def IsErrorFree {Work : Type*} (e : PerceptionProfile Work) : Prop :=
  ∀ w : Work, e.missedRelations w = 0

/-- Humean error-elimination refinement operator: restricts an evaluator pool `E` to
structurally error-free evaluators (`missedRelations w = 0` for all `w`). -/
def errorEliminate {Work : Type*} (E : Set (PerceptionProfile Work)) :
    Set (PerceptionProfile Work) :=
  { e ∈ E | IsErrorFree e }

theorem errorEliminate_subset {Work : Type*} (E : Set (PerceptionProfile Work)) :
    errorEliminate E ⊆ E :=
  (DDF.Foundations.OrderAndLattices.InteriorOp.restrict (@IsErrorFree Work)).deflationary E

theorem errorEliminate_mono {Work : Type*} {E₁ E₂ : Set (PerceptionProfile Work)}
    (h : E₁ ⊆ E₂) : errorEliminate E₁ ⊆ errorEliminate E₂ :=
  (DDF.Foundations.OrderAndLattices.InteriorOp.restrict (@IsErrorFree Work)).mono h

theorem errorEliminate_idem {Work : Type*} (E : Set (PerceptionProfile Work)) :
    errorEliminate (errorEliminate E) = errorEliminate E :=
  (DDF.Foundations.OrderAndLattices.InteriorOp.restrict (@IsErrorFree Work)).idem E

theorem errorEliminate_zero_missed {Work : Type*} (E : Set (PerceptionProfile Work)) :
    ∀ e ∈ errorEliminate E, ∀ w : Work, e.missedRelations w = 0 :=
  fun _ he => he.2

/-- Unanimous Pareto preference relation induced by evaluator pool `E`. -/
def ParetoLe {Work : Type*} (E : Set (PerceptionProfile Work)) (w₁ w₂ : Work) : Prop :=
  ∀ e ∈ E, e.rating w₁ ≤ e.rating w₂

/-- Strict Pareto dominance induced by evaluator pool `E`. -/
def ParetoLt {Work : Type*} (E : Set (PerceptionProfile Work)) (w₁ w₂ : Work) : Prop :=
  ParetoLe E w₁ w₂ ∧ ∃ e ∈ E, e.rating w₁ < e.rating w₂

/-- Mutual Pareto incomparability of two works across evaluator pool `E`. -/
def ParetoIncomparable {Work : Type*} (E : Set (PerceptionProfile Work)) (w₁ w₂ : Work) : Prop :=
  ¬ ParetoLe E w₁ w₂ ∧ ¬ ParetoLe E w₂ w₁

/-- A work lies on the Pareto-maximal frontier of `E` iff no work strictly Pareto-dominates it. -/
def IsParetoMaximal {Work : Type*} (E : Set (PerceptionProfile Work)) (w : Work) : Prop :=
  ∀ w' : Work, ¬ ParetoLt E w w'

private theorem paretoLe_iff_foundations {Work : Type*} (E : Set (PerceptionProfile Work))
    (w₁ w₂ : Work) :
    ParetoLe E w₁ w₂ ↔
      DDF.Foundations.OrderAndLattices.ParetoLe
        (fun e : E => e.1.rating w₁) (fun e : E => e.1.rating w₂) :=
  ⟨fun h e => h e.1 e.2, fun h e he => h ⟨e, he⟩⟩

private theorem paretoLt_iff_foundations {Work : Type*} (E : Set (PerceptionProfile Work))
    (w₁ w₂ : Work) :
    ParetoLt E w₁ w₂ ↔
      DDF.Foundations.OrderAndLattices.ParetoLt
        (fun e : E => e.1.rating w₁) (fun e : E => e.1.rating w₂) :=
  ⟨fun ⟨hle, e, he, hlt⟩ => ⟨(paretoLe_iff_foundations E w₁ w₂).mp hle, ⟨e, he⟩, hlt⟩,
   fun ⟨hle, e, hlt⟩ => ⟨(paretoLe_iff_foundations E w₁ w₂).mpr hle, e.1, e.2, hlt⟩⟩

theorem paretoLe_refl {Work : Type*} (E : Set (PerceptionProfile Work)) (w : Work) :
    ParetoLe E w w :=
  (paretoLe_iff_foundations E w w).mpr (DDF.Foundations.OrderAndLattices.paretoLe_refl _)

theorem paretoLe_trans {Work : Type*} (E : Set (PerceptionProfile Work)) {w₁ w₂ w₃ : Work}
    (h₁₂ : ParetoLe E w₁ w₂) (h₂₃ : ParetoLe E w₂ w₃) :
    ParetoLe E w₁ w₃ :=
  (paretoLe_iff_foundations E w₁ w₃).mpr
    (DDF.Foundations.OrderAndLattices.paretoLe_trans
      ((paretoLe_iff_foundations E w₁ w₂).mp h₁₂)
      ((paretoLe_iff_foundations E w₂ w₃).mp h₂₃))

theorem paretoLt_iff_le_not_le {Work : Type*} (E : Set (PerceptionProfile Work)) (w₁ w₂ : Work) :
    ParetoLt E w₁ w₂ ↔ ParetoLe E w₁ w₂ ∧ ¬ ParetoLe E w₂ w₁ := by
  rw [paretoLt_iff_foundations, paretoLe_iff_foundations, paretoLe_iff_foundations]
  exact DDF.Foundations.OrderAndLattices.paretoLt_iff_le_not_le _ _

/-- Every evaluator pool `E` induces a genuine `Preorder` on `Work` via unanimous Pareto
dominance. -/
def aestheticPreorder {Work : Type*} (E : Set (PerceptionProfile Work)) : Preorder Work where
  le := ParetoLe E
  lt := ParetoLt E
  le_refl := paretoLe_refl E
  le_trans := fun _ _ _ => paretoLe_trans E
  lt_iff_le_not_ge := paretoLt_iff_le_not_le E

/-- Refining an evaluator pool by eliminating structurally defective evaluators is
monotone on unanimous dominance: no valid unanimous ranking is lost, while previously
obscured rankings can become unblocked. -/
theorem paretoLe_mono_errorEliminate {Work : Type*} (E : Set (PerceptionProfile Work))
    {w₁ w₂ : Work} (h : ParetoLe E w₁ w₂) :
    ParetoLe (errorEliminate E) w₁ w₂ :=
  fun e he => h e (errorEliminate_subset E he)

/-- **Humean Non-Totality Theorem After Complete Error Elimination.**
Even after `errorEliminate` removes `100%` of structural perception errors (`missedRelations = 0`),
whenever two error-free evaluators of distinct blameless sensibilities disagree in opposite
directions on two works `w₁, w₂`:
1. every remaining evaluator has zero missed structural relations on every work;
2. `w₁` and `w₂` are strictly Pareto-incomparable under `errorEliminate E`;
3. `ParetoLe (errorEliminate E)` is strictly non-total; and
4. no scalar ranking `R : Work → ℚ` can faithfully represent `ParetoLe (errorEliminate E)`. -/
theorem error_eliminated_aesthetic_order_remains_non_total
    {Work : Type*} (E : Set (PerceptionProfile Work))
    {e₁ e₂ : PerceptionProfile Work}
    (he₁ : e₁ ∈ errorEliminate E) (he₂ : e₂ ∈ errorEliminate E)
    (hsens : e₁.sensibility ≠ e₂.sensibility)
    {w₁ w₂ : Work}
    (h₁ : e₁.rating w₂ < e₁.rating w₁)
    (h₂ : e₂.rating w₁ < e₂.rating w₂) :
    (∀ e ∈ errorEliminate E, ∀ w : Work, e.missedRelations w = 0) ∧
    e₁.sensibility ≠ e₂.sensibility ∧
    ParetoIncomparable (errorEliminate E) w₁ w₂ ∧
    ¬ (∀ x y : Work, ParetoLe (errorEliminate E) x y ∨ ParetoLe (errorEliminate E) y x) ∧
    ¬ ∃ R : Work → ℚ, ∀ x y : Work, ParetoLe (errorEliminate E) x y ↔ R x ≤ R y := by
  let eval : Work → (errorEliminate E → ℚ) := fun w e => e.1.rating w
  obtain ⟨⟨hnot12', hnot21'⟩, hnoRep⟩ :=
    DDF.Foundations.OrderAndLattices.pareto_pullback_no_linear_representation
      (L := ℚ) eval (a := w₁) (b := w₂) (i := ⟨e₁, he₁⟩) (j := ⟨e₂, he₂⟩) h₁ h₂
  have hnot12 : ¬ ParetoLe (errorEliminate E) w₁ w₂ :=
    fun h => hnot12' ((paretoLe_iff_foundations (errorEliminate E) w₁ w₂).mp h)
  have hnot21 : ¬ ParetoLe (errorEliminate E) w₂ w₁ :=
    fun h => hnot21' ((paretoLe_iff_foundations (errorEliminate E) w₂ w₁).mp h)
  refine ⟨errorEliminate_zero_missed E, hsens, ⟨hnot12, hnot21⟩, ?_, ?_⟩
  · intro htot
    exact (htot w₁ w₂).elim hnot12 hnot21
  · rintro ⟨R, hR⟩
    exact hnoRep ⟨R, fun u v =>
      (paretoLe_iff_foundations (errorEliminate E) u v).symm.trans (hR u v)⟩

/-- Canonical three-work domain separating objective defect elimination from blameless
pluralism on the Pareto-maximal frontier. -/
inductive AestheticWork where
  | contrapuntalMaster
  | lyricalMaster
  | flawedSketch
  deriving DecidableEq, Repr

/-- Error-free critic with blameless contrapuntal sensibility. -/
def contrapuntalCritic : PerceptionProfile AestheticWork where
  sensibility := .contrapuntal
  missedRelations := fun _ => 0
  rating := fun
    | .contrapuntalMaster => 9
    | .lyricalMaster => 5
    | .flawedSketch => 2

/-- Error-free critic with blameless lyrical sensibility. -/
def lyricalCritic : PerceptionProfile AestheticWork where
  sensibility := .lyrical
  missedRelations := fun _ => 0
  rating := fun
    | .contrapuntalMaster => 5
    | .lyricalMaster => 9
    | .flawedSketch => 2

/-- Structurally defective evaluator who misses `2` structural relations in
`contrapuntalMaster` and consequently mis-ranks `flawedSketch` above it. -/
def defectiveCritic : PerceptionProfile AestheticWork where
  sensibility := .contrapuntal
  missedRelations := fun
    | .contrapuntalMaster => 2
    | .lyricalMaster => 0
    | .flawedSketch => 0
  rating := fun
    | .contrapuntalMaster => 1
    | .lyricalMaster => 5
    | .flawedSketch => 4

/-- Unrefined critic pool mixing both blameless error-free critics with one defective reader. -/
def rawCriticPool : Set (PerceptionProfile AestheticWork) :=
  {contrapuntalCritic, lyricalCritic, defectiveCritic}

/-- Humean error-eliminated critic pool. -/
def refinedCriticPool : Set (PerceptionProfile AestheticWork) :=
  errorEliminate rawCriticPool

theorem mem_refinedCriticPool_iff (e : PerceptionProfile AestheticWork) :
    e ∈ refinedCriticPool ↔ e = contrapuntalCritic ∨ e = lyricalCritic := by
  constructor
  · rintro ⟨hmem, herr⟩
    simp only [rawCriticPool, Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
    rcases hmem with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
    · have h0 : defectiveCritic.missedRelations .contrapuntalMaster = 0 :=
        herr .contrapuntalMaster
      change (2 : ℕ) = 0 at h0
      omega
  · rintro (rfl | rfl)
    · exact ⟨Or.inl rfl, fun _ => rfl⟩
    · exact ⟨Or.inr (Or.inl rfl), fun _ => rfl⟩

theorem refinedCriticPool_antisymm :
    ∀ x y : AestheticWork,
      ParetoLe refinedCriticPool x y → ParetoLe refinedCriticPool y x → x = y := by
  have hC : contrapuntalCritic ∈ refinedCriticPool :=
    (mem_refinedCriticPool_iff contrapuntalCritic).mpr (Or.inl rfl)
  intro x y hxy hyx
  have hc : contrapuntalCritic.rating x = contrapuntalCritic.rating y :=
    le_antisymm (hxy contrapuntalCritic hC) (hyx contrapuntalCritic hC)
  cases x <;> cases y <;> first | rfl | (norm_num [contrapuntalCritic] at hc)

/-- Genuine antisymmetric `PartialOrder` induced on `AestheticWork` by the Humean
error-eliminated critic pool. -/
def humeanRefinedPartialOrder : PartialOrder AestheticWork :=
  { aestheticPreorder refinedCriticPool with
    le_antisymm := refinedCriticPool_antisymm }

/-- **Concrete Humean Corrigible Non-Total Partial Order Witness.**
On `AestheticWork`, `errorEliminate rawCriticPool` simultaneously proves:
1. Defective readings are strictly eliminated (`defectiveCritic ∈ rawCriticPool` yet
   `defectiveCritic ∉ refinedCriticPool`) while `100%` of retained evaluators are error-free.
2. Pure relativism fails (corrigibility): before error elimination, `defectiveCritic`
   blocks `flawedSketch ≤ contrapuntalMaster`, whereas after error elimination BOTH
   `contrapuntalMaster` and `lyricalMaster` strictly Pareto-dominate `flawedSketch`.
3. Total scalar ranking also fails: `refinedCriticPool` induces an antisymmetric partial
   order that remains strictly non-total, with a nonempty incomparable Pareto-maximal
   frontier `{contrapuntalMaster, lyricalMaster}` unrepresentable by any scalar ranking. -/
theorem humean_aesthetic_partial_order_concrete_witness :
    (defectiveCritic ∈ rawCriticPool ∧ defectiveCritic ∉ refinedCriticPool) ∧
    (∀ e ∈ refinedCriticPool, ∀ w : AestheticWork, e.missedRelations w = 0) ∧
    (∀ x y : AestheticWork,
      ParetoLe refinedCriticPool x y → ParetoLe refinedCriticPool y x → x = y) ∧
    (¬ ParetoLe rawCriticPool .flawedSketch .contrapuntalMaster) ∧
    ParetoLt refinedCriticPool .flawedSketch .contrapuntalMaster ∧
    ParetoLt refinedCriticPool .flawedSketch .lyricalMaster ∧
    ParetoIncomparable refinedCriticPool .contrapuntalMaster .lyricalMaster ∧
    IsParetoMaximal refinedCriticPool .contrapuntalMaster ∧
    IsParetoMaximal refinedCriticPool .lyricalMaster ∧
    ¬ (∀ x y : AestheticWork,
      ParetoLe refinedCriticPool x y ∨ ParetoLe refinedCriticPool y x) ∧
    ¬ ∃ R : AestheticWork → ℚ, ∀ x y : AestheticWork,
      ParetoLe refinedCriticPool x y ↔ R x ≤ R y := by
  have hC : contrapuntalCritic ∈ refinedCriticPool :=
    (mem_refinedCriticPool_iff contrapuntalCritic).mpr (Or.inl rfl)
  have hL : lyricalCritic ∈ refinedCriticPool :=
    (mem_refinedCriticPool_iff lyricalCritic).mpr (Or.inr rfl)
  have hDefIn : defectiveCritic ∈ rawCriticPool :=
    Or.inr (Or.inr rfl)
  have hDefOut : defectiveCritic ∉ refinedCriticPool := by
    intro ⟨_, herr⟩
    have h0 := herr .contrapuntalMaster
    change (2 : ℕ) = 0 at h0
    omega
  have hBlockedBefore : ¬ ParetoLe rawCriticPool .flawedSketch .contrapuntalMaster := by
    intro h
    have hbad := h defectiveCritic hDefIn
    norm_num [defectiveCritic] at hbad
  have hDomC : ParetoLt refinedCriticPool .flawedSketch .contrapuntalMaster := by
    refine ⟨?_, contrapuntalCritic, hC, by norm_num [contrapuntalCritic]⟩
    intro e he
    rcases (mem_refinedCriticPool_iff e).mp he with rfl | rfl
    · norm_num [contrapuntalCritic]
    · norm_num [lyricalCritic]
  have hDomL : ParetoLt refinedCriticPool .flawedSketch .lyricalMaster := by
    refine ⟨?_, lyricalCritic, hL, by norm_num [lyricalCritic]⟩
    intro e he
    rcases (mem_refinedCriticPool_iff e).mp he with rfl | rfl
    · norm_num [contrapuntalCritic]
    · norm_num [lyricalCritic]
  have hMaxC : IsParetoMaximal refinedCriticPool .contrapuntalMaster := by
    intro w ⟨hle, _, _, hlt⟩
    have hc := hle contrapuntalCritic hC
    cases w
    · exact lt_irrefl _ hlt
    · norm_num [contrapuntalCritic] at hc
    · norm_num [contrapuntalCritic] at hc
  have hMaxL : IsParetoMaximal refinedCriticPool .lyricalMaster := by
    intro w ⟨hle, _, _, hlt⟩
    have hl := hle lyricalCritic hL
    cases w
    · norm_num [lyricalCritic] at hl
    · exact lt_irrefl _ hlt
    · norm_num [lyricalCritic] at hl
  have hSensNe : contrapuntalCritic.sensibility ≠ lyricalCritic.sensibility := by
    change AestheticSensibility.contrapuntal ≠ AestheticSensibility.lyrical
    decide
  have hNonTot :=
    error_eliminated_aesthetic_order_remains_non_total rawCriticPool
      hC hL hSensNe
      (w₁ := .contrapuntalMaster) (w₂ := .lyricalMaster)
      (by norm_num [contrapuntalCritic]) (by norm_num [lyricalCritic])
  exact ⟨⟨hDefIn, hDefOut⟩, hNonTot.1, refinedCriticPool_antisymm,
    hBlockedBefore, hDomC, hDomL, hNonTot.2.2.1, hMaxC, hMaxL,
    hNonTot.2.2.2.1, hNonTot.2.2.2.2⟩

end HumeanAestheticOrder

/-! ## Section 4: Sabbath Leisure-Externality Conservation Law and Unified Synthesis -/

section SabbathConservationAndSynthesis

/-- Role occupied by a participant during a single time slot. -/
inductive SlotRole where
  | staffedLeisure
  | unstaffedRest
  | activeService
  deriving DecidableEq, Repr

/-- Protected rest comprises both staffed leisure and unstaffed rest, excluding active service. -/
def isRestRole : SlotRole → Prop
  | .staffedLeisure => True
  | .unstaffedRest => True
  | .activeService => False

theorem isRestRole_iff_ne_activeService (r : SlotRole) :
    isRestRole r ↔ r ≠ .activeService := by
  cases r with
  | staffedLeisure =>
    exact ⟨fun _ h => SlotRole.noConfusion h, fun _ => trivial⟩
  | unstaffedRest =>
    exact ⟨fun _ h => SlotRole.noConfusion h, fun _ => trivial⟩
  | activeService =>
    exact ⟨fun h => False.elim h, fun h => False.elim (h rfl)⟩

/-- Participant `i` receives at least one protected rest slot across the schedule. -/
def HasRestSlot {n T : ℕ} (assign : Fin n → Fin T → SlotRole) (i : Fin n) : Prop :=
  ∃ t : Fin T, isRestRole (assign i t)

/-- **Staffed-Leisure Externality Constraint**: in any time slot `t`, if at least one
participant enjoys `staffedLeisure`, then at least one participant must perform
`activeService` during that same slot `t`. -/
def RespectsStaffedExternality {n T : ℕ} (assign : Fin n → Fin T → SlotRole) : Prop :=
  ∀ t : Fin T, (∃ i : Fin n, assign i t = .staffedLeisure) →
    (∃ j : Fin n, assign j t = .activeService)

/-- **Impossibility of Simultaneous Universal Staffed Leisure.**
Under `RespectsStaffedExternality`, for any nonempty participant group (`n ≥ 1`), in NO
slot `t` can every participant simultaneously enjoy `staffedLeisure`. -/
theorem no_universal_simultaneous_staffed_leisure {n T : ℕ} (hn : 1 ≤ n)
    (assign : Fin n → Fin T → SlotRole)
    (hExt : RespectsStaffedExternality assign) (t : Fin T) :
    ¬ (∀ i : Fin n, assign i t = .staffedLeisure) := by
  intro hall
  let i₀ : Fin n := ⟨0, by omega⟩
  obtain ⟨j, hj⟩ := hExt t ⟨i₀, hall i₀⟩
  exact SlotRole.noConfusion (hj.symm.trans (hall j))

/-- Strengthened exclusion: any slot containing even one `staffedLeisure` participant
cannot give simultaneous protected rest to every participant. -/
theorem staffed_leisure_precludes_simultaneous_universal_rest {n T : ℕ}
    (assign : Fin n → Fin T → SlotRole)
    (hExt : RespectsStaffedExternality assign) (t : Fin T)
    (hStaffed : ∃ i : Fin n, assign i t = .staffedLeisure) :
    ¬ (∀ i : Fin n, isRestRole (assign i t)) := by
  intro hall
  obtain ⟨j, hj⟩ := hExt t hStaffed
  have hrest : isRestRole (assign j t) := hall j
  rw [hj] at hrest
  exact hrest

/-- Per-slot conservation cap: in any slot `t` with at least one staffed-leisure
participant, at most `n - 1` participants can rest during slot `t`. -/
theorem staffed_leisure_caps_simultaneous_rest_count {n T : ℕ}
    (assign : Fin n → Fin T → SlotRole)
    (hExt : RespectsStaffedExternality assign) (t : Fin T)
    (hStaffed : ∃ i : Fin n, assign i t = .staffedLeisure) :
    (Finset.univ.filter fun i : Fin n => assign i t ≠ .activeService).card ≤ n - 1 := by
  obtain ⟨j, hj⟩ := hExt t hStaffed
  have hsub :
      (Finset.univ.filter fun i : Fin n => assign i t ≠ .activeService) ⊆
        (Finset.univ : Finset (Fin n)).erase j := by
    intro i hi
    rw [Finset.mem_filter] at hi
    rw [Finset.mem_erase]
    refine ⟨?_, Finset.mem_univ i⟩
    intro heq
    subst heq
    exact hi.2 hj
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin] at hcard
  exact hcard

/-- Multi-slot conservation bound: if every slot `t : Fin T` has at least one participant
taking `staffedLeisure`, total rest person-slots across the schedule cannot exceed
`T * (n - 1)`. -/
theorem total_rest_slots_conservation_bound {n T : ℕ}
    (assign : Fin n → Fin T → SlotRole)
    (hExt : RespectsStaffedExternality assign)
    (hAllStaffed : ∀ t : Fin T, ∃ i : Fin n, assign i t = .staffedLeisure) :
    (∑ t : Fin T, (Finset.univ.filter fun i : Fin n => assign i t ≠ .activeService).card) ≤
      T * (n - 1) := by
  calc
    (∑ t : Fin T, (Finset.univ.filter fun i : Fin n => assign i t ≠ .activeService).card)
        ≤ ∑ _t : Fin T, (n - 1) :=
          Finset.sum_le_sum fun t _ =>
            staffed_leisure_caps_simultaneous_rest_count assign hExt t (hAllStaffed t)
    _ = T * (n - 1) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Nat.nsmul_eq_mul]

/-- A lone participant (`n = 1`) cannot enjoy `staffedLeisure` in any slot without
violating `RespectsStaffedExternality`. -/
theorem single_participant_cannot_have_staffed_leisure {T : ℕ}
    (assign : Fin 1 → Fin T → SlotRole)
    (hExt : RespectsStaffedExternality assign) (t : Fin T) :
    assign 0 t ≠ .staffedLeisure := by
  intro h0
  obtain ⟨j, hj⟩ := hExt t ⟨0, h0⟩
  have hj0 : j = 0 := Fin.fin_one_eq_zero j
  rw [hj0] at hj
  exact SlotRole.noConfusion (hj.symm.trans h0)

/-- **Unexempted Service-Stratum Deficit at `T = 1`.**
In a single time slot (`T = 1`), if any nonempty subset takes `staffedLeisure` under
`RespectsStaffedExternality`, at least one participant is forced into `activeService`
for every slot and receives ZERO protected rest slots. -/
theorem single_slot_staffed_leisure_forces_unexempted_service_stratum {n : ℕ}
    (assign : Fin n → Fin 1 → SlotRole)
    (hExt : RespectsStaffedExternality assign)
    (hStaffed : ∃ i : Fin n, assign i 0 = .staffedLeisure) :
    ∃ j : Fin n, (∀ t : Fin 1, assign j t = .activeService) ∧ ¬ HasRestSlot assign j := by
  obtain ⟨j, hj⟩ := hExt 0 hStaffed
  have hall : ∀ t : Fin 1, assign j t = .activeService := by
    intro t
    have ht0 : t = 0 := Fin.fin_one_eq_zero t
    rw [ht0]
    exact hj
  refine ⟨j, hall, ?_⟩
  rintro ⟨t, ht⟩
  rw [hall t] at ht
  exact ht

/-- Simultaneous universal unstaffed Sabbath schedule: every participant takes
`unstaffedRest` in every slot. -/
def unstaffedSabbathSchedule (n T : ℕ) (_ : Fin n) (_ : Fin T) : SlotRole :=
  .unstaffedRest

/-- Constructive two-shift staggered staffed-leisure schedule for `n ≥ 2` participants
and `T ≥ 2` slots: participant `0` serves in slot `0` and enjoys `staffedLeisure` in
all slots `t ≥ 1`; participant `1` enjoys `staffedLeisure` in slot `0` and serves in
slots `t ≥ 1`; all remaining participants (`i ≥ 2`) enjoy `staffedLeisure` in every slot. -/
def staggeredSabbathSchedule (n T : ℕ) (i : Fin n) (t : Fin T) : SlotRole :=
  if t.val = 0 then
    if i.val = 0 then .activeService else .staffedLeisure
  else
    if i.val = 1 then .activeService else .staffedLeisure

/-- Symmetric cyclic staggered staffed-leisure rotation over `T = n` slots (`n ≥ 2`):
participant `i` performs `activeService` in slot `i` and enjoys `staffedLeisure` in
every other slot `t ≠ i`. -/
def cyclicStaggeredSchedule (n : ℕ) (i t : Fin n) : SlotRole :=
  if i = t then .activeService else .staffedLeisure

/-- **Exact Feasibility Restoration via Unstaffed Sabbath or Staggered Rotation.**
1. **Unstaffed simultaneous rest (`T = 1`, any `n ≥ 1`)**: `unstaffedSabbathSchedule n 1`
   respects `RespectsStaffedExternality`, gives every participant simultaneous protected
   rest in a single slot, and leaves zero unexempted service stratum.
2. **Staggered staffed leisure (`n ≥ 2`, `T ≥ 2`)**: `staggeredSabbathSchedule n T`
   respects `RespectsStaffedExternality`, delivers genuine `staffedLeisure` in every slot,
   guarantees every participant at least one `staffedLeisure` slot (hence protected rest),
   and eliminates any permanently unexempted service stratum.
3. **Symmetric cyclic rotation (`T = n ≥ 2`)**: `cyclicStaggeredSchedule n` respects
   `RespectsStaffedExternality` and gives every participant exactly `1` `activeService`
   slot and `n - 1` `staffedLeisure` slots. -/
theorem staggered_or_unstaffed_sabbath_guarantees_every_participant_rest :
    (∀ n : ℕ, 1 ≤ n →
      let assign := unstaffedSabbathSchedule n 1
      RespectsStaffedExternality assign ∧
      (∀ i : Fin n, assign i 0 = .unstaffedRest ∧ HasRestSlot assign i) ∧
      ¬ ∃ j : Fin n, ∀ t : Fin 1, assign j t = .activeService) ∧
    (∀ n T : ℕ, 2 ≤ n → 2 ≤ T →
      let assign := staggeredSabbathSchedule n T
      RespectsStaffedExternality assign ∧
      (∀ t : Fin T, ∃ i : Fin n, assign i t = .staffedLeisure) ∧
      (∀ i : Fin n, (∃ t : Fin T, assign i t = .staffedLeisure) ∧ HasRestSlot assign i) ∧
      ¬ ∃ j : Fin n, ∀ t : Fin T, assign j t = .activeService) ∧
    (∀ n : ℕ, 2 ≤ n →
      let assign := cyclicStaggeredSchedule n
      RespectsStaffedExternality assign ∧
      (∀ i : Fin n, HasRestSlot assign i) ∧
      (∀ i : Fin n,
        (Finset.univ.filter fun t : Fin n => assign i t = .activeService).card = 1 ∧
        (Finset.univ.filter fun t : Fin n => assign i t = .staffedLeisure).card = n - 1)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro _ _
    refine ⟨?_, ?_, ?_⟩
    · intro _ ⟨_, hi⟩
      change SlotRole.unstaffedRest = SlotRole.staffedLeisure at hi
      exact SlotRole.noConfusion hi
    · intro _
      exact ⟨rfl, ⟨0, trivial⟩⟩
    · rintro ⟨_, hj⟩
      have h0 := hj 0
      change SlotRole.unstaffedRest = SlotRole.activeService at h0
      exact SlotRole.noConfusion h0
  · intro n T hn hT
    let i₀ : Fin n := ⟨0, by omega⟩
    let i₁ : Fin n := ⟨1, by omega⟩
    let t₀ : Fin T := ⟨0, by omega⟩
    let t₁ : Fin T := ⟨1, by omega⟩
    have hi₀_eq : i₀.val = 0 := rfl
    have hi₁_eq : i₁.val = 1 := rfl
    have hi₀_ne1 : i₀.val ≠ 1 := by change (0 : ℕ) ≠ 1; decide
    have hi₁_ne0 : i₁.val ≠ 0 := by change (1 : ℕ) ≠ 0; decide
    have ht₀_eq : t₀.val = 0 := rfl
    have ht₁_ne0 : t₁.val ≠ 0 := by change (1 : ℕ) ≠ 0; decide
    have hExt : RespectsStaffedExternality (staggeredSabbathSchedule n T) := by
      intro t _
      by_cases ht : t.val = 0
      · refine ⟨i₀, ?_⟩
        dsimp only [staggeredSabbathSchedule]
        rw [ite_eq_left ht, ite_eq_left hi₀_eq]
      · refine ⟨i₁, ?_⟩
        dsimp only [staggeredSabbathSchedule]
        rw [ite_eq_right ht, ite_eq_left hi₁_eq]
    have hEverySlotStaffed : ∀ t : Fin T, ∃ i : Fin n,
        staggeredSabbathSchedule n T i t = .staffedLeisure := by
      intro t
      by_cases ht : t.val = 0
      · refine ⟨i₁, ?_⟩
        dsimp only [staggeredSabbathSchedule]
        rw [ite_eq_left ht, ite_eq_right hi₁_ne0]
      · refine ⟨i₀, ?_⟩
        dsimp only [staggeredSabbathSchedule]
        rw [ite_eq_right ht, ite_eq_right hi₀_ne1]
    have hEveryPartRest : ∀ i : Fin n,
        (∃ t : Fin T, staggeredSabbathSchedule n T i t = .staffedLeisure) ∧
        HasRestSlot (staggeredSabbathSchedule n T) i := by
      intro i
      by_cases hi : i.val = 0
      · have hval : staggeredSabbathSchedule n T i t₁ = .staffedLeisure := by
          dsimp only [staggeredSabbathSchedule]
          rw [ite_eq_right ht₁_ne0, ite_eq_right (by omega : i.val ≠ 1)]
        exact ⟨⟨t₁, hval⟩, ⟨t₁, by rw [hval]; trivial⟩⟩
      · have hval : staggeredSabbathSchedule n T i t₀ = .staffedLeisure := by
          dsimp only [staggeredSabbathSchedule]
          rw [ite_eq_left ht₀_eq, ite_eq_right hi]
        exact ⟨⟨t₀, hval⟩, ⟨t₀, by rw [hval]; trivial⟩⟩
    have hNoPermanent : ¬ ∃ j : Fin n, ∀ t : Fin T,
        staggeredSabbathSchedule n T j t = .activeService := by
      rintro ⟨j, hj⟩
      obtain ⟨⟨t, ht⟩, _⟩ := hEveryPartRest j
      exact SlotRole.noConfusion ((hj t).symm.trans ht)
    exact ⟨hExt, hEverySlotStaffed, hEveryPartRest, hNoPermanent⟩
  · intro n hn
    have hExt : RespectsStaffedExternality (cyclicStaggeredSchedule n) := by
      intro t _
      refine ⟨t, ?_⟩
      dsimp only [cyclicStaggeredSchedule]
      exact ite_eq_left (rfl : t = t)
    have hCounts : ∀ i : Fin n,
        (Finset.univ.filter fun t : Fin n =>
          cyclicStaggeredSchedule n i t = .activeService).card = 1 ∧
        (Finset.univ.filter fun t : Fin n =>
          cyclicStaggeredSchedule n i t = .staffedLeisure).card = n - 1 := by
      intro i
      have hserv :
          (Finset.univ.filter fun t : Fin n =>
            cyclicStaggeredSchedule n i t = .activeService) = {i} := by
        ext t
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        dsimp only [cyclicStaggeredSchedule]
        by_cases h : i = t
        · rw [ite_eq_left h]
          exact ⟨fun _ => h.symm, fun _ => rfl⟩
        · rw [ite_eq_right h]
          exact ⟨fun hc => SlotRole.noConfusion hc, fun heq => False.elim (h heq.symm)⟩
      have hleis :
          (Finset.univ.filter fun t : Fin n =>
            cyclicStaggeredSchedule n i t = .staffedLeisure) =
            (Finset.univ : Finset (Fin n)).erase i := by
        ext t
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
        dsimp only [cyclicStaggeredSchedule]
        by_cases h : i = t
        · rw [ite_eq_left h]
          exact ⟨fun hc => SlotRole.noConfusion hc, fun hne => False.elim (hne h.symm)⟩
        · rw [ite_eq_right h]
          exact ⟨fun _ heq => h heq.symm, fun _ => rfl⟩
      refine ⟨?_, ?_⟩
      · rw [hserv, Finset.card_singleton]
      · rw [hleis, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
          Fintype.card_fin]
    have hRest : ∀ i : Fin n, HasRestSlot (cyclicStaggeredSchedule n) i := by
      intro i
      have hpos : 0 < (Finset.univ.filter fun t : Fin n =>
          cyclicStaggeredSchedule n i t = .staffedLeisure).card := by
        rw [(hCounts i).2]
        omega
      obtain ⟨t, ht⟩ := Finset.card_pos.mp hpos
      have hleis := (Finset.mem_filter.mp ht).2
      exact ⟨t, by rw [hleis]; trivial⟩
    exact ⟨hExt, hRest, hCounts⟩

/-- **Sabbath Leisure-Externality Conservation Law.**
Combines the impossibility of simultaneous universal staffed leisure, the single-slot
unexempted service-stratum deficit, and the exact constructive restoration of universal
protected rest via either simultaneous `unstaffedRest` (`T = 1`, `n ≥ 1`) or staggered
`staffedLeisure` rotation (`n ≥ 2`, `T ≥ 2`). -/
theorem universal_simultaneous_staffed_leisure_infeasible_staggered_feasible :
    (∀ {n T : ℕ}, 1 ≤ n →
      ∀ (assign : Fin n → Fin T → SlotRole),
        RespectsStaffedExternality assign →
        ∀ t : Fin T, ¬ (∀ i : Fin n, assign i t = .staffedLeisure)) ∧
    (∀ {n : ℕ} (assign : Fin n → Fin 1 → SlotRole),
      RespectsStaffedExternality assign →
      (∃ i : Fin n, assign i 0 = .staffedLeisure) →
      ∃ j : Fin n, (∀ t : Fin 1, assign j t = .activeService) ∧ ¬ HasRestSlot assign j) ∧
    (∀ n : ℕ, 1 ≤ n →
      ∃ assign : Fin n → Fin 1 → SlotRole,
        RespectsStaffedExternality assign ∧
        (∀ i : Fin n, assign i 0 = .unstaffedRest ∧ HasRestSlot assign i) ∧
        ¬ ∃ j : Fin n, ∀ t : Fin 1, assign j t = .activeService) ∧
    (∀ n T : ℕ, 2 ≤ n → 2 ≤ T →
      ∃ assign : Fin n → Fin T → SlotRole,
        RespectsStaffedExternality assign ∧
        (∀ t : Fin T, ∃ i : Fin n, assign i t = .staffedLeisure) ∧
        (∀ i : Fin n, (∃ t : Fin T, assign i t = .staffedLeisure) ∧ HasRestSlot assign i) ∧
        ¬ ∃ j : Fin n, ∀ t : Fin T, assign j t = .activeService) := by
  obtain ⟨hUnstaffed, hStaggered, _⟩ :=
    staggered_or_unstaffed_sabbath_guarantees_every_participant_rest
  refine ⟨fun hn assign hExt t => no_universal_simultaneous_staffed_leisure hn assign hExt t,
    fun assign hExt hSt => single_slot_staffed_leisure_forces_unexempted_service_stratum assign hExt hSt,
    fun n hn => ⟨unstaffedSabbathSchedule n 1, hUnstaffed n hn⟩,
    fun n T hn hT => ⟨staggeredSabbathSchedule n T, hStaggered n T hn hT⟩⟩

/-- **Unified Structural Synthesis**: packages the six conservation, anti-masking,
robust-intervention, and non-collapse theorems proved in this module into a single
cross-domain invariance statement. -/
theorem unified_corridor_robust_repair_and_sabbath_synthesis
    (c : CoevolutionaryCorridor) (K : ℕ)
    {Q g₁ g₁' g₂ : ℚ} (hQ : 0 < Q) (hg₁ : 0 < g₁) (hg₂ : 0 < g₂) (hgain : g₁ < g₁') :
    (safeYetUnjustCorridor c).Nonempty ∧
    (∃ cfg : IPCAreaConfig, cfg.catastropheCount = K ∧ ¬ AreaFamine cfg ∧
      areaFamineBool cfg = false) ∧
    (∃ (P : CausalRepairProblem Bool Bool (ℚ × Bool)) (M_E : Set Bool),
      M_E.Nontrivial ∧ IsEpistemicallyRobust P M_E false 3 ∧
      StrictlyDominatesOn P M_E false true) ∧
    (vesselFlow1 Q g₁ g₂ < vesselFlow1 Q g₁' g₂ ∧
      vesselFlow2 Q g₁' g₂ < vesselFlow2 Q g₁ g₂) ∧
    (ParetoLt refinedCriticPool .flawedSketch .contrapuntalMaster ∧
      ParetoIncomparable refinedCriticPool .contrapuntalMaster .lyricalMaster) ∧
    (∀ {n T : ℕ}, 1 ≤ n →
      ∀ (assign : Fin n → Fin T → SlotRole),
        RespectsStaffedExternality assign →
        ∀ t : Fin T, ¬ (∀ i : Fin n, assign i t = .staffedLeisure)) := by
  have h1 := (safe_just_corridor_and_coevolutionary_tipping_trap c).1
  obtain ⟨⟨cfg, hK, _, _, _, hnot, hbool⟩, _, _⟩ :=
    ipc_area_famine_masks_arbitrarily_many_catastrophe_households K
  have h3 := causal_underdetermination_robust_repair_witness (h_delay := 1) zero_lt_one (k := 1) le_rfl
  obtain ⟨_, _, hGain1, hStarve2, _⟩ :=
    local_conductance_gain_starves_parallel_vessel_under_fixed_inflow hQ hg₁ hg₂ hgain
  obtain ⟨_, _, _, _, hDomC, _, hInc, _, _, _, _⟩ :=
    humean_aesthetic_partial_order_concrete_witness
  exact ⟨h1, ⟨cfg, hK, hnot, hbool⟩, h3, ⟨hGain1, hStarve2⟩, ⟨hDomC, hInc⟩,
    fun hn assign hExt t => no_universal_simultaneous_staffed_leisure hn assign hExt t⟩

end SabbathConservationAndSynthesis

end DDF.FrontierDiscovery.SafeJustCorridorRobustRepairAndSabbathConservation
