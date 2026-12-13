import Mathlib.Tactic

/-!
# Endogenous-Capacity Millstone Debt Collapse, Permission-Incompleteness, Provisional Civil Transition, and Indivisible-Housing Transition Ordering

This standalone module formalizes two interconnected institutional and economic mechanisms
over exact rational dynamics and finite state machines:

## Part I: Endogenous-Capacity Millstone Debt Collapse, Permission-Incompleteness, and Provisional Civil Transition

1. **Endogenous-Capacity Millstone Seizure Trap
   (`millstone_seizure_traps_insolvency_and_reduces_total_lender_recovery`,
   `millstone_seizure_reduces_discounted_recovery_all_horizons`,
   `millstone_seizure_concrete_witness`)**:
   We model discrete-time compound debt with endogenous periodic earning capacity `(D_t, C_t)`
   and interest rate `r > 0`:
   `periodPayment r C D = min C ((1 + r) * D)` and
   `debtStep r C D = (1 + r) * D - periodPayment r C D`.
   - Under **non-seizure** (`D₀ > 0`, `r * D₀ < C₀`): net debt drops by at least
     `s = C₀ - r * D₀ > 0` (clamped at zero) every active period (`D_t > 0`), clearing the
     entire debt `D₀` in finite time `N ≥ 1` while the lender recovers full principal plus
     accrued interest (`D₀ + r * D₀ ≤ cumulativePayments r C₀ D₀ N`).
   - Under **earning-tool (millstone) seizure** of liquidation value `V ∈ (0, D₀)` that cuts
     periodic earning capacity by `ΔC` into the trap regime `C₀ - ΔC < r * (D₀ - V) < C₀`:
     (a) post-seizure debt `D'_t` grows strictly every single period (`D'_t < D'_{t+1}` for
     all `t : ℕ`) and diverges past every rational bound (permanent insolvency trap);
     (b) cumulative payments equal `(H : ℚ) * (C₀ - ΔC)` identically for every horizon `H`, so
     whenever `V + (H : ℚ) * (C₀ - ΔC) < D₀`, seizing the earning tool strictly reduces total
     lender recovery relative to preserving earning capacity (both at any clearance horizon
     `N ≥ 1` and at horizon `H` whenever `N ≤ H`); and
     (c) under geometric discounting `δ ∈ (0, 1)` with `0 ≤ C₀ - ΔC`, whenever the
     infinite-horizon ceiling `V + (C₀ - ΔC) / (1 - δ)` lies below a reference discounted
     recovery `R_ref` (instantiated to non-seizure discounted recovery in the concrete
     witness), seizure strictly reduces discounted lender recovery below `R_ref` across every
     finite horizon `H : ℕ` simultaneously.

2. **Permission-Incompleteness Theorem
   (`ramban_permission_incompleteness_constructive`,
   `finite_permission_list_admits_predatory_neighbor_violation`,
   `finite_banned_rat_points_admit_predatory_violation`,
   `permission_incompleteness_concrete_witness`)**:
   Over an infinite rational-parameterized strategy space `TransactionStrategy` (`ℚ × ℚ`)
   equipped with a holistic neighbor-welfare floor `NeighborFloor w₀ wFloor`, any finite list
   of transaction-level boolean permission rules `Rules : Fin m → TransactionStrategy → Bool`
   whose rules constrain only finite prohibited sets, single-axis caps, or bounded coordinate
   regions (generalized by `LeavesFreeMargin`) admits an explicit predatory strategy `s`
   passing `100%` of listed rules (`∀ i, Rules i s = true`) while strictly violating
   `NeighborFloor w₀ wFloor` (`neighborWelfare w₀ s ≤ wFloor - 1 < wFloor`). Consequently, no
   finite checklist of such transaction-level loophole rules can be logically equivalent to
   the holistic neighbor-protection invariant.

3. **Two-Component Provisional Civil Transition
   (`abolition_without_livelihood_floor_collapses_to_dependency`,
   `provisional_civil_transition_witness`)**:
   Transition out of personal title is modeled with two explicit components:
   `(titleConvertedToBoundedClaim : Bool, livelihoodFloor : ℚ)` relative to periodic
   subsistence need `S_min > 0`. Converting personal title alone with `livelihoodFloor < S_min`
   (in particular `livelihoodFloor ≤ 0`) fails `IndependentFreedom`, creates a strictly
   positive subsistence deficit (`EconomicResubjugation`), and drives survival-borrowing debt
   to strictly increase every period without bound. Conversely, livelihood without legal title
   conversion also fails `IndependentFreedom`; pairing title conversion with
   `S_min ≤ livelihoodFloor` achieves non-dependent freedom with zero subsistence deficit and
   identically zero survival debt.

## Part II: Two-Valid-Claims Indivisible-Housing Transition Ordering and Anti-Coercive-Departure Law

We formalize a housing transition state machine for a single indivisible dwelling `H_0`
claimed simultaneously by two innocent households: returning lawful titleholder `ownerA` and
municipally placed displaced occupant `occupantB`, with optional auxiliary unit `H_aux`
(carrying `habitable : Bool`), essential utilities `utilitiesOn : Bool`, handover/ceremony
staging flag, constructive-coercion flag `utilitiesConditionedOnExit : Bool`, signed release
flag `releaseFormSigned : Bool`, interim compensation `compensationPaid : ℚ`, and review date
`datedReview : Option ℕ`.

1. **Simultaneous Infeasibility Without Auxiliary Unit
   (`indivisible_dwelling_cannot_house_two_distinct`,
   `two_innocent_claims_infeasible_without_auxiliary_unit`)**:
   No single-unit exclusive occupancy map on one indivisible dwelling `H_0` (`PrimaryDwelling`)
   can house both `ownerA` and `occupantB` simultaneously, leaving at least one innocent
   household unhoused; introducing a distinct auxiliary unit `H_aux` (`ExpandedDwelling`)
   resolves the single-unit impossibility and makes bijective zero-homelessness exclusive
   habitation feasible.

2. **Non-Derogable Transition Ordering
   (`premature_eviction_or_ceremony_before_utilities_violates_shelter_floor`)**:
   Any transition vacating `occupantB` while `H_aux` is absent or uninhabitable
   (`auxHabitable st = false`), or staging handover/ceremony before essential utilities and
   water are operational (`utilitiesOn = false`), strictly violates `ShelterFloorPreserved`.

3. **Constructive Eviction and Unbounded-Taking Two-Sided Boundary
   (`utility_withholding_voids_voluntary_exit_and_unbounded_extension_is_taking`,
   `canonical_housing_transition_preserves_validity`,
   `housing_transition_boundary_countermodels`)**:
   Conditioning essential utility restoration on `occupantB`'s departure triggers
   `ConstructiveCoercion` and voids `VoluntaryDeparture` and `ValidHousingTransition` even
   when `occupantB` signs a release form (`releaseFormSigned = true`). Symmetrically,
   extending `occupantB`'s holdover in `H_0` indefinitely with `datedReview = none` and
   `compensationPaid = 0` triggers `UncompensatedIndefiniteTaking` and strictly violates
   `OwnerTitleProtected`. Valid transition therefore requires both dated review with positive
   interim compensation during holdover for `ownerA` and non-coercive habitable relocation
   for `occupantB`, realized explicitly by a four-stage ordered transition trajectory.

## Modeling Scope and Boundary Notes

- **Debt dynamics**: Interest rate `r > 0` and post-seizure capacity `C₀ - ΔC` are held
  constant across discrete periods; stochastic income shocks, endogenous refinancing, and
  partial depreciation of collateral lie outside this deterministic exact-rational model.
- **Permission rules**: `LeavesFreeMargin` captures finite exception sets, single-axis caps,
  and bounded coordinate windows; a rule directly constraining the exact holistic aggregate
  `s.regulatedAxis + s.freeMargin ≤ w₀ - wFloor` is not in `LeavesFreeMargin`, precisely
  reflecting the irreducibility of holistic floor invariants to finite loophole checklists.
- **Housing transition**: Exclusive habitation models two households that cannot co-occupy a
  single indivisible dwelling without losing exclusive shelter; divisibility into multi-family
  cohabitation is outside the `Subsingleton Dwelling` boundary.
-/

namespace DDF.FrontierDiscovery.EndogenousCapacityMillstoneDebtAndHousingTransition

open scoped BigOperators

/-! ============================================================================
## Part I: Millstone Debt Collapse, Permission-Incompleteness, and Civil Transition
============================================================================ -/

/-! ### Section 1.1: Endogenous-Capacity Millstone Debt Dynamics -/

/-- Periodic repayment collected from a debtor with debt balance `D`, periodic compound
interest rate `r`, and periodic earning capacity `C`: the debtor pays the smaller of
earning capacity `C` and total accrued obligation `(1 + r) * D`. -/
def periodPayment (r C D : ℚ) : ℚ :=
  min C ((1 + r) * D)

/-- One-period discrete debt balance transition under compound interest `r` and endogenous
earning capacity `C`: `D_{t+1} = (1 + r) * D_t - min C ((1 + r) * D_t)`. -/
def debtStep (r C D : ℚ) : ℚ :=
  (1 + r) * D - periodPayment r C D

/-- Debt balance trajectory `D_t` after `t` periods starting from initial principal `D₀`. -/
def debtBalance (r C D₀ : ℚ) : ℕ → ℚ
  | 0 => D₀
  | t + 1 => debtStep r C (debtBalance r C D₀ t)

/-- Cumulative nominal payments collected by the lender across periods `0, 1, ..., H - 1`. -/
def cumulativePayments (r C D₀ : ℚ) : ℕ → ℚ
  | 0 => 0
  | H + 1 => cumulativePayments r C D₀ H + periodPayment r C (debtBalance r C D₀ H)

/-- Cumulative interest accrued on active debt balances across periods `0, 1, ..., H - 1`. -/
def cumulativeInterest (r C D₀ : ℚ) : ℕ → ℚ
  | 0 => 0
  | H + 1 => cumulativeInterest r C D₀ H + r * debtBalance r C D₀ H

/-- Total nominal lender recovery over horizon `H` after seizing an earning tool of
liquidation value `V` that lowers periodic earning capacity by `ΔC`. -/
def seizureTotalRecovery (r C₀ ΔC D₀ V : ℚ) (H : ℕ) : ℚ :=
  V + cumulativePayments r (C₀ - ΔC) (D₀ - V) H

/-- Discounted present value of lender repayments across periods `0, 1, ..., H - 1` under
per-period discount factor `δ`. -/
def discountedPayments (r C D₀ δ : ℚ) : ℕ → ℚ
  | 0 => 0
  | H + 1 =>
      discountedPayments r C D₀ δ H + δ ^ H * periodPayment r C (debtBalance r C D₀ H)

/-- Total discounted lender recovery over horizon `H` after immediate liquidation of value
`V` and capacity loss `ΔC`. -/
def seizureDiscountedRecovery (r C₀ ΔC D₀ V δ : ℚ) (H : ℕ) : ℚ :=
  V + discountedPayments r (C₀ - ΔC) (D₀ - V) δ H

/-- Finite geometric sum `1 + δ + ... + δ ^ (H - 1)`. -/
def geomSum (δ : ℚ) : ℕ → ℚ
  | 0 => 0
  | H + 1 => geomSum δ H + δ ^ H

theorem debtStep_nonneg (r C D : ℚ) : 0 ≤ debtStep r C D := by
  unfold debtStep periodPayment
  linarith [min_le_right C ((1 + r) * D)]

theorem debtBalance_nonneg (r C D₀ : ℚ) (hD₀ : 0 ≤ D₀) :
    ∀ t : ℕ, 0 ≤ debtBalance r C D₀ t := by
  intro t
  cases t with
  | zero => exact hD₀
  | succ k => exact debtStep_nonneg r C (debtBalance r C D₀ k)

theorem periodPayment_zero (r C : ℚ) (hC : 0 ≤ C) : periodPayment r C 0 = 0 := by
  unfold periodPayment
  rw [mul_zero]
  exact min_eq_right hC

theorem debtStep_zero (r C : ℚ) (hC : 0 ≤ C) : debtStep r C 0 = 0 := by
  unfold debtStep
  rw [periodPayment_zero r C hC, mul_zero, sub_zero]

theorem debtBalance_stays_zero (r C D₀ : ℚ) (hC : 0 ≤ C) {N : ℕ}
    (hN : debtBalance r C D₀ N = 0) :
    ∀ t : ℕ, N ≤ t → debtBalance r C D₀ t = 0 := by
  intro t
  induction t with
  | zero =>
    intro ht
    have hN0 : N = 0 := by omega
    subst hN0
    exact hN
  | succ m ih =>
    intro ht
    by_cases hEq : N = m + 1
    · subst hEq
      exact hN
    · have hNm : N ≤ m := by omega
      change debtStep r C (debtBalance r C D₀ m) = 0
      rw [ih hNm]
      exact debtStep_zero r C hC

theorem cumulativePayments_const_after_clearance (r C D₀ : ℚ) (hC : 0 ≤ C) {N : ℕ}
    (hN : debtBalance r C D₀ N = 0) :
    ∀ H : ℕ, N ≤ H → cumulativePayments r C D₀ H = cumulativePayments r C D₀ N := by
  intro H
  induction H with
  | zero =>
    intro hH
    have hN0 : N = 0 := by omega
    subst hN0
    rfl
  | succ m ih =>
    intro hH
    by_cases hEq : N = m + 1
    · subst hEq
      rfl
    · have hNm : N ≤ m := by omega
      have hzero : debtBalance r C D₀ m = 0 := debtBalance_stays_zero r C D₀ hC hN m hNm
      change cumulativePayments r C D₀ m + periodPayment r C (debtBalance r C D₀ m) =
        cumulativePayments r C D₀ N
      rw [ih hNm, hzero, periodPayment_zero r C hC, add_zero]

/-- Exact debt-payment conservation law: cumulative payments plus remaining balance always
equals initial principal plus cumulative accrued interest. -/
theorem debt_payment_accounting_identity (r C D₀ : ℚ) (H : ℕ) :
    cumulativePayments r C D₀ H + debtBalance r C D₀ H =
      D₀ + cumulativeInterest r C D₀ H := by
  induction H with
  | zero =>
    simp only [cumulativePayments, debtBalance, cumulativeInterest, zero_add, add_zero]
  | succ m ih =>
    change (cumulativePayments r C D₀ m + periodPayment r C (debtBalance r C D₀ m)) +
        ((1 + r) * debtBalance r C D₀ m - periodPayment r C (debtBalance r C D₀ m)) =
      D₀ + (cumulativeInterest r C D₀ m + r * debtBalance r C D₀ m)
    have hring :
        (cumulativePayments r C D₀ m + periodPayment r C (debtBalance r C D₀ m)) +
          ((1 + r) * debtBalance r C D₀ m - periodPayment r C (debtBalance r C D₀ m)) =
        (cumulativePayments r C D₀ m + debtBalance r C D₀ m) + r * debtBalance r C D₀ m := by
      ring
    rw [hring, ih]
    ring

theorem cumulativeInterest_ge_first_period (r C D₀ : ℚ) (hr : 0 ≤ r) (hD₀ : 0 ≤ D₀) :
    ∀ H : ℕ, 1 ≤ H → r * D₀ ≤ cumulativeInterest r C D₀ H := by
  intro H
  induction H with
  | zero =>
    intro hH
    omega
  | succ m ih =>
    intro _
    by_cases hm : m = 0
    · subst hm
      change r * D₀ ≤ 0 + r * D₀
      linarith
    · have hm1 : 1 ≤ m := by omega
      have hprev : r * D₀ ≤ cumulativeInterest r C D₀ m := ih hm1
      have hterm : 0 ≤ r * debtBalance r C D₀ m :=
        mul_nonneg hr (debtBalance_nonneg r C D₀ hD₀ m)
      change r * D₀ ≤ cumulativeInterest r C D₀ m + r * debtBalance r C D₀ m
      linarith

theorem debtStep_le_sub_surplus (r C₀ D₀ D : ℚ) (hr : 0 < r) (hDle : D ≤ D₀) :
    debtStep r C₀ D ≤ max 0 (D - (C₀ - r * D₀)) := by
  unfold debtStep periodPayment
  rcases le_total C₀ ((1 + r) * D) with hle | hge
  · rw [min_eq_left hle]
    have hrD : r * D ≤ r * D₀ := mul_le_mul_of_nonneg_left hDle hr.le
    have hexpand : (1 + r) * D - C₀ = D + r * D - C₀ := by ring
    have hstep : (1 + r) * D - C₀ ≤ D - (C₀ - r * D₀) := by linarith
    exact le_trans hstep (le_max_right 0 (D - (C₀ - r * D₀)))
  · rw [min_eq_right hge, sub_self]
    exact le_max_left 0 (D - (C₀ - r * D₀))

/-- Under preserved earning capacity (`r * D₀ < C₀`), debt drops by at least the initial
periodic surplus `s = C₀ - r * D₀ > 0` every period until reaching zero. -/
theorem nonSeizure_debtBalance_upper_bound (r C₀ D₀ : ℚ)
    (hr : 0 < r) (hD₀ : 0 < D₀) (hcap : r * D₀ < C₀) :
    ∀ t : ℕ, debtBalance r C₀ D₀ t ≤ max 0 (D₀ - (t : ℚ) * (C₀ - r * D₀)) := by
  have hs : 0 < C₀ - r * D₀ := by linarith
  have hC₀ : 0 < C₀ := by linarith [mul_pos hr hD₀]
  intro t
  induction t with
  | zero =>
    have h0 : D₀ - (0 : ℚ) * (C₀ - r * D₀) = D₀ := by ring
    change D₀ ≤ max 0 (D₀ - ((0 : ℕ) : ℚ) * (C₀ - r * D₀))
    rw [Nat.cast_zero, h0]
    exact le_max_right 0 D₀
  | succ m ih =>
    rcases le_or_gt (D₀ - (m : ℚ) * (C₀ - r * D₀)) 0 with hnonpos | hpos
    · rw [max_eq_left hnonpos] at ih
      have hDt_nn : 0 ≤ debtBalance r C₀ D₀ m := debtBalance_nonneg r C₀ D₀ hD₀.le m
      have hzero : debtBalance r C₀ D₀ m = 0 := le_antisymm ih hDt_nn
      change debtStep r C₀ (debtBalance r C₀ D₀ m) ≤
        max 0 (D₀ - ((m + 1 : ℕ) : ℚ) * (C₀ - r * D₀))
      rw [hzero, debtStep_zero r C₀ hC₀.le]
      exact le_max_left 0 _
    · rw [max_eq_right hpos.le] at ih
      have hms_nn : 0 ≤ (m : ℚ) * (C₀ - r * D₀) := mul_nonneg (Nat.cast_nonneg m) hs.le
      have hDt_le : debtBalance r C₀ D₀ m ≤ D₀ := by linarith
      have hstep : debtBalance r C₀ D₀ (m + 1) ≤
          max 0 (debtBalance r C₀ D₀ m - (C₀ - r * D₀)) :=
        debtStep_le_sub_surplus r C₀ D₀ (debtBalance r C₀ D₀ m) hr hDt_le
      have hcast :
          D₀ - (m : ℚ) * (C₀ - r * D₀) - (C₀ - r * D₀) =
            D₀ - ((m + 1 : ℕ) : ℚ) * (C₀ - r * D₀) := by
        push_cast
        ring
      have hsub :
          debtBalance r C₀ D₀ m - (C₀ - r * D₀) ≤
            D₀ - ((m + 1 : ℕ) : ℚ) * (C₀ - r * D₀) := by
        linarith
      exact le_trans hstep
        (max_le (le_max_left 0 _) (le_trans hsub (le_max_right 0 _)))

theorem nonSeizure_strict_drop_while_pos (r C₀ D₀ : ℚ)
    (hr : 0 < r) (hD₀ : 0 < D₀) (hcap : r * D₀ < C₀) (t : ℕ)
    (hpos : 0 < debtBalance r C₀ D₀ t) :
    debtBalance r C₀ D₀ (t + 1) ≤ max 0 (debtBalance r C₀ D₀ t - (C₀ - r * D₀)) ∧
    debtBalance r C₀ D₀ (t + 1) < debtBalance r C₀ D₀ t := by
  have hs : 0 < C₀ - r * D₀ := by linarith
  have hbound := nonSeizure_debtBalance_upper_bound r C₀ D₀ hr hD₀ hcap t
  have hts_nn : 0 ≤ (t : ℚ) * (C₀ - r * D₀) := mul_nonneg (Nat.cast_nonneg t) hs.le
  have hDt_le : debtBalance r C₀ D₀ t ≤ D₀ :=
    le_trans hbound (max_le hD₀.le (by linarith))
  have hstep : debtBalance r C₀ D₀ (t + 1) ≤
      max 0 (debtBalance r C₀ D₀ t - (C₀ - r * D₀)) :=
    debtStep_le_sub_surplus r C₀ D₀ (debtBalance r C₀ D₀ t) hr hDt_le
  have hmax_lt : max 0 (debtBalance r C₀ D₀ t - (C₀ - r * D₀)) < debtBalance r C₀ D₀ t :=
    max_lt hpos (by linarith)
  exact ⟨hstep, lt_of_le_of_lt hstep hmax_lt⟩

/-- Under preserved earning capacity (`r * D₀ < C₀`), the debtor clears the entire debt `D₀`
in a finite number of periods `N ≥ 1`, and the lender recovers full principal plus positive
accrued interest (`D₀ + r * D₀ ≤ cumulativePayments r C₀ D₀ N`). -/
theorem nonSeizure_finite_time_clearance (r C₀ D₀ : ℚ)
    (hr : 0 < r) (hD₀ : 0 < D₀) (hcap : r * D₀ < C₀) :
    ∃ N : ℕ, 1 ≤ N ∧
      debtBalance r C₀ D₀ N = 0 ∧
      (∀ t : ℕ, N ≤ t → debtBalance r C₀ D₀ t = 0) ∧
      D₀ + r * D₀ ≤ cumulativePayments r C₀ D₀ N := by
  have hs : 0 < C₀ - r * D₀ := by linarith
  have hC₀ : 0 < C₀ := by linarith [mul_pos hr hD₀]
  obtain ⟨N, hN_gt⟩ := exists_nat_gt (D₀ / (C₀ - r * D₀))
  have hN_mul : D₀ < (N : ℚ) * (C₀ - r * D₀) := (div_lt_iff₀ hs).mp hN_gt
  have hN_pos : 1 ≤ N := by
    by_contra hlt
    have hN0 : N = 0 := by omega
    subst hN0
    rw [Nat.cast_zero, zero_mul] at hN_mul
    linarith
  have hbound := nonSeizure_debtBalance_upper_bound r C₀ D₀ hr hD₀ hcap N
  have hmax0 : max 0 (D₀ - (N : ℚ) * (C₀ - r * D₀)) = 0 := max_eq_left (by linarith)
  rw [hmax0] at hbound
  have hclear : debtBalance r C₀ D₀ N = 0 :=
    le_antisymm hbound (debtBalance_nonneg r C₀ D₀ hD₀.le N)
  have hstays := debtBalance_stays_zero r C₀ D₀ hC₀.le hclear
  have hacc := debt_payment_accounting_identity r C₀ D₀ N
  rw [hclear, add_zero] at hacc
  have hint := cumulativeInterest_ge_first_period r C₀ D₀ hr.le hD₀.le N hN_pos
  exact ⟨N, hN_pos, hclear, hstays, by linarith⟩

/-- Under earning-tool seizure into the trap regime `C' < r * D'₀` (with `D'₀ > 0`), debt
grows by at least `g = r * D'₀ - C' > 0` every period, giving an explicit linear lower bound
`D'₀ + t * g ≤ D'_t`. -/
theorem seizure_debtBalance_linear_lower_bound (r C' D'₀ : ℚ)
    (hr : 0 < r) (hD'₀ : 0 < D'₀) (htrap : C' < r * D'₀) :
    ∀ t : ℕ, D'₀ + (t : ℚ) * (r * D'₀ - C') ≤ debtBalance r C' D'₀ t := by
  have hg : 0 < r * D'₀ - C' := by linarith
  intro t
  induction t with
  | zero =>
    change D'₀ + ((0 : ℕ) : ℚ) * (r * D'₀ - C') ≤ D'₀
    rw [Nat.cast_zero, zero_mul, add_zero]
  | succ m ih =>
    have hmg_nn : 0 ≤ (m : ℚ) * (r * D'₀ - C') := mul_nonneg (Nat.cast_nonneg m) hg.le
    have hDm_ge : D'₀ ≤ debtBalance r C' D'₀ m := by linarith
    have hrDm : r * D'₀ ≤ r * debtBalance r C' D'₀ m :=
      mul_le_mul_of_nonneg_left hDm_ge hr.le
    have hexp : (1 + r) * debtBalance r C' D'₀ m =
        debtBalance r C' D'₀ m + r * debtBalance r C' D'₀ m := by
      ring
    have hCle : C' ≤ (1 + r) * debtBalance r C' D'₀ m := by linarith
    have hstep :
        debtBalance r C' D'₀ (m + 1) =
          debtBalance r C' D'₀ m + (r * debtBalance r C' D'₀ m - C') := by
      change (1 + r) * debtBalance r C' D'₀ m -
          min C' ((1 + r) * debtBalance r C' D'₀ m) = _
      rw [min_eq_left hCle]
      ring
    have hcast :
        D'₀ + ((m + 1 : ℕ) : ℚ) * (r * D'₀ - C') =
          (D'₀ + (m : ℚ) * (r * D'₀ - C')) + (r * D'₀ - C') := by
      push_cast
      ring
    linarith

theorem seizure_periodPayment_eq (r C' D'₀ : ℚ)
    (hr : 0 < r) (hD'₀ : 0 < D'₀) (htrap : C' < r * D'₀) (t : ℕ) :
    periodPayment r C' (debtBalance r C' D'₀ t) = C' := by
  have hg : 0 < r * D'₀ - C' := by linarith
  have hlb := seizure_debtBalance_linear_lower_bound r C' D'₀ hr hD'₀ htrap t
  have htg_nn : 0 ≤ (t : ℚ) * (r * D'₀ - C') := mul_nonneg (Nat.cast_nonneg t) hg.le
  have hDt_ge : D'₀ ≤ debtBalance r C' D'₀ t := by linarith
  have hrDt : r * D'₀ ≤ r * debtBalance r C' D'₀ t :=
    mul_le_mul_of_nonneg_left hDt_ge hr.le
  have hexp : (1 + r) * debtBalance r C' D'₀ t =
      debtBalance r C' D'₀ t + r * debtBalance r C' D'₀ t := by
    ring
  have hCle : C' ≤ (1 + r) * debtBalance r C' D'₀ t := by linarith
  unfold periodPayment
  exact min_eq_left hCle

theorem seizure_debtBalance_strict_growth (r C' D'₀ : ℚ)
    (hr : 0 < r) (hD'₀ : 0 < D'₀) (htrap : C' < r * D'₀) (t : ℕ) :
    debtBalance r C' D'₀ t + (r * D'₀ - C') ≤ debtBalance r C' D'₀ (t + 1) ∧
    debtBalance r C' D'₀ t < debtBalance r C' D'₀ (t + 1) := by
  have hg : 0 < r * D'₀ - C' := by linarith
  have hlb := seizure_debtBalance_linear_lower_bound r C' D'₀ hr hD'₀ htrap t
  have htg_nn : 0 ≤ (t : ℚ) * (r * D'₀ - C') := mul_nonneg (Nat.cast_nonneg t) hg.le
  have hDt_ge : D'₀ ≤ debtBalance r C' D'₀ t := by linarith
  have hrDt : r * D'₀ ≤ r * debtBalance r C' D'₀ t :=
    mul_le_mul_of_nonneg_left hDt_ge hr.le
  have hpay := seizure_periodPayment_eq r C' D'₀ hr hD'₀ htrap t
  have hnext :
      debtBalance r C' D'₀ (t + 1) =
        debtBalance r C' D'₀ t + (r * debtBalance r C' D'₀ t - C') := by
    change (1 + r) * debtBalance r C' D'₀ t - periodPayment r C' (debtBalance r C' D'₀ t) = _
    rw [hpay]
    ring
  exact ⟨by linarith, by linarith⟩

theorem seizure_cumulativePayments_exact (r C' D'₀ : ℚ)
    (hr : 0 < r) (hD'₀ : 0 < D'₀) (htrap : C' < r * D'₀) (H : ℕ) :
    cumulativePayments r C' D'₀ H = (H : ℚ) * C' := by
  induction H with
  | zero =>
    simp only [cumulativePayments, Nat.cast_zero, zero_mul]
  | succ m ih =>
    change cumulativePayments r C' D'₀ m + periodPayment r C' (debtBalance r C' D'₀ m) =
      ((m + 1 : ℕ) : ℚ) * C'
    rw [ih, seizure_periodPayment_eq r C' D'₀ hr hD'₀ htrap m]
    push_cast
    ring

theorem seizure_discountedPayments_exact (r C' D'₀ δ : ℚ)
    (hr : 0 < r) (hD'₀ : 0 < D'₀) (htrap : C' < r * D'₀) (H : ℕ) :
    discountedPayments r C' D'₀ δ H = C' * geomSum δ H := by
  induction H with
  | zero =>
    simp only [discountedPayments, geomSum, mul_zero]
  | succ m ih =>
    change discountedPayments r C' D'₀ δ m +
        δ ^ m * periodPayment r C' (debtBalance r C' D'₀ m) =
      C' * (geomSum δ m + δ ^ m)
    rw [ih, seizure_periodPayment_eq r C' D'₀ hr hD'₀ htrap m]
    ring

theorem geomSum_mul_one_sub (δ : ℚ) (H : ℕ) :
    (1 - δ) * geomSum δ H = 1 - δ ^ H := by
  induction H with
  | zero =>
    simp only [geomSum, mul_zero, pow_zero, sub_self]
  | succ m ih =>
    change (1 - δ) * (geomSum δ m + δ ^ m) = 1 - δ ^ (m + 1)
    rw [mul_add, ih, pow_succ δ m]
    ring

theorem geomSum_lt_inv_one_sub (δ : ℚ) (hδ0 : 0 < δ) (hδ1 : δ < 1) (H : ℕ) :
    geomSum δ H < 1 / (1 - δ) := by
  have h1 : 0 < 1 - δ := by linarith
  have hpow : 0 < δ ^ H := pow_pos hδ0 H
  rw [lt_div_iff₀ h1]
  have heq : geomSum δ H * (1 - δ) = 1 - δ ^ H := by
    rw [mul_comm]
    exact geomSum_mul_one_sub δ H
  linarith

/-- **Part I, Theorem 1 (`millstone_seizure_traps_insolvency_and_reduces_total_lender_recovery`)**:
In discrete-time compound debt with endogenous earning capacity:
1. Preserving earning capacity (`r * D₀ < C₀`) reduces debt by at least `C₀ - r * D₀ > 0`
   (clamped at zero) every active period (`0 < debtBalance r C₀ D₀ t`), clears the entire
   debt `D₀` in finite time `N ≥ 1`, and recovers full principal plus positive interest
   (`D₀ + r * D₀ ≤ cumulativePayments r C₀ D₀ N`).
2. Seizing an earning tool of liquidation value `V ∈ (0, D₀)` that lowers periodic capacity
   into `C₀ - ΔC < r * (D₀ - V)` (automatically forcing `0 < ΔC` and `r * (D₀ - V) < C₀`)
   creates a permanent insolvency trap: post-seizure debt grows strictly every single period
   (`D'_t < D'_{t+1}` for all `t : ℕ`), remains strictly positive forever, and diverges past
   every rational bound.
3. For any horizon `H` satisfying the explicit closed-form bound
   `V + (H : ℚ) * (C₀ - ΔC) < D₀`, total lender recovery under seizure equals
   `V + (H : ℚ) * (C₀ - ΔC)` and is strictly smaller than `D₀` and strictly smaller than full
   non-seizure lender recovery (both at clearance `N` and at horizon `H` whenever `N ≤ H`). -/
theorem millstone_seizure_traps_insolvency_and_reduces_total_lender_recovery
    (r D₀ C₀ V ΔC : ℚ) (H : ℕ)
    (hr : 0 < r) (hV_pos : 0 < V) (hV_lt : V < D₀)
    (hnonseize : r * D₀ < C₀)
    (hseize : C₀ - ΔC < r * (D₀ - V))
    (hhorizon_bound : V + (H : ℚ) * (C₀ - ΔC) < D₀) :
    (0 < ΔC ∧ r * (D₀ - V) < C₀) ∧
    (∃ N : ℕ, 1 ≤ N ∧
      debtBalance r C₀ D₀ N = 0 ∧
      (∀ t : ℕ, N ≤ t → debtBalance r C₀ D₀ t = 0) ∧
      D₀ + r * D₀ ≤ cumulativePayments r C₀ D₀ N ∧
      (∀ t : ℕ, 0 < debtBalance r C₀ D₀ t →
        debtBalance r C₀ D₀ (t + 1) ≤ max 0 (debtBalance r C₀ D₀ t - (C₀ - r * D₀)) ∧
        debtBalance r C₀ D₀ (t + 1) < debtBalance r C₀ D₀ t)) ∧
    ((∀ t : ℕ, debtBalance r (C₀ - ΔC) (D₀ - V) t <
        debtBalance r (C₀ - ΔC) (D₀ - V) (t + 1)) ∧
      (∀ t : ℕ, 0 < debtBalance r (C₀ - ΔC) (D₀ - V) t) ∧
      (∀ B : ℚ, ∃ t : ℕ, B < debtBalance r (C₀ - ΔC) (D₀ - V) t)) ∧
    (seizureTotalRecovery r C₀ ΔC D₀ V H = V + (H : ℚ) * (C₀ - ΔC) ∧
      seizureTotalRecovery r C₀ ΔC D₀ V H < D₀ ∧
      (∀ N : ℕ, 1 ≤ N → debtBalance r C₀ D₀ N = 0 →
        seizureTotalRecovery r C₀ ΔC D₀ V H < cumulativePayments r C₀ D₀ N ∧
        (N ≤ H → seizureTotalRecovery r C₀ ΔC D₀ V H < cumulativePayments r C₀ D₀ H))) := by
  have hD₀ : 0 < D₀ := by linarith
  have hD'₀ : 0 < D₀ - V := by linarith
  have hC₀ : 0 < C₀ := by linarith [mul_pos hr hD₀]
  have hrV : r * (D₀ - V) < r * D₀ := mul_lt_mul_of_pos_left (by linarith) hr
  have hr_lt_C₀ : r * (D₀ - V) < C₀ := lt_trans hrV hnonseize
  have hΔC_pos : 0 < ΔC := by linarith
  obtain ⟨N₀, hN₀_pos, hN₀_clear, hN₀_stays, hN₀_rec⟩ :=
    nonSeizure_finite_time_clearance r C₀ D₀ hr hD₀ hnonseize
  have hstrict_growth :
      ∀ t : ℕ, debtBalance r (C₀ - ΔC) (D₀ - V) t <
        debtBalance r (C₀ - ΔC) (D₀ - V) (t + 1) :=
    fun t => (seizure_debtBalance_strict_growth r (C₀ - ΔC) (D₀ - V) hr hD'₀ hseize t).2
  have halways_pos : ∀ t : ℕ, 0 < debtBalance r (C₀ - ΔC) (D₀ - V) t := by
    intro t
    have hlb := seizure_debtBalance_linear_lower_bound r (C₀ - ΔC) (D₀ - V) hr hD'₀ hseize t
    have hg : 0 < r * (D₀ - V) - (C₀ - ΔC) := by linarith
    have htg : 0 ≤ (t : ℚ) * (r * (D₀ - V) - (C₀ - ΔC)) :=
      mul_nonneg (Nat.cast_nonneg t) hg.le
    linarith
  have hunbounded : ∀ B : ℚ, ∃ t : ℕ, B < debtBalance r (C₀ - ΔC) (D₀ - V) t := by
    intro B
    have hg : 0 < r * (D₀ - V) - (C₀ - ΔC) := by linarith
    obtain ⟨t, ht⟩ := exists_nat_gt ((B - (D₀ - V)) / (r * (D₀ - V) - (C₀ - ΔC)))
    have hmul : B - (D₀ - V) < (t : ℚ) * (r * (D₀ - V) - (C₀ - ΔC)) :=
      (div_lt_iff₀ hg).mp ht
    have hlb := seizure_debtBalance_linear_lower_bound r (C₀ - ΔC) (D₀ - V) hr hD'₀ hseize t
    exact ⟨t, by linarith⟩
  have hseiz_eq : seizureTotalRecovery r C₀ ΔC D₀ V H = V + (H : ℚ) * (C₀ - ΔC) := by
    unfold seizureTotalRecovery
    rw [seizure_cumulativePayments_exact r (C₀ - ΔC) (D₀ - V) hr hD'₀ hseize H]
  have hseiz_lt_D₀ : seizureTotalRecovery r C₀ ΔC D₀ V H < D₀ := by
    rw [hseiz_eq]
    exact hhorizon_bound
  refine ⟨⟨hΔC_pos, hr_lt_C₀⟩, ?_, ⟨hstrict_growth, halways_pos, hunbounded⟩,
    ⟨hseiz_eq, hseiz_lt_D₀, ?_⟩⟩
  · exact ⟨N₀, hN₀_pos, hN₀_clear, hN₀_stays, hN₀_rec,
      fun t ht => nonSeizure_strict_drop_while_pos r C₀ D₀ hr hD₀ hnonseize t ht⟩
  · intro N hN_pos hN_clear
    have hacc := debt_payment_accounting_identity r C₀ D₀ N
    rw [hN_clear, add_zero] at hacc
    have hint := cumulativeInterest_ge_first_period r C₀ D₀ hr.le hD₀.le N hN_pos
    have hD₀_lt_rec : D₀ < cumulativePayments r C₀ D₀ N := by
      have hrD₀ : 0 < r * D₀ := mul_pos hr hD₀
      linarith
    refine ⟨lt_trans hseiz_lt_D₀ hD₀_lt_rec, ?_⟩
    intro hNH
    rw [cumulativePayments_const_after_clearance r C₀ D₀ hC₀.le hN_clear H hNH]
    exact lt_trans hseiz_lt_D₀ hD₀_lt_rec

/-- Discounted all-horizon dominance under millstone seizure: for any discount factor
`δ ∈ (0, 1)` and post-seizure capacity `0 ≤ C₀ - ΔC < r * (D₀ - V)`, whenever the
infinite-horizon discounted ceiling `V + (C₀ - ΔC) / (1 - δ)` lies strictly below a
reference non-seizure discounted recovery `R_ref`, seizing the earning tool strictly lowers
discounted lender recovery across every finite horizon `H : ℕ`. -/
theorem millstone_seizure_reduces_discounted_recovery_all_horizons
    (r D₀ C₀ V ΔC δ R_ref : ℚ)
    (hr : 0 < r) (hV_lt : V < D₀)
    (hC'_nonneg : 0 ≤ C₀ - ΔC)
    (hseize : C₀ - ΔC < r * (D₀ - V))
    (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hdisc_bound : V + (C₀ - ΔC) / (1 - δ) < R_ref) :
    ∀ H : ℕ,
      seizureDiscountedRecovery r C₀ ΔC D₀ V δ H ≤ V + (C₀ - ΔC) / (1 - δ) ∧
      seizureDiscountedRecovery r C₀ ΔC D₀ V δ H < R_ref := by
  have hD'₀ : 0 < D₀ - V := by linarith
  intro H
  have hgeom : geomSum δ H < 1 / (1 - δ) := geomSum_lt_inv_one_sub δ hδ0 hδ1 H
  have hmul : (C₀ - ΔC) * geomSum δ H ≤ (C₀ - ΔC) * (1 / (1 - δ)) :=
    mul_le_mul_of_nonneg_left hgeom.le hC'_nonneg
  rw [mul_one_div] at hmul
  have hexact : seizureDiscountedRecovery r C₀ ΔC D₀ V δ H =
      V + (C₀ - ΔC) * geomSum δ H := by
    unfold seizureDiscountedRecovery
    rw [seizure_discountedPayments_exact r (C₀ - ΔC) (D₀ - V) δ hr hD'₀ hseize H]
  exact ⟨by linarith, by linarith⟩

/-- Concrete rational witness instantiating `millstone_seizure_traps_insolvency_and_reduces_total_lender_recovery`
and `millstone_seizure_reduces_discounted_recovery_all_horizons` at `D₀ = 100`, `r = 1/10`,
`C₀ = 60`, `V = 20`, `ΔC = 55`, `H = 10`, and `δ = 9/10`:
- Non-seizure clears `D₀ = 100` in `N = 2` periods with nominal recovery `115` and discounted
  recovery `219/2 = 109.5`;
- Seizure traps debt in perpetual strict growth from `D'_0 = 80`, yielding horizon-10 nominal
  recovery `70` (strictly below horizon-10 non-seizure recovery `115`) and discounted
  recovery strictly below the non-seizure discounted recovery `219/2` for all `H : ℕ`
  (bounded above by the infinite-horizon seizure ceiling `70 < 219/2`). -/
theorem millstone_seizure_concrete_witness :
    debtBalance (1 / 10) 60 100 2 = 0 ∧
    cumulativePayments (1 / 10) 60 100 2 = 115 ∧
    discountedPayments (1 / 10) 60 100 (9 / 10) 2 = 219 / 2 ∧
    (∀ t : ℕ, debtBalance (1 / 10) (60 - 55) (100 - 20) t <
      debtBalance (1 / 10) (60 - 55) (100 - 20) (t + 1)) ∧
    seizureTotalRecovery (1 / 10) 60 55 100 20 10 = 70 ∧
    seizureTotalRecovery (1 / 10) 60 55 100 20 10 < cumulativePayments (1 / 10) 60 100 10 ∧
    (∀ H : ℕ, seizureDiscountedRecovery (1 / 10) 60 55 100 20 (9 / 10) H <
      discountedPayments (1 / 10) 60 100 (9 / 10) 2) := by
  have hp0 : periodPayment (1 / 10) 60 100 = 60 := by
    unfold periodPayment
    exact min_eq_left (by norm_num)
  have hd1 : debtBalance (1 / 10) 60 100 1 = 50 := by
    change (1 + (1 / 10 : ℚ)) * 100 - periodPayment (1 / 10) 60 100 = 50
    rw [hp0]
    norm_num
  have hp1 : periodPayment (1 / 10) 60 50 = 55 := by
    unfold periodPayment
    have hle : (1 + (1 / 10 : ℚ)) * 50 ≤ 60 := by norm_num
    rw [min_eq_right hle]
    norm_num
  have hd2 : debtBalance (1 / 10) 60 100 2 = 0 := by
    change (1 + (1 / 10 : ℚ)) * debtBalance (1 / 10) 60 100 1 -
        periodPayment (1 / 10) 60 (debtBalance (1 / 10) 60 100 1) = 0
    rw [hd1, hp1]
    norm_num
  have hcum2 : cumulativePayments (1 / 10) 60 100 2 = 115 := by
    change (0 + periodPayment (1 / 10) 60 100) +
        periodPayment (1 / 10) 60 (debtBalance (1 / 10) 60 100 1) = 115
    rw [hd1, hp0, hp1]
    norm_num
  have hdisc2 : discountedPayments (1 / 10) 60 100 (9 / 10) 2 = 219 / 2 := by
    change (0 + (9 / 10 : ℚ) ^ 0 * periodPayment (1 / 10) 60 100) +
        (9 / 10 : ℚ) ^ 1 * periodPayment (1 / 10) 60 (debtBalance (1 / 10) 60 100 1) = 219 / 2
    rw [hd1, hp0, hp1]
    norm_num
  have hmain :=
    millstone_seizure_traps_insolvency_and_reduces_total_lender_recovery
      (1 / 10) 100 60 20 55 10
      (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
  have hseiz10 : seizureTotalRecovery (1 / 10) 60 55 100 20 10 = 70 := by
    rw [hmain.2.2.2.1]
    norm_num
  have hseiz_lt10 :
      seizureTotalRecovery (1 / 10) 60 55 100 20 10 < cumulativePayments (1 / 10) 60 100 10 :=
    (hmain.2.2.2.2.2 2 (by omega) hd2).2 (by omega)
  have hdisc_all :=
    millstone_seizure_reduces_discounted_recovery_all_horizons
      (1 / 10) 100 60 20 55 (9 / 10) (219 / 2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
  refine ⟨hd2, hcum2, hdisc2, hmain.2.2.1.1, hseiz10, hseiz_lt10, ?_⟩
  intro H
  rw [hdisc2]
  exact (hdisc_all H).2


/-! ### Section 1.2: Permission-Incompleteness Theorem -/

/-- A rational-parameterized transaction strategy:
- `regulatedAxis` is an explicitly named transactional coordinate subject to formal caps;
- `freeMargin` is an auxiliary structuring margin (fees, collateral triggers, timing shifts,
  or risk externalization) that also acts directly on neighbor welfare. -/
structure TransactionStrategy where
  regulatedAxis : ℚ
  freeMargin : ℚ
  deriving DecidableEq

/-- Holistic neighbor welfare remaining from baseline endowment `w₀` after both axes of
strategy `s` extract from the neighbor. -/
def neighborWelfare (w₀ : ℚ) (s : TransactionStrategy) : ℚ :=
  w₀ - s.regulatedAxis - s.freeMargin

/-- Holistic neighbor-welfare floor: a strategy respects the neighbor's dignity floor
`wFloor` iff `wFloor ≤ neighborWelfare w₀ s`. -/
def NeighborFloor (w₀ wFloor : ℚ) (s : TransactionStrategy) : Prop :=
  wFloor ≤ neighborWelfare w₀ s

/-- Minimum of a finite `ℚ`-valued family `f : Fin n → ℚ` (defaulting to `0` at `n = 0`). -/
def minRat : {n : ℕ} → (Fin n → ℚ) → ℚ
  | 0, _ => 0
  | n + 1, f =>
      min (f ⟨0, Nat.zero_lt_succ n⟩)
        (minRat (fun j : Fin n => f ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩))

theorem minRat_le : ∀ {n : ℕ} (f : Fin n → ℚ) (i : Fin n), minRat f ≤ f i
  | 0, _, i => Fin.elim0 i
  | _ + 1, _, ⟨0, _⟩ => min_le_left _ _
  | n + 1, f, ⟨k + 1, hk⟩ =>
      le_trans (min_le_right _ _)
        (minRat_le (fun j : Fin n => f ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩)
          ⟨k, Nat.lt_of_succ_lt_succ hk⟩)

/-- Maximum of a finite `ℚ`-valued family `f : Fin n → ℚ` (defaulting to `0` at `n = 0`). -/
def maxRat : {n : ℕ} → (Fin n → ℚ) → ℚ
  | 0, _ => 0
  | n + 1, f =>
      max (f ⟨0, Nat.zero_lt_succ n⟩)
        (maxRat (fun j : Fin n => f ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩))

theorem le_maxRat : ∀ {n : ℕ} (f : Fin n → ℚ) (i : Fin n), f i ≤ maxRat f
  | 0, _, i => Fin.elim0 i
  | _ + 1, _, ⟨0, _⟩ => le_max_left _ _
  | n + 1, f, ⟨k + 1, hk⟩ =>
      le_trans
        (le_maxRat (fun j : Fin n => f ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩)
          ⟨k, Nat.lt_of_succ_lt_succ hk⟩)
        (le_max_right _ _)

/-- Canonical classes of transaction-level boolean permission rules that constrain only
finitely many prohibited strategies, a single regulated coordinate axis, or a bounded
coordinate region. -/
inductive PermissionRule where
  /-- Explicit finite blacklist prohibiting an enumerated set of strategies. -/
  | bannedSet (forbidden : Finset TransactionStrategy)
  /-- Single-axis cap requiring `s.regulatedAxis ≤ cap` while leaving `s.freeMargin` free. -/
  | singleAxisCap (cap : ℚ)
  /-- Bounded-region ban prohibiting strategies inside
  `|s.regulatedAxis| ≤ boundX ∧ |s.freeMargin| ≤ boundY`. -/
  | boundedWindow (boundX boundY : ℚ)

/-- Boolean permission evaluator for a transaction-level `PermissionRule`. -/
def PermissionRule.permits (rule : PermissionRule) (s : TransactionStrategy) : Bool :=
  match rule with
  | .bannedSet forbidden => decide (s ∉ forbidden)
  | .singleAxisCap cap => decide (s.regulatedAxis ≤ cap)
  | .boundedWindow boundX boundY =>
      decide (¬ (|s.regulatedAxis| ≤ boundX ∧ |s.freeMargin| ≤ boundY))

/-- Axis cap bound extracted constructively from a `PermissionRule`. -/
def ruleAxisFloor : PermissionRule → ℚ
  | .bannedSet _ => 0
  | .singleAxisCap cap => cap
  | .boundedWindow _ _ => 0

/-- Free-margin exception ceiling extracted constructively from a `PermissionRule`. -/
def ruleMarginCeiling : PermissionRule → ℚ
  | .bannedSet forbidden => ∑ s ∈ forbidden, |s.freeMargin|
  | .singleAxisCap _ => 0
  | .boundedWindow _ boundY => |boundY|

/-- Semantic characterization of a boolean permission rule that constrains only bounded
coordinate regions or finite exception sets along `freeMargin` once `regulatedAxis` respects
an axis cap: every strategy with `s.regulatedAxis ≤ cap` and `B < s.freeMargin` is
permitted. -/
def LeavesFreeMargin (rule : TransactionStrategy → Bool) : Prop :=
  ∃ cap B : ℚ, ∀ s : TransactionStrategy,
    s.regulatedAxis ≤ cap → B < s.freeMargin → rule s = true

theorem PermissionRule.permits_of_bounds (rule : PermissionRule) (s : TransactionStrategy)
    (hx : s.regulatedAxis ≤ ruleAxisFloor rule)
    (hy : ruleMarginCeiling rule < s.freeMargin) :
    rule.permits s = true := by
  cases rule with
  | bannedSet forbidden =>
    change decide (s ∉ forbidden) = true
    apply decide_eq_true
    intro hmem
    have hsum_le : |s.freeMargin| ≤ ∑ t ∈ forbidden, |t.freeMargin| :=
      Finset.single_le_sum (f := fun t : TransactionStrategy => |t.freeMargin|)
        (fun t _ => abs_nonneg t.freeMargin) hmem
    have hself : s.freeMargin ≤ |s.freeMargin| := le_abs_self s.freeMargin
    change (∑ t ∈ forbidden, |t.freeMargin|) < s.freeMargin at hy
    linarith
  | singleAxisCap cap =>
    change decide (s.regulatedAxis ≤ cap) = true
    change s.regulatedAxis ≤ cap at hx
    exact decide_eq_true hx
  | boundedWindow boundX boundY =>
    change decide (¬ (|s.regulatedAxis| ≤ boundX ∧ |s.freeMargin| ≤ boundY)) = true
    apply decide_eq_true
    intro hbox
    have hbound : boundY ≤ |boundY| := le_abs_self boundY
    have hself : s.freeMargin ≤ |s.freeMargin| := le_abs_self s.freeMargin
    change |boundY| < s.freeMargin at hy
    linarith [hbox.2]

theorem PermissionRule.leavesFreeMargin (rule : PermissionRule) :
    LeavesFreeMargin rule.permits :=
  ⟨ruleAxisFloor rule, ruleMarginCeiling rule,
    fun s hx hy => rule.permits_of_bounds s hx hy⟩

/-- Explicit constructive predatory strategy evading every rule in a finite checklist
`rules : Fin m → PermissionRule` while pushing neighbor welfare at least `1` unit below
the floor `wFloor`. -/
def predatoryStrategy {m : ℕ} (rules : Fin m → PermissionRule) (w₀ wFloor : ℚ) :
    TransactionStrategy :=
  let xStar := minRat (fun i => ruleAxisFloor (rules i))
  let yBound := maxRat (fun i => ruleMarginCeiling (rules i))
  ⟨xStar, max yBound (w₀ - wFloor - xStar) + 1⟩

/-- Constructive Permission-Incompleteness Theorem for explicit statutory checklists:
for every finite list `rules : Fin m → PermissionRule` combining arbitrary finite blacklists,
single-axis caps, and bounded-region bans, the explicitly constructed strategy
`predatoryStrategy rules w₀ wFloor` passes `100%` of listed rules while driving neighbor
welfare at least `1` unit strictly below `wFloor`. -/
theorem ramban_permission_incompleteness_constructive {m : ℕ}
    (rules : Fin m → PermissionRule) (w₀ wFloor : ℚ) :
    (∀ i : Fin m, (rules i).permits (predatoryStrategy rules w₀ wFloor) = true) ∧
    ¬ NeighborFloor w₀ wFloor (predatoryStrategy rules w₀ wFloor) ∧
    neighborWelfare w₀ (predatoryStrategy rules w₀ wFloor) ≤ wFloor - 1 ∧
    ¬ (∀ s : TransactionStrategy,
      (∀ i : Fin m, (rules i).permits s = true) ↔ NeighborFloor w₀ wFloor s) := by
  have hsx : (predatoryStrategy rules w₀ wFloor).regulatedAxis =
      minRat (fun i => ruleAxisFloor (rules i)) := rfl
  have hsy : (predatoryStrategy rules w₀ wFloor).freeMargin =
      max (maxRat (fun i => ruleMarginCeiling (rules i)))
        (w₀ - wFloor - minRat (fun i => ruleAxisFloor (rules i))) + 1 := rfl
  have hall : ∀ i : Fin m, (rules i).permits (predatoryStrategy rules w₀ wFloor) = true := by
    intro i
    apply PermissionRule.permits_of_bounds
    · rw [hsx]
      exact minRat_le (fun j => ruleAxisFloor (rules j)) i
    · rw [hsy]
      have h1 : ruleMarginCeiling (rules i) ≤ maxRat (fun j => ruleMarginCeiling (rules j)) :=
        le_maxRat (fun j => ruleMarginCeiling (rules j)) i
      have h2 : maxRat (fun j => ruleMarginCeiling (rules j)) ≤
          max (maxRat (fun j => ruleMarginCeiling (rules j)))
            (w₀ - wFloor - minRat (fun j => ruleAxisFloor (rules j))) :=
        le_max_left _ _
      linarith
  have hwelfare : neighborWelfare w₀ (predatoryStrategy rules w₀ wFloor) ≤ wFloor - 1 := by
    unfold neighborWelfare
    rw [hsx, hsy]
    have h3 : w₀ - wFloor - minRat (fun j => ruleAxisFloor (rules j)) ≤
        max (maxRat (fun j => ruleMarginCeiling (rules j)))
          (w₀ - wFloor - minRat (fun j => ruleAxisFloor (rules j))) :=
      le_max_right _ _
    linarith
  have hviol : ¬ NeighborFloor w₀ wFloor (predatoryStrategy rules w₀ wFloor) := by
    unfold NeighborFloor
    linarith
  refine ⟨hall, hviol, hwelfare, ?_⟩
  intro hequiv
  exact hviol ((hequiv (predatoryStrategy rules w₀ wFloor)).mp hall)

/-- **Part I, Theorem 2 (`finite_permission_list_admits_predatory_neighbor_violation`)**:
For any finite list of transaction-level boolean permission rules
`Rules : Fin m → TransactionStrategy → Bool` such that each rule leaves a bounded-exception
free margin (`LeavesFreeMargin (Rules i)`), and any baseline endowment `w₀` and neighbor
floor `wFloor`:
1. There exists a predatory strategy `s : TransactionStrategy` satisfying `100%` of listed
   permission rules (`∀ i : Fin m, Rules i s = true`) while strictly violating
   `NeighborFloor w₀ wFloor s` with `neighborWelfare w₀ s ≤ wFloor - 1 < wFloor`.
2. Consequently, the holistic neighbor-welfare floor cannot be reduced to logical equivalence
   with any finite list of such transaction-level permission rules. -/
theorem finite_permission_list_admits_predatory_neighbor_violation {m : ℕ}
    (Rules : Fin m → TransactionStrategy → Bool)
    (hRules : ∀ i : Fin m, LeavesFreeMargin (Rules i))
    (w₀ wFloor : ℚ) :
    (∃ s : TransactionStrategy,
      (∀ i : Fin m, Rules i s = true) ∧
      ¬ NeighborFloor w₀ wFloor s ∧
      neighborWelfare w₀ s ≤ wFloor - 1) ∧
    ¬ (∀ s : TransactionStrategy,
      (∀ i : Fin m, Rules i s = true) ↔ NeighborFloor w₀ wFloor s) := by
  unfold LeavesFreeMargin at hRules
  choose caps bounds hbounds using hRules
  let xStar := minRat caps
  let yStar := max (maxRat bounds) (w₀ - wFloor - xStar) + 1
  have hy_def : yStar = max (maxRat bounds) (w₀ - wFloor - xStar) + 1 := rfl
  let s : TransactionStrategy := ⟨xStar, yStar⟩
  have hall : ∀ i : Fin m, Rules i s = true := by
    intro i
    apply hbounds i s
    · exact minRat_le caps i
    · have h1 : bounds i ≤ maxRat bounds := le_maxRat bounds i
      have h2 : maxRat bounds ≤ max (maxRat bounds) (w₀ - wFloor - xStar) := le_max_left _ _
      change bounds i < yStar
      linarith [hy_def]
  have hwelfare : neighborWelfare w₀ s ≤ wFloor - 1 := by
    unfold neighborWelfare
    have h3 : w₀ - wFloor - xStar ≤ max (maxRat bounds) (w₀ - wFloor - xStar) := le_max_right _ _
    change w₀ - xStar - yStar ≤ wFloor - 1
    linarith [hy_def]
  have hviol : ¬ NeighborFloor w₀ wFloor s := by
    unfold NeighborFloor
    linarith
  refine ⟨⟨s, hall, hviol, hwelfare⟩, ?_⟩
  intro hequiv
  exact hviol ((hequiv s).mp hall)

/-- Explicit unbanned rational action violating a 1D neighbor-welfare floor `wFloor ≤ w₀ - x`
for any finite blacklist `banned : Finset ℚ`. -/
def predatoryRatAction (banned : Finset ℚ) (w₀ wFloor : ℚ) : ℚ :=
  max (∑ b ∈ banned, |b|) (w₀ - wFloor) + 1

/-- One-dimensional constructive specialization over `ℚ`: for any finite set of banned
actions `banned : Finset ℚ`, `predatoryRatAction banned w₀ wFloor` lies outside `banned`
while strictly violating the neighbor-welfare floor `wFloor ≤ w₀ - x`. -/
theorem finite_banned_rat_points_admit_predatory_violation
    (banned : Finset ℚ) (w₀ wFloor : ℚ) :
    predatoryRatAction banned w₀ wFloor ∉ banned ∧
    w₀ - predatoryRatAction banned w₀ wFloor ≤ wFloor - 1 ∧
    ¬ (wFloor ≤ w₀ - predatoryRatAction banned w₀ wFloor) := by
  have hdef : predatoryRatAction banned w₀ wFloor =
      max (∑ b ∈ banned, |b|) (w₀ - wFloor) + 1 := rfl
  have hnotmem : predatoryRatAction banned w₀ wFloor ∉ banned := by
    intro hmem
    have hsum_le : |predatoryRatAction banned w₀ wFloor| ≤ ∑ b ∈ banned, |b| :=
      Finset.single_le_sum (f := fun b : ℚ => |b|) (fun b _ => abs_nonneg b) hmem
    have hself : predatoryRatAction banned w₀ wFloor ≤
        |predatoryRatAction banned w₀ wFloor| :=
      le_abs_self _
    have hleft : ∑ b ∈ banned, |b| ≤ max (∑ b ∈ banned, |b|) (w₀ - wFloor) := le_max_left _ _
    linarith [hdef]
  have hright : w₀ - wFloor ≤ max (∑ b ∈ banned, |b|) (w₀ - wFloor) := le_max_right _ _
  exact ⟨hnotmem, by linarith [hdef], by linarith [hdef]⟩

/-- Concrete three-rule checklist combining a finite blacklist, a single-axis rate cap
(`regulatedAxis ≤ 5`), and a bounded-window ban (`|regulatedAxis| ≤ 10 ∧ |freeMargin| ≤ 20`). -/
def witnessChecklist : Fin 3 → PermissionRule :=
  fun i =>
    match i.1 with
    | 0 => .bannedSet {⟨0, 40⟩, ⟨5, 60⟩}
    | 1 => .singleAxisCap 5
    | _ => .boundedWindow 10 20

/-- Concrete three-rule checklist witness: `predatoryStrategy witnessChecklist 100 50`
satisfies all three rules while crushing neighbor welfare from `w₀ = 100` below the dignity
floor `wFloor = 50`. -/
theorem permission_incompleteness_concrete_witness :
    (∀ i : Fin 3, (witnessChecklist i).permits (predatoryStrategy witnessChecklist 100 50) = true) ∧
    ¬ NeighborFloor 100 50 (predatoryStrategy witnessChecklist 100 50) ∧
    neighborWelfare 100 (predatoryStrategy witnessChecklist 100 50) ≤ 49 := by
  have h := ramban_permission_incompleteness_constructive witnessChecklist 100 50
  refine ⟨h.1, h.2.1, ?_⟩
  linarith [h.2.2.1]


/-! ### Section 1.3: Two-Component Provisional Civil Transition -/

/-- Two-component provisional civil transition state out of personal title:
- `titleConvertedToBoundedClaim`: whether perpetual personal title has been legally converted
  into a time-bounded contractual claim;
- `livelihoodFloor`: independent periodic livelihood capacity or endowment floor available
  after release. -/
structure CivilTransitionState where
  titleConvertedToBoundedClaim : Bool
  livelihoodFloor : ℚ
  deriving DecidableEq

/-- Periodic subsistence shortfall suffered when `livelihoodFloor` falls below minimum
subsistence need `S_min`. -/
def subsistenceDeficit (S_min : ℚ) (st : CivilTransitionState) : ℚ :=
  max 0 (S_min - st.livelihoodFloor)

/-- Economic re-subjugation: strictly positive periodic subsistence shortfall forcing ongoing
survival borrowing and economic dependency. -/
def EconomicResubjugation (S_min : ℚ) (st : CivilTransitionState) : Prop :=
  0 < subsistenceDeficit S_min st

/-- Independent non-dependent freedom: requires both legal conversion of personal title into
a bounded claim and an independent livelihood floor meeting or exceeding `S_min`. -/
def IndependentFreedom (S_min : ℚ) (st : CivilTransitionState) : Prop :=
  st.titleConvertedToBoundedClaim = true ∧ S_min ≤ st.livelihoodFloor

/-- Cumulative survival-borrowing debt accrued when a person with periodic subsistence
deficit `d` must borrow `d` each period at compound interest rate `r ≥ 0`. -/
def survivalDebt (r d : ℚ) : ℕ → ℚ
  | 0 => 0
  | t + 1 => (1 + r) * survivalDebt r d t + d

theorem survivalDebt_zero_deficit (r : ℚ) : ∀ t : ℕ, survivalDebt r 0 t = 0 := by
  intro t
  induction t with
  | zero => rfl
  | succ m ih =>
    change (1 + r) * survivalDebt r 0 m + 0 = 0
    rw [ih, mul_zero, add_zero]

theorem survivalDebt_nonneg (r d : ℚ) (hr : 0 ≤ r) (hd : 0 ≤ d) :
    ∀ t : ℕ, 0 ≤ survivalDebt r d t := by
  intro t
  induction t with
  | zero => exact le_rfl
  | succ m ih =>
    change 0 ≤ (1 + r) * survivalDebt r d m + d
    exact add_nonneg (mul_nonneg (by linarith) ih) hd

theorem survivalDebt_ge_linear (r d : ℚ) (hr : 0 ≤ r) (hd : 0 ≤ d) :
    ∀ t : ℕ, (t : ℚ) * d ≤ survivalDebt r d t := by
  intro t
  induction t with
  | zero =>
    change ((0 : ℕ) : ℚ) * d ≤ 0
    rw [Nat.cast_zero, zero_mul]
  | succ m ih =>
    have hnn : 0 ≤ survivalDebt r d m := survivalDebt_nonneg r d hr hd m
    have hrB : 0 ≤ r * survivalDebt r d m := mul_nonneg hr hnn
    have hexp : (1 + r) * survivalDebt r d m =
        survivalDebt r d m + r * survivalDebt r d m := by
      ring
    have hcast : ((m + 1 : ℕ) : ℚ) * d = (m : ℚ) * d + d := by
      push_cast
      ring
    change ((m + 1 : ℕ) : ℚ) * d ≤ (1 + r) * survivalDebt r d m + d
    linarith

theorem survivalDebt_strict_growth (r d : ℚ) (hr : 0 ≤ r) (hd : 0 < d) (t : ℕ) :
    survivalDebt r d t < survivalDebt r d (t + 1) := by
  have hnn : 0 ≤ survivalDebt r d t := survivalDebt_nonneg r d hr hd.le t
  have hrB : 0 ≤ r * survivalDebt r d t := mul_nonneg hr hnn
  have hexp : (1 + r) * survivalDebt r d t =
      survivalDebt r d t + r * survivalDebt r d t := by
    ring
  change survivalDebt r d t < (1 + r) * survivalDebt r d t + d
  linarith

theorem survivalDebt_unbounded (r d : ℚ) (hr : 0 ≤ r) (hd : 0 < d) (B : ℚ) :
    ∃ t : ℕ, B < survivalDebt r d t := by
  obtain ⟨t, ht⟩ := exists_nat_gt (B / d)
  have hmul : B < (t : ℚ) * d := (div_lt_iff₀ hd).mp ht
  exact ⟨t, lt_of_lt_of_le hmul (survivalDebt_ge_linear r d hr hd.le t)⟩

theorem economicResubjugation_iff_lt (S_min : ℚ) (st : CivilTransitionState) :
    EconomicResubjugation S_min st ↔ st.livelihoodFloor < S_min := by
  constructor
  · unfold EconomicResubjugation subsistenceDeficit
    intro h
    by_contra hge
    have hle : S_min - st.livelihoodFloor ≤ 0 := by linarith
    rw [max_eq_left hle] at h
    linarith
  · unfold EconomicResubjugation subsistenceDeficit
    intro h
    have hpos : 0 < S_min - st.livelihoodFloor := by linarith
    rw [max_eq_right hpos.le]
    exact hpos

theorem subsistenceDeficit_eq_zero_iff (S_min : ℚ) (st : CivilTransitionState) :
    subsistenceDeficit S_min st = 0 ↔ S_min ≤ st.livelihoodFloor := by
  constructor
  · unfold subsistenceDeficit
    intro h
    have hle : S_min - st.livelihoodFloor ≤ max 0 (S_min - st.livelihoodFloor) :=
      le_max_right 0 _
    linarith
  · unfold subsistenceDeficit
    intro h
    exact max_eq_left (by linarith)

/-- **Part I, Theorem 3 (`abolition_without_livelihood_floor_collapses_to_dependency`)**:
For any positive subsistence need `S_min > 0` and borrowing rate `r ≥ 0`:
1. Converting personal title alone while leaving `livelihoodFloor < S_min` fails
   `IndependentFreedom`, forces `EconomicResubjugation`, and drives survival-borrowing debt
   to strictly increase every period and diverge past every rational bound.
2. In particular, any release with zero or non-positive independent livelihood floor
   (`livelihoodFloor ≤ 0`) fails `IndependentFreedom` and triggers `EconomicResubjugation`.
3. Provisioning livelihood without legal title conversion (`titleConvertedToBoundedClaim = false`)
   likewise fails `IndependentFreedom`.
4. Pairing legal title conversion (`titleConvertedToBoundedClaim = true`) with an independent
   livelihood floor `S_min ≤ livelihoodFloor` achieves `IndependentFreedom`, eliminates
   `EconomicResubjugation`, zeroes `subsistenceDeficit`, and keeps survival debt identically
   zero across all periods. -/
theorem abolition_without_livelihood_floor_collapses_to_dependency
    (S_min r : ℚ) (hS_min : 0 < S_min) (hr : 0 ≤ r) :
    (∀ st : CivilTransitionState,
      st.titleConvertedToBoundedClaim = true → st.livelihoodFloor < S_min →
      ¬ IndependentFreedom S_min st ∧
      EconomicResubjugation S_min st ∧
      (∀ t : ℕ, survivalDebt r (subsistenceDeficit S_min st) t <
        survivalDebt r (subsistenceDeficit S_min st) (t + 1)) ∧
      (∀ B : ℚ, ∃ t : ℕ, B < survivalDebt r (subsistenceDeficit S_min st) t)) ∧
    (∀ st : CivilTransitionState,
      st.livelihoodFloor ≤ 0 →
      ¬ IndependentFreedom S_min st ∧ EconomicResubjugation S_min st) ∧
    (∀ st : CivilTransitionState,
      st.titleConvertedToBoundedClaim = false → ¬ IndependentFreedom S_min st) ∧
    (∀ st : CivilTransitionState,
      st.titleConvertedToBoundedClaim = true → S_min ≤ st.livelihoodFloor →
      IndependentFreedom S_min st ∧
      ¬ EconomicResubjugation S_min st ∧
      subsistenceDeficit S_min st = 0 ∧
      (∀ t : ℕ, survivalDebt r (subsistenceDeficit S_min st) t = 0)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro st _ hlt
    have hnotFree : ¬ IndependentFreedom S_min st := fun hfree => by linarith [hfree.2]
    have hresub : EconomicResubjugation S_min st :=
      (economicResubjugation_iff_lt S_min st).mpr hlt
    exact ⟨hnotFree, hresub,
      fun t => survivalDebt_strict_growth r (subsistenceDeficit S_min st) hr hresub t,
      fun B => survivalDebt_unbounded r (subsistenceDeficit S_min st) hr hresub B⟩
  · intro st hle
    have hlt : st.livelihoodFloor < S_min := by linarith
    exact ⟨fun hfree => by linarith [hfree.2],
      (economicResubjugation_iff_lt S_min st).mpr hlt⟩
  · intro st hfalse hfree
    have htrue := hfree.1
    rw [hfalse] at htrue
    cases htrue
  · intro st hconv hfloor
    have hdef0 : subsistenceDeficit S_min st = 0 :=
      (subsistenceDeficit_eq_zero_iff S_min st).mpr hfloor
    have hnotResub : ¬ EconomicResubjugation S_min st := by
      unfold EconomicResubjugation
      linarith
    refine ⟨⟨hconv, hfloor⟩, hnotResub, hdef0, ?_⟩
    intro t
    rw [hdef0]
    exact survivalDebt_zero_deficit r t

/-- Title-only transition witness with livelihood floor `6 < 10`. -/
def titleOnlyTransitionState : CivilTransitionState := ⟨true, 6⟩

/-- Livelihood-only witness without legal title conversion (`titleConvertedToBoundedClaim = false`). -/
def floorOnlyTransitionState : CivilTransitionState := ⟨false, 12⟩

/-- Paired two-component transition witness (`titleConvertedToBoundedClaim = true`, `livelihoodFloor = 12 ≥ 10`). -/
def pairedTransitionState : CivilTransitionState := ⟨true, 12⟩

/-- Concrete witness separating all three civil-transition regimes at `S_min = 10`, `r = 1/10`:
title-only release `titleOnlyTransitionState` collapses into dependency, livelihood without
conversion `floorOnlyTransitionState` fails freedom, and paired conversion
`pairedTransitionState` achieves non-dependent freedom with identically zero survival debt. -/
theorem provisional_civil_transition_witness :
    (¬ IndependentFreedom 10 titleOnlyTransitionState ∧
      EconomicResubjugation 10 titleOnlyTransitionState ∧
      subsistenceDeficit 10 titleOnlyTransitionState = 4) ∧
    (¬ IndependentFreedom 10 floorOnlyTransitionState ∧
      ¬ EconomicResubjugation 10 floorOnlyTransitionState) ∧
    (IndependentFreedom 10 pairedTransitionState ∧
      ¬ EconomicResubjugation 10 pairedTransitionState ∧
      ∀ t : ℕ, survivalDebt (1 / 10) (subsistenceDeficit 10 pairedTransitionState) t = 0) := by
  have hmain := abolition_without_livelihood_floor_collapses_to_dependency
    10 (1 / 10) (by norm_num) (by norm_num)
  have h1 := hmain.1 titleOnlyTransitionState rfl (by change (6 : ℚ) < 10; norm_num)
  have hdef1 : subsistenceDeficit 10 titleOnlyTransitionState = 4 := by
    change max (0 : ℚ) (10 - 6) = 4
    have hle : (0 : ℚ) ≤ 10 - 6 := by norm_num
    rw [max_eq_right hle]
    norm_num
  have h2_free : ¬ IndependentFreedom 10 floorOnlyTransitionState :=
    hmain.2.2.1 floorOnlyTransitionState rfl
  have h2_resub : ¬ EconomicResubjugation 10 floorOnlyTransitionState := by
    rw [economicResubjugation_iff_lt]
    change ¬ ((12 : ℚ) < 10)
    norm_num
  have h3 := hmain.2.2.2 pairedTransitionState rfl (by change (10 : ℚ) ≤ 12; norm_num)
  exact ⟨⟨h1.1, h1.2.1, hdef1⟩, ⟨h2_free, h2_resub⟩, ⟨h3.1, h3.2.1, h3.2.2.2⟩⟩


/-! ============================================================================
## Part II: Indivisible-Housing Transition Ordering and Anti-Coercive-Departure Law
============================================================================ -/

/-! ### Section 2.1: Simultaneous Infeasibility Without an Auxiliary Housing Unit -/

/-- Two innocent households holding competing valid claims over a single indivisible
dwelling: returning lawful titleholder `ownerA` and municipally placed displaced occupant
`occupantB`. -/
inductive Household
  | ownerA
  | occupantB
  deriving DecidableEq

/-- Single indivisible primary dwelling `H_0`. -/
inductive PrimaryDwelling
  | H_0
  deriving DecidableEq

/-- Expanded two-unit housing stock consisting of the primary dwelling `H_0` and a distinct
auxiliary unit `H_aux`. -/
inductive ExpandedDwelling
  | H_0
  | H_aux
  deriving DecidableEq

instance : Subsingleton PrimaryDwelling where
  allEq a b := by
    cases a
    cases b
    rfl

/-- General single-unit exclusive-habitation impossibility: on any indivisible dwelling type
(`Subsingleton Dwelling`), no exclusive occupancy assignment `occ : Dwelling → H` can house
two distinct households `A ≠ B` simultaneously. -/
theorem indivisible_dwelling_cannot_house_two_distinct {Dwelling H : Type*}
    [Subsingleton Dwelling] {A B : H} (hne : A ≠ B) (occ : Dwelling → H) :
    ¬ ((∃ d : Dwelling, occ d = A) ∧ (∃ d : Dwelling, occ d = B)) := by
  rintro ⟨⟨d₁, hd₁⟩, ⟨d₂, hd₂⟩⟩
  have hdeq : d₁ = d₂ := Subsingleton.elim d₁ d₂
  rw [hdeq] at hd₁
  exact hne (hd₁.symm.trans hd₂)

/-- **Part II, Theorem 1 (`two_innocent_claims_infeasible_without_auxiliary_unit`)**:
On a single indivisible dwelling `H_0`:
1. `ownerA` and `occupantB` are distinct innocent households;
2. Every single-unit occupancy map `occ : PrimaryDwelling → Household` obeys exclusive
   habitation (`occ .H_0 = .ownerA → occ .H_0 ≠ .occupantB`), cannot house both households
   simultaneously, and leaves at least one innocent household unhoused;
3. Introducing a distinct auxiliary unit `H_aux` (`ExpandedDwelling`) makes zero-homelessness
   exclusive habitation feasible via a bijective assignment placing `ownerA` in `H_0` and
   `occupantB` in `H_aux`. -/
theorem two_innocent_claims_infeasible_without_auxiliary_unit :
    Household.ownerA ≠ Household.occupantB ∧
    (∀ occ : PrimaryDwelling → Household,
      (occ .H_0 = .ownerA → occ .H_0 ≠ .occupantB) ∧
      ¬ ((∃ d : PrimaryDwelling, occ d = .ownerA) ∧
         (∃ d : PrimaryDwelling, occ d = .occupantB)) ∧
      (∃ h : Household, ∀ d : PrimaryDwelling, occ d ≠ h)) ∧
    (∃ occ : ExpandedDwelling → Household,
      Function.Bijective occ ∧ occ .H_0 = .ownerA ∧ occ .H_aux = .occupantB) := by
  have hne : Household.ownerA ≠ Household.occupantB := by decide
  refine ⟨hne, ?_, ?_⟩
  · intro occ
    refine ⟨?_, indivisible_dwelling_cannot_house_two_distinct hne occ, ?_⟩
    · intro hA hB
      exact hne (hA.symm.trans hB)
    · cases h0 : occ .H_0 with
      | ownerA =>
        refine ⟨.occupantB, ?_⟩
        intro d
        cases d
        rw [h0]
        exact hne
      | occupantB =>
        refine ⟨.ownerA, ?_⟩
        intro d
        cases d
        rw [h0]
        exact hne.symm
  · refine ⟨fun d => match d with | .H_0 => .ownerA | .H_aux => .occupantB, ?_, rfl, rfl⟩
    constructor
    · intro d₁ d₂ h
      cases d₁ <;> cases d₂ <;> first | rfl | cases h
    · intro h
      cases h with
      | ownerA => exact ⟨.H_0, rfl⟩
      | occupantB => exact ⟨.H_aux, rfl⟩


/-! ### Section 2.2: Housing Transition State Machine and Non-Derogable Ordering -/

/-- Auxiliary housing unit `H_aux` carrying an explicit habitability certification. -/
structure AuxiliaryUnit where
  habitable : Bool
  deriving DecidableEq

/-- Occupancy location of displaced innocent household `B` during the transition of `H_0`. -/
inductive OccupantLocation
  | inPrimaryH0
  | relocatedToAux
  | vacatedWithoutAux
  deriving DecidableEq

/-- State of the indivisible-housing transition machine governing returning titleholder `A`
and municipally placed displaced occupant `B`. -/
structure HousingTransitionState where
  occupantLoc : OccupantLocation
  auxUnit : Option AuxiliaryUnit
  utilitiesOn : Bool
  ceremonyOrHandoverStaged : Bool
  utilitiesConditionedOnExit : Bool
  releaseFormSigned : Bool
  compensationPaid : ℚ
  datedReview : Option ℕ

/-- Whether an auxiliary unit `H_aux` exists and is certified habitable. -/
def auxHabitable (st : HousingTransitionState) : Bool :=
  match st.auxUnit with
  | some u => u.habitable
  | none => false

/-- Whether occupant `B` has vacated the primary dwelling `H_0`. -/
def occupantVacatedH0 (st : HousingTransitionState) : Bool :=
  match st.occupantLoc with
  | .inPrimaryH0 => false
  | .relocatedToAux => true
  | .vacatedWithoutAux => true

theorem auxHabitable_eq_true_iff (st : HousingTransitionState) :
    auxHabitable st = true ↔
      ∃ u : AuxiliaryUnit, st.auxUnit = some u ∧ u.habitable = true := by
  rcases st with ⟨_, aux, _, _, _, _, _, _⟩
  cases aux with
  | none =>
    constructor
    · intro hf
      cases hf
    · rintro ⟨_, hu, _⟩
      cases hu
  | some u =>
    constructor
    · intro hu
      exact ⟨u, rfl, hu⟩
    · rintro ⟨u', hu', hhab⟩
      cases hu'
      exact hhab

theorem occupantVacatedH0_eq_false_of_inPrimary (st : HousingTransitionState)
    (h : st.occupantLoc = .inPrimaryH0) : occupantVacatedH0 st = false := by
  unfold occupantVacatedH0
  rw [h]

theorem occupantVacatedH0_eq_true_of_relocated (st : HousingTransitionState)
    (h : st.occupantLoc = .relocatedToAux) : occupantVacatedH0 st = true := by
  unfold occupantVacatedH0
  rw [h]

theorem occupantLoc_eq_relocated_of_vacated (st : HousingTransitionState)
    (hne : st.occupantLoc ≠ .vacatedWithoutAux) (hvac : occupantVacatedH0 st = true) :
    st.occupantLoc = .relocatedToAux := by
  rcases st with ⟨loc, _, _, _, _, _, _, _⟩
  cases loc with
  | inPrimaryH0 => cases hvac
  | relocatedToAux => rfl
  | vacatedWithoutAux => exact False.elim (hne rfl)

/-- Non-derogable shelter-floor invariant for housing transitions:
1. Occupant `B` is never vacated without an auxiliary unit (`occupantLoc ≠ .vacatedWithoutAux`);
2. Any departure of `B` from `H_0` requires a present, habitable auxiliary unit `H_aux`;
3. Essential utilities and water remain operational (`utilitiesOn = true`);
4. No transfer or handover ceremony may be staged before essential utilities are operational
   and a habitable auxiliary unit is ready. -/
def ShelterFloorPreserved (st : HousingTransitionState) : Prop :=
  st.occupantLoc ≠ .vacatedWithoutAux ∧
  (occupantVacatedH0 st = true → auxHabitable st = true) ∧
  st.utilitiesOn = true ∧
  (st.ceremonyOrHandoverStaged = true → st.utilitiesOn = true ∧ auxHabitable st = true)

/-- **Part II, Theorem 2 (`premature_eviction_or_ceremony_before_utilities_violates_shelter_floor`)**:
Non-derogable transition ordering:
1. Vacating `B` from `H_0` while `H_aux` is absent or uninhabitable (`auxHabitable st = false`,
   including `st.auxUnit = some ⟨false⟩` or `st.occupantLoc = .vacatedWithoutAux`) strictly
   violates `ShelterFloorPreserved`.
2. Staging transfer or handover ceremony while essential utilities/water are off
   (`st.ceremonyOrHandoverStaged = true ∧ st.utilitiesOn = false`, or any state with
   `st.utilitiesOn = false`) strictly violates `ShelterFloorPreserved`.
3. Conversely, every state preserving `ShelterFloorPreserved` enforces operational utilities,
   actual habitable `H_aux` upon departure (`occupantLoc = .relocatedToAux`), and operational
   utilities plus habitable `H_aux` before any staged handover. -/
theorem premature_eviction_or_ceremony_before_utilities_violates_shelter_floor
    (st : HousingTransitionState) :
    ((occupantVacatedH0 st = true ∧ auxHabitable st = false) → ¬ ShelterFloorPreserved st) ∧
    ((occupantVacatedH0 st = true ∧ st.auxUnit = some ⟨false⟩) → ¬ ShelterFloorPreserved st) ∧
    (st.occupantLoc = .vacatedWithoutAux → ¬ ShelterFloorPreserved st) ∧
    ((st.ceremonyOrHandoverStaged = true ∧ st.utilitiesOn = false) → ¬ ShelterFloorPreserved st) ∧
    (st.utilitiesOn = false → ¬ ShelterFloorPreserved st) ∧
    (ShelterFloorPreserved st →
      st.utilitiesOn = true ∧
      (occupantVacatedH0 st = true →
        st.occupantLoc = .relocatedToAux ∧
        ∃ u : AuxiliaryUnit, st.auxUnit = some u ∧ u.habitable = true) ∧
      (st.ceremonyOrHandoverStaged = true →
        st.utilitiesOn = true ∧
        ∃ u : AuxiliaryUnit, st.auxUnit = some u ∧ u.habitable = true)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨hvac, hnot⟩ hpres
    have hhab : auxHabitable st = true := hpres.2.1 hvac
    rw [hnot] at hhab
    cases hhab
  · rintro ⟨hvac, haux⟩ hpres
    have hhab : auxHabitable st = true := hpres.2.1 hvac
    unfold auxHabitable at hhab
    rw [haux] at hhab
    cases hhab
  · intro hloc hpres
    exact hpres.1 hloc
  · rintro ⟨_, hoff⟩ hpres
    have hon : st.utilitiesOn = true := hpres.2.2.1
    rw [hoff] at hon
    cases hon
  · intro hoff hpres
    have hon : st.utilitiesOn = true := hpres.2.2.1
    rw [hoff] at hon
    cases hon
  · intro hpres
    refine ⟨hpres.2.2.1, ?_, ?_⟩
    · intro hvac
      exact ⟨occupantLoc_eq_relocated_of_vacated st hpres.1 hvac,
        (auxHabitable_eq_true_iff st).mp (hpres.2.1 hvac)⟩
    · intro hstage
      have hpair := hpres.2.2.2 hstage
      exact ⟨hpair.1, (auxHabitable_eq_true_iff st).mp hpair.2⟩


/-! ### Section 2.3: Constructive Eviction, Unbounded Taking, and Ordered Transition Machine -/

/-- Non-coercive voluntary departure of occupant `B`:
requires signed release consent, absence of utility-withholding coercion, operational
essential utilities, and a certified habitable auxiliary unit `H_aux`. -/
def VoluntaryDeparture (st : HousingTransitionState) : Prop :=
  st.releaseFormSigned = true ∧
  st.utilitiesConditionedOnExit = false ∧
  st.utilitiesOn = true ∧
  auxHabitable st = true

/-- Constructive eviction / coercion: conditioning essential utility restoration on `B`'s
departure, or shutting off essential utilities during transition. -/
def ConstructiveCoercion (st : HousingTransitionState) : Prop :=
  st.utilitiesConditionedOnExit = true ∨ st.utilitiesOn = false

/-- Protection of returning titleholder `A`'s lawful property title:
either `B` has already vacated `H_0`, or any interim holdover is strictly bounded by both
a dated review (`datedReview.isSome = true`) and positive interim compensation
(`0 < compensationPaid`). -/
def OwnerTitleProtected (st : HousingTransitionState) : Prop :=
  occupantVacatedH0 st = true ∨ (st.datedReview.isSome = true ∧ 0 < st.compensationPaid)

/-- Uncompensated indefinite taking of titleholder `A`'s property: `B` remains in `H_0`
with no dated review (`datedReview = none`) and non-positive interim compensation. -/
def UncompensatedIndefiniteTaking (st : HousingTransitionState) : Prop :=
  st.occupantLoc = .inPrimaryH0 ∧ st.datedReview = none ∧ st.compensationPaid ≤ 0

/-- Joint two-sided lawful housing transition invariant protecting both innocent households:
- `B`'s shelter floor holds without constructive coercion;
- `A`'s property title is protected (recovered or bounded by dated review and interim
  compensation);
- Any departure of `B` from `H_0` satisfies genuine non-coercive `VoluntaryDeparture`. -/
def ValidHousingTransition (st : HousingTransitionState) : Prop :=
  ShelterFloorPreserved st ∧
  OwnerTitleProtected st ∧
  ¬ ConstructiveCoercion st ∧
  (occupantVacatedH0 st = true → VoluntaryDeparture st)

theorem utilitiesConditioned_eq_false_of_not_coercion (st : HousingTransitionState)
    (h : ¬ ConstructiveCoercion st) : st.utilitiesConditionedOnExit = false := by
  rcases st with ⟨_, _, _, _, cond, _, _, _⟩
  cases cond with
  | false => rfl
  | true => exact False.elim (h (Or.inl rfl))

theorem datedReview_exists_some_of_isSome (st : HousingTransitionState)
    (h : st.datedReview.isSome = true) : ∃ d : ℕ, st.datedReview = some d := by
  rcases st with ⟨_, _, _, _, _, _, _, rev⟩
  cases rev with
  | none => cases h
  | some d => exact ⟨d, rfl⟩

/-- **Part II, Theorem 3 (`utility_withholding_voids_voluntary_exit_and_unbounded_extension_is_taking`)**:
Two-sided lawful-transition boundary:
1. **Constructive coercion voids voluntary exit**: conditioning essential utility restoration
   on `B`'s departure (`st.utilitiesConditionedOnExit = true`) entails
   `ConstructiveCoercion st` and strictly voids `VoluntaryDeparture st` and
   `ValidHousingTransition st`, even when `B` signed a release form (`releaseFormSigned = true`).
2. **Unbounded uncompensated extension is a taking**: keeping `B` in `H_0` with
   `datedReview = none` and `compensationPaid = 0` entails `UncompensatedIndefiniteTaking st`
   and strictly violates `OwnerTitleProtected st` and `ValidHousingTransition st` (moreover,
   either `datedReview = none` alone or `compensationPaid ≤ 0` alone violates
   `OwnerTitleProtected st` while `B` remains in `H_0`).
3. **Two-sided structural necessity**:
   - Any valid interim state (`occupantLoc = .inPrimaryH0 ∧ ValidHousingTransition st`) must
     keep essential utilities unconditioned and operational while maintaining both a dated
     review (`∃ d : ℕ, st.datedReview = some d`) and positive interim compensation;
   - Any valid completed departure (`occupantVacatedH0 st = true ∧ ValidHousingTransition st`)
     must relocate `B` non-coercively into a habitable `H_aux` (`occupantLoc = .relocatedToAux`)
     while protecting `A`'s recovered title. -/
theorem utility_withholding_voids_voluntary_exit_and_unbounded_extension_is_taking
    (st : HousingTransitionState) :
    (st.utilitiesConditionedOnExit = true →
      ConstructiveCoercion st ∧ ¬ VoluntaryDeparture st ∧ ¬ ValidHousingTransition st) ∧
    ((st.occupantLoc = .inPrimaryH0 ∧ st.datedReview = none ∧ st.compensationPaid = 0) →
      UncompensatedIndefiniteTaking st ∧ ¬ OwnerTitleProtected st ∧ ¬ ValidHousingTransition st) ∧
    ((st.occupantLoc = .inPrimaryH0 ∧ (st.datedReview = none ∨ st.compensationPaid ≤ 0)) →
      ¬ OwnerTitleProtected st) ∧
    ((st.occupantLoc = .inPrimaryH0 ∧ ValidHousingTransition st) →
      st.utilitiesOn = true ∧ st.utilitiesConditionedOnExit = false ∧
      (∃ d : ℕ, st.datedReview = some d) ∧ 0 < st.compensationPaid) ∧
    ((occupantVacatedH0 st = true ∧ ValidHousingTransition st) →
      st.occupantLoc = .relocatedToAux ∧
      (∃ u : AuxiliaryUnit, st.auxUnit = some u ∧ u.habitable = true) ∧
      st.utilitiesOn = true ∧ st.utilitiesConditionedOnExit = false ∧
      VoluntaryDeparture st ∧ OwnerTitleProtected st) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro hcond
    have hcoerc : ConstructiveCoercion st := Or.inl hcond
    have hnotVol : ¬ VoluntaryDeparture st := by
      intro hvol
      have hfalse : st.utilitiesConditionedOnExit = false := hvol.2.1
      rw [hcond] at hfalse
      cases hfalse
    have hnotValid : ¬ ValidHousingTransition st := fun hv => hv.2.2.1 hcoerc
    exact ⟨hcoerc, hnotVol, hnotValid⟩
  · rintro ⟨hloc, hrev, hcomp⟩
    have htake : UncompensatedIndefiniteTaking st := ⟨hloc, hrev, by linarith⟩
    have hnotProt : ¬ OwnerTitleProtected st := by
      intro hprot
      rcases hprot with hvac | ⟨hdate, _⟩
      · rw [occupantVacatedH0_eq_false_of_inPrimary st hloc] at hvac
        cases hvac
      · rw [hrev] at hdate
        cases hdate
    have hnotValid : ¬ ValidHousingTransition st := fun hv => hnotProt hv.2.1
    exact ⟨htake, hnotProt, hnotValid⟩
  · rintro ⟨hloc, hfail⟩ hprot
    rcases hprot with hvac | ⟨hdate, hpos⟩
    · rw [occupantVacatedH0_eq_false_of_inPrimary st hloc] at hvac
      cases hvac
    · rcases hfail with hrev | hle
      · rw [hrev] at hdate
        cases hdate
      · linarith
  · rintro ⟨hloc, hvalid⟩
    have hon : st.utilitiesOn = true := hvalid.1.2.2.1
    have hnocond : st.utilitiesConditionedOnExit = false :=
      utilitiesConditioned_eq_false_of_not_coercion st hvalid.2.2.1
    rcases hvalid.2.1 with hvac | ⟨hdate, hpos⟩
    · rw [occupantVacatedH0_eq_false_of_inPrimary st hloc] at hvac
      cases hvac
    · exact ⟨hon, hnocond, datedReview_exists_some_of_isSome st hdate, hpos⟩
  · rintro ⟨hvac, hvalid⟩
    have hvol : VoluntaryDeparture st := hvalid.2.2.2 hvac
    have hloc : st.occupantLoc = .relocatedToAux :=
      occupantLoc_eq_relocated_of_vacated st hvalid.1.1 hvac
    have haux : ∃ u : AuxiliaryUnit, st.auxUnit = some u ∧ u.habitable = true :=
      (auxHabitable_eq_true_iff st).mp hvol.2.2.2
    exact ⟨hloc, haux, hvol.2.2.1, hvol.2.1, hvol, hvalid.2.1⟩

/-- Ordered lawful transition steps of the indivisible-housing state machine:
1. `provisionHabitableAux`: certifies a habitable auxiliary unit `H_aux` while utilities
   remain unconditioned and operational;
2. `relocateVoluntarily`: moves `B` into the certified habitable `H_aux` upon non-coerced
   consent;
3. `stageHandover`: stages formal handover to titleholder `A` only after operational
   utilities and habitable relocation of `B` are complete. -/
inductive LawfulHousingStep : HousingTransitionState → HousingTransitionState → Prop
  | provisionHabitableAux (st : HousingTransitionState)
      (hloc : st.occupantLoc = .inPrimaryH0)
      (hon : st.utilitiesOn = true)
      (hnocond : st.utilitiesConditionedOnExit = false) :
      LawfulHousingStep st { st with auxUnit := some ⟨true⟩ }
  | relocateVoluntarily (st : HousingTransitionState)
      (hloc : st.occupantLoc = .inPrimaryH0)
      (haux : auxHabitable st = true)
      (hon : st.utilitiesOn = true)
      (hnocond : st.utilitiesConditionedOnExit = false) :
      LawfulHousingStep st { st with occupantLoc := .relocatedToAux, releaseFormSigned := true }
  | stageHandover (st : HousingTransitionState)
      (hloc : st.occupantLoc = .relocatedToAux)
      (haux : auxHabitable st = true)
      (hon : st.utilitiesOn = true)
      (hnocond : st.utilitiesConditionedOnExit = false)
      (hsigned : st.releaseFormSigned = true) :
      LawfulHousingStep st { st with ceremonyOrHandoverStaged := true }

theorem not_constructiveCoercion_of_flags (st : HousingTransitionState)
    (hnocond : st.utilitiesConditionedOnExit = false) (hon : st.utilitiesOn = true) :
    ¬ ConstructiveCoercion st := by
  rintro (hc | ho)
  · rw [hnocond] at hc
    cases hc
  · rw [hon] at ho
    cases ho

/-- Every `LawfulHousingStep` preserves `ValidHousingTransition`. -/
theorem lawfulHousingStep_preserves_valid {s₁ s₂ : HousingTransitionState}
    (hvalid : ValidHousingTransition s₁) (hstep : LawfulHousingStep s₁ s₂) :
    ValidHousingTransition s₂ := by
  cases hstep with
  | provisionHabitableAux hloc hon hnocond =>
    have hvac_false : occupantVacatedH0 { s₁ with auxUnit := some ⟨true⟩ } = false :=
      occupantVacatedH0_eq_false_of_inPrimary { s₁ with auxUnit := some ⟨true⟩ } hloc
    have hprot : OwnerTitleProtected { s₁ with auxUnit := some ⟨true⟩ } := by
      rcases hvalid.2.1 with hvac | hrev
      · exact Or.inl hvac
      · exact Or.inr hrev
    have hnoc : ¬ ConstructiveCoercion { s₁ with auxUnit := some ⟨true⟩ } :=
      not_constructiveCoercion_of_flags { s₁ with auxUnit := some ⟨true⟩ } hnocond hon
    refine ⟨⟨hvalid.1.1, fun _ => rfl, hon, fun _ => ⟨hon, rfl⟩⟩, hprot, hnoc, ?_⟩
    intro hvac
    rw [hvac_false] at hvac
    cases hvac
  | relocateVoluntarily _ haux hon hnocond =>
    have hvol : VoluntaryDeparture
        { s₁ with occupantLoc := .relocatedToAux, releaseFormSigned := true } :=
      ⟨rfl, hnocond, hon, haux⟩
    have hnoc : ¬ ConstructiveCoercion
        { s₁ with occupantLoc := .relocatedToAux, releaseFormSigned := true } :=
      not_constructiveCoercion_of_flags
        { s₁ with occupantLoc := .relocatedToAux, releaseFormSigned := true } hnocond hon
    refine ⟨⟨fun h => (by cases h), fun _ => haux, hon, fun _ => ⟨hon, haux⟩⟩, Or.inl rfl, hnoc,
      fun _ => hvol⟩
  | stageHandover hloc haux hon hnocond hsigned =>
    have hvol : VoluntaryDeparture { s₁ with ceremonyOrHandoverStaged := true } :=
      ⟨hsigned, hnocond, hon, haux⟩
    have hnoc : ¬ ConstructiveCoercion { s₁ with ceremonyOrHandoverStaged := true } :=
      not_constructiveCoercion_of_flags { s₁ with ceremonyOrHandoverStaged := true } hnocond hon
    have hvac : occupantVacatedH0 { s₁ with ceremonyOrHandoverStaged := true } = true :=
      occupantVacatedH0_eq_true_of_relocated { s₁ with ceremonyOrHandoverStaged := true } hloc
    refine ⟨⟨hvalid.1.1, fun _ => haux, hon, fun _ => ⟨hon, haux⟩⟩, Or.inl hvac, hnoc,
      fun _ => hvol⟩

/-- Canonical initial interim state: `B` occupies `H_0` with operational unconditioned
utilities while `A` receives a dated 30-day review and positive interim compensation `500`. -/
def canonicalInitialState : HousingTransitionState where
  occupantLoc := .inPrimaryH0
  auxUnit := none
  utilitiesOn := true
  ceremonyOrHandoverStaged := false
  utilitiesConditionedOnExit := false
  releaseFormSigned := false
  compensationPaid := 500
  datedReview := some 30

/-- Stage 1: habitable auxiliary unit `H_aux` provisioned. -/
def canonicalAuxProvisionedState : HousingTransitionState :=
  { canonicalInitialState with auxUnit := some ⟨true⟩ }

/-- Stage 2: non-coercive voluntary relocation of `B` into habitable `H_aux`. -/
def canonicalRelocatedState : HousingTransitionState :=
  { canonicalAuxProvisionedState with
    occupantLoc := .relocatedToAux
    releaseFormSigned := true }

/-- Stage 3: completed handover of `H_0` to titleholder `A`. -/
def canonicalHandoverState : HousingTransitionState :=
  { canonicalRelocatedState with ceremonyOrHandoverStaged := true }

/-- Full non-vacuous four-stage lawful housing transition trajectory: every stage satisfies
`ValidHousingTransition` and connects by `LawfulHousingStep`, concluding with `B`
voluntarily housed in habitable `H_aux` and `A`'s title restored with handover staged. -/
theorem canonical_housing_transition_preserves_validity :
    ValidHousingTransition canonicalInitialState ∧
    LawfulHousingStep canonicalInitialState canonicalAuxProvisionedState ∧
    ValidHousingTransition canonicalAuxProvisionedState ∧
    LawfulHousingStep canonicalAuxProvisionedState canonicalRelocatedState ∧
    ValidHousingTransition canonicalRelocatedState ∧
    LawfulHousingStep canonicalRelocatedState canonicalHandoverState ∧
    ValidHousingTransition canonicalHandoverState ∧
    VoluntaryDeparture canonicalHandoverState ∧
    OwnerTitleProtected canonicalHandoverState ∧
    canonicalHandoverState.ceremonyOrHandoverStaged = true := by
  have hinit : ValidHousingTransition canonicalInitialState := by
    refine ⟨⟨fun h => (by cases h), fun h => (by cases h), rfl, fun h => (by cases h)⟩,
      Or.inr ⟨rfl, by change (0 : ℚ) < 500; norm_num⟩, ?_, fun h => (by cases h)⟩
    rintro (h | h) <;> cases h
  have hstep1 : LawfulHousingStep canonicalInitialState canonicalAuxProvisionedState :=
    LawfulHousingStep.provisionHabitableAux canonicalInitialState rfl rfl rfl
  have hs1 : ValidHousingTransition canonicalAuxProvisionedState :=
    lawfulHousingStep_preserves_valid hinit hstep1
  have hstep2 : LawfulHousingStep canonicalAuxProvisionedState canonicalRelocatedState :=
    LawfulHousingStep.relocateVoluntarily canonicalAuxProvisionedState rfl rfl rfl rfl
  have hs2 : ValidHousingTransition canonicalRelocatedState :=
    lawfulHousingStep_preserves_valid hs1 hstep2
  have hstep3 : LawfulHousingStep canonicalRelocatedState canonicalHandoverState :=
    LawfulHousingStep.stageHandover canonicalRelocatedState rfl rfl rfl rfl rfl
  have hs3 : ValidHousingTransition canonicalHandoverState :=
    lawfulHousingStep_preserves_valid hs2 hstep3
  exact ⟨hinit, hstep1, hs1, hstep2, hs2, hstep3, hs3, hs3.2.2.2 rfl, hs3.2.1, rfl⟩

/-- Countermodel 1: signed release with habitable `H_aux` and active utilities, yet
essential utility restoration is conditioned on departure (`utilitiesConditionedOnExit = true`). -/
def coercedReleaseWitness : HousingTransitionState :=
  { canonicalRelocatedState with utilitiesConditionedOnExit := true }

/-- Countermodel 2: operational unconditioned utilities during holdover, yet `datedReview = none`
and `compensationPaid = 0` (indefinite uncompensated taking of `A`'s title). -/
def unboundedTakingWitness : HousingTransitionState :=
  { canonicalInitialState with datedReview := none, compensationPaid := 0 }

/-- Countermodel 3: vacating `B` while `H_aux` is uninhabitable (`auxUnit = some ⟨false⟩`). -/
def prematureEvictionWitness : HousingTransitionState :=
  { canonicalRelocatedState with auxUnit := some ⟨false⟩ }

/-- Countermodel 4: staging handover ceremony while essential utilities are off. -/
def prematureCeremonyWitness : HousingTransitionState :=
  { canonicalHandoverState with utilitiesOn := false }

/-- Explicit boundary countermodels demonstrating mutual independence of every prerequisite:
1. `coercedReleaseWitness`: signed release (`releaseFormSigned = true`), operational utilities,
   and habitable `H_aux`, yet `utilitiesConditionedOnExit = true` voids `VoluntaryDeparture`
   and `ValidHousingTransition` despite preserving `ShelterFloorPreserved` and
   `OwnerTitleProtected`.
2. `unboundedTakingWitness`: operational unconditioned utilities preserve
   `ShelterFloorPreserved`, yet `datedReview = none` and `compensationPaid = 0` trigger
   `UncompensatedIndefiniteTaking` and refute `OwnerTitleProtected`.
3. `prematureEvictionWitness`: vacating `B` while `auxUnit = some ⟨false⟩` refutes
   `ShelterFloorPreserved`.
4. `prematureCeremonyWitness`: staging handover while `utilitiesOn = false` refutes
   `ShelterFloorPreserved`. -/
theorem housing_transition_boundary_countermodels :
    (coercedReleaseWitness.releaseFormSigned = true ∧
      ShelterFloorPreserved coercedReleaseWitness ∧
      OwnerTitleProtected coercedReleaseWitness ∧
      ConstructiveCoercion coercedReleaseWitness ∧
      ¬ VoluntaryDeparture coercedReleaseWitness ∧
      ¬ ValidHousingTransition coercedReleaseWitness) ∧
    (ShelterFloorPreserved unboundedTakingWitness ∧
      ¬ ConstructiveCoercion unboundedTakingWitness ∧
      UncompensatedIndefiniteTaking unboundedTakingWitness ∧
      ¬ OwnerTitleProtected unboundedTakingWitness ∧
      ¬ ValidHousingTransition unboundedTakingWitness) ∧
    (¬ ShelterFloorPreserved prematureEvictionWitness ∧
      ¬ ValidHousingTransition prematureEvictionWitness) ∧
    (¬ ShelterFloorPreserved prematureCeremonyWitness ∧
      ¬ ValidHousingTransition prematureCeremonyWitness) := by
  have hcoerc := (utility_withholding_voids_voluntary_exit_and_unbounded_extension_is_taking
    coercedReleaseWitness).1 rfl
  have htake := (utility_withholding_voids_voluntary_exit_and_unbounded_extension_is_taking
    unboundedTakingWitness).2.1 ⟨rfl, rfl, rfl⟩
  have hevict : ¬ ShelterFloorPreserved prematureEvictionWitness :=
    (premature_eviction_or_ceremony_before_utilities_violates_shelter_floor
      prematureEvictionWitness).2.1 ⟨rfl, rfl⟩
  have hcer : ¬ ShelterFloorPreserved prematureCeremonyWitness :=
    (premature_eviction_or_ceremony_before_utilities_violates_shelter_floor
      prematureCeremonyWitness).2.2.2.1 ⟨rfl, rfl⟩
  refine ⟨⟨rfl, ⟨fun h => (by cases h), fun _ => rfl, rfl, fun h => (by cases h)⟩, Or.inl rfl,
      hcoerc.1, hcoerc.2.1, hcoerc.2.2⟩,
    ⟨⟨fun h => (by cases h), fun h => (by cases h), rfl, fun h => (by cases h)⟩,
      (by rintro (h | h) <;> cases h), htake.1, htake.2.1, htake.2.2⟩,
    ⟨hevict, fun hv => hevict hv.1⟩,
    ⟨hcer, fun hv => hcer hv.1⟩⟩

end DDF.FrontierDiscovery.EndogenousCapacityMillstoneDebtAndHousingTransition
