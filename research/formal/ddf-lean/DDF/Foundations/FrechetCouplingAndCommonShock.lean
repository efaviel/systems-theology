import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Frechet-Hoeffding couplings, finite survival bounds, and common-shock mixtures

This standalone foundational module formalizes three dependence primitives over arbitrary
linearly ordered fields (covering both `ℚ` and `ℝ`), together with asymptotic limit
refinements over `ℝ`:

1. **Canonical 2x2 Frechet-Hoeffding coupling polytope and sharp ratio range**:
   exact lower and upper joint-probability envelopes `frechetLower` and `frechetUpper`,
   exact coupling width `frechetGap`, the four-cell table `JointTable2x2`, exact
   attainability across `[frechetLower p q, frechetUpper p q]`, and sharp closed-interval
   and half-ray characterizations of attainable joint-probability ratios across two
   independently specified couplings.
2. **Finite probability laws and `L`-event Boole-Frechet survival bounds**:
   a polymorphic finite probability law `FiniteLaw` with decidable event mass `eventProb`,
   bidirectional bridges with `JointTable2x2`, and exact Boole-Frechet union and
   all-avoidance survival bounds for any finite family `E : Fin L → Ω → Prop`.
3. **Common-shock convex mixtures and anchored decoupling**:
   exact algebraic, monotonicity, and floor laws for `commonShockMixture`,
   `correlatedFailureRisk`, and `anchoredCaptureRisk`, including the unanchored
   common-shock floor, Archimedean floor-breach under a single decoupled reviewer, and
   non-monotone unanimity likelihood ratios.
-/

namespace DDF.Foundations.FrechetCouplingAndCommonShock

open Filter Set
open scoped BigOperators Topology

/-! ## Section 1: Canonical 2x2 Frechet-Hoeffding Coupling Polytope and Sharp Ratio Range -/

/-- Lower Frechet-Hoeffding bound for the joint probability of two events with marginals `p` and `q`. -/
def frechetLower {K : Type*} [Ring K] [LinearOrder K] (p q : K) : K :=
  max 0 (p + q - 1)

/-- Upper Frechet-Hoeffding bound for the joint probability of two events with marginals `p` and `q`. -/
def frechetUpper {K : Type*} [LinearOrder K] (p q : K) : K :=
  min p q

/-- Width of the Frechet-Hoeffding coupling interval for marginals `p` and `q`. -/
def frechetGap {K : Type*} [Ring K] [LinearOrder K] (p q : K) : K :=
  frechetUpper p q - frechetLower p q

theorem frechetLower_nonneg {K : Type*} [Ring K] [LinearOrder K] (p q : K) :
    0 ≤ frechetLower p q :=
  le_max_left 0 (p + q - 1)

theorem frechetUpper_nonneg {K : Type*} [Ring K] [LinearOrder K] {p q : K}
    (hp0 : 0 ≤ p) (hq0 : 0 ≤ q) :
    0 ≤ frechetUpper p q :=
  le_min hp0 hq0

theorem frechetLower_le_frechetUpper {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {p q : K}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    frechetLower p q ≤ frechetUpper p q := by
  unfold frechetLower frechetUpper
  exact max_le (le_min hp0 hq0) (le_min (by linarith) (by linarith))

/-- Closed-form identity for the Frechet-Hoeffding coupling width:
`frechetUpper p q - frechetLower p q = min (min p q) (min (1 - p) (1 - q))`. -/
theorem frechetGap_eq {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (p q : K) :
    frechetGap p q = min (min p q) (min (1 - p) (1 - q)) := by
  unfold frechetGap frechetUpper frechetLower
  rcases le_total p q with hpq | hqp <;>
    rcases le_total 0 (p + q - 1) with hsum | hsum
  · rw [min_eq_left hpq, max_eq_right hsum,
      min_eq_right (show 1 - q ≤ 1 - p by linarith),
      min_eq_right (show 1 - q ≤ p by linarith)]
    ring
  · rw [min_eq_left hpq, max_eq_left hsum,
      min_eq_right (show 1 - q ≤ 1 - p by linarith),
      min_eq_left (show p ≤ 1 - q by linarith)]
    ring
  · rw [min_eq_right hqp, max_eq_right hsum,
      min_eq_left (show 1 - p ≤ 1 - q by linarith),
      min_eq_right (show 1 - p ≤ q by linarith)]
    ring
  · rw [min_eq_right hqp, max_eq_left hsum,
      min_eq_left (show 1 - p ≤ 1 - q by linarith),
      min_eq_left (show q ≤ 1 - p by linarith)]
    ring

theorem frechetGap_nonneg {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {p q : K} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    0 ≤ frechetGap p q :=
  sub_nonneg.mpr (frechetLower_le_frechetUpper hp0 hp1 hq0 hq1)

theorem frechetLower_diag {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {p : K} (hp : 1 ≤ 2 * p) :
    frechetLower p p = 2 * p - 1 := by
  unfold frechetLower
  rw [max_eq_right (by linarith : 0 ≤ p + p - 1)]
  ring

theorem frechetUpper_diag {K : Type*} [LinearOrder K] (p : K) :
    frechetUpper p p = p :=
  min_self p

theorem frechetGap_diag {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {p : K} (hp : 1 ≤ 2 * p) :
    frechetGap p p = 1 - p := by
  unfold frechetGap
  rw [frechetUpper_diag, frechetLower_diag hp]
  ring

/-- A valid 2x2 joint probability table over a linearly ordered field `K`.
The four cells record joint binary outcomes `(1, 1)`, `(1, 0)`, `(0, 1)`, and `(0, 0)`. -/
structure JointTable2x2 (K : Type*) [Field K] [LinearOrder K] [IsStrictOrderedRing K] where
  p11 : K
  p10 : K
  p01 : K
  p00 : K
  p11_nonneg : 0 ≤ p11
  p10_nonneg : 0 ≤ p10
  p01_nonneg : 0 ≤ p01
  p00_nonneg : 0 ≤ p00
  sum_one : p11 + p10 + p01 + p00 = 1

namespace JointTable2x2

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- First marginal probability `p11 + p10`. -/
def marg1 (T : JointTable2x2 K) : K := T.p11 + T.p10

/-- Second marginal probability `p11 + p01`. -/
def marg2 (T : JointTable2x2 K) : K := T.p11 + T.p01

theorem marg1_nonneg (T : JointTable2x2 K) : 0 ≤ T.marg1 :=
  add_nonneg T.p11_nonneg T.p10_nonneg

theorem marg2_nonneg (T : JointTable2x2 K) : 0 ≤ T.marg2 :=
  add_nonneg T.p11_nonneg T.p01_nonneg

theorem marg1_le_one (T : JointTable2x2 K) : T.marg1 ≤ 1 := by
  unfold marg1
  linarith [T.sum_one, T.p01_nonneg, T.p00_nonneg]

theorem marg2_le_one (T : JointTable2x2 K) : T.marg2 ≤ 1 := by
  unfold marg2
  linarith [T.sum_one, T.p10_nonneg, T.p00_nonneg]

theorem p11_le_one (T : JointTable2x2 K) : T.p11 ≤ 1 := by
  linarith [T.sum_one, T.p10_nonneg, T.p01_nonneg, T.p00_nonneg]

/-- Every valid 2x2 joint table satisfies the Frechet-Hoeffding bounds for its marginals. -/
theorem bounds (T : JointTable2x2 K) :
    frechetLower T.marg1 T.marg2 ≤ T.p11 ∧ T.p11 ≤ frechetUpper T.marg1 T.marg2 := by
  unfold frechetLower frechetUpper marg1 marg2
  refine ⟨max_le T.p11_nonneg ?_, le_min ?_ ?_⟩
  · linarith [T.sum_one, T.p00_nonneg]
  · linarith [T.p10_nonneg]
  · linarith [T.p01_nonneg]

/-- The joint cell attains the additive lower bound `marg1 + marg2 - 1` if and only if
the double-zero cell `p00` vanishes. -/
theorem p11_eq_lower_iff_p00_zero (T : JointTable2x2 K) :
    T.p11 = T.marg1 + T.marg2 - 1 ↔ T.p00 = 0 := by
  unfold marg1 marg2
  constructor <;> intro h <;> linarith [T.sum_one]

/-- Explicit 2x2 joint table attaining arbitrary marginals `p, q` and any target joint
probability `t` inside `[frechetLower p q, frechetUpper p q]`. -/
def ofJoint (p q t : K)
    (hlo : frechetLower p q ≤ t) (hhi : t ≤ frechetUpper p q) : JointTable2x2 K where
  p11 := t
  p10 := p - t
  p01 := q - t
  p00 := 1 - p - q + t
  p11_nonneg := (le_max_left 0 (p + q - 1)).trans hlo
  p10_nonneg := sub_nonneg.mpr (hhi.trans (min_le_left p q))
  p01_nonneg := sub_nonneg.mpr (hhi.trans (min_le_right p q))
  p00_nonneg := by
    have h : p + q - 1 ≤ t := (le_max_right 0 (p + q - 1)).trans hlo
    linarith
  sum_one := by ring

@[simp]
theorem ofJoint_p11 (p q t : K)
    (hlo : frechetLower p q ≤ t) (hhi : t ≤ frechetUpper p q) :
    (ofJoint p q t hlo hhi).p11 = t := rfl

@[simp]
theorem ofJoint_marg1 (p q t : K)
    (hlo : frechetLower p q ≤ t) (hhi : t ≤ frechetUpper p q) :
    (ofJoint p q t hlo hhi).marg1 = p := by
  unfold marg1 ofJoint
  ring

@[simp]
theorem ofJoint_marg2 (p q t : K)
    (hlo : frechetLower p q ≤ t) (hhi : t ≤ frechetUpper p q) :
    (ofJoint p q t hlo hhi).marg2 = q := by
  unfold marg2 ofJoint
  ring

/-- Countermonotone extremal coupling attaining `frechetLower p q`. -/
def lowerTable {p q : K} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    JointTable2x2 K :=
  ofJoint p q (frechetLower p q) le_rfl (frechetLower_le_frechetUpper hp0 hp1 hq0 hq1)

/-- Comonotone extremal coupling attaining `frechetUpper p q`. -/
def upperTable {p q : K} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    JointTable2x2 K :=
  ofJoint p q (frechetUpper p q) (frechetLower_le_frechetUpper hp0 hp1 hq0 hq1) le_rfl

@[simp]
theorem lowerTable_p11 {p q : K} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    (lowerTable hp0 hp1 hq0 hq1).p11 = frechetLower p q := rfl

@[simp]
theorem lowerTable_marg1 {p q : K} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    (lowerTable hp0 hp1 hq0 hq1).marg1 = p :=
  ofJoint_marg1 p q (frechetLower p q) le_rfl (frechetLower_le_frechetUpper hp0 hp1 hq0 hq1)

@[simp]
theorem lowerTable_marg2 {p q : K} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    (lowerTable hp0 hp1 hq0 hq1).marg2 = q :=
  ofJoint_marg2 p q (frechetLower p q) le_rfl (frechetLower_le_frechetUpper hp0 hp1 hq0 hq1)

@[simp]
theorem upperTable_p11 {p q : K} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    (upperTable hp0 hp1 hq0 hq1).p11 = frechetUpper p q := rfl

@[simp]
theorem upperTable_marg1 {p q : K} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    (upperTable hp0 hp1 hq0 hq1).marg1 = p :=
  ofJoint_marg1 p q (frechetUpper p q) (frechetLower_le_frechetUpper hp0 hp1 hq0 hq1) le_rfl

@[simp]
theorem upperTable_marg2 {p q : K} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    (upperTable hp0 hp1 hq0 hq1).marg2 = q :=
  ofJoint_marg2 p q (frechetUpper p q) (frechetLower_le_frechetUpper hp0 hp1 hq0 hq1) le_rfl

end JointTable2x2

/-- Exact attainability characterization for 2x2 couplings: a joint probability `t` is
realized by some valid 2x2 table with marginals `(p, q)` if and only if `t` lies in the
closed Frechet-Hoeffding interval `[frechetLower p q, frechetUpper p q]`. -/
theorem joint_probability_attainable_iff {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (p q t : K) :
    (∃ T : JointTable2x2 K, T.marg1 = p ∧ T.marg2 = q ∧ T.p11 = t) ↔
      frechetLower p q ≤ t ∧ t ≤ frechetUpper p q := by
  constructor
  · rintro ⟨T, h1, h2, h11⟩
    rw [← h1, ← h2, ← h11]
    exact T.bounds
  · rintro ⟨hlo, hhi⟩
    exact ⟨JointTable2x2.ofJoint p q t hlo hhi,
      JointTable2x2.ofJoint_marg1 p q t hlo hhi,
      JointTable2x2.ofJoint_marg2 p q t hlo hhi,
      rfl⟩

/-- A finite ratio `r` is attainable across two independently coupled 2x2 tables with
marginals `(pC, qC)` (numerator) and `(pI, qI)` (denominator) if there exist valid tables
realizing those marginals with `0 < TI.p11` and `TC.p11 / TI.p11 = r`. -/
def AttainableCouplingRatio {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (pC qC pI qI r : K) : Prop :=
  ∃ (TC TI : JointTable2x2 K),
    TC.marg1 = pC ∧ TC.marg2 = qC ∧
    TI.marg1 = pI ∧ TI.marg2 = qI ∧
    0 < TI.p11 ∧ TC.p11 / TI.p11 = r

/-- Exact algebraic characterization of all attainable joint-probability ratios across two
independently specified 2x2 Frechet-Hoeffding polytopes. -/
theorem attainableCouplingRatio_iff {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {pC qC pI qI : K}
    (hpC0 : 0 ≤ pC) (hpC1 : pC ≤ 1) (hqC0 : 0 ≤ qC) (hqC1 : qC ≤ 1)
    (hpI0 : 0 ≤ pI) (hpI1 : pI ≤ 1) (hqI0 : 0 ≤ qI) (hqI1 : qI ≤ 1) (r : K) :
    AttainableCouplingRatio pC qC pI qI r ↔
      0 ≤ r ∧
      0 < frechetUpper pI qI ∧
      (r = 0 ∨ 0 < frechetUpper pC qC) ∧
      frechetLower pC qC ≤ r * frechetUpper pI qI ∧
      r * frechetLower pI qI ≤ frechetUpper pC qC := by
  constructor
  · rintro ⟨TC, TI, hmC1, hmC2, hmI1, hmI2, hTIpos, hratio⟩
    have hCbounds : frechetLower pC qC ≤ TC.p11 ∧ TC.p11 ≤ frechetUpper pC qC := by
      rw [← hmC1, ← hmC2]
      exact TC.bounds
    have hIbounds : frechetLower pI qI ≤ TI.p11 ∧ TI.p11 ≤ frechetUpper pI qI := by
      rw [← hmI1, ← hmI2]
      exact TI.bounds
    have hr : 0 ≤ r := by
      rw [← hratio]
      exact div_nonneg TC.p11_nonneg hTIpos.le
    have hmass : r * TI.p11 = TC.p11 := ((div_eq_iff hTIpos.ne').mp hratio).symm
    refine ⟨hr, hTIpos.trans_le hIbounds.2, ?_, ?_, ?_⟩
    · rcases eq_or_lt_of_le hr with h | h
      · exact Or.inl h.symm
      · refine Or.inr ?_
        have hpos : 0 < TC.p11 := by
          rw [← hmass]
          exact mul_pos h hTIpos
        exact hpos.trans_le hCbounds.2
    · exact hCbounds.1.trans (by rw [← hmass]; exact mul_le_mul_of_nonneg_left hIbounds.2 hr)
    · exact (mul_le_mul_of_nonneg_left hIbounds.1 hr).trans (by rw [hmass]; exact hCbounds.2)
  · rintro ⟨hr, hUI, hUC, hlo, hhi⟩
    by_cases hfit : r * frechetUpper pI qI ≤ frechetUpper pC qC
    · refine ⟨JointTable2x2.ofJoint pC qC (r * frechetUpper pI qI) hlo hfit,
        JointTable2x2.upperTable hpI0 hpI1 hqI0 hqI1,
        JointTable2x2.ofJoint_marg1 pC qC (r * frechetUpper pI qI) hlo hfit,
        JointTable2x2.ofJoint_marg2 pC qC (r * frechetUpper pI qI) hlo hfit,
        JointTable2x2.upperTable_marg1 hpI0 hpI1 hqI0 hqI1,
        JointTable2x2.upperTable_marg2 hpI0 hpI1 hqI0 hqI1,
        hUI, ?_⟩
      change (r * frechetUpper pI qI) / frechetUpper pI qI = r
      exact mul_div_cancel_right₀ r hUI.ne'
    · have hcross : frechetUpper pC qC < r * frechetUpper pI qI := lt_of_not_ge hfit
      have hUC0 : 0 ≤ frechetUpper pC qC := frechetUpper_nonneg hpC0 hqC0
      have hrpos : 0 < r := lt_of_le_of_ne hr fun h => by
        rw [← h, zero_mul] at hcross
        exact (not_lt_of_ge hUC0) hcross
      have hUCpos : 0 < frechetUpper pC qC := hUC.resolve_left hrpos.ne'
      have hyL : frechetLower pI qI ≤ frechetUpper pC qC / r := by
        rw [le_div_iff₀ hrpos, mul_comm]
        exact hhi
      have hyU : frechetUpper pC qC / r ≤ frechetUpper pI qI := by
        rw [div_le_iff₀ hrpos, mul_comm]
        exact hcross.le
      refine ⟨JointTable2x2.upperTable hpC0 hpC1 hqC0 hqC1,
        JointTable2x2.ofJoint pI qI (frechetUpper pC qC / r) hyL hyU,
        JointTable2x2.upperTable_marg1 hpC0 hpC1 hqC0 hqC1,
        JointTable2x2.upperTable_marg2 hpC0 hpC1 hqC0 hqC1,
        JointTable2x2.ofJoint_marg1 pI qI (frechetUpper pC qC / r) hyL hyU,
        JointTable2x2.ofJoint_marg2 pI qI (frechetUpper pC qC / r) hyL hyU,
        div_pos hUCpos hrpos, ?_⟩
      change frechetUpper pC qC / (frechetUpper pC qC / r) = r
      exact div_div_cancel₀ hUCpos.ne'

/-- Sharp closed-interval characterization of attainable coupling ratios when the
denominator Frechet lower bound is strictly positive: attainable values of
`TC.p11 / TI.p11` are precisely `[frechetLower pC qC / frechetUpper pI qI,
frechetUpper pC qC / frechetLower pI qI]`. -/
theorem sharp_frechet_ratio_interval {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {pC qC pI qI : K}
    (hpC0 : 0 ≤ pC) (hpC1 : pC ≤ 1) (hqC0 : 0 ≤ qC) (hqC1 : qC ≤ 1)
    (hpI0 : 0 ≤ pI) (hpI1 : pI ≤ 1) (hqI0 : 0 ≤ qI) (hqI1 : qI ≤ 1)
    (hLI : 0 < frechetLower pI qI) (r : K) :
    AttainableCouplingRatio pC qC pI qI r ↔
      frechetLower pC qC / frechetUpper pI qI ≤ r ∧
      r ≤ frechetUpper pC qC / frechetLower pI qI := by
  have hUI : 0 < frechetUpper pI qI :=
    hLI.trans_le (frechetLower_le_frechetUpper hpI0 hpI1 hqI0 hqI1)
  rw [attainableCouplingRatio_iff hpC0 hpC1 hqC0 hqC1 hpI0 hpI1 hqI0 hqI1 r]
  constructor
  · rintro ⟨_, _, _, hlo, hhi⟩
    exact ⟨(div_le_iff₀ hUI).mpr hlo, (le_div_iff₀ hLI).mpr hhi⟩
  · rintro ⟨hlo, hhi⟩
    have hr : 0 ≤ r := (div_nonneg (frechetLower_nonneg pC qC) hUI.le).trans hlo
    have hmulLo : frechetLower pC qC ≤ r * frechetUpper pI qI := (div_le_iff₀ hUI).mp hlo
    have hmulHi : r * frechetLower pI qI ≤ frechetUpper pC qC := (le_div_iff₀ hLI).mp hhi
    refine ⟨hr, hUI, ?_, hmulLo, hmulHi⟩
    rcases eq_or_lt_of_le hr with h | h
    · exact Or.inl h.symm
    · exact Or.inr ((mul_pos h hLI).trans_le hmulHi)

/-- Shared-copula Frechet ratio ceiling: when numerator and denominator events are evaluated on
ONE shared 2x2 joint table `T` (so `T.p11 ≤ frechetUpper T.marg1 T.marg2 = min T.marg1 T.marg2`),
the ratio `T.p11 / frechetUpper p q` (and hence both conditional ratios `T.p11 / T.marg1` and
`T.p11 / T.marg2`) is at most `1`, with exact attainable range
`[frechetLower p q / frechetUpper p q, 1] ⊆ [0, 1]` and sharp ceiling `1` attained by
`JointTable2x2.upperTable`. In contrast, `sharp_frechet_ratio_interval` allows two independent
tables `TC` and `TI` whose ratio can strictly exceed `1`. -/
theorem shared_copula_frechet_ratio_le_one {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {p q : K}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hU : 0 < frechetUpper p q) :
    (∀ T : JointTable2x2 K, T.marg1 = p → T.marg2 = q →
      0 ≤ T.p11 / frechetUpper p q ∧
      T.p11 / frechetUpper p q ≤ 1 ∧
      T.p11 / T.marg1 ≤ 1 ∧
      T.p11 / T.marg2 ≤ 1) ∧
    (∃ T : JointTable2x2 K, T.marg1 = p ∧ T.marg2 = q ∧
      T.p11 / frechetUpper p q = 1) ∧
    (∀ r : K,
      (∃ T : JointTable2x2 K, T.marg1 = p ∧ T.marg2 = q ∧
        T.p11 / frechetUpper p q = r) ↔
        frechetLower p q / frechetUpper p q ≤ r ∧ r ≤ 1) := by
  refine ⟨?_, ?_, ?_⟩
  · intro T h1 h2
    have hbounds : frechetLower p q ≤ T.p11 ∧ T.p11 ≤ frechetUpper p q := by
      rw [← h1, ← h2]
      exact T.bounds
    have hpPos : 0 < T.marg1 := by
      rw [h1]
      exact hU.trans_le (min_le_left p q)
    have hqPos : 0 < T.marg2 := by
      rw [h2]
      exact hU.trans_le (min_le_right p q)
    refine ⟨div_nonneg T.p11_nonneg hU.le, (div_le_one hU).mpr hbounds.2,
      (div_le_one hpPos).mpr (T.bounds.2.trans (min_le_left _ _)),
      (div_le_one hqPos).mpr (T.bounds.2.trans (min_le_right _ _))⟩
  · refine ⟨JointTable2x2.upperTable hp0 hp1 hq0 hq1,
      JointTable2x2.upperTable_marg1 hp0 hp1 hq0 hq1,
      JointTable2x2.upperTable_marg2 hp0 hp1 hq0 hq1, ?_⟩
    change frechetUpper p q / frechetUpper p q = 1
    exact div_self hU.ne'
  · intro r
    constructor
    · rintro ⟨T, h1, h2, rfl⟩
      have hbounds : frechetLower p q ≤ T.p11 ∧ T.p11 ≤ frechetUpper p q := by
        rw [← h1, ← h2]
        exact T.bounds
      exact ⟨div_le_div_of_nonneg_right hbounds.1 hU.le, (div_le_one hU).mpr hbounds.2⟩
    · rintro ⟨hlo, hhi⟩
      have hlo' : frechetLower p q ≤ r * frechetUpper p q := (div_le_iff₀ hU).mp hlo
      have hhi' : r * frechetUpper p q ≤ frechetUpper p q := by
        have := mul_le_mul_of_nonneg_right hhi hU.le
        simpa only [one_mul] using this
      refine ⟨JointTable2x2.ofJoint p q (r * frechetUpper p q) hlo' hhi',
        JointTable2x2.ofJoint_marg1 p q (r * frechetUpper p q) hlo' hhi',
        JointTable2x2.ofJoint_marg2 p q (r * frechetUpper p q) hlo' hhi', ?_⟩
      change (r * frechetUpper p q) / frechetUpper p q = r
      exact mul_div_cancel_right₀ r hU.ne'

/-- Explicit contrast between the two-independent-tables ratio interval `[0, 2]` and the
single-shared-copula ratio interval `[0, 1]`:
1. Across two independently chosen 2x2 tables with numerator marginals `(1/2, 1/2)` and
   denominator marginals `(3/4, 1/2)`, the sharp attainable ratio interval is `[0, 2]`.
2. On ONE shared 2x2 table with marginals `(1/2, 1/2)`, the sharp attainable joint-to-upper
   ratio interval is `[0, 1]`, attaining `1` and never exceeding `1`. -/
theorem independent_table_ratio_Icc_zero_two_vs_shared_copula_Icc_zero_one
    {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] :
    (∀ r : K, AttainableCouplingRatio (1 / 2) (1 / 2) (3 / 4) (1 / 2) r ↔ 0 ≤ r ∧ r ≤ 2) ∧
    (∀ r : K,
      (∃ T : JointTable2x2 K, T.marg1 = 1 / 2 ∧ T.marg2 = 1 / 2 ∧
        T.p11 / frechetUpper (1 / 2) (1 / 2) = r) ↔ 0 ≤ r ∧ r ≤ 1) := by
  have hLC : frechetLower (1 / 2 : K) (1 / 2) = 0 := by
    unfold frechetLower
    exact max_eq_left (by linarith)
  have hUC : frechetUpper (1 / 2 : K) (1 / 2) = 1 / 2 := min_self (1 / 2 : K)
  have hLI : frechetLower (3 / 4 : K) (1 / 2) = 1 / 4 := by
    unfold frechetLower
    rw [max_eq_right (by linarith)]
    ring
  have hUI : frechetUpper (3 / 4 : K) (1 / 2) = 1 / 2 := by
    unfold frechetUpper
    exact min_eq_right (by linarith)
  have hLIpos : (0 : K) < frechetLower (3 / 4 : K) (1 / 2) := by
    rw [hLI]
    linarith
  have hUCpos : (0 : K) < frechetUpper (1 / 2 : K) (1 / 2) := by
    rw [hUC]
    linarith
  constructor
  · intro r
    rw [sharp_frechet_ratio_interval (by linarith) (by linarith) (by linarith) (by linarith)
      (by linarith) (by linarith) (by linarith) (by linarith) hLIpos r]
    rw [hLC, hUC, hLI, hUI, zero_div]
    have htwo : (1 / 2 : K) / (1 / 4 : K) = 2 := by
      rw [div_eq_iff (by linarith : (1 / 4 : K) ≠ 0)]
      ring
    rw [htwo]
  · intro r
    have hshared := (shared_copula_frechet_ratio_le_one
      (p := (1 / 2 : K)) (q := (1 / 2 : K))
      (by linarith) (by linarith) (by linarith) (by linarith) hUCpos).2.2 r
    rw [hLC, zero_div] at hshared
    exact hshared

/-- Set-equality form of `sharp_frechet_ratio_interval`. -/
theorem sharp_frechet_ratio_set_Icc {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {pC qC pI qI : K}
    (hpC0 : 0 ≤ pC) (hpC1 : pC ≤ 1) (hqC0 : 0 ≤ qC) (hqC1 : qC ≤ 1)
    (hpI0 : 0 ≤ pI) (hpI1 : pI ≤ 1) (hqI0 : 0 ≤ qI) (hqI1 : qI ≤ 1)
    (hLI : 0 < frechetLower pI qI) :
    {r : K | AttainableCouplingRatio pC qC pI qI r} =
      Set.Icc (frechetLower pC qC / frechetUpper pI qI)
        (frechetUpper pC qC / frechetLower pI qI) := by
  ext r
  exact sharp_frechet_ratio_interval hpC0 hpC1 hqC0 hqC1 hpI0 hpI1 hqI0 hqI1 hLI r

/-- Sharp half-ray characterization of attainable coupling ratios when the denominator
Frechet lower bound vanishes while both upper bounds are strictly positive: attainable
finite values of `TC.p11 / TI.p11` are precisely `[frechetLower pC qC / frechetUpper pI qI, ∞)`. -/
theorem sharp_frechet_ratio_ray {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {pC qC pI qI : K}
    (hpC0 : 0 ≤ pC) (hpC1 : pC ≤ 1) (hqC0 : 0 ≤ qC) (hqC1 : qC ≤ 1)
    (hpI0 : 0 ≤ pI) (hpI1 : pI ≤ 1) (hqI0 : 0 ≤ qI) (hqI1 : qI ≤ 1)
    (hLI : frechetLower pI qI = 0)
    (hUI : 0 < frechetUpper pI qI) (hUC : 0 < frechetUpper pC qC) (r : K) :
    AttainableCouplingRatio pC qC pI qI r ↔
      frechetLower pC qC / frechetUpper pI qI ≤ r := by
  rw [attainableCouplingRatio_iff hpC0 hpC1 hqC0 hqC1 hpI0 hpI1 hqI0 hqI1 r]
  constructor
  · rintro ⟨_, _, _, hlo, _⟩
    exact (div_le_iff₀ hUI).mpr hlo
  · intro hlo
    refine ⟨(div_nonneg (frechetLower_nonneg pC qC) hUI.le).trans hlo,
      hUI, Or.inr hUC, (div_le_iff₀ hUI).mp hlo, ?_⟩
    rw [hLI, mul_zero]
    exact hUC.le

/-- Set-equality form of `sharp_frechet_ratio_ray`. -/
theorem sharp_frechet_ratio_set_Ici {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {pC qC pI qI : K}
    (hpC0 : 0 ≤ pC) (hpC1 : pC ≤ 1) (hqC0 : 0 ≤ qC) (hqC1 : qC ≤ 1)
    (hpI0 : 0 ≤ pI) (hpI1 : pI ≤ 1) (hqI0 : 0 ≤ qI) (hqI1 : qI ≤ 1)
    (hLI : frechetLower pI qI = 0)
    (hUI : 0 < frechetUpper pI qI) (hUC : 0 < frechetUpper pC qC) :
    {r : K | AttainableCouplingRatio pC qC pI qI r} =
      Set.Ici (frechetLower pC qC / frechetUpper pI qI) := by
  ext r
  exact sharp_frechet_ratio_ray hpC0 hpC1 hqC0 hqC1 hpI0 hpI1 hqI0 hqI1 hLI hUI hUC r

/-- Opposite extremal 2x2 tables attain both endpoints of the sharp Frechet ratio interval. -/
theorem frechet_ratio_endpoint_tables {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {pC qC pI qI : K}
    (hpC0 : 0 ≤ pC) (hpC1 : pC ≤ 1) (hqC0 : 0 ≤ qC) (hqC1 : qC ≤ 1)
    (hpI0 : 0 ≤ pI) (hpI1 : pI ≤ 1) (hqI0 : 0 ≤ qI) (hqI1 : qI ≤ 1)
    (hLI : 0 < frechetLower pI qI) :
    AttainableCouplingRatio pC qC pI qI (frechetLower pC qC / frechetUpper pI qI) ∧
    AttainableCouplingRatio pC qC pI qI (frechetUpper pC qC / frechetLower pI qI) := by
  have hUI : 0 < frechetUpper pI qI :=
    hLI.trans_le (frechetLower_le_frechetUpper hpI0 hpI1 hqI0 hqI1)
  refine ⟨⟨JointTable2x2.lowerTable hpC0 hpC1 hqC0 hqC1,
      JointTable2x2.upperTable hpI0 hpI1 hqI0 hqI1,
      JointTable2x2.lowerTable_marg1 hpC0 hpC1 hqC0 hqC1,
      JointTable2x2.lowerTable_marg2 hpC0 hpC1 hqC0 hqC1,
      JointTable2x2.upperTable_marg1 hpI0 hpI1 hqI0 hqI1,
      JointTable2x2.upperTable_marg2 hpI0 hpI1 hqI0 hqI1,
      hUI, rfl⟩,
    ⟨JointTable2x2.upperTable hpC0 hpC1 hqC0 hqC1,
      JointTable2x2.lowerTable hpI0 hpI1 hqI0 hqI1,
      JointTable2x2.upperTable_marg1 hpC0 hpC1 hqC0 hqC1,
      JointTable2x2.upperTable_marg2 hpC0 hpC1 hqC0 hqC1,
      JointTable2x2.lowerTable_marg1 hpI0 hpI1 hqI0 hqI1,
      JointTable2x2.lowerTable_marg2 hpI0 hpI1 hqI0 hqI1,
      hLI, rfl⟩⟩

/-- When the denominator upper bound vanishes, no finite coupling ratio is attainable. -/
theorem frechet_ratio_empty_of_zero_upper_denom {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {pC qC pI qI : K}
    (hUI : frechetUpper pI qI = 0) (r : K) :
    ¬ AttainableCouplingRatio pC qC pI qI r := by
  rintro ⟨_, TI, _, _, hmI1, hmI2, hTIpos, _⟩
  have hle : TI.p11 ≤ 0 := by
    rw [← hUI, ← hmI1, ← hmI2]
    exact TI.bounds.2
  exact (not_lt_of_ge hle) hTIpos

/-- When the numerator upper bound vanishes while the denominator upper bound is positive,
zero is the unique attainable coupling ratio. -/
theorem frechet_ratio_eq_zero_of_zero_upper_num {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {pC qC pI qI : K}
    (hpC0 : 0 ≤ pC) (hpC1 : pC ≤ 1) (hqC0 : 0 ≤ qC) (hqC1 : qC ≤ 1)
    (hpI0 : 0 ≤ pI) (hpI1 : pI ≤ 1) (hqI0 : 0 ≤ qI) (hqI1 : qI ≤ 1)
    (hUC : frechetUpper pC qC = 0) (hUI : 0 < frechetUpper pI qI) (r : K) :
    AttainableCouplingRatio pC qC pI qI r ↔ r = 0 := by
  constructor
  · rintro ⟨TC, _, hmC1, hmC2, _, _, _, hratio⟩
    have hle : TC.p11 ≤ 0 := by
      rw [← hUC, ← hmC1, ← hmC2]
      exact TC.bounds.2
    have hz : TC.p11 = 0 := le_antisymm hle TC.p11_nonneg
    rw [← hratio, hz, zero_div]
  · rintro rfl
    refine ⟨JointTable2x2.upperTable hpC0 hpC1 hqC0 hqC1,
      JointTable2x2.upperTable hpI0 hpI1 hqI0 hqI1,
      JointTable2x2.upperTable_marg1 hpC0 hpC1 hqC0 hqC1,
      JointTable2x2.upperTable_marg2 hpC0 hpC1 hqC0 hqC1,
      JointTable2x2.upperTable_marg1 hpI0 hpI1 hqI0 hqI1,
      JointTable2x2.upperTable_marg2 hpI0 hpI1 hqI0 hqI1,
      hUI, ?_⟩
    change frechetUpper pC qC / frechetUpper pI qI = 0
    rw [hUC, zero_div]

/-- A strict ratio threshold holds across every compatible pair of 2x2 couplings if and
only if it holds at the least favorable endpoint `frechetLower pC qC / frechetUpper pI qI`. -/
theorem all_couplings_exceed_margin_iff {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {pC qC pI qI : K}
    (hpC0 : 0 ≤ pC) (hpC1 : pC ≤ 1) (hqC0 : 0 ≤ qC) (hqC1 : qC ≤ 1)
    (hpI0 : 0 ≤ pI) (hpI1 : pI ≤ 1) (hqI0 : 0 ≤ qI) (hqI1 : qI ≤ 1)
    (hUI : 0 < frechetUpper pI qI) (margin : K) :
    (∀ r, AttainableCouplingRatio pC qC pI qI r → margin < r) ↔
      margin < frechetLower pC qC / frechetUpper pI qI := by
  have hleast : AttainableCouplingRatio pC qC pI qI (frechetLower pC qC / frechetUpper pI qI) :=
    ⟨JointTable2x2.lowerTable hpC0 hpC1 hqC0 hqC1,
      JointTable2x2.upperTable hpI0 hpI1 hqI0 hqI1,
      JointTable2x2.lowerTable_marg1 hpC0 hpC1 hqC0 hqC1,
      JointTable2x2.lowerTable_marg2 hpC0 hpC1 hqC0 hqC1,
      JointTable2x2.upperTable_marg1 hpI0 hpI1 hqI0 hqI1,
      JointTable2x2.upperTable_marg2 hpI0 hpI1 hqI0 hqI1,
      hUI, rfl⟩
  constructor
  · intro h
    exact h _ hleast
  · intro h r hr
    have hbounds := (attainableCouplingRatio_iff hpC0 hpC1 hqC0 hqC1 hpI0 hpI1 hqI0 hqI1 r).mp hr
    exact h.trans_le ((div_le_iff₀ hUI).mpr hbounds.2.2.2.1)

/-! ## Section 2: Finite Probability Laws and `L`-Event Boole-Frechet Survival Bounds -/

/-- A finite probability law on a finite sample space `Ω` valued in an ordered field `K`. -/
structure FiniteLaw (Ω : Type*) [Fintype Ω] (K : Type*)
    [Field K] [LinearOrder K] [IsStrictOrderedRing K] where
  prob : Ω → K
  prob_nonneg : ∀ ω, 0 ≤ prob ω
  prob_sum : ∑ ω, prob ω = 1

/-- Probability mass of a decidable event `E : Ω → Prop` under a finite law `μ`. -/
def eventProb {Ω : Type*} [Fintype Ω] {K : Type*}
    [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (μ : FiniteLaw Ω K) (E : Ω → Prop) [DecidablePred E] : K :=
  ∑ ω ∈ Finset.univ.filter E, μ.prob ω

theorem eventProb_nonneg {Ω : Type*} [Fintype Ω] {K : Type*}
    [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (μ : FiniteLaw Ω K) (E : Ω → Prop) [DecidablePred E] :
    0 ≤ eventProb μ E :=
  Finset.sum_nonneg fun ω _ => μ.prob_nonneg ω

theorem eventProb_le_one {Ω : Type*} [Fintype Ω] {K : Type*}
    [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (μ : FiniteLaw Ω K) (E : Ω → Prop) [DecidablePred E] :
    eventProb μ E ≤ 1 := by
  unfold eventProb
  calc
    ∑ ω ∈ Finset.univ.filter E, μ.prob ω
        ≤ ∑ ω ∈ (Finset.univ : Finset Ω), μ.prob ω :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset E Finset.univ)
            fun ω _ _ => μ.prob_nonneg ω
    _ = 1 := μ.prob_sum

theorem eventProb_mono {Ω : Type*} [Fintype Ω] {K : Type*}
    [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (μ : FiniteLaw Ω K) {A B : Ω → Prop} [DecidablePred A] [DecidablePred B]
    (hAB : ∀ ω, A ω → B ω) :
    eventProb μ A ≤ eventProb μ B := by
  unfold eventProb
  rw [Finset.sum_filter, Finset.sum_filter]
  refine Finset.sum_le_sum fun ω _ => ?_
  by_cases hA : A ω
  · have hB : B ω := hAB ω hA
    simp [hA, hB]
  · by_cases hB : B ω <;> simp [hA, hB, μ.prob_nonneg ω]

theorem eventProb_congr {Ω : Type*} [Fintype Ω] {K : Type*}
    [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (μ : FiniteLaw Ω K) {A B : Ω → Prop} [DecidablePred A] [DecidablePred B]
    (h : ∀ ω, A ω ↔ B ω) :
    eventProb μ A = eventProb μ B := by
  unfold eventProb
  rw [Finset.sum_filter, Finset.sum_filter]
  refine Finset.sum_congr rfl fun ω _ => ?_
  by_cases hA : A ω
  · have hB : B ω := (h ω).mp hA
    simp [hA, hB]
  · have hB : ¬ B ω := fun hb => hA ((h ω).mpr hb)
    simp [hA, hB]

theorem eventProb_add_compl {Ω : Type*} [Fintype Ω] {K : Type*}
    [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (μ : FiniteLaw Ω K) (E : Ω → Prop) [DecidablePred E] :
    eventProb μ E + eventProb μ (fun ω => ¬ E ω) = 1 := by
  unfold eventProb
  rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
  refine (Finset.sum_congr rfl fun ω _ => ?_).trans μ.prob_sum
  by_cases h : E ω <;> simp [h]

theorem eventProb_compl {Ω : Type*} [Fintype Ω] {K : Type*}
    [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (μ : FiniteLaw Ω K) (E : Ω → Prop) [DecidablePred E] :
    eventProb μ (fun ω => ¬ E ω) = 1 - eventProb μ E := by
  linarith [eventProb_add_compl μ E]

/-- Inclusion-exclusion identity `P(A ∧ B) + P(A ∨ B) = P(A) + P(B)` on a finite law. -/
theorem eventProb_and_add_or {Ω : Type*} [Fintype Ω] {K : Type*}
    [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (μ : FiniteLaw Ω K) (A B : Ω → Prop) [DecidablePred A] [DecidablePred B] :
    eventProb μ (fun ω => A ω ∧ B ω) + eventProb μ (fun ω => A ω ∨ B ω) =
      eventProb μ A + eventProb μ B := by
  unfold eventProb
  simp only [Finset.sum_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ω _ => ?_
  by_cases hA : A ω <;> by_cases hB : B ω <;> simp [hA, hB]

/-- Complementary partition `P(A ∨ B) + P(¬ A ∧ ¬ B) = 1` on a finite law. -/
theorem eventProb_or_add_neither {Ω : Type*} [Fintype Ω] {K : Type*}
    [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (μ : FiniteLaw Ω K) (A B : Ω → Prop) [DecidablePred A] [DecidablePred B] :
    eventProb μ (fun ω => A ω ∨ B ω) + eventProb μ (fun ω => ¬ A ω ∧ ¬ B ω) = 1 := by
  unfold eventProb
  simp only [Finset.sum_filter, ← Finset.sum_add_distrib]
  refine (Finset.sum_congr rfl fun ω _ => ?_).trans μ.prob_sum
  by_cases hA : A ω <;> by_cases hB : B ω <;> simp [hA, hB]

/-- Canonical 2x2 joint table induced by two decidable events on a finite probability law. -/
def FiniteLaw.toJointTable2x2 {Ω : Type*} [Fintype Ω] {K : Type*}
    [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (μ : FiniteLaw Ω K) (A B : Ω → Prop) [DecidablePred A] [DecidablePred B] :
    JointTable2x2 K where
  p11 := eventProb μ (fun ω => A ω ∧ B ω)
  p10 := eventProb μ (fun ω => A ω ∧ ¬ B ω)
  p01 := eventProb μ (fun ω => ¬ A ω ∧ B ω)
  p00 := eventProb μ (fun ω => ¬ A ω ∧ ¬ B ω)
  p11_nonneg := eventProb_nonneg μ _
  p10_nonneg := eventProb_nonneg μ _
  p01_nonneg := eventProb_nonneg μ _
  p00_nonneg := eventProb_nonneg μ _
  sum_one := by
    unfold eventProb
    simp only [Finset.sum_filter, ← Finset.sum_add_distrib]
    refine (Finset.sum_congr rfl fun ω _ => ?_).trans μ.prob_sum
    by_cases hA : A ω <;> by_cases hB : B ω <;> simp [hA, hB]

theorem FiniteLaw.toJointTable2x2_p11 {Ω : Type*} [Fintype Ω] {K : Type*}
    [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (μ : FiniteLaw Ω K) (A B : Ω → Prop) [DecidablePred A] [DecidablePred B] :
    (μ.toJointTable2x2 A B).p11 = eventProb μ (fun ω => A ω ∧ B ω) := rfl

theorem FiniteLaw.toJointTable2x2_p00 {Ω : Type*} [Fintype Ω] {K : Type*}
    [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (μ : FiniteLaw Ω K) (A B : Ω → Prop) [DecidablePred A] [DecidablePred B] :
    (μ.toJointTable2x2 A B).p00 = eventProb μ (fun ω => ¬ A ω ∧ ¬ B ω) := rfl

theorem FiniteLaw.toJointTable2x2_marg1 {Ω : Type*} [Fintype Ω] {K : Type*}
    [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (μ : FiniteLaw Ω K) (A B : Ω → Prop) [DecidablePred A] [DecidablePred B] :
    (μ.toJointTable2x2 A B).marg1 = eventProb μ A := by
  unfold JointTable2x2.marg1 FiniteLaw.toJointTable2x2 eventProb
  simp only [Finset.sum_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ω _ => ?_
  by_cases hA : A ω <;> by_cases hB : B ω <;> simp [hA, hB]

theorem FiniteLaw.toJointTable2x2_marg2 {Ω : Type*} [Fintype Ω] {K : Type*}
    [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (μ : FiniteLaw Ω K) (A B : Ω → Prop) [DecidablePred A] [DecidablePred B] :
    (μ.toJointTable2x2 A B).marg2 = eventProb μ B := by
  unfold JointTable2x2.marg2 FiniteLaw.toJointTable2x2 eventProb
  simp only [Finset.sum_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ω _ => ?_
  by_cases hA : A ω <;> by_cases hB : B ω <;> simp [hA, hB]

/-- Exact Frechet-Hoeffding bounds for any two decidable events on a finite probability law. -/
theorem frechet_bounds_of_finite_events {Ω : Type*} [Fintype Ω] {K : Type*}
    [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (μ : FiniteLaw Ω K) (A B : Ω → Prop) [DecidablePred A] [DecidablePred B] :
    frechetLower (eventProb μ A) (eventProb μ B) ≤ eventProb μ (fun ω => A ω ∧ B ω) ∧
    eventProb μ (fun ω => A ω ∧ B ω) ≤ frechetUpper (eventProb μ A) (eventProb μ B) := by
  simpa only [FiniteLaw.toJointTable2x2_marg1, FiniteLaw.toJointTable2x2_marg2,
    FiniteLaw.toJointTable2x2_p11] using (μ.toJointTable2x2 A B).bounds

/-- Finite-law form of `shared_copula_frechet_ratio_le_one`: for any two decidable events on ONE
shared finite probability law `μ` with `0 < frechetUpper (eventProb μ A) (eventProb μ B)`, the
joint-to-upper ratio `P(A ∧ B) / min(P(A), P(B))` and both conditional ratios `P(A ∧ B) / P(A)`
and `P(A ∧ B) / P(B)` are at most `1`. -/
theorem finite_law_shared_copula_ratio_le_one {Ω : Type*} [Fintype Ω] {K : Type*}
    [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (μ : FiniteLaw Ω K) (A B : Ω → Prop) [DecidablePred A] [DecidablePred B]
    (hU : 0 < frechetUpper (eventProb μ A) (eventProb μ B)) :
    0 ≤ eventProb μ (fun ω => A ω ∧ B ω) / frechetUpper (eventProb μ A) (eventProb μ B) ∧
    eventProb μ (fun ω => A ω ∧ B ω) / frechetUpper (eventProb μ A) (eventProb μ B) ≤ 1 ∧
    eventProb μ (fun ω => A ω ∧ B ω) / eventProb μ A ≤ 1 ∧
    eventProb μ (fun ω => A ω ∧ B ω) / eventProb μ B ≤ 1 := by
  have h := (shared_copula_frechet_ratio_le_one
    (eventProb_nonneg μ A) (eventProb_le_one μ A)
    (eventProb_nonneg μ B) (eventProb_le_one μ B) hU).1
    (μ.toJointTable2x2 A B)
    (FiniteLaw.toJointTable2x2_marg1 μ A B)
    (FiniteLaw.toJointTable2x2_marg2 μ A B)
  simpa only [FiniteLaw.toJointTable2x2_p11, FiniteLaw.toJointTable2x2_marg1,
    FiniteLaw.toJointTable2x2_marg2] using h

/-- Exact characterization of the additive Frechet lower bound on a finite law:
`P(A ∧ B) = P(A) + P(B) - 1` if and only if `P(¬ A ∧ ¬ B) = 0`. -/
theorem both_events_eq_frechet_lower_iff_no_double_failure {Ω : Type*} [Fintype Ω] {K : Type*}
    [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (μ : FiniteLaw Ω K) (A B : Ω → Prop) [DecidablePred A] [DecidablePred B] :
    eventProb μ (fun ω => A ω ∧ B ω) = eventProb μ A + eventProb μ B - 1 ↔
      eventProb μ (fun ω => ¬ A ω ∧ ¬ B ω) = 0 := by
  simpa only [FiniteLaw.toJointTable2x2_p11, FiniteLaw.toJointTable2x2_p00,
    FiniteLaw.toJointTable2x2_marg1, FiniteLaw.toJointTable2x2_marg2] using
    (μ.toJointTable2x2 A B).p11_eq_lower_iff_p00_zero

/-- Realizes any 2x2 joint table as a finite probability law on `Bool × Bool`. -/
def JointTable2x2.toFiniteLaw {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (T : JointTable2x2 K) : FiniteLaw (Bool × Bool) K where
  prob
    | (true, true) => T.p11
    | (true, false) => T.p10
    | (false, true) => T.p01
    | (false, false) => T.p00
  prob_nonneg := by
    rintro ⟨a, b⟩
    match a, b with
    | true, true => exact T.p11_nonneg
    | true, false => exact T.p10_nonneg
    | false, true => exact T.p01_nonneg
    | false, false => exact T.p00_nonneg
  prob_sum := by
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool]
    linarith [T.sum_one]

theorem JointTable2x2.toFiniteLaw_events {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (T : JointTable2x2 K) :
    eventProb T.toFiniteLaw (fun x => x.1 = true) = T.marg1 ∧
    eventProb T.toFiniteLaw (fun x => x.2 = true) = T.marg2 ∧
    eventProb T.toFiniteLaw (fun x => x.1 = true ∧ x.2 = true) = T.p11 := by
  refine ⟨?_, ?_, ?_⟩
  · unfold eventProb JointTable2x2.marg1
    rw [Finset.sum_filter, Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, JointTable2x2.toFiniteLaw, eq_self, Bool.false_eq_true,
      ite_true, ite_false]
    ring
  · unfold eventProb JointTable2x2.marg2
    rw [Finset.sum_filter, Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, JointTable2x2.toFiniteLaw, eq_self, Bool.false_eq_true,
      ite_true, ite_false]
    ring
  · unfold eventProb
    rw [Finset.sum_filter, Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, JointTable2x2.toFiniteLaw, eq_self, Bool.false_eq_true,
      true_and, false_and, ite_true, ite_false]
    ring

/-- Boole union bound for a finite family of `L` decidable events on a finite law. -/
theorem boole_union_bound {Ω : Type*} [Fintype Ω] {K : Type*}
    [Field K] [LinearOrder K] [IsStrictOrderedRing K] {L : ℕ}
    (μ : FiniteLaw Ω K) (E : Fin L → Ω → Prop) [∀ i, DecidablePred (E i)] :
    eventProb μ (fun ω => ∃ i : Fin L, E i ω) ≤ ∑ i : Fin L, eventProb μ (E i) := by
  unfold eventProb
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun ω _ => ?_
  by_cases h : ∃ i : Fin L, E i ω
  · obtain ⟨i, hi⟩ := h
    have hsingle :
        (if E i ω then μ.prob ω else 0) ≤ ∑ j : Fin L, if E j ω then μ.prob ω else 0 :=
      Finset.single_le_sum (f := fun j : Fin L => if E j ω then μ.prob ω else 0)
        (fun j _ => by by_cases hj : E j ω <;> simp [hj, μ.prob_nonneg ω]) (Finset.mem_univ i)
    have hif_ex : (if ∃ j : Fin L, E j ω then μ.prob ω else 0) = μ.prob ω :=
      ite_eq_left ⟨i, hi⟩
    have hif_i : (if E i ω then μ.prob ω else 0) = μ.prob ω :=
      ite_eq_left hi
    rw [hif_ex]
    rw [hif_i] at hsingle
    exact hsingle
  · have hif_ex : (if ∃ j : Fin L, E j ω then μ.prob ω else 0) = 0 :=
      ite_eq_right h
    rw [hif_ex]
    exact Finset.sum_nonneg fun j _ => by by_cases hj : E j ω <;> simp [hj, μ.prob_nonneg ω]

/-- Each single event is bounded above by the union of the finite family. -/
theorem boole_union_lower {Ω : Type*} [Fintype Ω] {K : Type*}
    [Field K] [LinearOrder K] [IsStrictOrderedRing K] {L : ℕ}
    (μ : FiniteLaw Ω K) (E : Fin L → Ω → Prop) [∀ i, DecidablePred (E i)] (j : Fin L) :
    eventProb μ (E j) ≤ eventProb μ (fun ω => ∃ i : Fin L, E i ω) :=
  eventProb_mono μ fun _ h => ⟨j, h⟩

/-- All-avoidance probability equals one minus the probability that some event occurs. -/
theorem eventProb_forall_not_eq_one_sub_exists {Ω : Type*} [Fintype Ω] {K : Type*}
    [Field K] [LinearOrder K] [IsStrictOrderedRing K] {L : ℕ}
    (μ : FiniteLaw Ω K) (E : Fin L → Ω → Prop) [∀ i, DecidablePred (E i)] :
    eventProb μ (fun ω => ∀ i : Fin L, ¬ E i ω) =
      1 - eventProb μ (fun ω => ∃ i : Fin L, E i ω) := by
  have hiff : ∀ ω, (∀ i : Fin L, ¬ E i ω) ↔ ¬ (∃ i : Fin L, E i ω) := by
    intro ω
    constructor
    · rintro hall ⟨i, hi⟩
      exact hall i hi
    · intro hnex i hi
      exact hnex ⟨i, hi⟩
  rw [eventProb_congr μ hiff, eventProb_compl]

/-- Lower Boole-Frechet survival bound: avoiding all `L` events has probability at least
`max 0 (1 - ∑ i, eventProb μ (E i))`. -/
theorem boole_frechet_survival_lower {Ω : Type*} [Fintype Ω] {K : Type*}
    [Field K] [LinearOrder K] [IsStrictOrderedRing K] {L : ℕ}
    (μ : FiniteLaw Ω K) (E : Fin L → Ω → Prop) [∀ i, DecidablePred (E i)] :
    max 0 (1 - ∑ i : Fin L, eventProb μ (E i)) ≤
      eventProb μ (fun ω => ∀ i : Fin L, ¬ E i ω) := by
  refine max_le (eventProb_nonneg μ _) ?_
  rw [eventProb_forall_not_eq_one_sub_exists μ E]
  linarith [boole_union_bound μ E]

/-- Upper Boole-Frechet survival bound: avoiding all `L` events has probability at most
`1 - eventProb μ (E j)` for every `j : Fin L`. -/
theorem boole_frechet_survival_upper {Ω : Type*} [Fintype Ω] {K : Type*}
    [Field K] [LinearOrder K] [IsStrictOrderedRing K] {L : ℕ}
    (μ : FiniteLaw Ω K) (E : Fin L → Ω → Prop) [∀ i, DecidablePred (E i)] (j : Fin L) :
    eventProb μ (fun ω => ∀ i : Fin L, ¬ E i ω) ≤ 1 - eventProb μ (E j) := by
  rw [eventProb_forall_not_eq_one_sub_exists μ E]
  linarith [boole_union_lower μ E j]

/-- Combined `L`-event Boole-Frechet survival bounds on any finite probability law. -/
theorem boole_frechet_survival_bounds {Ω : Type*} [Fintype Ω] {K : Type*}
    [Field K] [LinearOrder K] [IsStrictOrderedRing K] {L : ℕ}
    (μ : FiniteLaw Ω K) (E : Fin L → Ω → Prop) [∀ i, DecidablePred (E i)] :
    max 0 (1 - ∑ i : Fin L, eventProb μ (E i)) ≤
      eventProb μ (fun ω => ∀ i : Fin L, ¬ E i ω) ∧
    ∀ j : Fin L, eventProb μ (fun ω => ∀ i : Fin L, ¬ E i ω) ≤ 1 - eventProb μ (E j) :=
  ⟨boole_frechet_survival_lower μ E, boole_frechet_survival_upper μ E⟩

/-- For nonempty families (`[NeZero L]`), the per-index survival upper bounds combine into
the single worst-margin bound `1 - sup' i, eventProb μ (E i)`. -/
theorem boole_frechet_survival_le_one_sub_sup' {Ω : Type*} [Fintype Ω] {K : Type*}
    [Field K] [LinearOrder K] [IsStrictOrderedRing K] {L : ℕ} [NeZero L]
    (μ : FiniteLaw Ω K) (E : Fin L → Ω → Prop) [∀ i, DecidablePred (E i)] :
    eventProb μ (fun ω => ∀ i : Fin L, ¬ E i ω) ≤
      1 - Finset.univ.sup' Finset.univ_nonempty (fun i : Fin L => eventProb μ (E i)) := by
  have hsup :
      Finset.univ.sup' Finset.univ_nonempty (fun i : Fin L => eventProb μ (E i)) ≤
        eventProb μ (fun ω => ∃ i : Fin L, E i ω) :=
    Finset.sup'_le _ _ fun j _ => boole_union_lower μ E j
  rw [eventProb_forall_not_eq_one_sub_exists μ E]
  linarith

/-! ## Section 3: Common-Shock Convex Mixture Floor and Anchored Decoupling -/

/-- Two-regime convex mixture: with weight `q` the common-shock regime gives `a`, and with
weight `1 - q` the residual regime gives `b`. -/
def commonShockMixture {K : Type*} [Ring K] (q a b : K) : K :=
  q * a + (1 - q) * b

/-- Joint failure probability of a non-empty panel of `k ≥ 1` channels with individual rate `p`
and common-shock weight `c`: with weight `c` all channels share one failure draw (`p`), and with
weight `1 - c` they fail independently (`p ^ k`).

This formula models non-empty panels `k ≥ 1`; at `k = 0` it evaluates algebraically to
`c * p + (1 - c)` rather than the vacuous empty-panel probability `1`. Use `panelAllFailRisk`
when empty panels `k = 0` must take the vacuous all-fail probability `1`. -/
def correlatedFailureRisk {K : Type*} [Ring K] (c p : K) (k : ℕ) : K :=
  c * p + (1 - c) * p ^ k

/-- Total all-fail probability of a panel of `k` channels with individual rate `p` and
common-shock weight `c`: an empty panel (`k = 0`) vacuously fails with probability `1`, and every
non-empty panel (`k ≥ 1`) agrees with `correlatedFailureRisk c p k`. -/
def panelAllFailRisk {K : Type*} [Ring K] (c p : K) : ℕ → K
  | 0 => 1
  | k + 1 => correlatedFailureRisk c p (k + 1)

@[simp]
theorem panelAllFailRisk_zero {K : Type*} [Ring K] (c p : K) :
    panelAllFailRisk c p 0 = 1 := rfl

theorem panelAllFailRisk_eq_correlatedFailureRisk_of_pos {K : Type*} [Ring K]
    (c p : K) {k : ℕ} (hk : 0 < k) :
    panelAllFailRisk c p k = correlatedFailureRisk c p k := by
  cases k with
  | zero => exact absurd hk (Nat.lt_irrefl 0)
  | succ _ => rfl

/-- Explicit empty-panel divergence: at `k = 0` with `c = 1/2` and `p = 1/2`, the non-empty
panel formula `correlatedFailureRisk` evaluates to `3/4`, whereas the total empty-panel
semantics `panelAllFailRisk` gives `1`. -/
theorem correlatedFailureRisk_zero_ne_empty_panel :
    correlatedFailureRisk (1 / 2 : ℚ) (1 / 2) 0 = 3 / 4 ∧
    panelAllFailRisk (1 / 2 : ℚ) (1 / 2) 0 = 1 := by
  constructor
  · unfold correlatedFailureRisk
    ring
  · rfl

/-- Joint capture probability of a panel of size `k` containing `m` shock-decoupled (anchored)
members and `k - m` unanchored members, each with individual error rate `r` under common
shock probability `q`: under the shock all unanchored members fail while the `m` anchored
members fail independently (`r ^ m`); without the shock all `k` members fail independently
(`r ^ k`). -/
def anchoredCaptureRisk {K : Type*} [Ring K] (q r : K) (k m : ℕ) : K :=
  q * r ^ m + (1 - q) * r ^ k

theorem correlatedFailureRisk_eq_commonShockMixture {K : Type*} [Ring K]
    (c p : K) (k : ℕ) :
    correlatedFailureRisk c p k = commonShockMixture c p (p ^ k) := rfl

theorem anchoredCaptureRisk_eq_commonShockMixture {K : Type*} [Ring K]
    (q r : K) (k m : ℕ) :
    anchoredCaptureRisk q r k m = commonShockMixture q (r ^ m) (r ^ k) := rfl

@[simp]
theorem commonShockMixture_zero {K : Type*} [Ring K] (a b : K) :
    commonShockMixture 0 a b = b := by
  unfold commonShockMixture
  simp

@[simp]
theorem commonShockMixture_one {K : Type*} [Ring K] (a b : K) :
    commonShockMixture 1 a b = a := by
  unfold commonShockMixture
  simp

theorem commonShockMixture_diag {K : Type*} [CommRing K] (q a : K) :
    commonShockMixture q a a = a := by
  unfold commonShockMixture
  ring

theorem commonShockMixture_bounds {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {q a b : K} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    min a b ≤ commonShockMixture q a b ∧ commonShockMixture q a b ≤ max a b := by
  unfold commonShockMixture
  have h1mq : 0 ≤ 1 - q := sub_nonneg.mpr hq1
  constructor
  · have hsum : q * min a b + (1 - q) * min a b = min a b := by ring
    have ha : q * min a b ≤ q * a := mul_le_mul_of_nonneg_left (min_le_left a b) hq0
    have hb : (1 - q) * min a b ≤ (1 - q) * b := mul_le_mul_of_nonneg_left (min_le_right a b) h1mq
    linarith
  · have hsum : q * max a b + (1 - q) * max a b = max a b := by ring
    have ha : q * a ≤ q * max a b := mul_le_mul_of_nonneg_left (le_max_left a b) hq0
    have hb : (1 - q) * b ≤ (1 - q) * max a b := mul_le_mul_of_nonneg_left (le_max_right a b) h1mq
    linarith

theorem commonShockMixture_strictMono_in_weight {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {q₁ q₂ a b : K} (hq : q₁ < q₂) (hba : b < a) :
    commonShockMixture q₁ a b < commonShockMixture q₂ a b := by
  unfold commonShockMixture
  have hdiff : (q₂ * a + (1 - q₂) * b) - (q₁ * a + (1 - q₁) * b) = (q₂ - q₁) * (a - b) := by
    ring
  have hpos : 0 < (q₂ - q₁) * (a - b) := mul_pos (sub_pos.mpr hq) (sub_pos.mpr hba)
  linarith

/-- With zero anchored reviewers (`m = 0`), capture risk reduces to `q + (1 - q) * r ^ k`. -/
theorem anchoredCaptureRisk_zero {K : Type*} [Ring K] (q r : K) (k : ℕ) :
    anchoredCaptureRisk q r k 0 = q + (1 - q) * r ^ k := by
  unfold anchoredCaptureRisk
  rw [pow_zero, mul_one]

/-- With one anchored reviewer (`m = 1`), `anchoredCaptureRisk` coincides algebraically
with `correlatedFailureRisk`. -/
theorem anchoredCaptureRisk_one_eq_correlatedFailureRisk {K : Type*} [Ring K]
    (q r : K) (k : ℕ) :
    anchoredCaptureRisk q r k 1 = correlatedFailureRisk q r k := by
  unfold anchoredCaptureRisk correlatedFailureRisk
  rw [pow_one]

/-- Full decoupling (`m = k`) removes common-shock exposure and recovers independent risk
`r ^ k = correlatedFailureRisk 0 r k`. -/
theorem anchoredCaptureRisk_full_eq_independent {K : Type*} [CommRing K]
    (q r : K) (k : ℕ) :
    anchoredCaptureRisk q r k k = r ^ k ∧
    anchoredCaptureRisk q r k k = correlatedFailureRisk 0 r k := by
  unfold anchoredCaptureRisk correlatedFailureRisk
  constructor <;> ring

/-- At full correlation (`c = 1`), adding more channels gives zero risk reduction. -/
theorem correlatedFailureRisk_full_corr {K : Type*} [CommRing K] (p : K) (k : ℕ) :
    correlatedFailureRisk 1 p k = p := by
  unfold correlatedFailureRisk
  ring

/-- At zero correlation (`c = 0`), correlated failure risk recovers independent risk `p ^ k`. -/
theorem correlatedFailureRisk_zero_corr {K : Type*} [CommRing K] (p : K) (k : ℕ) :
    correlatedFailureRisk 0 p k = p ^ k := by
  unfold correlatedFailureRisk
  ring

/-- A single channel (`k = 1`) has risk `p` for every correlation weight `c`. -/
theorem correlatedFailureRisk_one {K : Type*} [CommRing K] (c p : K) :
    correlatedFailureRisk c p 1 = p := by
  unfold correlatedFailureRisk
  rw [pow_one]
  ring

/-- Correlated failure risk is strictly positive whenever `0 ≤ c ≤ 1` and `0 < p`. -/
theorem correlatedFailureRisk_pos {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {c p : K} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hp0 : 0 < p) (k : ℕ) :
    0 < correlatedFailureRisk c p k := by
  unfold correlatedFailureRisk
  rcases eq_or_lt_of_le hc1 with rfl | hcLt
  · simp [hp0]
  · exact add_pos_of_nonneg_of_pos (mul_nonneg hc0 hp0.le)
      (mul_pos (sub_pos.mpr hcLt) (pow_pos hp0 k))

/-- Common-shock correlation enforces the lower floor `c * p ≤ correlatedFailureRisk c p k`,
which is strict whenever `c < 1`. -/
theorem correlatedFailureRisk_floor {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {c p : K} (hc1 : c ≤ 1) (hp0 : 0 < p) (k : ℕ) :
    c * p ≤ correlatedFailureRisk c p k ∧
    (c < 1 → c * p < correlatedFailureRisk c p k) := by
  unfold correlatedFailureRisk
  have hpow : 0 < p ^ k := pow_pos hp0 k
  constructor
  · exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hc1) hpow.le)
  · intro hcLt
    exact lt_add_of_pos_right (c * p) (mul_pos (sub_pos.mpr hcLt) hpow)

/-- For `k ≥ 2` channels with individual error rate `0 < p < 1` and correlation `c ≤ 1`,
plural channels strictly improve on a single channel if and only if correlation is strictly
incomplete (`c < 1`). -/
theorem correlatedFailureRisk_lt_single_iff {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {c p : K} {k : ℕ}
    (hc1 : c ≤ 1) (hp0 : 0 < p) (hp1 : p < 1) (hk : 2 ≤ k) :
    correlatedFailureRisk c p k < p ↔ c < 1 := by
  have hpk : p ^ k < p := pow_lt_self_of_lt_one₀ hp0 hp1 (by omega : 1 < k)
  have hdiff : p - correlatedFailureRisk c p k = (1 - c) * (p - p ^ k) := by
    unfold correlatedFailureRisk
    ring
  have hppos : 0 < p - p ^ k := sub_pos.mpr hpk
  constructor
  · intro hlt
    by_contra hnot
    have heq : c = 1 := le_antisymm hc1 (not_lt.mp hnot)
    rw [heq, correlatedFailureRisk_full_corr] at hlt
    exact lt_irrefl p hlt
  · intro hcLt
    have hprod : 0 < (1 - c) * (p - p ^ k) := mul_pos (sub_pos.mpr hcLt) hppos
    linarith

/-- Under incomplete correlation (`c < 1`) and `0 < p < 1`, correlated failure risk is
strictly decreasing in the panel size `k`. -/
theorem correlatedFailureRisk_strictAnti_in_k {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {c p : K} (hc1 : c < 1) (hp0 : 0 < p) (hp1 : p < 1) :
    StrictAnti (correlatedFailureRisk c p) := by
  intro m n hmn
  unfold correlatedFailureRisk
  have hpow : p ^ n < p ^ m := pow_lt_pow_right_of_lt_one₀ hp0 hp1 hmn
  have hmul : (1 - c) * p ^ n < (1 - c) * p ^ m :=
    mul_lt_mul_of_pos_left hpow (sub_pos.mpr hc1)
  linarith

/-- For `k ≥ 2` and `0 < p < 1`, correlated failure risk is strictly increasing in the
common-shock correlation weight `c`. -/
theorem correlatedFailureRisk_strictMono_in_c {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {c₁ c₂ p : K} {k : ℕ}
    (hp0 : 0 < p) (hp1 : p < 1) (hk : 2 ≤ k) (hc : c₁ < c₂) :
    correlatedFailureRisk c₁ p k < correlatedFailureRisk c₂ p k :=
  commonShockMixture_strictMono_in_weight hc (pow_lt_self_of_lt_one₀ hp0 hp1 (by omega : 1 < k))

/-- Unanchored common-shock floor: with `m = 0` anchored reviewers, `q < 1`, and `0 < r`,
capture risk stays strictly above the common-shock floor `q` for every finite panel size `k`. -/
theorem unanchored_common_shock_floor {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {q r : K} (hq1 : q < 1) (hr0 : 0 < r) :
    ∀ k : ℕ, q < anchoredCaptureRisk q r k 0 := by
  intro k
  rw [anchoredCaptureRisk_zero]
  exact lt_add_of_pos_right q (mul_pos (sub_pos.mpr hq1) (pow_pos hr0 k))

/-- For fixed `m`, `q < 1`, and `0 < r < 1`, anchored capture risk is strictly decreasing
in the total panel size `k`. -/
theorem anchoredCaptureRisk_strictAnti_in_k {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {q r : K} (hq1 : q < 1) (hr0 : 0 < r) (hr1 : r < 1) (m : ℕ) :
    StrictAnti (fun k => anchoredCaptureRisk q r k m) := by
  intro k₁ k₂ hlt
  unfold anchoredCaptureRisk
  have hpow : r ^ k₂ < r ^ k₁ := pow_lt_pow_right_of_lt_one₀ hr0 hr1 hlt
  have hmul : (1 - q) * r ^ k₂ < (1 - q) * r ^ k₁ :=
    mul_lt_mul_of_pos_left hpow (sub_pos.mpr hq1)
  linarith

/-- For fixed `k`, `0 < q`, and `0 < r < 1`, anchored capture risk is strictly decreasing
in the number `m` of decoupled reviewers. -/
theorem anchoredCaptureRisk_strictAnti_in_m {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {q r : K} (hq0 : 0 < q) (hr0 : 0 < r) (hr1 : r < 1) (k : ℕ) :
    StrictAnti (fun m => anchoredCaptureRisk q r k m) := by
  intro m₁ m₂ hlt
  unfold anchoredCaptureRisk
  have hpow : r ^ m₂ < r ^ m₁ := pow_lt_pow_right_of_lt_one₀ hr0 hr1 hlt
  have hmul : q * r ^ m₂ < q * r ^ m₁ := mul_lt_mul_of_pos_left hpow hq0
  linarith

/-- Exact decoupling gain and floor-breach criterion for `m` anchored reviewers in a panel
of size `k`:
1. Exact decoupling savings relative to an unanchored panel equal `q * (1 - r ^ m)`.
2. Strict improvement over an unanchored panel holds if and only if `1 ≤ m`.
3. Breaching the common-shock floor `q` holds if and only if `(1 - q) * r ^ k < q * (1 - r ^ m)`. -/
theorem anchoredCaptureRisk_decoupling_gain_iff {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {q r : K} (hq0 : 0 < q) (hr0 : 0 < r) (hr1 : r < 1) (k m : ℕ) :
    anchoredCaptureRisk q r k 0 - anchoredCaptureRisk q r k m = q * (1 - r ^ m) ∧
    (anchoredCaptureRisk q r k m < anchoredCaptureRisk q r k 0 ↔ 1 ≤ m) ∧
    (anchoredCaptureRisk q r k m < q ↔ (1 - q) * r ^ k < q * (1 - r ^ m)) := by
  have hgap : anchoredCaptureRisk q r k 0 - anchoredCaptureRisk q r k m = q * (1 - r ^ m) := by
    unfold anchoredCaptureRisk
    rw [pow_zero]
    ring
  have hiff1 : anchoredCaptureRisk q r k m < anchoredCaptureRisk q r k 0 ↔ 1 ≤ m := by
    constructor
    · intro hlt
      by_contra hm
      have hm0 : m = 0 := by omega
      rw [hm0] at hlt
      exact lt_irrefl _ hlt
    · intro hm
      have hrm : r ^ m < 1 := pow_lt_one₀ hr0.le hr1 (by omega : m ≠ 0)
      have hpos : 0 < q * (1 - r ^ m) := mul_pos hq0 (sub_pos.mpr hrm)
      linarith
  have hiff2 : anchoredCaptureRisk q r k m < q ↔ (1 - q) * r ^ k < q * (1 - r ^ m) := by
    have heq : q - anchoredCaptureRisk q r k m = q * (1 - r ^ m) - (1 - q) * r ^ k := by
      unfold anchoredCaptureRisk
      ring
    constructor <;> intro h <;> linarith
  exact ⟨hgap, hiff1, hiff2⟩

private theorem bernoulli_ineq {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {d : K} (hd : 0 ≤ d) :
    ∀ n : ℕ, 1 + (n : K) * d ≤ (1 + d) ^ n
  | 0 => by simp
  | n + 1 => by
    have ih := bernoulli_ineq hd n
    rw [pow_succ, Nat.cast_add_one]
    have hdd : 0 ≤ (n : K) * d * d := mul_nonneg (mul_nonneg (Nat.cast_nonneg n) hd) hd
    have hmul : (1 + (n : K) * d) * (1 + d) ≤ (1 + d) ^ n * (1 + d) :=
      mul_le_mul_of_nonneg_right ih (by linarith)
    have hexp : (1 + (n : K) * d) * (1 + d) = 1 + ((n : K) + 1) * d + (n : K) * d * d := by
      ring
    linarith

private theorem pow_eventually_lt_of_lt_one {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [Archimedean K] {r ε : K}
    (hr0 : 0 < r) (hr1 : r < 1) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ k : ℕ, N ≤ k → r ^ k < ε := by
  let d : K := (1 - r) / r
  have hd : 0 < d := div_pos (sub_pos.mpr hr1) hr0
  have hprod : (1 + d) * r = 1 := by
    dsimp [d]
    rw [add_mul, one_mul, div_mul_cancel₀ (1 - r) hr0.ne']
    ring
  have hεd : 0 < ε * d := mul_pos hε hd
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / (ε * d))
  refine ⟨N, fun k hk => ?_⟩
  have hNk : (N : K) ≤ (k : K) := Nat.cast_le.mpr hk
  have h1 : 1 / (ε * d) < (k : K) := lt_of_lt_of_le hN hNk
  have h2 : 1 < (k : K) * (ε * d) := by
    have hm := mul_lt_mul_of_pos_right h1 hεd
    rwa [div_mul_cancel₀ (1 : K) hεd.ne'] at hm
  have h3 : 1 < ε * (1 + (k : K) * d) := by
    have hexp : ε * (1 + (k : K) * d) = ε + (k : K) * (ε * d) := by ring
    linarith
  have hrk : 0 < r ^ k := pow_pos hr0 k
  have hbern : 1 + (k : K) * d ≤ (1 + d) ^ k := bernoulli_ineq hd.le k
  have hmulpow : (1 + d) ^ k * r ^ k = 1 := by
    rw [← mul_pow, hprod, one_pow]
  have hupper : (1 + (k : K) * d) * r ^ k ≤ 1 := by
    calc
      (1 + (k : K) * d) * r ^ k ≤ (1 + d) ^ k * r ^ k :=
        mul_le_mul_of_nonneg_right hbern hrk.le
      _ = 1 := hmulpow
  have h4 : r ^ k < ε * ((1 + (k : K) * d) * r ^ k) := by
    have hm := mul_lt_mul_of_pos_right h3 hrk
    rwa [one_mul, mul_assoc ε (1 + (k : K) * d) (r ^ k)] at hm
  have h5 : ε * ((1 + (k : K) * d) * r ^ k) ≤ ε := by
    have hm := mul_le_mul_of_nonneg_left hupper hε.le
    rwa [mul_one] at hm
  exact lt_of_lt_of_le h4 h5

/-- Archimedean floor-breach theorem: over any Archimedean linearly ordered field `K`,
whenever `0 < q < 1`, `0 < r < 1`, and at least one reviewer is decoupled from the common
shock (`1 ≤ m`), there exists a finite threshold `K₀` such that every panel of size
`k ≥ K₀` strictly breaches the common-shock floor `q`. -/
theorem single_anchored_reviewer_breaches_shock_floor {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [Archimedean K] {q r : K}
    (hq0 : 0 < q) (hq1 : q < 1) (hr0 : 0 < r) (hr1 : r < 1) {m : ℕ} (hm : 1 ≤ m) :
    ∃ K₀ : ℕ, ∀ k : ℕ, K₀ ≤ k → anchoredCaptureRisk q r k m < q := by
  have h1mq : 0 < 1 - q := sub_pos.mpr hq1
  have hrm : r ^ m < 1 := pow_lt_one₀ hr0.le hr1 (by omega : m ≠ 0)
  have hε : 0 < q * (1 - r ^ m) / (1 - q) :=
    div_pos (mul_pos hq0 (sub_pos.mpr hrm)) h1mq
  obtain ⟨K₀, hK₀⟩ := pow_eventually_lt_of_lt_one hr0 hr1 hε
  refine ⟨K₀, fun k hk => ?_⟩
  have hrk : r ^ k < q * (1 - r ^ m) / (1 - q) := hK₀ k hk
  have hmul : (1 - q) * r ^ k < q * (1 - r ^ m) := by
    have hm' : r ^ k * (1 - q) < q * (1 - r ^ m) := (lt_div_iff₀ h1mq).mp hrk
    rwa [mul_comm (r ^ k) (1 - q)] at hm'
  exact (anchoredCaptureRisk_decoupling_gain_iff hq0 hr0 hr1 k m).2.2.mpr hmul

/-- Floor-breach threshold chosen on the physical panel domain `max 2 m ≤ K₀`. -/
theorem single_anchored_reviewer_breaches_shock_floor_ge {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [Archimedean K] {q r : K}
    (hq0 : 0 < q) (hq1 : q < 1) (hr0 : 0 < r) (hr1 : r < 1) {m : ℕ} (hm : 1 ≤ m) :
    ∃ K₀ : ℕ, max 2 m ≤ K₀ ∧ ∀ k : ℕ, K₀ ≤ k → anchoredCaptureRisk q r k m < q := by
  obtain ⟨N, hN⟩ := single_anchored_reviewer_breaches_shock_floor hq0 hq1 hr0 hr1 hm
  exact ⟨max N (max 2 m), le_max_right N (max 2 m), fun k hk =>
    hN k (le_trans (le_max_left N (max 2 m)) hk)⟩

/-- Algebraic unanimity likelihood-ratio premium: for `0 < f < t`, `0 ≤ c < 1`, and any
panel size `n ≥ 2`, the mixture likelihood ratio strictly exceeds the single-witness ratio
`t / f`. -/
theorem correlatedFailureLR_gt_single {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {c t f : K}
    (hc0 : 0 ≤ c) (hc1 : c < 1) (hf0 : 0 < f) (hft : f < t) {n : ℕ} (hn : 2 ≤ n) :
    t / f < correlatedFailureRisk c t n / correlatedFailureRisk c f n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  have hpow : f ^ k < t ^ k := pow_lt_pow_left₀ hft hf0.le (show k ≠ 0 by omega)
  have hden : 0 < correlatedFailureRisk c f (k + 1) :=
    correlatedFailureRisk_pos hc0 hc1.le hf0 (k + 1)
  rw [div_lt_div_iff₀ hf0 hden]
  unfold correlatedFailureRisk
  rw [pow_succ, pow_succ]
  have hpos : 0 < (1 - c) * f * t * (t ^ k - f ^ k) :=
    mul_pos (mul_pos (mul_pos (sub_pos.mpr hc1) hf0) (hf0.trans hft)) (sub_pos.mpr hpow)
  have hdiff :
      (c * t + (1 - c) * (t ^ k * t)) * f - t * (c * f + (1 - c) * (f ^ k * f)) =
        (1 - c) * f * t * (t ^ k - f ^ k) := by
    ring
  linarith

/-- As panel size grows over `ℝ`, correlated failure risk converges to the common-shock
floor `c * p`. -/
theorem correlatedFailureRisk_tendsto {c p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) :
    Tendsto (correlatedFailureRisk c p) atTop (𝓝 (c * p)) := by
  have hpow : Tendsto (fun n : ℕ => p ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hp0 hp1
  have h : Tendsto (fun n : ℕ => c * p + (1 - c) * p ^ n) atTop (𝓝 (c * p + (1 - c) * 0)) :=
    (tendsto_const_nhds (x := c * p)).add (hpow.const_mul (1 - c))
  change Tendsto (fun n : ℕ => c * p + (1 - c) * p ^ n) atTop (𝓝 (c * p))
  simpa only [mul_zero, add_zero] using h

/-- Under strictly positive common-shock weight `0 < c`, the common-shock weight cancels
in the limit and the mixture likelihood ratio returns to the single-witness ratio `t / f`. -/
theorem correlatedFailureLR_tendsto {c t f : ℝ}
    (hc0 : 0 < c) (ht0 : 0 ≤ t) (ht1 : t < 1) (hf0 : 0 < f) (hf1 : f < 1) :
    Tendsto (fun n : ℕ => correlatedFailureRisk c t n / correlatedFailureRisk c f n)
      atTop (𝓝 (t / f)) := by
  have h := (correlatedFailureRisk_tendsto (c := c) ht0 ht1).div
    (correlatedFailureRisk_tendsto (c := c) hf0.le hf1) (mul_pos hc0 hf0).ne'
  simpa only [Pi.div_def, mul_div_mul_left t f hc0.ne'] using h

private theorem correlatedFailureRisk_step_loss {c p : ℝ} (n : ℕ) :
    correlatedFailureRisk c p n - correlatedFailureRisk c p (n + 1) =
      (1 - c) * (1 - p) * p ^ n := by
  unfold correlatedFailureRisk
  rw [pow_succ]
  ring

/-- Beyond a finite panel size `N ≥ 2`, every additional unanimous channel strictly lowers
the mixture likelihood ratio back toward `t / f`. -/
theorem correlatedFailureLR_eventually_strictAnti {c t f : ℝ}
    (hc0 : 0 < c) (hc1 : c < 1) (hf0 : 0 < f) (hft : f < t) (ht1 : t < 1) :
    ∃ N : ℕ, 2 ≤ N ∧ ∀ n : ℕ, N ≤ n →
      correlatedFailureRisk c t (n + 1) / correlatedFailureRisk c f (n + 1) <
        correlatedFailureRisk c t n / correlatedFailureRisk c f n := by
  have ht0 : 0 < t := hf0.trans hft
  have hbf := correlatedFailureLR_tendsto hc0 ht0.le ht1 hf0 (hft.trans ht1)
  have hpow : Tendsto (fun n : ℕ => (f / t) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (div_pos hf0 ht0).le ((div_lt_one ht0).2 hft)
  have hlim : (t / f * (1 - f)) * 0 < 1 - t := by
    rw [mul_zero]
    exact sub_pos.mpr ht1
  have hsmall := ((hbf.mul_const (1 - f)).mul hpow).eventually_lt_const hlim
  obtain ⟨K, hK⟩ := eventually_atTop.1 hsmall
  refine ⟨max 2 K, le_max_left 2 K, fun n hn => ?_⟩
  have hsmall_n :
      (correlatedFailureRisk c t n / correlatedFailureRisk c f n) * (1 - f) * (f / t) ^ n <
        1 - t := hK n (le_trans (le_max_right 2 K) hn)
  rw [div_pow, ← mul_div_assoc, div_lt_iff₀ (pow_pos ht0 n)] at hsmall_n
  have hloss :
      (1 - c) * ((correlatedFailureRisk c t n / correlatedFailureRisk c f n) * (1 - f) * f ^ n) <
        (1 - c) * ((1 - t) * t ^ n) :=
    mul_lt_mul_of_pos_left hsmall_n (sub_pos.mpr hc1)
  have hden_n : 0 < correlatedFailureRisk c f n := correlatedFailureRisk_pos hc0.le hc1.le hf0 n
  have hden_succ : 0 < correlatedFailureRisk c f (n + 1) :=
    correlatedFailureRisk_pos hc0.le hc1.le hf0 (n + 1)
  have hbal :
      (correlatedFailureRisk c t n / correlatedFailureRisk c f n) * correlatedFailureRisk c f n =
        correlatedFailureRisk c t n :=
    div_mul_cancel₀ _ hden_n.ne'
  rw [div_lt_iff₀ hden_succ]
  have hrf := correlatedFailureRisk_step_loss (c := c) (p := f) n
  have hrt := correlatedFailureRisk_step_loss (c := c) (p := t) n
  have hrival :
      (correlatedFailureRisk c t n / correlatedFailureRisk c f n) *
        (correlatedFailureRisk c f n - correlatedFailureRisk c f (n + 1)) =
      (correlatedFailureRisk c t n / correlatedFailureRisk c f n) *
        ((1 - c) * (1 - f) * f ^ n) :=
    congrArg ((correlatedFailureRisk c t n / correlatedFailureRisk c f n) * ·) hrf
  rw [mul_sub, hbal] at hrival
  have hreassoc1 :
      (correlatedFailureRisk c t n / correlatedFailureRisk c f n) * ((1 - c) * (1 - f) * f ^ n) =
        (1 - c) * ((correlatedFailureRisk c t n / correlatedFailureRisk c f n) * (1 - f) * f ^ n) := by
    ring
  have hreassoc2 : (1 - c) * ((1 - t) * t ^ n) = (1 - c) * (1 - t) * t ^ n := by
    ring
  linarith

/-- Non-monotone unanimity likelihood-ratio law over `ℝ`: for `0 < c < 1` and
`0 < f < t < 1`,
1. every finite panel of size `n ≥ 2` strictly exceeds the single-witness ratio `t / f`,
2. as `n → ∞`, the mixture ratio converges back down to `t / f`, and
3. beyond a finite threshold `N ≥ 2`, every additional unanimous channel strictly reduces
   the likelihood ratio. -/
theorem nonmonotone_unanimity_lr_bound {c t f : ℝ}
    (hc0 : 0 < c) (hc1 : c < 1) (hf0 : 0 < f) (hft : f < t) (ht1 : t < 1) :
    (∀ n : ℕ, 2 ≤ n → t / f < correlatedFailureRisk c t n / correlatedFailureRisk c f n) ∧
    Tendsto (fun n : ℕ => correlatedFailureRisk c t n / correlatedFailureRisk c f n)
      atTop (𝓝 (t / f)) ∧
    (∃ N : ℕ, 2 ≤ N ∧ ∀ n : ℕ, N ≤ n →
      correlatedFailureRisk c t (n + 1) / correlatedFailureRisk c f (n + 1) <
        correlatedFailureRisk c t n / correlatedFailureRisk c f n) :=
  ⟨fun _ hn => correlatedFailureLR_gt_single hc0.le hc1 hf0 hft hn,
   correlatedFailureLR_tendsto hc0 (hf0.trans hft).le ht1 hf0 (hft.trans ht1),
   correlatedFailureLR_eventually_strictAnti hc0 hc1 hf0 hft ht1⟩

end DDF.Foundations.FrechetCouplingAndCommonShock
