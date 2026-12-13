import DDF.FrontierDiscovery.BearerPreservingOptimalTransportRedress
import DDF.Groundings.CslibLinearLogicNonFungibleResourcesBridge
import DDF.FrontierDiscovery.CoalitionResistantWhistleblowingAndCompressedRisk
import DDF.FrontierDiscovery.DifferentiallyPrivateForgivingDeterrenceFrontier
import DDF.LawAndEthics.BurdenOfProofAndEvidentiaryStandards
import DDF.DeepReality.ComputationalComplexityAndVerificationGaps
import DDF.FrontierDiscovery.PaperComplianceVacuumAndBellmanDisclosure
import DDF.Groundings.MathlibComputabilityHaltingBridge
import DDF.DeepReality.ConvexOptimizationAndDuality
import DDF.Reality.TypedBridgeConstitution

/-!
# Bearer-specific settlement, private audits, and timely recourse

The settlement test uses every submitted receipt and permits every same-bearer
date pair. The audit tests concern the public binary outcome. A protected
reviewer's search time and the public outcome's disclosure error are distinct
constraints, even when the reviewer can settle the invoice exactly.
-/

namespace DDF.UnifiedReality.JusticeAndInstitutions.LinearJusticePrivacyDueProcess

open DDF.Foundations.NonFungibleMatchingAndPhase
open DDF.Groundings.CslibLinearLogicNonFungibleResourcesBridge (Settles settles_iff)
open DDF.FrontierDiscovery.BearerPreservingOptimalTransportRedress
open DDF.FrontierDiscovery.OptimalMechanismDesignForTruthfulWhistleblowing
open DDF.FrontierDiscovery.CoalitionResistantWhistleblowingAndCompressedRisk
open DDF.FrontierDiscovery.DifferentiallyPrivateForgivingDeterrenceFrontier
open DDF.DeepReality.RepeatedGamesForgivenessAndDeterrence (OnePeriodRepairPPE)
open DDF.LawAndEthics.BurdenOfProofAndEvidentiaryStandards
open DDF.DeepReality.ComputationalComplexityAndVerificationGaps
open DDF.FrontierDiscovery.PaperComplianceVacuumAndBellmanDisclosure (dueProcessHoldCeiling)
open DDF.Groundings.MathlibComputabilityHaltingBridge
open DDF.DeepReality.ConvexOptimizationAndDuality.FloorProgram (priceTotal)
open DDF.Reality.TypedBridgeConstitution
open scoped Classical BigOperators

noncomputable section

/-- Exact linear discharge and timely delivery require both stock balance and the cut budget. -/
theorem linear_hall_delay_iff {B : Type} [DecidableEq B] {n : ℕ}
    (c r : DatedUnits B n) (L : ℤ) :
    let f := fun x : c => x.1.1
    let g := fun y : r => y.1.1
    (hallDeficiency (fiberEligible f g) = 0 ∧
      Fintype.card c = Fintype.card r ∧ cutDiscrepancy c r ≤ L) ↔
    (Settles (imageMultiset g) (imageMultiset f).toList ∧
      ∃ s : Settlement c r, totalDelay s ≤ L) := by
  intro f g
  rw [hallDeficiency_eq_zero_iff_feasible, ← and_assoc,
    ← hallExhaustive_iff_hallFeasible_and_card, hallExhaustive_fiberEligible_iff,
    settles_iff, Multiset.coe_toList]
  constructor
  · rintro ⟨balance, budget⟩
    obtain ⟨e, he⟩ := (exists_equiv_of_imageMultiset_eq f g).mp balance
    have counts := (bearer_settlement_exists_iff c r).mp ⟨⟨e, he⟩⟩
    obtain ⟨s, cost⟩ := (least_bearer_preserving_delay_cost c r counts).1
    exact ⟨balance.symm, s, cost.le.trans budget⟩
  · rintro ⟨balance, s, budget⟩
    exact ⟨balance.symm, (cutDiscrepancy_le_totalDelay s).trans budget⟩

/-- A cut charges its signed imbalance at a price of absolute value at most one. -/
def signedCutBill {B : Type} [DecidableEq B] {n : ℕ} (c r : DatedUnits B n)
    (p : B → ℕ → ℝ) : ℝ :=
  ∑ b ∈ bearers c r, ∑ k ∈ Finset.range (n - 1), p b k * ((cdf c b k : ℝ) - cdf r b k)

/-- The sign of each imbalance attains the largest admissible bill, including on empty supports. -/
theorem cut_price_attained {B : Type} [DecidableEq B] {n : ℕ} (c r : DatedUnits B n) :
    IsGreatest {z | ∃ p : B → ℕ → ℝ, (∀ b k, |p b k| ≤ 1) ∧ signedCutBill c r p = z}
      (cutDiscrepancy c r : ℝ) := by
  let gap := fun b k => (cdf c b k : ℝ) - cdf r b k
  have cost : (cutDiscrepancy c r : ℝ) =
      ∑ b ∈ bearers c r, ∑ k ∈ Finset.range (n - 1), |gap b k| := by
    simp [cutDiscrepancy, gap, Int.cast_sum, Int.cast_abs]
  rw [cost]
  constructor
  · refine ⟨fun b k => if 0 ≤ gap b k then 1 else -1, ?_, ?_⟩
    · intro b k
      by_cases h : 0 ≤ gap b k <;> norm_num [h]
    · unfold signedCutBill
      apply Finset.sum_congr rfl
      intro b _
      apply Finset.sum_congr rfl
      intro k _
      change (if 0 ≤ gap b k then 1 else -1) * gap b k = |gap b k|
      split <;> rename_i h
      · simp [abs_of_nonneg h]
      · simp [abs_of_neg (lt_of_not_ge h)]
  · rintro z ⟨p, hp, rfl⟩
    apply Finset.sum_le_sum
    intro b _
    apply Finset.sum_le_sum
    intro k _
    calc
      p b k * gap b k ≤ |p b k * gap b k| := le_abs_self _
      _ = |p b k| * |gap b k| := abs_mul _ _
      _ ≤ 1 * |gap b k| := mul_le_mul_of_nonneg_right (hp b k) (abs_nonneg _)
      _ = _ := one_mul _

/-- For a symmetric audit the larger of the two singleton likelihood ratios is exactly `s`. -/
theorem symmetric_privacy_iff (A : BinaryAudit) {s S : ℝ} (hs : 1 < s)
    (hS : 1 ≤ S) (ha : (A.α : ℝ) = 1 / (1 + s)) (hb : (A.β : ℝ) = s / (1 + s)) :
    A.PureDP S ↔ s ≤ S := by
  have hd : 0 < 1 + s := by linarith
  have comp : 1 - 1 / (1 + s) = s / (1 + s) := by field_simp; ring
  have rev : 1 - s / (1 + s) = 1 / (1 + s) := by linarith only [comp]
  rw [pureDP_iff A hS, ha, hb, comp, rev]
  have reverseBound : 1 ≤ S * s := one_le_mul_of_one_le_of_one_le hS hs.le
  simp only [← mul_div_assoc, div_le_div_iff_of_pos_right hd, mul_one]
  exact ⟨And.left, fun h => ⟨h, reverseBound, h, reverseBound⟩⟩

/-- Equal-prior evidence acts at the cutoff. Filing and coalition incentives are strict,
while deterrence and the privacy ceiling allow equality. -/
theorem protected_audit_corridor
    (e : Environment) (G : TrustGame) (A : BinaryAudit) (j : Tier)
    (s S B D g : ℝ) (k : ℕ) (hs : 1 < s) (hS : 1 ≤ S)
    (hD : 0 < D) (hk : 0 < k) (hq : e.q = s / (1 + s))
    (ha : (A.α : ℝ) = 1 - e.q) (hb : (A.β : ℝ) = e.q) :
    (A.PureDP S ∧ UniqueTruthful e (independent B) ∧
      StrictCoalitionDeterrence e B D k ∧
      j.decision (1 - e.q) = .wait ∧ j.decision e.q = .act ∧
      OnePeriodRepairPPE (auditedGame G A g)) ↔
    (s ≤ S ∧ e.R < s * (B - e.R) ∧ B + D / k < s * (e.F - D / k) ∧
      1 < j.cutoff * (1 + s) ∧ j.cutoff * (1 + s) ≤ s ∧
      g * (1 + s + G.discount.rate) ≤ G.discount.rate * (s - 1) * (G.R - G.P)) := by
  have hd : 0 < 1 + s := by linarith
  have hn : 1 - e.q = 1 / (1 + s) := by rw [hq]; field_simp; ring
  have decisions : (j.decision (1 - e.q) = .wait ∧ j.decision e.q = .act) ↔
      1 < j.cutoff * (1 + s) ∧ j.cutoff * (1 + s) ≤ s := by
    have tier (x y : ℝ) : (j.decision x = .wait ∧ j.decision y = .act) ↔
        x < j.cutoff ∧ j.cutoff ≤ y := by simp [Tier.decision]
    rw [tier, hn, hq, div_lt_iff₀ hd, le_div_iff₀ hd]
  let u := D / (k : ℝ)
  have hu : 0 ≤ u := by dsimp [u]; positivity
  have genuine : e.R < e.q * B ↔ e.R < s * (B - e.R) := by
    rw [hq, div_mul_eq_mul_div, lt_div_iff₀ hd]
    constructor <;> intro h <;> linarith only [h]
  have coalition : (1 - e.q) * B + u < e.q * e.F ↔ B + u < s * (e.F - u) := by
    rw [hn, hq, div_mul_eq_mul_div, one_mul, div_add' _ _ _ hd.ne',
      div_mul_eq_mul_div s (1 + s) e.F, div_lt_div_iff_of_pos_right hd]
    constructor <;> intro h <;> linarith only [h]
  have deterrence := one_period_repair_ppe_iff G A g
  rw [ha, hb, hn, hq] at deterrence
  simp only [← mul_div_assoc, div_mul_eq_mul_div, mul_one, one_add_div hd.ne',
    ← sub_div, div_le_div_iff_of_pos_right hd] at deterrence
  rw [symmetric_privacy_iff A hs hS (ha.trans hn) (hb.trans hq),
    truthful_whistleblowing_dsic_iff, coalition_false_report_deterrence_iff e B D k hk hD,
    genuine, deterrence]
  constructor
  · rintro ⟨privacy, ⟨truth, _⟩, coal, wait, act, game⟩
    exact ⟨privacy, truth, coalition.mp coal, (decisions.mp ⟨wait, act⟩).1,
      (decisions.mp ⟨wait, act⟩).2, by linarith only [game]⟩
  · rintro ⟨privacy, truth, coal, low, high, game⟩
    obtain ⟨wait, act⟩ := decisions.mpr ⟨low, high⟩
    have strict := coalition.mpr coal
    exact ⟨privacy, ⟨truth, by linarith only [strict, hu]⟩, strict, wait, act,
      by linarith only [game]⟩

/-- A singleton route can force a full scan. Exhaustive search meets that same worst-case bound. -/
theorem recourse_search_window_iff (n : ℕ) (τ overhead d α f H c₀ : ℚ)
    (w : ℕ) (hτ : 0 < τ) :
    (∃ t : QueryTree (Bits n) (Option (Bits n)), t.Finds ∧
      ∀ o, overhead + τ * ((t.queries o).length : ℚ) <
        dueProcessHoldCeiling f d α H c₀ w) ↔
    overhead + τ * ((2 ^ n : ℕ) : ℚ) < dueProcessHoldCeiling f d α H c₀ w := by
  constructor
  · rintro ⟨t, finds, timely⟩
    obtain ⟨witness, _, _, _, _, lower⟩ := proof_discovery_gap t finds
    apply lt_of_le_of_lt _ (timely (QueryTree.singletonOracle witness))
    gcongr
  · intro budget
    obtain ⟨finds, upper, _⟩ := exhaustive_search_tight n
    refine ⟨_, finds, fun o => lt_of_le_of_lt ?_ budget⟩
    have bound := upper o
    gcongr

/-- A receipt means that some finite replay returned. Every total computable classifier
errs on a program outside any given finite list of corrections. -/
theorem timely_replay_cannot_decide_eventual_receipt (input : ℕ)
    (check : Nat.Partrec.Code → Bool) (hc : Computable check) (docket : Finset Nat.Partrec.Code) :
    ∃ c ∉ docket, check c ≠ verdict (fun p => ∃ fuel, observedHalt fuel p input = true) c := by
  simp_rw [← halts_iff_observed]
  apply error_outside_finite_docket _ hc docket
  exact fun h => ComputablePred.halting_problem input (Computable.computablePred h)

/-- A sanction spends `loss * p` from the same stock as repair. The floor vector attains
the boundary when its marginal profile has strictly positive total price. -/
theorem sanction_repair_frontier {ι : Type} [Fintype ι]
    (c r u : ι → ℝ) (hc : 0 ≤ c) (hu : 0 < priceTotal c u)
    (K reserve loss p t : ℝ) :
    (∃ x : ι → ℝ, (∀ i, r i + t * u i ≤ x i) ∧
      reserve + loss * p + priceTotal c x ≤ K) ↔
    t ≤ (K - reserve - loss * p - priceTotal c r) / priceTotal c u := by
  let budget := K - reserve - loss * p
  let P := DDF.DeepReality.ConvexOptimizationAndDuality.FloorProgram.linearAllocation budget c
  let y : ι → ℝ := fun i => r i + t * u i
  let floorAt (s : Finset ι) : ι → ℝ := fun i => r i + if i ∈ s then t * u i else 0
  have hstep : ∀ s : Finset ι,
      P.value r - P.value (floorAt s) = ∑ i ∈ s, c i * (t * u i) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      have h0 : floorAt ∅ = r := by funext i; simp [floorAt]
      rw [h0, sub_self, Finset.sum_empty]
    | @insert i s hi ih =>
      have hshift : floorAt (insert i s) =
          DDF.DeepReality.ConvexOptimizationAndDuality.FloorProgram.shift
            (floorAt s) i (t * u i) := by
        funext j
        by_cases hji : i = j
        · subst hji
          simp [floorAt, DDF.DeepReality.ConvexOptimizationAndDuality.FloorProgram.shift, hi]
        · simp [floorAt, DDF.DeepReality.ConvexOptimizationAndDuality.FloorProgram.shift,
            hji, Ne.symm hji]
      have hprice :=
        DDF.DeepReality.ConvexOptimizationAndDuality.FloorProgram.linear_floor_price
          budget hc (floorAt s) i (t * u i)
      rw [Finset.sum_insert hi, hshift]
      linarith only [ih, hprice]
  have huniv : floorAt Finset.univ = y := by funext i; simp [floorAt, y]
  have hdrop : P.value r - P.value y = t * priceTotal c u := by
    rw [← huniv, hstep Finset.univ, priceTotal, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hbase : P.value r = budget - priceTotal c r :=
    (DDF.DeepReality.ConvexOptimizationAndDuality.FloorProgram.linear_certificate budget hc r).value_eq
  have hcert :=
    DDF.DeepReality.ConvexOptimizationAndDuality.FloorProgram.linear_certificate budget hc y
  have hvy : P.value y = budget - priceTotal c r - t * priceTotal c u := by
    linarith only [hdrop, hbase]
  rw [le_div_iff₀ hu]
  constructor
  · rintro ⟨x, covers, hbud⟩
    have hmem : x ∈ P.feasible y := ⟨trivial, covers⟩
    have hle : P.surplus x ≤ P.surplus y := hcert.greatest.2 ⟨x, hmem, rfl⟩
    have hy_eq : P.value y = P.surplus y := hcert.value_eq
    have hsurp_x : 0 ≤ P.surplus x := by
      change 0 ≤ budget - priceTotal c x
      dsimp only [budget]
      linarith only [hbud]
    linarith only [hle, hy_eq, hvy, hsurp_x]
  · intro hbud
    refine ⟨y, fun _ => le_rfl, ?_⟩
    have hy_eq : P.value y = P.surplus y := hcert.value_eq
    have hsy : P.surplus y = budget - priceTotal c y := rfl
    dsimp only [budget] at hvy hsy
    linarith only [hbud, hy_eq, hvy, hsy]

/-- The public positive event has probability `α` on the infeasible neighbor and `β`
on the feasible one. Privacy bounds how small the two errors can simultaneously be. -/
theorem public_closure_error_floor (A : BinaryAudit) {s η : ℝ} (hs : 1 ≤ s)
    (privacy : A.PureDP s) (falseClosure : (A.α : ℝ) ≤ η)
    (missedClosure : 1 - (A.β : ℝ) ≤ η) : 1 / (1 + s) ≤ η := by
  rw [div_le_iff₀ (by linarith : 0 < 1 + s)]
  have alarm := (pureDP_iff A hs).mp privacy |>.1
  linarith only [alarm, missedClosure, mul_le_mul_of_nonneg_left falseClosure (by linarith : 0 ≤ s)]

/-- The worked audit pays three units on independent confirmation and charges four
for established fabrication. The disruption benefit of one is shared by two filers. -/
def workedEnvironment (s : ℝ) (hs : 1 < s) : Environment where
  q := s / (1 + s)
  R := 1
  F := 4
  informative := (lt_div_iff₀ (by linarith)).mpr (by linarith)
  atMostOne := (div_le_iff₀ (by linarith)).mpr (by linarith)
  retaliation_pos := by norm_num
  penalty_pos := by norm_num

def workedGame : TrustGame where
  R := 4
  P := 0
  alternative := 0
  punishment_lt_reward := by norm_num
  punishment_nash := le_rfl
  discount := ⟨1 / 2, by norm_num, by norm_num⟩

def workedAudit (s : ℝ) (hs : 1 < s) : BinaryAudit :=
  let e := workedEnvironment s hs
  have nonneg : 0 ≤ e.q := by linarith only [e.informative]
  { α := ⟨1 - e.q, sub_nonneg.mpr e.atMostOne, sub_le_self _ nonneg⟩
    β := ⟨e.q, nonneg, e.atMostOne⟩ }

/-- Operational requirements for the worked parameters, including the false-alarm cap. -/
def WorkedAuditFeasible (s : ℝ) (hs : 1 < s) : Prop :=
  let e := workedEnvironment s hs
  let A := workedAudit s hs
  (A.PureDP 4 ∧ UniqueTruthful e (independent 3) ∧ StrictCoalitionDeterrence e 3 1 2 ∧
    Tier.ClearAndConvincing.decision (1 - e.q) = .wait ∧
    Tier.ClearAndConvincing.decision e.q = .act ∧
    OnePeriodRepairPPE (auditedGame workedGame A (1 / 2))) ∧ (A.α : ℝ) ≤ 1 / 4

private theorem worked_factor_iff (s : ℝ) (hs : 1 < s) :
    WorkedAuditFeasible s hs ↔ 3 ≤ s ∧ s ≤ 4 := by
  unfold WorkedAuditFeasible
  dsimp only
  rw [protected_audit_corridor _ _ _ _ s 4 3 1 (1 / 2) 2 hs (by norm_num)
    (by norm_num) (by decide) rfl rfl rfl, Tier.cutoffs.2.2.1]
  change (s ≤ 4 ∧ (1 : ℝ) < s * (3 - 1) ∧ 3 + 1 / 2 < s * (4 - 1 / 2) ∧
    1 < 3 / 4 * (1 + s) ∧ 3 / 4 * (1 + s) ≤ s ∧
    1 / 2 * (1 + s + 1 / 2) ≤ 1 / 2 * (s - 1) * (4 - 0)) ∧
    1 - s / (1 + s) ≤ 1 / 4 ↔ _
  have cap : 1 - s / (1 + s) ≤ 1 / 4 ↔ 3 ≤ s := by
    rw [sub_le_comm, le_div_iff₀ (by linarith)]
    constructor <;> intro h <;> linarith only [h]
  rw [cap]
  constructor
  · exact fun h => ⟨h.2, h.1.1⟩
  · rintro ⟨low, high⟩
    exact ⟨⟨high, by linarith, by linarith, by linarith, by linarith, by linarith⟩, low⟩

/-- Every privacy loss in the closed interval is realized by the explicit audit at
`s = exp ε`. The lower endpoint acts at the tier cutoff and meets the false-alarm cap. -/
theorem worked_log_privacy_window (ε : ℝ) :
    (∃ (s : ℝ) (hs : 1 < s), Real.log s = ε ∧ WorkedAuditFeasible s hs) ↔
      Real.log 3 ≤ ε ∧ ε ≤ Real.log 4 := by
  constructor
  · rintro ⟨s, hs, rfl, feasible⟩
    obtain ⟨low, high⟩ := (worked_factor_iff s hs).mp feasible
    exact ⟨Real.log_le_log (by norm_num) low, Real.log_le_log (by linarith) high⟩
  · rintro ⟨low, high⟩
    have low' := (Real.log_le_iff_le_exp (by norm_num : (0 : ℝ) < 3)).mp low
    have high' := (Real.le_log_iff_exp_le (by norm_num : (0 : ℝ) < 4)).mp high
    have hs : 1 < Real.exp ε := by linarith
    exact ⟨_, hs, Real.log_exp ε, (worked_factor_iff _ hs).mpr ⟨low', high'⟩⟩

/-- Stock, timing, incentives, recourse and public error bounds for the same design task. -/
theorem linear_justice_privacy_frontier_master :
    (type_of% @linear_hall_delay_iff) ∧ (type_of% @cut_price_attained) ∧
    (type_of% protected_audit_corridor) ∧ (type_of% recourse_search_window_iff) ∧
    (type_of% timely_replay_cannot_decide_eventual_receipt) ∧ (type_of% @sanction_repair_frontier) ∧
    (type_of% @public_closure_error_floor) ∧ (type_of% worked_log_privacy_window) :=
  ⟨@linear_hall_delay_iff, @cut_price_attained, protected_audit_corridor, recourse_search_window_iff,
    timely_replay_cannot_decide_eventual_receipt, @sanction_repair_frontier,
    @public_closure_error_floor, worked_log_privacy_window⟩

/-- Each entry names both the source law and its consequence for the protected docket. -/
def linearJusticePrivacyTransfers : List ConstraintTransfer :=
  [ { bridgeId := "XFER.LJP.SETTLEMENT"
      sourceNode := .r1_disposition
      targetNode := .r8_moralObligation
      sourceLawName := (``least_bearer_preserving_delay_cost).toString
      targetConsequenceName := (``linear_hall_delay_iff).toString
      kind := .forbids
      eliminates := ["Discharge with a missing bearer-specific receipt or an insufficient date budget."]
      pricesOrShapes := "The absolute cumulative imbalances sum to the minimum delivery cost."
      leavesOpen := "The desk can choose which receipts to submit before issuing the linear invoice."
      regime := "Finite labeled batches with unit cost per crossed date and all same-label pairs allowed." }
  , { bridgeId := "XFER.LJP.AUDIT"
      sourceNode := .informationalQuantumSubstrate
      targetNode := .r8_moralObligation
      sourceLawName := (``pureDP_iff).toString
      targetConsequenceName := (``protected_audit_corridor).toString
      kind := .shapes
      eliminates := ["A deployed ratio that fails the filing, hearing, privacy, or deterrence test."]
      pricesOrShapes := "One symmetric binary channel must meet all six inequalities at once."
      leavesOpen := "The choice of ratio inside the corridor and the confidential hearing procedure."
      regime := "Equal prior odds, symmetric confirmation, independent awards and one-period punishment." }
  , { bridgeId := "XFER.LJP.RECOURSE"
      sourceNode := .informationalQuantumSubstrate
      targetNode := .r8_moralObligation
      sourceLawName := (``proof_discovery_gap).toString
      targetConsequenceName := (``recourse_search_window_iff).toString
      kind := .leavesOpen
      eliminates := ["Guaranteed timely exact blind search when its worst case reaches the deadline."]
      pricesOrShapes := "The strict window must cover fixed overhead and one query for every candidate."
      leavesOpen := "A supplied valid route can still be verified in one query."
      regime := "Deterministic unstructured search over bit strings, positive query time and a strict ceiling." }
  , { bridgeId := "XFER.LJP.REPAIR"
      sourceNode := .r2_causalRole
      targetNode := .r8_moralObligation
      sourceLawName := (``DDF.DeepReality.ConvexOptimizationAndDuality.FloorProgram.linear_floor_price).toString
      targetConsequenceName := (``sanction_repair_frontier).toString
      kind := .prices
      eliminates := ["A repair profile whose cost exceeds stock remaining after reserves and sanctions."]
      pricesOrShapes := "The loss of repair capacity per sanction unit is the shared loss divided by the profile price."
      leavesOpen := "Sanction funding from other stock and the choice of admissible repair profile."
      regime := "Divisible common stock, nonnegative bearer prices and positive marginal profile price." }
  , { bridgeId := "XFER.LJP.CLOSURE"
      sourceNode := .informationalQuantumSubstrate
      targetNode := .r8_moralObligation
      sourceLawName := (``pureDP_iff).toString
      targetConsequenceName := (``public_closure_error_floor).toString
      kind := .forbids
      eliminates := ["A public closure bit with both errors below the reciprocal of one plus the privacy factor."]
      pricesOrShapes := "A common bound on false closure and missed closure must cover the privacy error floor."
      leavesOpen := "Exact receipts can be delivered to a confidential audience."
      regime := "One public event on adjacent feasible and infeasible records under pure privacy." } ]

theorem linearJusticePrivacyTransfers_verified :
    (linearJusticePrivacyTransfers.map ConstraintTransfer.bridgeId).Nodup ∧
    linearJusticePrivacyTransfers.length = 5 ∧
    ∀ k : TransferKind, (linearJusticePrivacyTransfers.map ConstraintTransfer.kind).contains k := by
  refine ⟨by decide, rfl, ?_⟩
  intro k
  cases k <;> decide

open Lean in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for (name, _) in (← getEnv).constants.map₂.toList do
    for dep in ← collectAxioms name do
      unless allowed.contains dep do
        throwError "{name} depends on {dep}"

end

end DDF.UnifiedReality.JusticeAndInstitutions.LinearJusticePrivacyDueProcess
