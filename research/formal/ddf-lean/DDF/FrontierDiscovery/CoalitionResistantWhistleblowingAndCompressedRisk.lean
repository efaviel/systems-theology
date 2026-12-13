import DDF.FrontierDiscovery.OptimalMechanismDesignForTruthfulWhistleblowing
import DDF.Foundations.InformationAndCoding

/-!
# Coordinated false reports and the decision value of a compressed signal

All members file together or all stay silent. Filing earns the group one
transferable disruption benefit in addition to the individual verifier payoffs.
Strict deterrence requires a losing member for every division of the benefit.

For a binary state, the decision maker pays for false positives and false
negatives. Both information regimes optimize over rules on what is observed.
-/

namespace DDF.FrontierDiscovery.CoalitionResistantWhistleblowingAndCompressedRisk

noncomputable section

open scoped BigOperators NNReal

section Coalition

open OptimalMechanismDesignForTruthfulWhistleblowing

/-- With silence as the outside option, each nonzero chance of coordinated
filing must hurt at least one participant under every budget-balanced split. -/
def StrictCoalitionDeterrence (e : Environment) (B D : ℝ) (k : ℕ) : Prop :=
  ∀ share : Fin k → ℝ≥0, (∑ i, (share i : ℝ)) = D →
    ∀ p : Chance, 0 < p.val →
      ∃ i, p.val * (reportGain e (independent B) false + share i) < 0

/-- The joint surplus is strictly negative exactly when even the equal split
cannot make coordinated filing weakly acceptable to everyone. -/
theorem coalition_false_report_deterrence_iff (e : Environment) (B D : ℝ) (k : ℕ)
    (hk : 0 < k) (hD : 0 < D) :
    StrictCoalitionDeterrence e B D k ↔ (1 - e.q) * B + D / k < e.q * e.F := by
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  have budget : (k : ℝ) * (D / k) = D := by
    rw [mul_comm, div_mul_cancel₀ D hk'.ne']
  constructor
  · intro deter
    let equalShare : ℝ≥0 := ⟨D / k, (div_pos hD hk').le⟩
    have hequal : (∑ _ : Fin k, (equalShare : ℝ)) = D := by
      change (∑ _ : Fin k, D / (k : ℝ)) = D
      simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using budget
    obtain ⟨_, hloss⟩ := deter (fun _ => equalShare) hequal report (by norm_num [report])
    simp only [report, one_mul, gain_mistaken, independent] at hloss
    change (1 - e.q) * B - e.q * e.F + D / k < 0 at hloss
    linarith
  · intro bound share hsum p hp
    by_contra! allGain
    have total := Finset.sum_nonneg (s := Finset.univ) (fun i _ =>
      nonneg_of_mul_nonneg_right (allGain i) hp)
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, hsum, gain_mistaken, independent] at total
    have perHead : (1 - e.q) * B - e.q * e.F + D / k < 0 := by linarith
    have loss := mul_neg_of_pos_of_neg hk' perHead
    rw [mul_add, budget] at loss
    exact loss.not_ge total

/-- The designer can post a nonnegative award implementing individual truth
and strictly deterring the coordinated deviation. -/
def FeasibleEscrow (e : Environment) (D : ℝ) (k : ℕ) : Prop :=
  ∃ B : ℝ, 0 ≤ B ∧ UniqueTruthful e (independent B) ∧ StrictCoalitionDeterrence e B D k

/-- Equalizing the genuine and coalition-adjusted false-report margins gives
a witness even for perfect verification. -/
theorem coalition_escrow_feasible_iff (e : Environment) (D : ℝ) (k : ℕ)
    (hk : 0 < k) (hD : 0 < D) :
    FeasibleEscrow e D k ↔ e.q * (D / k) < e.q ^ 2 * e.F - (1 - e.q) * e.R := by
  have hq := accuracy_pos e
  have sharePos : 0 < D / (k : ℝ) := div_pos hD (by exact_mod_cast hk)
  constructor
  · rintro ⟨B, _, truthfulB, deter⟩
    have coverage := ((truthful_whistleblowing_dsic_iff e B).mp truthfulB).1
    have cap := (coalition_false_report_deterrence_iff e B D k hk hD).mp deter
    linarith only [mul_le_mul_of_nonneg_left coverage.le (sub_nonneg.mpr e.atMostOne),
      mul_lt_mul_of_pos_left cap hq]
  · intro frontier
    let B := e.R + e.q * e.F - D / k
    have coverage : e.R < e.q * B := by dsimp [B]; linarith only [frontier]
    have cap : (1 - e.q) * B + D / k < e.q * e.F := by dsimp [B]; linarith only [frontier]
    refine ⟨B, (pos_of_mul_pos_right (e.retaliation_pos.trans coverage) hq.le).le,
      (truthful_whistleblowing_dsic_iff e B).mpr ⟨coverage, by linarith only [cap, sharePos]⟩,
      (coalition_false_report_deterrence_iff e B D k hk hD).mpr cap⟩

/-- At fixed accuracy the individual penalty cutoff rises by exactly the
per-member disruption gain divided by verification accuracy. -/
theorem coalition_penalty_threshold (e : Environment) (D : ℝ) (k : ℕ)
    (hk : 0 < k) (hD : 0 < D) :
    FeasibleEscrow e D k ↔ (1 - e.q) * e.R / e.q ^ 2 + (D / k) / e.q < e.F := by
  rw [coalition_escrow_feasible_iff e D k hk hD]
  have hq := accuracy_pos e
  have shift : (D / k) / e.q = (e.q * (D / k)) / e.q ^ 2 := by
    field_simp
  rw [shift, ← add_div, div_lt_iff₀ (pow_pos hq 2)]
  constructor <;> intro h <;> linarith only [h]

/-- At fixed penalty the positive root of the binding quadratic is the strict
accuracy cutoff. If it reaches one, no admissible accuracy can suffice. -/
theorem coalition_accuracy_threshold (e : Environment) (D : ℝ) (k : ℕ)
    (hk : 0 < k) (hD : 0 < D) :
    let b := e.R - D / k
    FeasibleEscrow e D k ↔ (Real.sqrt (b ^ 2 + 4 * e.F * e.R) - b) / (2 * e.F) < e.q := by
  intro b
  let disc := b ^ 2 + 4 * e.F * e.R
  have cross : 0 < 4 * e.F * e.R := mul_pos (mul_pos (by norm_num) e.penalty_pos) e.retaliation_pos
  have lower : -b < Real.sqrt disc := Real.lt_sqrt_of_sq_lt (by dsimp [disc]; linarith only [cross])
  have plus : 0 < 2 * e.F * e.q + b + Real.sqrt disc := by
    linarith only [lower, mul_pos e.penalty_pos (accuracy_pos e)]
  have rootSquare : (Real.sqrt disc) ^ 2 = disc :=
    Real.sq_sqrt ((sq_nonneg b).trans (le_add_of_nonneg_right cross.le))
  have product :
      (2 * e.F * e.q + b - Real.sqrt disc) * (2 * e.F * e.q + b + Real.sqrt disc) =
        4 * e.F * (e.q ^ 2 * e.F - (1 - e.q) * e.R - e.q * (D / k)) := by
    calc
      _ = (2 * e.F * e.q + b) ^ 2 - (Real.sqrt disc) ^ 2 := by ring
      _ = _ := by rw [rootSquare]; dsimp [disc, b]; ring
  rw [coalition_escrow_feasible_iff e D k hk hD, div_lt_iff₀ (mul_pos (by norm_num) e.penalty_pos)]
  change _ ↔ Real.sqrt disc - b < e.q * (2 * e.F)
  rw [← sub_pos, ← mul_pos_iff_of_pos_left (mul_pos (by norm_num : (0 : ℝ) < 4) e.penalty_pos),
    ← product, mul_pos_iff_of_pos_right plus]
  constructor <;> intro h <;> linarith only [h]

/-- One filer loses a quarter. The same two filings plus one unit of
disruption yield a joint gain of one half. -/
theorem two_filer_disruption_gain :
    let g := reportGain exampleEnvironment (independent 5) false
    g = -(1 / 4 : ℝ) ∧ (∑ _ : Fin 2, g) + 1 = 1 / 2 := by
  norm_num [gain_mistaken, independent, exampleEnvironment, nsmul_eq_mul]

/-- Charging the surcharge at the error probability gives a false positive
for feasibility. In this environment the actual frontier holds at equality. -/
theorem error_probability_surcharge_counterexample :
    let e := exampleEnvironment
    (1 - e.q) * (1 / 2) < e.q ^ 2 * e.F - (1 - e.q) * e.R ∧
      ¬ FeasibleEscrow e 1 2 := by
  dsimp only
  rw [coalition_escrow_feasible_iff _ _ _ (by decide) (by norm_num)]
  norm_num [exampleEnvironment]

end Coalition

section Decision

open DDF.Foundations.InformationAndCoding

variable {X Y : Type*} [Fintype X]

/-- Conditional expected loss at posterior probability `p` of the true state. -/
def actionLoss (fp fnCost p : ℝ) : Bool → ℝ
  | true => fp * (1 - p)
  | false => fnCost * p

def optimalAction (fp fnCost p : ℝ) : Bool :=
  if fp * (1 - p) ≤ fnCost * p then true else false

private theorem optimalAction_le (fp fnCost p : ℝ) (b : Bool) :
    actionLoss fp fnCost p (optimalAction fp fnCost p) ≤ actionLoss fp fnCost p b := by
  cases b <;> unfold optimalAction <;> split <;> simp_all [actionLoss]
  linarith

variable (j : Source (Bool × X))

/-- Risk under the normalized joint law, with a zero charge for correct decisions. -/
def expectedRisk (fp fnCost : ℝ) (d : X → Bool) : ℝ :=
  ∑ x, if d x then fp * j.mass (false, x) else fnCost * j.mass (true, x)

private theorem expectedRisk_eq_sum_conditional (fp fnCost : ℝ) (d : X → Bool) :
    expectedRisk j fp fnCost d = ∑ x, secondMarginal j.mass x *
      actionLoss fp fnCost (posteriorMass j.mass true x) (d x) := by
  apply Finset.sum_congr rfl
  intro x _
  by_cases null : secondMarginal j.mass x = 0
  · have zeroMass (b : Bool) : j.mass (b, x) = 0 := by
      have bound := joint_le_secondMarginal (fun z => j.isProbabilityOn.1 z (Finset.mem_univ _)) b x
      exact le_antisymm (bound.trans_eq null) (j.isProbabilityOn.1 _ (Finset.mem_univ _))
    simp [null, zeroMass]
  have htrue : posteriorMass j.mass true x * secondMarginal j.mass x = j.mass (true, x) :=
    div_mul_cancel₀ _ null
  have hsum : j.mass (false, x) + j.mass (true, x) = secondMarginal j.mass x := by
    simp [secondMarginal, add_comm]
  cases d x <;> simp only [Bool.false_eq_true, ite_false, ite_true, actionLoss]
  · rw [← htrue]; ring
  · rw [show j.mass (false, x) = secondMarginal j.mass x -
        posteriorMass j.mass true x * secondMarginal j.mass x by linarith only [htrue, hsum]]
    ring

/-- The observation map limits the decision rules available to the infimum. -/
def bayesRisk (r : X → Y) (fp fnCost : ℝ) : ℝ :=
  sInf (Set.range fun d : Y → Bool => expectedRisk j fp fnCost (d ∘ r))

/-- Even for an infinite report alphabet only finitely many induced decisions
on the raw signals are possible, so the infimum is attained. -/
theorem bayesRisk_isLeast (r : X → Y) (fp fnCost : ℝ) :
    IsLeast (Set.range fun d : Y → Bool => expectedRisk j fp fnCost (d ∘ r))
      (bayesRisk j r fp fnCost) := by
  classical
  let rules := Set.range fun d : Y → Bool => d ∘ r
  obtain ⟨a, ⟨d, hd⟩, best⟩ := Set.exists_min_image rules (expectedRisk j fp fnCost)
    (Set.toFinite _) ⟨_, fun _ => false, rfl⟩
  have least : IsLeast (Set.range fun b : Y → Bool => expectedRisk j fp fnCost (b ∘ r))
      (expectedRisk j fp fnCost a) :=
    ⟨⟨d, congrArg (expectedRisk j fp fnCost) hd⟩,
      fun _ ⟨b, hb⟩ => hb ▸ best _ ⟨b, rfl⟩⟩
  simpa only [bayesRisk, least.csInf_eq] using least

theorem full_information_risk_le (r : X → Y) (fp fnCost : ℝ) :
    bayesRisk j id fp fnCost ≤ bayesRisk j r fp fnCost := by
  obtain ⟨d, hd⟩ := (bayesRisk_isLeast j r fp fnCost).1
  exact hd ▸ (bayesRisk_isLeast j id fp fnCost).2 ⟨d ∘ r, rfl⟩

theorem posterior_rule_attains (fp fnCost : ℝ) :
    expectedRisk j fp fnCost (optimalAction fp fnCost ∘ posteriorMass j.mass true) =
      bayesRisk j id fp fnCost := by
  have least := bayesRisk_isLeast j id fp fnCost
  apply le_antisymm _ (least.2 ⟨optimalAction fp fnCost ∘ posteriorMass j.mass true, rfl⟩)
  obtain ⟨d, hd⟩ := least.1
  rw [← hd]
  change expectedRisk j fp fnCost (optimalAction fp fnCost ∘ posteriorMass j.mass true) ≤
    expectedRisk j fp fnCost d
  simp only [expectedRisk_eq_sum_conditional]
  exact Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
    (optimalAction_le _ _ _ _) ((secondMarginal_isProbabilityOn j.isProbabilityOn).1 x (Finset.mem_univ _))

/-- At the midpoint cost threshold, a shared report forces the same decision
on opposite sides of a strict preference reversal. Either decision loses
strictly on a positive-mass signal. -/
theorem midpoint_risk_gap (r : X → Y) {x z : X} (mx : 0 < secondMarginal j.mass x)
    (mz : 0 < secondMarginal j.mass z) (collision : r x = r z)
    (ordered : posteriorMass j.mass true x < posteriorMass j.mass true z) :
    let t := (posteriorMass j.mass true x + posteriorMass j.mass true z) / 2
    0 < t ∧ 0 < 1 - t ∧ bayesRisk j id t (1 - t) < bayesRisk j r t (1 - t) := by
  let p := posteriorMass j.mass true
  let t := (p x + p z) / 2
  change 0 < t ∧ 0 < 1 - t ∧ bayesRisk j id t (1 - t) < bayesRisk j r t (1 - t)
  change p x < p z at ordered
  have hx : p x < t := by dsimp [t]; linarith only [ordered]
  have hz : t < p z := by dsimp [t]; linarith only [ordered]
  have px := posteriorMass_isProbabilityOn j.isProbabilityOn mx
  have pz := posteriorMass_isProbabilityOn j.isProbabilityOn mz
  refine ⟨(px.1 true (Finset.mem_univ _)).trans_lt hx,
    sub_pos.mpr (hz.trans_le (pz.le_one (Finset.mem_univ true))), ?_⟩
  obtain ⟨d, hd⟩ := (bayesRisk_isLeast j r t (1 - t)).1
  change expectedRisk j t (1 - t) (d ∘ r) = bayesRisk j r t (1 - t) at hd
  rw [← posterior_rule_attains j t (1 - t), ← hd]
  simp only [expectedRisk_eq_sum_conditional]
  apply Finset.sum_lt_sum
  · exact fun w hw => mul_le_mul_of_nonneg_left (optimalAction_le _ _ _ _)
      ((secondMarginal_isProbabilityOn j.isProbabilityOn).1 w hw)
  · cases h : d (r x) with
    | false =>
      have wrong : actionLoss t (1 - t) (p z) true < actionLoss t (1 - t) (p z) false := by
        unfold actionLoss; linarith only [hz]
      refine ⟨z, Finset.mem_univ _, mul_lt_mul_of_pos_left ?_ mz⟩
      simp only [Function.comp_apply, ← collision, h]
      exact (optimalAction_le _ _ _ true).trans_lt wrong
    | true =>
      have wrong : actionLoss t (1 - t) (p x) false < actionLoss t (1 - t) (p x) true := by
        unfold actionLoss; linarith only [hx]
      refine ⟨x, Finset.mem_univ _, mul_lt_mul_of_pos_left ?_ mx⟩
      simp only [Function.comp_apply, h]
      exact (optimalAction_le _ _ _ false).trans_lt wrong

theorem compressed_report_preserves_all_risks_iff (r : X → Y)
    (positive : ∀ x, 0 < secondMarginal j.mass x) :
    (∀ fp fnCost : ℝ, 0 < fp → 0 < fnCost → bayesRisk j r fp fnCost = bayesRisk j id fp fnCost) ↔
      ∀ x z, r x = r z → posteriorMass j.mass true x = posteriorMass j.mass true z := by
  constructor
  · intro preserved x z collision
    have noGap {a b : X} (same : r a = r b)
        (ordered : posteriorMass j.mass true a < posteriorMass j.mass true b) : False := by
      obtain ⟨ht, hc, gap⟩ := midpoint_risk_gap j r (positive a) (positive b) same ordered
      exact gap.ne (preserved _ _ ht hc).symm
    exact le_antisymm (le_of_not_gt (noGap collision.symm)) (le_of_not_gt (noGap collision))
  · intro fiber fp fnCost _ _
    let a := optimalAction fp fnCost ∘ posteriorMass j.mass true
    have factor : a.FactorsThrough r := fun x z h => congrArg (optimalAction fp fnCost) (fiber x z h)
    obtain ⟨d, hd⟩ := (Function.factorsThrough_iff _).mp factor
    apply le_antisymm _ (full_information_risk_le j r fp fnCost)
    rw [← posterior_rule_attains j fp fnCost]
    exact (bayesRisk_isLeast j r fp fnCost).2 ⟨d, congrArg (expectedRisk j fp fnCost) hd.symm⟩

end Decision
end

open Lean in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut checked := #[]
  for (name, info) in (← getEnv).constants.map₂ do
    if info.isTheorem then
      checked := checked.push name
      for dep in ← collectAxioms name do
        unless allowed.contains dep do
          throwError "{name} depends on unexpected foundation {dep}"
  for name in #[``coalition_false_report_deterrence_iff, ``coalition_escrow_feasible_iff,
      ``midpoint_risk_gap, ``compressed_report_preserves_all_risks_iff] do
    unless checked.contains name do throwError "Missing theorem {name} in foundation check"

end DDF.FrontierDiscovery.CoalitionResistantWhistleblowingAndCompressedRisk
