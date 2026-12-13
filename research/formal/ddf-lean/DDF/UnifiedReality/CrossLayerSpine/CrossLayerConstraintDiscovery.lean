import DDF.Reality.TypedBridgeConstitution
import DDF.Groundings.QuantumInfoEntropyDPIBridge
import DDF.Groundings.PhyslibClassicalMechanicsBridge
import DDF.Groundings.MathlibModelTheorySemanticsBridge
import DDF.FrontierDiscovery.QuantumSteinLemmaFiniteBlocklength
import DDF.Biology.GeneRegulatoryNetworksAndHomeostasis
import DDF.FrontierDiscovery.TypedMoralRepairHallBoundary
import DDF.FrontierDiscovery.GisinMassarCloningVsPointerBroadcasting
import DDF.FrontierDiscovery.RecycledMatterHallObstructionAndGapTrilemma
import DDF.FrontierDiscovery.VanishingRateMiracleSummabilityDichotomy
import DDF.UnifiedReality.DomainSynthesisBridges.QuantumAndPhysicsBridge
import DDF.UnifiedReality.CrossLayerSpine.LifeToMindAndLanguage

/-!
# Cross-layer constraint discovery

Each test fixes its observation channel, resource pool or cohort before comparing
the proposed explanations. The hospital calculations use a retrospective loss of
one per referral and ten per missed positive. They concern decisions on archived
records with fixed labels.
-/

namespace DDF.UnifiedReality.CrossLayerSpine.CrossLayerConstraintDiscovery

open DDF.Reality.TypedBridgeConstitution
open DDF.Reality.CanonicalPurposeTower (CanonicalNode)
open DDF.Groundings.QuantumInfoEntropyDPIBridge
open DDF.Groundings.PhyslibClassicalMechanicsBridge
open DDF.Groundings.MathlibModelTheorySemanticsBridge

/-- A more discriminating alarm on the same input states needs another channel. -/
theorem alarm_gain_refutes_pure_compression {I S A : Type*}
    [Fintype I] [DecidableEq I] [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A]
    {α : ℝ} (hα : 1 ≤ α) (sensor : CPTPMap I S) (alarm : CPTPMap I A) (ρ σ : MState I)
    (gain : D̃_ α(sensor ρ‖sensor σ) < D̃_ α(alarm ρ‖alarm σ)) :
    ¬ sensor.IsDegradableTo alarm :=
  fun h => gain.not_ge (degradable_contracts_sandwichedRenyi hα sensor alarm h ρ σ)

/-- Two recipients of the same tripartite readout cannot both certify negative
conditional entropy for the same subsystem. -/
theorem incompatible_quantum_certificates_by_monogamy {A B C : Type*}
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C]
    (ρ : MState (A × B × C)) (ab : qConditionalEnt ρ.assoc'.traceRight < 0) :
    ¬ qConditionalEnt ρ.SWAP.assoc.traceLeft.SWAP < 0 :=
  (quantum_entanglement_monogamy_conditional_entropy ρ ab).le.not_gt

section Stein
open NNReal Topology ResourcePretheory FreeStateTheory UnitalPretheory UnitalFreeStateTheory
open scoped Prob OptimalHypothesisRate ENNReal

/-- Both tolerances select the same unique finite exponent through the common
resource-distance sequence for the preparation. -/
theorem stein_shared_exponent_two_tolerances {ι : Type*} [UnitalFreeStateTheory ι] {i : ι}
    (ρ : MState (H i)) (ε₁ ε₂ : Prob) (h₁ : 0 < ε₁ ∧ ε₁ < 1) (h₂ : 0 < ε₂ ∧ ε₂ < 1) :
    ∃! d : ℝ≥0,
      Filter.atTop.Tendsto (fun n ↦ Prob.negLog (β_ ε₁(ρ ⊗ᵣ^[n]‖IsFree)) / n) (𝓝 d) ∧
      Filter.atTop.Tendsto (fun n ↦ Prob.negLog (β_ ε₂(ρ ⊗ᵣ^[n]‖IsFree)) / n) (𝓝 d) ∧
      Filter.atTop.Tendsto (fun n ↦ (⨅ σ ∈ IsFree, 𝐃(ρ ⊗ᵣ^[n]‖σ)) / n) (𝓝 d) := by
  obtain ⟨a, ha, ra⟩ := quantum_asymptotic_distinguishability_eq_resource_entropy ρ ε₁ h₁
  obtain ⟨b, hb, rb⟩ := quantum_asymptotic_distinguishability_eq_resource_entropy ρ ε₂ h₂
  have eq : (a : ℝ≥0∞) = b := tendsto_nhds_unique ra rb
  obtain rfl : a = b := ENNReal.coe_injective eq
  exact ⟨a, ⟨ha, hb, ra⟩, fun d hd => ENNReal.coe_injective (tendsto_nhds_unique hd.2.2 ra)⟩
end Stein

open DDF.FrontierDiscovery.QuantumSteinLemmaFiniteBlocklength
open DDF.Foundations.InformationAndCoding
open DDF.Interop.MathlibKLDataProcessing

/-- On n independent samples an audit with controlled type-I error has a strictly
positive type-II error floor. A proposed clearance below it refutes that test. -/
theorem finite_testing_clearance_floor {X : Type*} [Fintype X] {p q : X → ℝ}
    (hp : IsProbabilityOn Finset.univ p) (hq : IsProbabilityOn Finset.univ q)
    (hs : SupportIncluded Finset.univ p q) (n : ℕ) (T : Test (Fin n → X))
    {ε : ℝ} (hε : ε < 1) (calibrated : alpha (iid p n) T ≤ ε) :
    let floor := Real.exp (-((n : ℝ) * klNats p q + Real.binEntropy ε) / (1 - ε))
    0 < floor ∧ floor ≤ beta (iid q n) T := by
  refine ⟨Real.exp_pos _, ?_⟩
  simpa only [iid_kl hp hs] using
    beta_lower (iid_prob hp n) (iid_prob hq n) (iid_support hp hs n) T hε calibrated

/-- Demand reaches the staffing limit at an interior time before the observed overflow. -/
theorem continuous_staffing_capacity_crossing (demand : ℝ → ℝ) (capacity start overflow : ℝ)
    (times : start < overflow) (hc : ContinuousOn demand (Set.Icc start overflow))
    (below : demand start < capacity) (above : capacity < demand overflow) :
    ∃ t ∈ Set.Ioo start overflow, demand t = capacity := by
  obtain ⟨t, h₀, h₁, he⟩ :=
    (continuum_regime_validity_ceiling demand capacity start overflow times hc below above).1
  exact ⟨t, ⟨h₀, h₁⟩, he⟩

/-- With the same finite carrier for slots and claimants, a missing credit forces
two distinct slots to name the same claimant. Successor omits zero on ℕ. -/
theorem finite_credit_collision_vs_infinite_horizon {A : Type} [Fintype A]
    (credit : A → A) (claimant : A) (omitted : ∀ slot, credit slot ≠ claimant) :
    (∃ x y, x ≠ y ∧ credit x = credit y) ∧
    Function.Injective Nat.succ ∧ (∀ n, Nat.succ n ≠ 0) := by
  refine ⟨?_, Nat.succ_injective, Nat.succ_ne_zero⟩
  by_contra! noCollision
  have inj : Function.Injective credit := fun {x y} h => by
    by_contra hne
    exact noCollision x y hne h
  obtain ⟨x, hx⟩ := finite_injective_surjective_vs_infinite_countermodel.1 A credit inj claimant
  exact omitted x hx

open DDF.Biology.GeneRegulatoryNetworksAndHomeostasis

/-- An observed deviation from the predicted signed tracking error falsifies the
constant-target feedback recurrence on this same trajectory. -/
theorem care_tracking_model_falsified (x : ℕ → ℝ) (gain target : ℝ) (n : ℕ)
    (drift : x n - target ≠ (1 - gain) ^ n * (x 0 - target)) :
    ¬ ∀ k, x (k + 1) = feedback gain target (x k) := by
  intro recurrence
  have hn := congrFun (trajectory_unique recurrence) n
  exact drift (by rw [hn]; exact signed_error gain target (x 0) n)

open DDF.FrontierDiscovery.TypedMoralRepairHallBoundary
open DDF.FrontierDiscovery.HallMarriageNonFungibleAllocationBoundary (Feasible)

/-- The same Hall shortfall refutes any civic, institutional or theological promise
entailing repair with these eligible units now. Later dates and added eligible
stock have different eligibility maps. -/
theorem refute_promised_repair {W L E : Type*} [DecidableEq L] [DecidableEq E]
    (localStock : W → Finset L) (outside : W → Finset E) (S : Finset W)
    (shortfall : (S.biUnion localStock).card + (S.biUnion outside).card < S.card)
    {promise : Prop} (immediate : promise → Feasible (combinedElig localStock outside)) :
    ¬ promise := fun h =>
  shortfall.not_ge ((combined_repair_feasible_iff_hall_sum localStock outside).mp (immediate h) S)

/-! ## External UCI Heart cohorts

B marks exercise-induced angina or ST depression of at least one. S marks chest
pain type 1 or 2. Missing entries do not activate the corresponding flag.
Positive means the archived diagnosis is greater than zero. Rows below follow
(B,S) = (false,false), (false,true), (true,false), (true,true).
-/

abbrev HeartRule := Bool → Bool → Bool

structure HeartCell where
  negative : Nat
  positive : Nat
  deriving DecidableEq, Repr

structure HeartCohort where
  neither : HeartCell
  symptom : HeartCell
  biomarker : HeartCell
  both : HeartCell
  deriving DecidableEq, Repr

def hungary : HeartCohort := ⟨⟨63,20⟩, ⟨90,4⟩, ⟨20,74⟩, ⟨15,8⟩⟩
def switzerland : HeartCohort := ⟨⟨3,39⟩, ⟨2,5⟩, ⟨3,70⟩, ⟨0,1⟩⟩
def vaLongBeach : HeartCohort := ⟨⟨23,46⟩, ⟨10,4⟩, ⟨16,93⟩, ⟨2,6⟩⟩

private def HeartCell.add (x y : HeartCell) : HeartCell :=
  ⟨x.negative + y.negative, x.positive + y.positive⟩

private def HeartCohort.add (x y : HeartCohort) : HeartCohort :=
  ⟨x.neither.add y.neither, x.symptom.add y.symptom,
    x.biomarker.add y.biomarker, x.both.add y.both⟩

def pooledHeart := (hungary.add switzerland).add vaLongBeach

theorem pooled_heart_cells :
    pooledHeart = ⟨⟨89,105⟩, ⟨102,13⟩, ⟨39,237⟩, ⟨17,15⟩⟩ := rfl

def HeartCohort.total (c : HeartCohort) (f : HeartCell → Bool → Nat) (r : HeartRule) : Nat :=
  f c.neither (r false false) + f c.symptom (r false true) +
    f c.biomarker (r true false) + f c.both (r true true)

def referrals (c : HeartCohort) : HeartRule → Nat :=
  c.total fun cell action => if action then cell.negative + cell.positive else 0

def misses (c : HeartCohort) : HeartRule → Nat :=
  c.total fun cell action => if action then 0 else cell.positive

def siteLoss (c : HeartCohort) (r : HeartRule) := referrals c r + 10 * misses c r
def heartLoss := siteLoss pooledHeart
def allRefer : HeartRule := fun _ _ => true
def combined : HeartRule := fun b s => b || s
def biomarkerOnly : HeartRule := fun b _ => b
def symptomOnly : HeartRule := fun _ s => s

theorem heart_external_site_sizes :
    referrals hungary allRefer = 294 ∧ referrals switzerland allRefer = 123 ∧
    referrals vaLongBeach allRefer = 200 ∧ referrals pooledHeart allRefer = 617 := by decide

/-- Evaluation of an arbitrary rule is determined by its four actions. -/
private theorem checkRules {P : HeartRule → Prop}
    (all : ∀ a b c d : Bool, P (fun x y =>
      if x then (if y then d else c) else (if y then b else a))) (r : HeartRule) : P r := by
  have h := all (r false false) (r false true) (r true false) (r true true)
  convert h using 1
  funext x y
  cases x <;> cases y <;> rfl

theorem optimal_heart_policy (refer : HeartRule) :
    617 ≤ heartLoss refer ∧ (heartLoss refer = 617 ↔ ∀ b s, refer b s = true) := by
  dsimp only [heartLoss]
  rw [pooled_heart_cells]
  apply checkRules (r := refer)
  decide

/-- Tie at 115/13. Above this cost, avoiding the 13 misses pays for 115 extra referrals. -/
theorem heart_combined_vs_biomarker_crossover (missCost : ℚ) :
    (referrals pooledHeart combined : ℚ) + missCost * misses pooledHeart combined <
      referrals pooledHeart biomarkerOnly + missCost * misses pooledHeart biomarkerOnly ↔
      115 / 13 < missCost := by
  rw [pooled_heart_cells]
  change 423 + missCost * 105 < 308 + missCost * 118 ↔ _
  constructor <;> intro h <;> linarith

theorem heart_site_reversal_hungary :
    (siteLoss hungary biomarkerOnly = 357 ∧ siteLoss hungary combined = 411 ∧
      siteLoss hungary biomarkerOnly < siteLoss hungary combined) ∧
    (siteLoss switzerland combined = 471 ∧ siteLoss switzerland biomarkerOnly = 514 ∧
      siteLoss switzerland combined < siteLoss switzerland biomarkerOnly) ∧
    (siteLoss vaLongBeach combined = 591 ∧ siteLoss vaLongBeach biomarkerOnly = 617 ∧
      siteLoss vaLongBeach combined < siteLoss vaLongBeach biomarkerOnly) ∧
    heartLoss combined < heartLoss biomarkerOnly := by
  dsimp only [heartLoss]
  rw [pooled_heart_cells]
  decide

/-- The recorded logistic baseline uses additional Cleveland-trained predictors. -/
theorem heart_external_policy_losses :
    heartLoss allRefer = 617 ∧ logisticBaseline = 717 ∧ heartLoss combined = 1473 ∧
    heartLoss biomarkerOnly = 1488 ∧ heartLoss symptomOnly = 3567 := by decide

/-- The abstraction's false-negative atom is exactly the missed-positive count
for each archived policy divided by this same cohort's size. -/
theorem heart_cells_match_bridge (i : Fin 3) :
    let rule := if i = 0 then symptomOnly else if i = 1 then biomarkerOnly else combined
    (uciHeartLowerModel.kernel i).prob 1 = (misses pooledHeart rule : ℚ) / 617 := by
  fin_cases i <;> rfl

/-- For counts x,y the factor n^n / (x^x y^y) has base-two logarithm n H(Y).
Products below keep this ratio exact, including empty cells via 0^0 = 1. -/
private def entropyNumerator (c : HeartCell) : Nat :=
  (c.negative + c.positive) ^ (c.negative + c.positive)

private def entropyDenominator (c : HeartCell) : Nat :=
  c.negative ^ c.negative * c.positive ^ c.positive

private def refinementNumerator (c : HeartCohort) : Nat :=
  entropyNumerator (c.neither.add c.symptom) * entropyNumerator (c.biomarker.add c.both) *
    entropyDenominator c.neither * entropyDenominator c.symptom *
    entropyDenominator c.biomarker * entropyDenominator c.both

private def refinementDenominator (c : HeartCohort) : Nat :=
  entropyDenominator (c.neither.add c.symptom) * entropyDenominator (c.biomarker.add c.both) *
    entropyNumerator c.neither * entropyNumerator c.symptom *
    entropyNumerator c.biomarker * entropyNumerator c.both

/-- Empirical I(diagnosis; symptom | biomarker) is the difference between coarse
and refined conditional entropies, in bits per record. -/
noncomputable def symptomConditionalBits (c : HeartCohort) : ℝ :=
  Real.logb 2 ((refinementNumerator c : ℝ) / refinementDenominator c) / referrals c allRefer

/-- Compare log ratios by clearing a positive denominator and taking powers.
The proof stays symbolic so the large integer checks can use kernel arithmetic. -/
private theorem logRatioBounds (N D a b c d : Nat) (nPos : 0 < N) (dPos : 0 < D)
    (lower : 2^a * D^b < N^b) (upper : N^d < 2^c * D^d) :
    let x := Real.logb 2 ((N : ℝ) / D)
    (a : ℝ) < b * x ∧ d * x < c := by
  have hd : 0 < (D : ℝ) := by exact_mod_cast dPos
  have hn : 0 < (N : ℝ) := by exact_mod_cast nPos
  have lo : (2 : ℝ)^a < ((N : ℝ) / D)^b := by
    rw [div_pow, lt_div_iff₀ (pow_pos hd _)]
    exact_mod_cast lower
  have hi : ((N : ℝ) / D)^d < (2 : ℝ)^c := by
    rw [div_pow, div_lt_iff₀ (pow_pos hd _)]
    exact_mod_cast upper
  have base : (1 : ℝ) < 2 := by norm_num
  have hl := Real.logb_lt_logb base (pow_pos (by norm_num : (0 : ℝ) < 2) a) lo
  have hh := Real.logb_lt_logb base (pow_pos (div_pos hn hd) d) hi
  simpa only [Real.logb_pow, Real.logb_self_eq_one base, mul_one] using And.intro hl hh

private theorem roundHeartBits {x : ℝ} (h : 1536 < 25 * x ∧ 34 * x < 2089) :
    0.099575 < x / 617 ∧ x / 617 < 0.099585 := by
  constructor <;> linarith [h.1, h.2]

set_option exponentiation.threshold 2200 in
/-- Integer power comparisons certify the five-decimal rounding without floating point. -/
theorem heart_symptom_information_bits :
    0.099575 < symptomConditionalBits pooledHeart ∧ symptomConditionalBits pooledHeart < 0.099585 :=
  roundHeartBits (logRatioBounds (refinementNumerator pooledHeart) (refinementDenominator pooledHeart)
    1536 25 2089 34 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))

/-- A deterministic optimum at each referral cap. Each threshold is the pooled
number of referrals consumed by the rule selected there. -/
def bestCappedHeartRule (K : Nat) : HeartRule :=
  if 617 ≤ K then allRefer
  else if 502 ≤ K then fun b s => b || !s
  else if 470 ≤ K then fun _ s => !s
  else if 423 ≤ K then combined
  else if 308 ≤ K then biomarkerOnly
  else if 276 ≤ K then fun b s => b && !s
  else if 226 ≤ K then fun b s => b == s
  else if 194 ≤ K then fun b s => !(b || s)
  else if 147 ≤ K then symptomOnly
  else if 32 ≤ K then fun b s => b && s
  else fun _ _ => false

/-- A finite certificate for one capacity band only needs the next breakpoint.
Every rule fitting K also fits strictly below that breakpoint. -/
private theorem optimalBelow {chosen : HeartRule} {K next : Nat} (below : ¬ next ≤ K)
    (checked : ∀ a b c d : Bool,
      let r : HeartRule := fun x y => if x then (if y then d else c) else (if y then b else a)
      referrals pooledHeart r < next → heartLoss chosen ≤ heartLoss r)
    (r : HeartRule) : referrals pooledHeart r ≤ K → heartLoss chosen ≤ heartLoss r :=
  checkRules (P := fun rule => referrals pooledHeart rule ≤ K → heartLoss chosen ≤ heartLoss rule)
    (fun a b c d h => checked a b c d (lt_of_le_of_lt h (Nat.lt_of_not_ge below))) r

/-- Complete loss frontier, including the zero-cap and unrestricted endpoints. -/
theorem best_capped_heart_rule_optimal (K : Nat) :
    referrals pooledHeart (bestCappedHeartRule K) ≤ K ∧
    ∀ r, referrals pooledHeart r ≤ K → heartLoss (bestCappedHeartRule K) ≤ heartLoss r := by
  constructor
  · unfold bestCappedHeartRule
    split_ifs <;> first | assumption | exact Nat.zero_le _
  · unfold bestCappedHeartRule
    split_ifs with h617 h502 h470 h423 h308 h276 h226 h194 h147 h32
    · exact fun r _ => (optimal_heart_policy r).1
    · exact optimalBelow h617 (by decide)
    · exact optimalBelow h502 (by decide)
    · exact optimalBelow h470 (by decide)
    · exact optimalBelow h423 (by decide)
    · exact optimalBelow h308 (by decide)
    · exact optimalBelow h276 (by decide)
    · exact optimalBelow h226 (by decide)
    · exact optimalBelow h194 (by decide)
    · exact optimalBelow h147 (by decide)
    · exact optimalBelow h32 (by decide)

/-- Under caps from 502 through 616, referring everyone except the symptom-only cell
is globally optimal at 632. Every feasible biomarker-only decision costs at least
1488. The extra symptom observation can therefore change the optimal action. -/
def skipSymptomOnly : HeartRule := fun b s => b || !s

theorem heart_capacity_constrained_frontier (K : Nat) (cap : K < 617) :
    ¬ referrals pooledHeart allRefer ≤ K ∧
    (502 ≤ K → referrals pooledHeart skipSymptomOnly ≤ K ∧ heartLoss skipSymptomOnly = 632 ∧
      (∀ r, referrals pooledHeart r ≤ K → heartLoss skipSymptomOnly ≤ heartLoss r) ∧
      (∀ f : Bool → Bool, referrals pooledHeart (fun b _ => f b) ≤ K →
        1488 ≤ heartLoss (fun b _ => f b))) := by
  dsimp only [heartLoss]
  rw [pooled_heart_cells]
  refine ⟨Nat.not_le_of_lt cap, fun low => ⟨low, rfl, ?_, ?_⟩⟩
  · intro r
    apply checkRules (r := r)
    intro a b c d
    cases a <;> cases b <;> cases c <;> cases d <;> first
      | exact fun _ => by decide
      | exact fun h => False.elim ((Nat.not_le_of_lt cap) h)
  · intro f
    have bounds : ∀ a b : Bool,
        referrals ⟨⟨89, 105⟩, ⟨102, 13⟩, ⟨39, 237⟩, ⟨17, 15⟩⟩ (fun x _ => if x then b else a) ≤ K →
        1488 ≤ siteLoss ⟨⟨89, 105⟩, ⟨102, 13⟩, ⟨39, 237⟩, ⟨17, 15⟩⟩ (fun x _ => if x then b else a) := by
      intro a b
      cases a <;> cases b <;> first
        | exact fun _ => by decide
        | exact fun h => False.elim ((Nat.not_le_of_lt cap) h)
    have eq : (fun x : Bool => if x then f true else f false) = f := by
      funext x
      cases x <;> rfl
    simpa only [show ((fun x _ => if x then f true else f false) : HeartRule) =
      (fun x _ => f x) from congrArg (fun g : Bool → Bool => fun b (_ : Bool) => g b) eq] using
      bounds (f false) (f true)

open DDF.FrontierDiscovery

/-- Under exact harmonic intervention step ratios `1 - 1 / (i + 2)`, no positive
history-ratio floor survives across the panel. -/
theorem no_positive_floor_for_harmonic_interventions {Ω Site : Type*}
    [MeasurableSpace Ω] {firstHuman : ℕ}
    (panel : FifthHingePreHumanAnimalPainAndFullHiddenness.PainPanel Ω Site firstHuman)
    (design biology : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure design] [MeasureTheory.IsProbabilityMeasure biology]
    (rival : ∀ n, 0 < biology.real (panel.history n))
    (hstep : ∀ i, 0 < design.real (panel.history i) →
      FifthHingePreHumanAnimalPainAndFullHiddenness.stepRatio design biology
        (panel.history i) (panel.episode i).event = 1 - (1 : ℝ) / ((i : ℝ) + 2)) :
    ¬ ∃ L > 0, ∀ n, L ≤ FifthHingePreHumanAnimalPainAndFullHiddenness.likelihoodRatio
      design biology (panel.history n) (rival n) := by
  rw [VanishingRateMiracleSummabilityDichotomy.positive_floor_iff_summable_interventions
    panel design biology (fun i => (1 : ℝ) / ((i : ℝ) + 2))
    VanishingRateMiracleSummabilityDichotomy.harmonic_rate_bounds rival hstep]
  exact VanishingRateMiracleSummabilityDichotomy.harmonic_rate_not_summable

/-- Because persistent internal entropy decrease forces `1 < b.budget`, no
embodied organism has export budget at or below one, and a unit exploration
grant leaves strictly positive residual threat capacity while separating the
two translated signals. -/
theorem embodied_budget_exceeds_unit_and_supports_exploration
    (b : DDF.UnifiedReality.CrossLayerSpine.LifeToMindAndLanguage.Embodiment) (prior : ℝ) :
    ¬ b.budget ≤ 1 ∧
    ∃ a : DDF.MindAndLanguage.PredictiveMindAndAttention.Allocation
        DDF.MindAndLanguage.PredictiveMindAndAttention.Channel b.budget,
      0 < a.grant .threat ∧
      b.prediction (a.grant .exploration) prior (fun _ => false) ≠
        b.prediction (a.grant .exploration) prior (fun _ => true) := by
  have hgt : 1 < b.budget := b.budget_gt_one
  obtain ⟨a, hthreat, hsep, _⟩ := b.prediction_separation prior zero_lt_one hgt.le
  exact ⟨not_le.mpr hgt, a, by linarith, hsep⟩

/-- Both names are resolved by Lean at the point of registration. -/
private def transfer (id : String) (source target : CanonicalNode) (law result : Lean.Name)
    (kind : TransferKind) (excluded : List String) (effect alternatives regime : String) :
    ConstraintTransfer :=
  ⟨id, source, target, law.toString, result.toString, kind, excluded, effect, alternatives, regime⟩

def crossLayerConstraintTransfers : List ConstraintTransfer :=
  [ transfer "XFER.ALARM" .informationalQuantumSubstrate .r4_regulatoryTarget
      ``degradable_contracts_sandwichedRenyi ``alarm_gain_refutes_pure_compression .forbids
      ["post-processing alone"] "Distinguishability cannot grow."
      "An independent sensor or changed preparation." "Same input pair and Rényi order at least one."
  , transfer "XFER.MONOGAMY" .informationalQuantumSubstrate .r2_causalRole
      ``quantum_entanglement_monogamy_conditional_entropy ``incompatible_quantum_certificates_by_monogamy .forbids
      ["two negative conditional entropies"] "One recipient bounds the other."
      "Classical correlated readouts." "Two marginals of one tripartite state."
  , transfer "XFER.STEIN" .informationalQuantumSubstrate .r2_causalRole
      ``quantum_asymptotic_distinguishability_eq_resource_entropy ``stein_shared_exponent_two_tolerances .shapes
      ["tolerance-dependent limiting exponent"] "Fixes asymptotic testing rate."
      "Different finite-sample errors." "One resource theory and two interior tolerances."
  , transfer "XFER.TEST" .informationalQuantumSubstrate .r7_consciousWelfare
      ``beta_lower ``finite_testing_clearance_floor .prices
      ["clearance below the type-II floor"] "Sample size and KL limit clearance."
      "More samples or more informative observations." "Independent finite samples with included support."
  , transfer "XFER.STAFF" .r1_disposition .r4_regulatoryTarget
      ``continuum_regime_validity_ceiling ``continuous_staffing_capacity_crossing .shapes
      ["unbroken subcapacity operation"] "A staffed limit is reached before overflow."
      "Capacity changes and discontinuous arrivals." "Continuous demand and fixed capacity."
  , transfer "XFER.CREDIT" .r2_causalRole .r8_moralObligation
      ``finite_injective_surjective_vs_infinite_countermodel ``finite_credit_collision_vs_infinite_horizon .leavesOpen
      ["collision-free incomplete finite credit"] "One slot per claimant bounds coverage."
      "Successor on an infinite ledger." "Endomorphism of the same ledger."
  , transfer "XFER.TRACK" .r4_regulatoryTarget .r7_consciousWelfare
      ``signed_error ``care_tracking_model_falsified .forbids
      ["the specified exact recurrence"] "Gain and initial state fix the trace."
      "Noise, time-varying targets or alternate feedback." "Fixed target, exact observation and constant gain."
  , transfer "XFER.REPAIR" .r2_causalRole .r8_moralObligation
      ``combined_repair_feasible_iff_hall_sum ``refute_promised_repair .forbids
      ["immediate matching on deficient stock"] "Each bearer requires an eligible distinct unit."
      "Delayed repair or additional eligible outside stock." "One date and two specified eligibility maps."
  , transfer "XFER.HEART" .r7_consciousWelfare .r8_moralObligation
      ``pooled_heart_cells ``optimal_heart_policy .shapes
      ["a lower-loss pooled two-flag rule"] "At miss cost ten the optimum refers all 617."
      "Different losses, capacities or populations." "Archived external cohort, deterministic two-flag rules."
  , transfer "XFER.CAP" .r4_regulatoryTarget .r7_consciousWelfare
      ``pooled_heart_cells ``heart_capacity_constrained_frontier .prices
      ["refer everyone below capacity 617"] "Symptom information lowers loss at caps 502 through 616."
      "Other caps, predictors or allocation within a cell." "One referral per selected record."
  , transfer "XFER.CROSSOVER" .r7_consciousWelfare .r8_moralObligation
      ``pooled_heart_cells ``heart_combined_vs_biomarker_crossover .prices
      ["cost-independent preference for the combined rule"] "115 extra referrals avoid 13 misses."
      "Alternative valuations of a missed case." "Same pooled cohort and unit referral cost."
  , transfer "XFER.SITE" .r2_causalRole .r7_consciousWelfare
      ``pooled_heart_cells ``heart_site_reversal_hungary .leavesOpen
      ["uniform site ordering of the two policies"] "The Hungary stratum reverses the pooled comparison."
      "Independent validation elsewhere." "Retrospective hospital strata at miss cost ten."
  , transfer "XFER.CLONING" .informationalQuantumSubstrate .r2_causalRole
      ``GisinMassarCloningVsPointerBroadcasting.gisin_massar_1toM_cloning_bound ``GisinMassarCloningVsPointerBroadcasting.gisin_massar_optimal_feasibility_iff .prices
      ["above-ceiling universal cloning"] "Multiplicity caps achievable fidelity."
      "Copying commuting pointer states." "Universal qubit cloning in the specified channel class."
  , transfer "XFER.GAP" .r1_disposition .r9_ultimateTelos
      ``RecycledMatterHallObstructionAndGapTrilemma.matter_anchored_return_forces_hall ``RecycledMatterHallObstructionAndGapTrilemma.embodied_gap_coupled_trilemma_impossibility .forbids
      ["jointly satisfying the embodied gap trilemma"] "Matching and continuity constrain return."
      "Realizations relaxing a trilemma premise." "The specified gap and material eligibility conditions."
  , transfer "XFER.TAIL" .r1_disposition .r9_ultimateTelos
      ``VanishingRateMiracleSummabilityDichotomy.positive_floor_iff_summable_interventions ``no_positive_floor_for_harmonic_interventions .shapes
      ["positive history-ratio floor for harmonic interventions"] "Summability controls the tail budget."
      "Summable vanishing rates." "Matched panel, positive support and exact step ratios."
  , transfer "XFER.CONTEXT" .informationalQuantumSubstrate .layer0Ground
      ``DDF.UnifiedReality.DomainSynthesisBridges.QuantumAndPhysicsBridge.grounded_context_limits ``DDF.UnifiedReality.DomainSynthesisBridges.QuantumAndPhysicsBridge.strict_grounded_context_limits .forbids
      ["joint context-independent sign certificates"] "A grounding path must preserve the records it warrants."
      "Context-sensitive records." "Grounding adequacy and the specified square or GHZ targets."
  , transfer "XFER.BODY" .r1_disposition .r6_organismicGoal
      ``DDF.UnifiedReality.CrossLayerSpine.LifeToMindAndLanguage.Embodiment.budget_gt_one ``embodied_budget_exceeds_unit_and_supports_exploration .prices
      ["export budget at or below one"] "Persistent internal decrease requires extra entropy export."
      "Other production rates and windows." "Unit production, strict internal decrease, fixed window."
  ]

theorem transfer_catalog_verified :
    (crossLayerConstraintTransfers.map ConstraintTransfer.bridgeId).Nodup ∧
    crossLayerConstraintTransfers.length = 17 ∧
    ∀ k : TransferKind, (crossLayerConstraintTransfers.map ConstraintTransfer.kind).contains k := by
  refine ⟨by decide, rfl, ?_⟩
  intro k
  cases k <;> decide

/-- The master audit retains the hypotheses and conclusions of each registered
discovery. Its projections can be used independently by downstream consumers. -/
structure CrossLayerDiscoveryAudit : Prop where
  catalog : type_of% (@transfer_catalog_verified)
  alarm : type_of% (@alarm_gain_refutes_pure_compression.{0, 0, 0})
  monogamy : type_of% (@incompatible_quantum_certificates_by_monogamy.{0, 0, 0})
  sharedExponent : type_of% (@stein_shared_exponent_two_tolerances.{0, 0})
  finiteClearance : type_of% (@finite_testing_clearance_floor.{0})
  staffing : type_of% (@continuous_staffing_capacity_crossing)
  finiteLedger : type_of% (@finite_credit_collision_vs_infinite_horizon)
  care : type_of% (@care_tracking_model_falsified)
  repair : type_of% (@refute_promised_repair.{0, 0, 0})
  siteSizes : type_of% (@heart_external_site_sizes)
  rawCells : type_of% (@pooled_heart_cells)
  bridge : type_of% (@heart_cells_match_bridge)
  unrestricted : type_of% (@optimal_heart_policy)
  losses : type_of% (@heart_external_policy_losses)
  crossover : type_of% (@heart_combined_vs_biomarker_crossover)
  sites : type_of% (@heart_site_reversal_hungary)
  informationBits : type_of% (@heart_symptom_information_bits)
  capacity : type_of% (@heart_capacity_constrained_frontier)
  allCaps : type_of% (@best_capped_heart_rule_optimal)

theorem crossLayerConstraintDiscovery_master_verified : CrossLayerDiscoveryAudit where
  catalog := @transfer_catalog_verified
  alarm := @alarm_gain_refutes_pure_compression
  monogamy := @incompatible_quantum_certificates_by_monogamy
  sharedExponent := @stein_shared_exponent_two_tolerances
  finiteClearance := @finite_testing_clearance_floor
  staffing := @continuous_staffing_capacity_crossing
  finiteLedger := @finite_credit_collision_vs_infinite_horizon
  care := @care_tracking_model_falsified
  repair := @refute_promised_repair
  siteSizes := @heart_external_site_sizes
  rawCells := @pooled_heart_cells
  bridge := @heart_cells_match_bridge
  unrestricted := @optimal_heart_policy
  losses := @heart_external_policy_losses
  crossover := @heart_combined_vs_biomarker_crossover
  sites := @heart_site_reversal_hungary
  informationBits := @heart_symptom_information_bits
  capacity := @heart_capacity_constrained_frontier
  allCaps := @best_capped_heart_rule_optimal

end DDF.UnifiedReality.CrossLayerSpine.CrossLayerConstraintDiscovery
