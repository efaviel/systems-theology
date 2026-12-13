/- Discipline: Systems Theology | Elijah Faviel -/
import DDF.UnifiedReality.MetaphysicsAndTheology.FourPillarsAndSharedBudgetCoupling
import DDF.UnifiedReality.JusticeAndInstitutions.MultiGenerationalInstitutionalAntiDecay
import DDF.Economics.DebtUsuryAndJubileeResetDynamics
import DDF.Reality.TypedBridgeConstitution
import DDF.UnifiedReality.HingesAndCalibration.EmpiricalRealDataCrossLayer
import DDF.Meta.KernelHygieneAndVacuityAudit

/-!
# Sardex Clearing, Jubilee Leverage, and Household Scarcity Calibration

Within **systems theology**, this module provides two
strictly unit-separated empirical calibrations linked into DDF's institutional escrow and
household budget-wall models, preserving explicit bridge-tier honesty throughout.

## For Mathematical & Formal-Methods Researchers

- **Empirical Mutual-Credit Cycle Clearing (Sardex 2019 Replay):** Transcribes exact published
  rational statistics from Fleischman, Dini & Littera (2020) (`3,199` firms, `138,378` invoices,
  `23.1%` mean monthly value cleared vs. `40.2%` invoice-count denominator) into
  `ClearingBatch` and proves both exact gross-leverage reduction (preserving every net creditor
  position while releasing `28x` cleared value in external escrow) and the sharp structural
  wall that cycle clearing alone cannot eliminate net-deficit debtors, who still require timely
  Jubilee cadence (`1 ≤ tMax`) to prevent unbounded collateral growth.
- **Empirical Scarcity Bandwidth & Household Consent Squeeze:** Calibrates the shared
  thermo-cash-care household budget wall (`SharedHouseholdBudget`) against published cognitive
  scarcity and debt-health measurements, proving exact inhabited squeeze and restoration regimes
  (`occupiedAt_iff`, `affordable_restoration`, `forced_squeeze`), Fréchet partial-identification
  bounds (`harvest_gain_partial_identification`), and sensitivity error margins.
- **Strict Bridge-Tier Audit (`retrospective_bridge_warrants`):** Formalizes
  `BridgeAuditRecord` tiers separating `.sharedStructuralLaw`, `.empiricalCausalBridge` (with
  explicit Rubenstein `L^1` error and `registeredForecast = none`), and `.analogyOnly` (proving
  that composition with an unmeasured score-to-cap conversion absorbs back to `.analogyOnly`).
  Certified by a complete monomorphic master structure covering every public theorem with
  zero omissions and 6 direct-pruned transfers.

## For Systems Theologians & Biblical Scholars

- **Systems-Theology Architecture:** Exemplifies Rules 2, 4, and 10 of systems theology: real
  empirical data from mutual-credit clearing (Sardex) and household scarcity studies are wired
  directly into the formal verification engine without overclaiming; every unmeasured unit
  conversion is explicitly flagged as `.analogyOnly`, and neither study is falsely presented as
  a prospective DDF intervention.
- **Scriptural Resonances (Structural & Theological):** Offered strictly as structural and
  theological resonance rather than deductive exegesis from ZFC, the finding that mutual
  clearing releases systemic liquidity yet still leaves net-deficit households trapped unless
  periodic debt relief intervenes echoes Leviticus 25 (Jubilee debt and land release protecting
  vulnerable households from permanent squeeze), Luke 16:10-12 (faithful stewardship of honest
  ledgers), and Deuteronomy 17:14-20 alongside 1 Samuel 8:10-18 (guarding households against
  compounding extractive burdens).
- **Epistemic Boundary:** All empirical rationals transcribe published study precision or
  explicitly derived calculations; strict inequalities apply to the calibrated mathematical
  model, and retrospective bridge tiers remain explicitly separated from prospective registered
  forecasts.

## Calibration Scope Note

In systems theology these are two calibrations with different units. Invoice value prices
the debt-dependent part of a model escrow. Correct Raven items scale the total resources
of a hypothetical household. Neither study followed a DDF intervention. All empirical
rationals below transcribe the precision of the published statistic or are identified as
calculations from those statistics. Strict inequalities refer to the resulting model.
-/

namespace DDF.UnifiedReality.JusticeAndInstitutions.EmpiricalSardexJubileeAndHouseholdCalibration

open Filter
open scoped BigOperators Topology
open DDF.UnifiedReality.JusticeAndInstitutions.MultiGenerationalInstitutionalAntiDecay
open DDF.UnifiedReality.MetaphysicsAndTheology.FourPillarsAndSharedBudgetCoupling
open DDF.Economics.DebtUsuryAndJubileeResetDynamics
open DDF.UnifiedReality.HingesAndCalibration.EmpiricalRealDataCrossLayer (frechet_unreached_impaired_bounds oddsLift)
open DDF.Physics.InformationThermodynamicsAndLife
open DDF.Economics.InequalityGiniAtkinsonAndPovertyFloors
open DDF.UnifiedReality.MindBioAndFormation.ThermoBioEconCoupling
open DDF.CorruptionAndFormation.GenerationalTraumaAndTransmission
open DDF.MindAndLanguage.PredictiveMindAndAttention
open DDF.LawAndEthics.ContractConsentCoercionAndDuress
open DDF.UnifiedReality.MindBioAndFormation.ImmunologyTraumaConsentSafeguarding
open DDF.Reality.CanonicalPurposeTower
open DDF.Reality.TypedBridgeConstitution

inductive StudyDesign where
  | administrative_observational
  | natural_experiment
  | randomized_vignette_observational_stratum
  | observational_meta_analysis
  deriving DecidableEq

inductive SamplingUnit where
  | firm | farmer | shopper | paper
  deriving DecidableEq

/-- The sampling unit belongs to the cited series. Each payload gives its own denominators. -/
structure EmpiricalDatasetRecord (Measurements : Type) where
  citation : String
  design : StudyDesign
  sampleSize : ℕ
  unit : SamplingUnit
  positiveSample : 0 < sampleSize
  measurements : Measurements

/-! ## 1. Net positions, gross obligations and collateral -/

structure SardexMeasurements where
  invoices : ℕ
  euroEquivalent : ℚ
  monthlyValueShare : Fin 12 → ℚ
  /-- Mean monthly share of invoice value cleared in clearing-alone replay (`23.1%`). -/
  meanValueShare : ℚ
  /-- Mean monthly share of invoice count at least partly settled (`40.2%`, distinct count denominator). -/
  meanInvoiceShare : ℚ
  /-- Approximate value-share center in the abstract for the separate combined-credit simulation (`~50%`). -/
  combinedShareApprox : ℚ

/-- Tomaž Fleischman, Paolo Dini and Giuseppe Littera (2020), “Liquidity-Saving through
Obligation-Clearing and Mutual Credit: An Effective Monetary Innovation for SMEs in Times
of Crisis”, Journal of Risk and Financial Management 13(12), 295, §§2.1 and 2.2, Table 1.
https://doi.org/10.3390/jrfm13120295

The annual 2019 Sardex business-to-business extract supplies the firm count, transaction
count and euro-equivalent volume. The authors replay monthly clearing on those invoices.
The two reported means average monthly percentages. The second counts invoices at least
partly settled. The abstract gives the separate combined-credit simulation as approximately
one half. Only the clearing-alone table supplies the fraction used in the graph. Actual Sardex
balances carry zero interest (§4.2). The positive-interest ledger below is an external model.
-/
def sardex : EmpiricalDatasetRecord SardexMeasurements where
  citation := "Fleischman, Dini & Littera (2020), JRFM 13(12), 295, §2 and Table 1. doi:10.3390/jrfm13120295"
  design := .administrative_observational
  unit := .firm
  sampleSize := 3199
  positiveSample := by decide
  measurements :=
    { invoices := 138378
      euroEquivalent := 3102597797 / 100
      monthlyValueShare := fun m => (match m.val with
        | 0 => 237 | 1 => 204 | 2 => 212 | 3 => 232 | 4 => 246 | 5 => 246
        | 6 => 237 | 7 => 186 | 8 => 248 | 9 => 238 | 10 => 228 | _ => 263 : ℚ) / 1000
      meanValueShare := 231 / 1000
      meanInvoiceShare := 402 / 1000
      combinedShareApprox := 1 / 2 }

structure NationalClearing where
  operatingYear : ℕ
  euroCleared : ℚ
  gdpShare : ℚ
  registeredFirmShare : ℚ

/-- Fleischman, Dini & Littera (2020), JRFM 13(12), 295, §1.2, Fig. 2 and accompanying
administrative totals. Slovenia, 2012. The denominators for the two percentages are
national GDP and registered firms, respectively. https://doi.org/10.3390/jrfm13120295 -/
def slovenia2012 : EmpiricalDatasetRecord NationalClearing :=
  ⟨"Fleischman, Dini & Littera (2020), JRFM 13(12), 295, §1.2, Fig. 2. doi:10.3390/jrfm13120295",
   .administrative_observational, 14000, .firm, by decide, ⟨2012, 683000000, 189 / 10000, 83 / 1000⟩⟩

/-- Fleischman, Dini & Littera (2020), JRFM 13(12), 295, §1.2, Fig. 2 and accompanying
administrative totals. Slovenia, 2019. https://doi.org/10.3390/jrfm13120295 -/
def slovenia2019 : EmpiricalDatasetRecord NationalClearing :=
  ⟨slovenia2012.citation, .administrative_observational, 2700, .firm, by decide,
    ⟨2019, 209000000, 5 / 1000, 12 / 1000⟩⟩

abbrev clearingFraction : ℚ := sardex.measurements.meanValueShare

/-- The Slovenian crisis-year system cleared more euros and a larger share of GDP, yet
euros per participating firm were higher in the later year. These per-firm means use the
reported totals at their published precision. For e of independent error in each GDP
share, the ordering is strict up to exactly 139/20000 of GDP. The Sardex denominators
are invoice value and invoice count, respectively. -/
theorem clearing_denominators_and_national_comparison (e : ℚ) :
    clearingFraction = 231/1000 ∧ sardex.measurements.meanInvoiceShare = 402/1000 ∧
    slovenia2019.measurements.euroCleared < slovenia2012.measurements.euroCleared ∧
    slovenia2012.measurements.euroCleared / slovenia2012.sampleSize = 341500/7 ∧
    slovenia2019.measurements.euroCleared / slovenia2019.sampleSize = 2090000/27 ∧
    slovenia2012.measurements.euroCleared / slovenia2012.sampleSize <
      slovenia2019.measurements.euroCleared / slovenia2019.sampleSize ∧
    (slovenia2019.measurements.gdpShare + e < slovenia2012.measurements.gdpShare - e ↔
      e < 139/20000) := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, ?_⟩
  norm_num [slovenia2019, slovenia2012]
  constructor <;> intro h <;> linarith

/-- The entry at (i,j) is owed by i to j. Incoming less outgoing is the creditor position. -/
def netPosition {n : ℕ} (w : Fin n → Fin n → ℚ) (i : Fin n) : ℚ :=
  (∑ j, w j i) - ∑ j, w i j

def gross {n : ℕ} (w : Fin n → Fin n → ℚ) : ℚ := ∑ i, ∑ j, w i j

/-- A feasible clearing decomposes each invoice into a surviving and a cancelled weight.
The cancelled part is a nonnegative circulation. Overlapping trade cycles are allowed. -/
structure ClearingBatch (n : ℕ) where
  surviving : Fin n → Fin n → ℚ
  cancelled : Fin n → Fin n → ℚ
  surviving_nonneg : ∀ i j, 0 ≤ surviving i j
  cancelled_nonneg : ∀ i j, 0 ≤ cancelled i j
  balanced : ∀ i, netPosition cancelled i = 0

def ClearingBatch.original {n : ℕ} (b : ClearingBatch n) (i j : Fin n) : ℚ :=
  b.surviving i j + b.cancelled i j

private theorem clearing_accounts {n : ℕ} (b : ClearingBatch n) :
    (∀ i, netPosition b.surviving i = netPosition b.original i) ∧
    gross b.original = gross b.surviving + gross b.cancelled := by
  constructor
  · intro i
    have h := b.balanced i
    simp only [netPosition, ClearingBatch.original, Finset.sum_add_distrib] at h ⊢
    linarith
  · simp only [gross, ClearingBatch.original, Finset.sum_add_distrib]

/-- Clearing reduces the invoice principal carried by the state. -/
noncomputable def nettedState (s : GenerationState) : GenerationState :=
  { s with debt := (1 - (clearingFraction : ℝ)) * s.debt
           debt_pos := mul_pos (by norm_num [clearingFraction, sardex]) s.debt_pos }

/-- A gross-prefunding policy escrows all invoice face value before clearing.
`MultiGenerationalInstitutionalAntiDecay` also charges fixed amounts for budget and drift.
The debt component falls in the calibrated proportion, and the total external reserve falls
by 28 times the value cleared. Every creditor retains its net position. -/
theorem empirical_mutual_credit_cycle_clearing_reduces_gross_leverage
    {n : ℕ} (b : ClearingBatch n) (s : GenerationState) (external : s.funding = .external)
    (principal_eq : s.debt = (gross b.original : ℝ))
    (calibrated : gross b.cancelled = clearingFraction * gross b.original) :
    (∀ i, netPosition b.surviving i = netPosition b.original i) ∧
    gross b.surviving = (1 - clearingFraction) * gross b.original ∧
    gross b.surviving < gross b.original ∧
    (nettedState s).debt = (gross b.surviving : ℝ) ∧
    s.committedReserve - (nettedState s).committedReserve = 28 * (gross b.cancelled : ℝ) ∧
    (nettedState s).committedReserve < s.committedReserve := by
  obtain ⟨net, total⟩ := clearing_accounts b
  have posR : (0 : ℝ) < (gross b.original : ℝ) := principal_eq ▸ s.debt_pos
  have pos : 0 < gross b.original := by exact_mod_cast posR
  have reduced : gross b.surviving = (1 - clearingFraction) * gross b.original := by
    rw [calibrated] at total
    linarith
  have cut : 0 < gross b.cancelled := calibrated ▸ mul_pos (by decide +kernel) pos
  have debtEq : (nettedState s).debt = (gross b.surviving : ℝ) := by
    rw [reduced, Rat.cast_mul, Rat.cast_sub, Rat.cast_one, ← principal_eq]
    rfl
  have changeR : s.debt = (nettedState s).debt + (gross b.cancelled : ℝ) := by
    rw [principal_eq, debtEq]
    exact_mod_cast total
  have saving : s.committedReserve - (nettedState s).committedReserve = 28 * (gross b.cancelled : ℝ) := by
    rw [s.committedReserve_eq external, (nettedState s).committedReserve_eq external,
      GenerationState.gain, GenerationState.gain, abs_of_pos s.debt_pos,
      abs_of_pos (nettedState s).debt_pos]
    change 28 * (max 0 s.budget + s.debt + |s.drift| + 2) -
      28 * (max 0 s.budget + (nettedState s).debt + |s.drift| + 2) = _
    linarith
  have cutR : (0 : ℝ) < (gross b.cancelled : ℝ) := by exact_mod_cast cut
  exact ⟨net, reduced, by linarith, debtEq, saving, by linarith⟩

/-- A debtor whose net interest bill exceeds service capacity keeps a positive liability
under every feasible cycle removal. With surviving outflow as principal, every feasible
unassisted schedule diverges. Zero cadence requires unbounded escrow. One reserve covers
all timely positive Jubilee cadences. For a positive remaining principal, a capital
payment above the strict threshold permits finite payoff with cash left each period. -/
theorem cycle_clearing_cannot_eliminate_net_deficit_debtors
    {n : ℕ} (b : ClearingBatch n) (i : Fin n) (I : MultiGenInstitution)
    (principal_eq : I.principal = ((∑ j, b.surviving i j : ℚ) : ℝ))
    (shortfall : I.capacity < I.rate * -(netPosition b.original i : ℝ)) :
    netPosition b.surviving i = netPosition b.original i ∧
    0 < -netPosition b.original i ∧
    -netPosition b.original i ≤ ∑ j, b.surviving i j ∧
    (∀ pay, Feasible I.capacity pay → Tendsto (debt I.rate I.principal pay) atTop atTop) ∧
    (∀ B : ℝ, ∃ g, B < (I.state 0 .expander .external g).committedReserve) ∧
    0 < I.tMax ∧
    (∃ M : ℝ, ∀ T, 0 < T → T ≤ I.tMax → ∀ g,
      (I.state T .expander .external g).committedReserve ≤ M) ∧
    0 < I.principal - I.capacity / I.rate ∧
    (∀ x : ℝ, I.rate * (I.principal - x) < I.capacity ↔ I.principal - I.capacity / I.rate < x) ∧
    (∀ x : ℝ, x < I.principal →
      ((∃ pay, Feasible I.capacity pay ∧
        (∀ t, 0 ≤ debt I.rate (I.principal - x) pay t ∧ 0 < surplus I.capacity pay t) ∧
        ∃ N, ∀ t ≥ N, debt I.rate (I.principal - x) pay t = 0 ∧ pay t = 0) ↔
        I.principal - I.capacity / I.rate < x)) := by
  have net := (clearing_accounts b).1 i
  have income := Finset.sum_nonneg (s := Finset.univ) (fun j _ => b.surviving_nonneg j i)
  have floor : -netPosition b.original i ≤ ∑ j, b.surviving i j := by
    rw [← net]
    simp only [netPosition]
    linarith
  have floorR : -(netPosition b.original i : ℝ) ≤ I.principal := by
    rw [principal_eq]
    exact_mod_cast floor
  have trap := shortfall.trans_le (mul_le_mul_of_nonneg_left floorR I.rate_pos.le)
  have threshold : I.capacity / I.rate < I.principal :=
    (div_lt_iff₀ I.rate_pos).2 (by linarith)
  have drift := I.delta_pos_iff.mpr (Or.inr threshold)
  have capacity := (mul_nonneg I.rate_pos.le I.serviced_nonneg).trans I.affordable
  have deficitR : 0 < -(netPosition b.original i : ℝ) :=
    (mul_pos_iff_of_pos_left I.rate_pos).mp (capacity.trans_lt shortfall)
  have timely := I.tMax_pos drift
  have one := I.ledger_to_escrow_coupling drift Nat.zero_lt_one timely
  obtain ⟨M, bounded⟩ := I.uniform_jubilee_collateral drift
  refine ⟨net, by exact_mod_cast deficitR, floor, fun pay hp =>
    (debt_trap_escape_impossibility I.rate_pos hp trap).2.2, one.2, timely,
    ⟨M, fun _ hT ht => bounded hT ht⟩, sub_pos.mpr threshold, ?_, ?_⟩
  · intro x
    rw [mul_comm I.rate, ← lt_div_iff₀ I.rate_pos]
    constructor <;> intro h <;> linarith
  · intro x hx
    rw [finite_payoff_iff I.rate_pos (sub_pos.mpr hx)]
    constructor <;> intro h <;> linarith

/-- A normalized three-firm witness. The units realize the published fraction with one
triangle and one residual invoice. They are model units and have no firm-level provenance. -/
def triangleBatch : ClearingBatch 3 where
  surviving i j := if i = 0 ∧ j = 1 then 769 else 0
  cancelled i j := if j = i + 1 then 77 else 0
  surviving_nonneg i j := by split_ifs <;> norm_num
  cancelled_nonneg i j := by split_ifs <;> norm_num
  balanced := by decide +kernel

/-! ## 2. Household resources and the bandwidth proxy -/

structure HarvestMeasurements where
  ravenPairs : ℕ
  ravenItems : ℕ
  ravenBefore : ℚ
  ravenAfter : ℚ
  stroopTimePairs : ℕ
  secondsBefore : ℚ
  secondsAfter : ℚ
  stroopErrorPairs : ℕ
  errorsBefore : ℚ
  errorsAfter : ℚ

/-- Anandi Mani, Sendhil Mullainathan, Eldar Shafir and Jiaying Zhao (2013), “Poverty
Impedes Cognitive Function”, Science 341(6149), 976 to 980, Table 1 panel B, column 1,
Fig. 4 and field-study text. https://doi.org/10.1126/science.1238041

The study follows 464 Tamil Nadu sugarcane farmers. Each task has its own paired
respondent count. Means below are raw means, in correct items, seconds and errors.
Harvest/payment timing supplies within-farmer variation. Retesting and seasonal
confounding matter when interpreting a change in group means as a personal effect.
-/
def harvest : EmpiricalDatasetRecord HarvestMeasurements :=
  ⟨"Mani, Mullainathan, Shafir & Zhao (2013), Science 341(6149), 976 to 980, Table 1B. doi:10.1126/science.1238041",
   .natural_experiment, 464, .farmer, by decide,
   ⟨460, 10, 435 / 100, 545 / 100, 452, 14605 / 100, 13183 / 100, 453, 593 / 100, 516 / 100⟩⟩

structure MallScores where
  compatible : ℚ
  incompatible : ℚ

structure MallMeasurements where
  easyRepairUSD : ℕ
  hardRepairUSD : ℕ
  lowHard : MallScores
  lowEasy : MallScores
  highHard : MallScores
  highEasy : MallScores
  ravenBetweenIncomeEasyT : ℚ
  ravenBetweenIncomeHardT : ℚ
  ravenWithinLowT : ℚ
  ravenWithinHighT : ℚ

/-- Mani, Mullainathan, Shafir & Zhao (2013), Science 341(6149), 976 to 980, experiment 1,
Fig. 1 and accompanying tests, https://doi.org/10.1126/science.1238041. Their “Response
to Comment on ‘Poverty Impedes Cognitive Function’”, Science 342(6163), 1169-e (2013),
Table 2, prints all eight accuracy cells for the same experiment.
https://doi.org/10.1126/science.1246799

New Jersey shoppers were randomized to hypothetical costs. Income group was observed.
The eight means measure spatial compatibility. For Raven the original figure plots
the group means and its text reports the exact printed t contrasts. Degrees of freedom
are 50 (easy), 47 (hard), 49 (lower income) and 48 (higher income).
-/
def mall : EmpiricalDatasetRecord MallMeasurements :=
  ⟨"Mani et al. (2013), Science, experiment 1, doi:10.1126/science.1238041, and response Table 2, doi:10.1126/science.1246799",
   .randomized_vignette_observational_stratum, 101, .shopper, by decide,
   ⟨150, 1500, ⟨74/100, 53/100⟩, ⟨91/100, 75/100⟩, ⟨92/100, 81/100⟩, ⟨91/100, 87/100⟩,
    13/100, 321/100, 263/100, 56/100⟩⟩

structure PooledOdds where
  studies : ℕ
  people : ℕ
  estimate : ℚ
  lower95 : ℚ
  upper95 : ℚ
  ci_ordered : lower95 ≤ estimate ∧ estimate ≤ upper95
  lower95_pos : 0 < lower95

structure DebtHealthMeasurements where
  mentalDisorder : PooledOdds
  depression : PooledOdds
  disorderWithoutDebt : ℚ
  disorderWithDebt : ℚ

/-- Thomas Richardson, Peter Elliott and Ronald Roberts (2013), “The relationship between
personal unsecured debt and mental and physical health: a systematic review and
meta-analysis”, Clinical Psychology Review 33(8), 1148 to 1162, Table 1.
https://doi.org/10.1016/j.cpr.2013.08.009

The review counts papers. Each pooled endpoint has its own study count, participant
count, odds ratio and 95% interval. The last two fractions use the published counts for
mental disorder. A meta-analytic odds ratio can differ from the crude table odds ratio.
Selection, heterogeneity and reverse causation limit causal interpretation.
-/
def debtHealth : EmpiricalDatasetRecord DebtHealthMeasurements :=
  ⟨"Richardson, Elliott & Roberts (2013), Clinical Psychology Review 33(8), 1148 to 1162, Table 1. doi:10.1016/j.cpr.2013.08.009",
   .observational_meta_analysis, 65, .paper, by decide,
   ⟨⟨7, 33961, 324/100, 291/100, 360/100, by decide +kernel, by decide +kernel⟩,
    ⟨4, 33987, 277/100, 250/100, 307/100, by decide +kernel, by decide +kernel⟩,
    5212/29783, 1754/4178⟩⟩

/-- The equal-weight monthly value mean rounds to the reported Sardex value share.
Each Sardex figure (`23.1%` mean monthly invoice value cleared, `40.2%` mean monthly
invoice count at least partly settled, and `~50%` combined-credit simulation) uses a
distinct denominator or simulation regime, so they are recorded separately without
ordering them on one monotone effectiveness scale. The remaining comparisons use each
series' own denominators. -/
theorem record_consistency :
    let monthlyMean := (∑ m : Fin 12, sardex.measurements.monthlyValueShare m) / 12
    monthlyMean = 2777/12000 ∧ |monthlyMean - clearingFraction| = 5/12000 ∧
    |monthlyMean - clearingFraction| < 1/2000 ∧
    sardex.sampleSize = 3199 ∧
    sardex.measurements.invoices = 138378 ∧
    sardex.measurements.euroEquivalent = 3102597797/100 ∧
    slovenia2019.measurements.registeredFirmShare = 12/1000 ∧
    slovenia2012.measurements.registeredFirmShare = 83/1000 ∧
    slovenia2019.measurements.registeredFirmShare < slovenia2012.measurements.registeredFirmShare ∧
    clearingFraction = 231/1000 ∧
    sardex.measurements.meanInvoiceShare = 402/1000 ∧
    sardex.measurements.combinedShareApprox = 1/2 ∧
    harvest.measurements.ravenPairs ≤ harvest.sampleSize ∧
    harvest.measurements.stroopTimePairs ≤ harvest.sampleSize ∧
    harvest.measurements.stroopErrorPairs ≤ harvest.sampleSize ∧
    debtHealth.measurements.disorderWithoutDebt = 5212/29783 ∧
    debtHealth.measurements.disorderWithDebt = 1754/4178 ∧
    29783 + 4178 = debtHealth.measurements.mentalDisorder.people := by
  decide +kernel

/-- Fractional reduction in the published mean correct Raven score relative to post-harvest. -/
def scarcityTax : ℚ := 1 - harvest.measurements.ravenBefore / harvest.measurements.ravenAfter

/-- Scaling a model resource cap by the relative Raven score is a transfer assumption.
A second context tests its descriptive fit below. Both datasets measure cognition. Caregiver time, trauma reset and consent belong to the model. -/
def preBudget (attenuation : ℚ) : ℚ := 12 * (1 - scarcityTax + attenuation)

/-- These three cells and the remaining mass form a probability table with the
published pre-harvest and post-harvest item accuracies as its marginals. -/
def harvestItemCoupling (lost gained both : ℚ) : Prop :=
  0 ≤ lost ∧ 0 ≤ gained ∧ 0 ≤ both ∧ lost + gained + both ≤ 1 ∧
  lost + both = harvest.measurements.ravenBefore / harvest.measurements.ravenItems ∧
  gained + both = harvest.measurements.ravenAfter / harvest.measurements.ravenItems

/-- The income split, ceiling and retest issues were debated by J. M. Wicherts and
A. Zand Scholten (2013), “Comment on ‘Poverty Impedes Cognitive Function’”, Science
342(6163), 1169-d, https://doi.org/10.1126/science.1246680, and by Mani et al. in their
reply, https://doi.org/10.1126/science.1246799. Leandro S. Carvalho, Stephan Meier and
Stephanie W. Wang (2016), “Poverty and Economic Decision-Making: Evidence from Changes
in Financial Resources at Payday”, American Economic Review 106(2), 260 to 284,
found no cognitive-task difference in their randomized US payday comparison.
https://doi.org/10.1257/aer.20140481

Here a hypothetical coupling of random scored items has the two reported average
correct-answer rates as marginals. The increase identifies a lower bound on newly
correct items. Nested correct answers attain the marginal bound. Independent correct
answers attain the stronger bound under nonpositive association. -/
theorem harvest_gain_partial_identification :
    (∀ {lost gained both : ℚ}, 0 ≤ lost →
      lost + both = harvest.measurements.ravenBefore / harvest.measurements.ravenItems →
      gained + both = harvest.measurements.ravenAfter / harvest.measurements.ravenItems →
      11/100 ≤ gained ∧ (both ≤ (109/200 : ℚ) * (87/200) → 12317/40000 ≤ gained)) ∧
    (∃ lost both, harvestItemCoupling lost (11/100) both) ∧
    (∃ lost both, harvestItemCoupling lost (12317/40000) both ∧ both = (109/200) * (87/200)) := by
  refine ⟨?_, ⟨0, 87/200, ?_⟩, ⟨7917/40000, 9483/40000, ?_, by decide +kernel⟩⟩
  · intro lost gained both hlost pre post
    have bounds := frechet_unreached_impaired_bounds hlost post pre
    norm_num [harvest] at bounds ⊢
    exact bounds
  all_goals unfold harvestItemCoupling; decide +kernel

noncomputable section

def householdBath := ReservoirFlux.unitBath 2 (by norm_num)
def householdCohort : Finset Unit := {()}
def householdFloor (_ : Unit) : ℝ := 10
def householdIncome (_ : Unit) : ℝ := 8
def householdLoss (_ : Unit) : ℝ := 1

/-- The household, thermal window and cash-service terms are fixed across both regimes.
The model numbers come from the `FourPillarsAndSharedBudgetCoupling` household witness. The
restored cap of 12 places the proxy-scaled low cap strictly inside the inhabited squeeze
interval. -/
def sameFamily (B : SharedHouseholdBudget) : Prop :=
  B.flux = householdBath ∧ B.a = 0 ∧ B.b = 1 ∧ B.kappa = 1

def keepsSolvency (B : SharedHouseholdBudget) : Prop :=
  ProtectedPayoff householdCohort householdFloor householdIncome householdLoss B.E_cash (1/2) 4

/-- The care resource can serve both functions as in the reusable-care household convention. -/
def restoredAt (cap : ℝ) : Prop :=
  ∃ (B : SharedHouseholdBudget) (s : Support) (a : Allocation Channel B.E_care),
    sameFamily B ∧ B.E_total = cap ∧ keepsSolvency B ∧
    squeezeHouseholdEnv.equilibrium ≤ a.grant .threat ∧ s.source = .caregiver ∧
    (s.available : ℝ) ≤ max 0 (B.E_care - squeezeHouseholdEnv.equilibrium) ∧
    ValidConsent ((mkHouseholdDecision a (1/2)).record affirmativeResponse) ∧
    squeezeHouseholdEnv.buffered squeezeHouseholdEnv.equilibrium s.buffer = squeezeHouseholdEnv.baseline

def squeezedAt (cap : ℝ) : Prop :=
  ∀ (B : SharedHouseholdBudget) (s : Support) (a : Allocation Channel B.E_care),
    sameFamily B → B.E_total = cap → keepsSolvency B →
    squeezeHouseholdEnv.equilibrium ≤ a.grant .threat →
    (s.available : ℝ) ≤ max 0 (B.E_care - squeezeHouseholdEnv.equilibrium) →
    (∀ response : Response, ¬ ValidConsent ((mkHouseholdDecision a (1/2)).record response)) ∧
    squeezeHouseholdEnv.buffered squeezeHouseholdEnv.equilibrium s.buffer ≠ squeezeHouseholdEnv.baseline

/-- Satisfiability of all premises of the universal squeeze, with actual caregiver support. -/
def occupiedAt (cap : ℝ) : Prop :=
  ∃ (B : SharedHouseholdBudget) (s : Support) (a : Allocation Channel B.E_care),
    sameFamily B ∧ B.E_total = cap ∧ keepsSolvency B ∧ s.source = .caregiver ∧
    squeezeHouseholdEnv.equilibrium ≤ a.grant .threat ∧
    (s.available : ℝ) ≤ max 0 (B.E_care - squeezeHouseholdEnv.equilibrium)

private theorem thermal_cost : 1 * (householdBath.temperature * householdBath.entropyExport 0 1) = 2 := by
  norm_num [householdBath, ReservoirFlux.entropyExport, ReservoirFlux.unitBath]

private theorem family_thermal {B : SharedHouseholdBudget} (family : sameFamily B) : B.E_thermo = 2 := by
  obtain ⟨hf, ha, hb, hk⟩ := family
  unfold SharedHouseholdBudget.E_thermo
  rw [hf, ha, hb, hk]
  exact thermal_cost

private theorem family_costs :
    povertyGap householdCohort householdFloor (fun i => householdIncome i - householdLoss i) = 3 ∧
    squeezeHouseholdEnv.equilibrium = 2 ∧ squeezeHouseholdEnv.retention = 1/2 := by
  norm_num [povertyGap, shortfall, householdCohort, householdFloor, householdIncome, householdLoss, squeezeHouseholdEnv,
    DDF.CorruptionAndFormation.GenerationalTraumaAndTransmission.Environment.equilibrium]

/-- Above the common wall, `FourPillarsAndSharedBudgetCoupling` constructs a solvent budget
with caregiver support and a valid affirmative response for this family. -/
theorem affordable_restoration {cap : ℝ} (above : 10 < cap) : restoredAt cap := by
  obtain ⟨gap, eqm, retention⟩ := family_costs
  have wall := (shared_energy_thermo_cash_care_consent_wall
    (Fact := Unit) (Exit := Unit) (Resource := Unit) householdCohort householdFloor householdIncome householdLoss
    (by norm_num : (0 : ℝ) < 1/2) (by norm_num : (0 : ℝ) < 4) squeezeHouseholdEnv
    (by linarith : 0 < squeezeHouseholdEnv.equilibrium)
    (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num : (1/2 : ℝ) < 1)).2
  obtain ⟨B, s, a, hf, ha, hb, hk, hcap, caregiver, solvent, locked, valid, _, _, avail, reset⟩ :=
    wall householdBath (a := 0) (b := 1) (κ := 1) (E_tot := cap) (by norm_num) (by norm_num) (by
      rw [thermal_cost, gap, eqm, retention]
      norm_num
      exact above)
  exact ⟨B, s, a, ⟨hf, ha, hb, hk⟩, hcap, solvent, locked, caregiver, avail.le, valid, reset⟩

/-- Two thermal units and two threat units leave strictly more than five cash units
exactly when the solvent, threat-locked household can occupy the cap. -/
theorem occupiedAt_iff (cap : ℝ) : occupiedAt cap ↔ 9 < cap := by
  obtain ⟨gap, eqm, _⟩ := family_costs
  constructor
  · rintro ⟨B, s, a, family, hcap, solvent, _, locked, avail⟩
    have floor := (shared_budget_squeeze_forces_care_and_consent_collapse B
      householdCohort householdFloor householdIncome householdLoss
      (by norm_num : (0 : ℝ) < 1/2) (by norm_num : (0 : ℝ) < 4) solvent squeezeHouseholdEnv s
      (by norm_num : (1/2 : ℝ) < 1) a locked (mkHouseholdDecision a (1/2)) (fun h => h)
      (by linarith) avail).1
    rw [family_thermal family, gap, eqm, hcap] at floor
    linarith
  · intro enough
    let B : SharedHouseholdBudget :=
      { flux := householdBath, a := 0, b := 1, hab := by norm_num, kappa := 1, kappa_nonneg := by norm_num
        E_total := cap, E_cash := cap - 4, E_care := 2
        E_cash_nonneg := by linarith, E_care_nonneg := by norm_num
        budget_conservation := by rw [thermal_cost]; linarith }
    let a : Allocation Channel B.E_care := reflectionPlan 2 0 le_rfl (by norm_num)
    let s : Support := ⟨.caregiver, 1, 1, 0⟩
    refine ⟨B, s, a, ⟨rfl, rfl, rfl, rfl⟩, rfl, ?_, rfl, ?_, ?_⟩
    · unfold keepsSolvency
      rw [protectedCash_iff _ _ _ _ _ _ _ (by norm_num) (by norm_num), gap]
      change (1 / 2 : ℝ) * 4 + 3 < cap - 4
      linarith
    · change squeezeHouseholdEnv.equilibrium ≤ 2 - 0
      rw [eqm]
      norm_num
    · exact le_max_left _ _

/-- On the inhabited interval (9, 10], every solvent allocation satisfying the threat
lock and support ceiling loses both consent and reset. -/
theorem forced_squeeze {cap : ℝ} (enough : 9 < cap) (below : cap ≤ 10) :
    occupiedAt cap ∧ squeezedAt cap := by
  refine ⟨(occupiedAt_iff cap).2 enough, ?_⟩
  intro B s a family hcap solvent locked avail
  obtain ⟨gap, eqm, retention⟩ := family_costs
  apply (shared_budget_squeeze_forces_care_and_consent_collapse B
    householdCohort householdFloor householdIncome householdLoss
    (by norm_num : (0 : ℝ) < 1/2) (by norm_num : (0 : ℝ) < 4) solvent squeezeHouseholdEnv s
    (by norm_num : (1/2 : ℝ) < 1) a locked (mkHouseholdDecision a (1/2)) (fun h => h)
    (by linarith) avail).2.2.2
  rw [family_thermal family, gap, eqm, retention, hcap]
  norm_num
  exact below

private theorem restored_allocation {cap : ℝ} (h : restoredAt cap) : occupiedAt cap ∧ ¬ squeezedAt cap := by
  obtain ⟨B, s, a, family, total, solvent, locked, caregiver, avail, valid, _⟩ := h
  exact ⟨⟨B, s, a, family, total, solvent, caregiver, locked, avail⟩,
    fun squeezed => (squeezed B s a family total solvent locked avail).1 affirmativeResponse valid⟩

private theorem household_regimes (cap : ℝ) :
    (restoredAt cap ↔ 10 < cap) ∧ ((occupiedAt cap ∧ squeezedAt cap) ↔ cap ∈ Set.Ioc 9 10) := by
  refine ⟨⟨?_, affordable_restoration⟩, ⟨?_, fun ⟨lo, hi⟩ => forced_squeeze lo hi⟩⟩
  · intro h
    obtain ⟨occ, possible⟩ := restored_allocation h
    exact lt_of_not_ge fun hi => possible (forced_squeeze ((occupiedAt_iff cap).1 occ) hi).2
  · rintro ⟨occ, squeezed⟩
    exact ⟨(occupiedAt_iff cap).1 occ,
      le_of_not_gt fun hi => (restored_allocation (affordable_restoration hi)).2 squeezed⟩

/-- The identical model family admits both actual consent and reset after harvest.
At the scaled pre-harvest cap a solvent allocation exists, and every solvent partition
under the same threat and caregiver constraints fails both tests. -/
theorem empirical_scarcity_tax_drives_household_into_consent_squeeze :
    scarcityTax = 22/109 ∧ preBudget 0 = 1044/109 ∧ preBudget 0 < 10 ∧
    restoredAt 12 ∧ occupiedAt (preBudget 0 : ℝ) ∧ squeezedAt (preBudget 0 : ℝ) := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel,
    affordable_restoration (by norm_num), forced_squeeze ?_ ?_⟩ <;>
    norm_num [preBudget, scarcityTax, harvest]

end

/-! ## 3. Perturbation bounds and retrospective bridge warrants -/

/-- A signed shift is subtracted from the clearing fraction. The two endpoints are
sharp for a strict saving and a strictly positive remainder on any positive ledger. -/
theorem clearing_sensitivity (offset g : ℚ) (positive : 0 < g) :
    ((1 - (clearingFraction - offset)) * g < g ↔ offset < 231/1000) ∧
    (0 < (1 - (clearingFraction - offset)) * g ↔ -(769/1000) < offset) := by
  have fraction : clearingFraction = 231/1000 := by decide +kernel
  rw [fraction]
  constructor
  · conv_lhs => rhs; rw [← one_mul g]
    rw [mul_lt_mul_iff_left₀ positive]
    constructor <;> intro h <;> linarith
  · rw [mul_pos_iff_of_pos_right positive]
    constructor <;> intro h <;> linarith

/-- Offsets in (-(21/436), 23/654] support a solvent household and force both losses.
At the lower endpoint the threat lock is infeasible. Above the upper endpoint a
restored allocation exists. Offsets are measured in fractions of the restored budget. -/
theorem scarcity_attenuation_frontier (offset : ℚ) :
    (preBudget offset < 10 ↔ offset < 23/654) ∧
    (preBudget offset = 10 ↔ offset = 23/654) ∧
    (restoredAt (preBudget offset : ℝ) ↔ 23/654 < offset) ∧
    (occupiedAt (preBudget offset : ℝ) ↔ -(21/436 : ℝ) < offset) ∧
    ((occupiedAt (preBudget offset : ℝ) ∧ squeezedAt (preBudget offset : ℝ)) ↔
      -(21/436) < offset ∧ offset ≤ 23/654) := by
  have tax : scarcityTax = 22/109 := by decide +kernel
  have value : preBudget offset = 12 * (1 - 22/109 + offset) := by rw [preBudget, tax]
  have floor_cast : -(21/436 : ℝ) = ((-(21/436) : ℚ) : ℝ) := by norm_num
  obtain ⟨restore, squeeze⟩ := household_regimes (preBudget offset : ℝ)
  rw [restore, squeeze, occupiedAt_iff, Set.mem_Ioc, floor_cast, Rat.cast_lt]
  norm_cast
  rw [value]
  refine ⟨?_, ?_, ?_, ?_, and_congr ?_ ?_⟩ <;> constructor <;> intro h <;> linarith

/-- Vary the restored cap C while keeping the published Raven ratio fixed. The lower
cutoff is feasibility of a solvent, threat-locked allocation. The upper cutoff is
the last baseline cap whose scaled allocation must lose both consent and reset. -/
theorem baseline_cap_sensitivity (C : ℝ) :
    let cap := (1 - (scarcityTax : ℝ)) * C
    (cap ∈ Set.Ioc 9 10 ↔ 327/29 < C ∧ C ≤ 1090/87) ∧
    ((occupiedAt cap ∧ squeezedAt cap) ↔ 327/29 < C ∧ C ≤ 1090/87) ∧
    (C ≤ 327/29 → ¬ occupiedAt cap) ∧ (1090/87 < C → restoredAt cap) := by
  intro cap
  have scale : 1 - (scarcityTax : ℝ) = 87/109 := by norm_num [scarcityTax, harvest]
  have value : cap = 87/109 * C := by rw [← scale]
  have band : cap ∈ Set.Ioc 9 10 ↔ 327/29 < C ∧ C ≤ 1090/87 := by
    rw [Set.mem_Ioc, value]
    apply and_congr <;> constructor <;> intro h <;> linarith
  refine ⟨band, (household_regimes cap).2.trans band, ?_, ?_⟩
  · rw [occupiedAt_iff, value]
    intro low occupied
    linarith
  · rw [(household_regimes cap).1, value]
    intro high
    linarith

/-- Independent signed errors in either raw Raven mean can also be propagated before
taking their ratio. The least favorable pair increases the pre-harvest mean and
decreases the post-harvest mean. Throughout the closed squeeze box the opposite
corner gives a lower cap of 5604/611, strictly above the occupancy floor. A larger
radius permits an explicit perturbation with a restored allocation. -/
theorem raven_score_error_budget_frontier (e : ℚ) (nonnegative : 0 ≤ e)
    (denominator : e < harvest.measurements.ravenAfter) :
    ((∀ u v : ℚ, |u| ≤ e → |v| ≤ e →
      12 * (harvest.measurements.ravenBefore + u) / (harvest.measurements.ravenAfter + v) < 10) ↔
      e < 23/220) ∧
    (e ≤ 23/220 → ∀ u v : ℚ, |u| ≤ e → |v| ≤ e →
      let cap : ℝ := ((12 * (harvest.measurements.ravenBefore + u) /
        (harvest.measurements.ravenAfter + v) : ℚ) : ℝ)
      occupiedAt cap ∧ squeezedAt cap) ∧
    (23/220 < e → restoredAt ((12 * (harvest.measurements.ravenBefore + e) /
      (harvest.measurements.ravenAfter - e) : ℚ) : ℝ)) := by
  have before : harvest.measurements.ravenBefore = 87/20 := by decide +kernel
  have after : harvest.measurements.ravenAfter = 109/20 := by decide +kernel
  rw [after] at denominator
  rw [before, after]
  have pos (v : ℚ) (hv : |v| ≤ e) : 0 < 109/20 + v := by linarith [(abs_le.mp hv).1]
  have plus : |e| ≤ e := (abs_of_nonneg nonnegative).le
  have minus : |-e| ≤ e := by simpa only [abs_neg] using plus
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · intro all
    have worst := (div_lt_iff₀ (pos _ minus)).mp (all e (-e) plus minus)
    linarith
  · intro small u v hu hv
    apply (div_lt_iff₀ (pos v hv)).2
    linarith [(abs_le.mp hu).2, (abs_le.mp hv).1]
  · intro small u v hu hv cap
    have lower : 5604/611 ≤ 12 * (87/20 + u) / (109/20 + v) :=
      (le_div_iff₀ (pos v hv)).2 (by linarith [(abs_le.mp hu).1, (abs_le.mp hv).2])
    have upper : 12 * (87/20 + u) / (109/20 + v) ≤ 10 :=
      (div_le_iff₀ (pos v hv)).2 (by linarith [(abs_le.mp hu).2, (abs_le.mp hv).1])
    apply forced_squeeze (cap := cap) <;> dsimp only [cap]
    · exact_mod_cast lt_of_lt_of_le (by norm_num : (9 : ℚ) < 5604/611) lower
    · exact_mod_cast upper
  · intro large
    apply affordable_restoration
    have h : 10 < 12 * (87/20 + e) / (109/20 - e) :=
      (lt_div_iff₀ (sub_pos.mpr denominator)).2 (by linarith)
    exact_mod_cast h

/-- Worst-case independent additive errors of magnitude e in each printed endpoint
can move a difference by 2e. A difference of two income-group contrasts can move by
4e. The endpoints are attainable by taking opposite signs in the adverse cells. The
units are correct items, seconds, errors, and accuracy fractions respectively. -/
theorem score_measurement_margins (e : ℚ) :
    (harvest.measurements.ravenBefore + e < harvest.measurements.ravenAfter - e ↔ e < 11/20) ∧
    (harvest.measurements.secondsAfter + e < harvest.measurements.secondsBefore - e ↔ e < 711/100) ∧
    (harvest.measurements.errorsAfter + e < harvest.measurements.errorsBefore - e ↔ e < 77/200) ∧
    ((mall.measurements.highEasy.compatible + e) - (mall.measurements.highHard.compatible - e) <
      (mall.measurements.lowEasy.compatible - e) - (mall.measurements.lowHard.compatible + e) ↔ e < 9/200) ∧
    ((mall.measurements.highEasy.incompatible + e) - (mall.measurements.highHard.incompatible - e) <
      (mall.measurements.lowEasy.incompatible - e) - (mall.measurements.lowHard.incompatible + e) ↔ e < 1/25) := by
  norm_num [harvest, mall]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> constructor <;> intro h <;> linarith

private theorem odds_above_baseline {p θ : ℚ} (hp : 0 < p) (hu : p < 1) (ht : 0 < θ) :
    p < oddsLift θ p ↔ 1 < θ := by
  have denom : 0 < 1 - p + θ * p := add_pos (sub_pos.mpr hu) (mul_pos ht hp)
  rw [oddsLift, lt_div_iff₀ denom]
  have factor : 0 < p * (1 - p) := mul_pos hp (sub_pos.mpr hu)
  constructor
  · intro h
    by_contra! hn
    have := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hn) factor.le
    nlinarith
  · intro h
    have := mul_pos (sub_pos.mpr h) factor
    nlinarith

/-- The no-debt mental-disorder prevalence supplies a common reference probability for
all four odds lifts. The depression calculations at that reference are standardized
examples. Additive odds-ratio shifts and positive multiplicative bias factors have
sharp thresholds at every interior baseline probability. -/
theorem debt_health_calibration (offset : ℚ) :
    let ref := debtHealth.measurements.disorderWithoutDebt
    let mental := debtHealth.measurements.mentalDisorder
    let depression := debtHealth.measurements.depression
    oddsLift mental.estimate ref = 422172/1036447 ∧ oddsLift mental.lower95 ref = 379173/993448 ∧
    oddsLift depression.estimate ref = 360931/975206 ∧ oddsLift depression.lower95 ref = 13030/37601 ∧
    ref < oddsLift mental.estimate ref ∧ oddsLift mental.estimate ref < debtHealth.measurements.disorderWithDebt ∧
    ∀ p : ℚ, 0 < p → p < 1 →
      let additive := fun (θ margin : ℚ) => 0 < θ - offset → (p < oddsLift (θ - offset) p ↔ offset < margin)
      additive mental.estimate (224/100) ∧ additive depression.estimate (177/100) ∧
      additive mental.lower95 (191/100) ∧ additive depression.lower95 (3/2) ∧
      (∀ B > 0, p < oddsLift (mental.lower95 / B) p ↔ B < 291/100) ∧
      (∀ B > 0, p < oddsLift (depression.lower95 / B) p ↔ B < 5/2) := by
  intro ref mental depression
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, ?_⟩
  intro p hp hu additive
  have shift (θ margin : ℚ) (hm : θ - 1 = margin) : additive θ margin := by
    intro positive
    rw [odds_above_baseline hp hu positive]
    constructor <;> intro h <;> linarith
  have factor (θ : ℚ) (ht : 0 < θ) : ∀ B > 0, p < oddsLift (θ / B) p ↔ B < θ := by
    intro B hB
    rw [odds_above_baseline hp hu (div_pos ht hB), lt_div_iff₀ hB, one_mul]
  refine ⟨shift _ _ (by decide +kernel), shift _ _ (by decide +kernel),
    shift _ _ (by decide +kernel), shift _ _ (by decide +kernel),
    factor _ mental.lower95_pos, ?_⟩
  rw [← show depression.lower95 = 5/2 by decide +kernel]
  exact factor _ depression.lower95_pos

/-- A binary event defined by a published value fraction or mean item accuracy.
For invoices the sampling mass is value. For scores it is answer accuracy. -/
def eventMass (p : ℚ) (lo : 0 ≤ p) (hi : p ≤ 1) : FinDist Bool where
  prob b := if b then p else 1 - p
  nonneg b := by cases b <;> simp [lo, sub_nonneg.mpr hi]
  sum_one := by simp

/-- Both distributions have the same recorded event coding. -/
def replayError (observed predicted : FinDist Bool) : ℚ :=
  l1Dist (pushforward id observed) predicted

/-- Every row strictly improves on its paired baseline. The comparison row attains
the maximum replay error and supplies the two errors in the empirical certificate. -/
structure RetrospectiveReplay (Fine Coarse : Type) where
  observed : CausalModel Bool Fine
  prediction : CausalModel Bool Coarse
  baseline : CausalModel Bool Coarse
  condition : Fine → Coarse
  onto : Function.Surjective condition
  comparisonRow : Fine
  maxError : ℚ
  nonnegative : 0 ≤ maxError
  withinTolerance : maxError ≤ maxAdmissibleRubensteinTol
  bounded : ∀ i, replayError (observed.kernel i) (prediction.kernel (condition i)) ≤ maxError
  attained : replayError (observed.kernel comparisonRow) (prediction.kernel (condition comparisonRow)) = maxError
  better : ∀ i, replayError (observed.kernel i) (prediction.kernel (condition i)) <
    replayError (observed.kernel i) (baseline.kernel (condition i))
  baselineName : String
  provenance : String
  hasProvenance : provenance ≠ ""

def RetrospectiveReplay.certificate {F C : Type} (r : RetrospectiveReplay F C) :
    EmpiricalBridgeCertificate r.observed r.prediction where
  eps := r.maxError
  epsNonneg := r.nonnegative
  epsLeTol := r.withinTolerance
  bridge :=
    { q := id, ω := r.condition, consistent := r.bounded
      nonemptyInt := ⟨r.comparisonRow⟩, qSurjective := Function.surjective_id, ωSurjective := r.onto }
  control :=
    { controlName := r.baselineName, proposedError := r.maxError
      controlError := replayError (r.observed.kernel r.comparisonRow)
        (r.baseline.kernel (r.condition r.comparisonRow))
      proposedNonneg := r.nonnegative, beatsControl := r.attained ▸ r.better r.comparisonRow }
  controlBoundToEps := rfl
  datasetRef := r.provenance
  datasetNonEmpty := r.hasProvenance

def RetrospectiveReplay.witness {F C : Type} (r : RetrospectiveReplay F C) : CertifiedEmpiricalWitness where
  O₁ := Bool
  I₁ := F
  O₂ := Bool
  I₂ := C
  M₁ := r.observed
  M₂ := r.prediction
  cert := r.certificate

/-- Table 1 of Fleischman, Dini & Littera (2020), doi:10.3390/jrfm13120295. Freeze
January's clearing share, then score the remaining months in calendar order. August
attains the largest binary L1 discrepancy. Zero clearing is the paired baseline. This
holdout is an analyst's retrospective split of the published series. -/
def sardexReplay : RetrospectiveReplay (Fin 11) Unit where
  observed := ⟨fun m => eventMass (sardex.measurements.monthlyValueShare m.succ)
    (by fin_cases m <;> decide +kernel) (by fin_cases m <;> decide +kernel)⟩
  prediction := ⟨fun _ => eventMass (sardex.measurements.monthlyValueShare 0)
    (by decide +kernel) (by decide +kernel)⟩
  baseline := ⟨fun _ => diracBool false⟩
  condition := fun _ => ()
  onto := fun _ => ⟨0, rfl⟩
  comparisonRow := 6
  maxError := 51/500
  nonnegative := by decide +kernel
  withinTolerance := by decide +kernel
  bounded := by decide +kernel
  attained := by decide +kernel
  better := by decide +kernel
  baselineName := "Zero invoice value cleared each month"
  provenance := sardex.citation
  hasProvenance := by decide +kernel

def trialScore (s : MallScores) (incompatible : Bool) : ℚ :=
  if incompatible then s.incompatible else s.compatible

/-- Transfer only the pre/post Raven ratio to lower-income easy-condition accuracy
and score the prediction against the hard-condition cells of the independent mall
sample. The competing prediction carries easy-condition accuracy forward unchanged.
Sources are Mani et al. (2013), Table 1B, doi:10.1126/science.1238041, and the same
authors' response Table 2, doi:10.1126/science.1246799. The trials here test a
descriptive prediction across two tasks. They have no measured DDF care outcome. -/
def householdReplay : RetrospectiveReplay Bool Bool where
  observed := ⟨fun t => eventMass (trialScore mall.measurements.lowHard t)
    (by cases t <;> decide +kernel) (by cases t <;> decide +kernel)⟩
  prediction := ⟨fun t => eventMass ((1 - scarcityTax) * trialScore mall.measurements.lowEasy t)
    (by cases t <;> decide +kernel) (by cases t <;> decide +kernel)⟩
  baseline := ⟨fun t => eventMass (trialScore mall.measurements.lowEasy t)
    (by cases t <;> decide +kernel) (by cases t <;> decide +kernel)⟩
  condition := id
  onto := Function.surjective_id
  comparisonRow := true
  maxError := 374/2725
  nonnegative := by decide +kernel
  withinTolerance := by decide +kernel
  bounded := by decide +kernel
  attained := by decide +kernel
  better := by decide +kernel
  baselineName := "Carry lower-income easy-scenario accuracy forward into the hard scenario"
  provenance := harvest.citation ++ " / " ++ mall.citation
  hasProvenance := by decide +kernel

/-- Higher-income shoppers reverse the lower-income accuracy comparison on both trial
types. The reversal margins are radii for independent errors in the two absolute
accuracy discrepancies. The published Raven t contrasts are larger in the hard
condition across incomes and in the lower-income group across conditions. -/
theorem retrospective_controls_and_income_limit :
    sardexReplay.certificate.eps = 51/500 ∧ sardexReplay.certificate.control.controlError = 93/250 ∧
    householdReplay.certificate.eps = 374/2725 ∧ householdReplay.certificate.control.controlError = 11/25 ∧
    (∀ m : Fin 11, replayError (sardexReplay.observed.kernel m) (sardexReplay.prediction.kernel ()) <
      replayError (sardexReplay.observed.kernel m) (sardexReplay.baseline.kernel ())) ∧
    (∀ t : Bool, replayError (householdReplay.observed.kernel t) (householdReplay.prediction.kernel t) <
      replayError (householdReplay.observed.kernel t) (householdReplay.baseline.kernel t)) ∧
    mall.measurements.ravenBetweenIncomeEasyT < mall.measurements.ravenBetweenIncomeHardT ∧
    mall.measurements.ravenWithinHighT < mall.measurements.ravenWithinLowT ∧
    ∀ (t : Bool) (e : ℚ),
      let easy := trialScore mall.measurements.highEasy t
      let hard := trialScore mall.measurements.highHard t
      (|hard - easy| + e < |hard - (1 - scarcityTax) * easy| - e ↔
        e < if t then 303/10900 else 1001/10900) := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    sardexReplay.better, householdReplay.better, by decide +kernel, by decide +kernel, ?_⟩
  intro t e
  cases t <;> norm_num [trialScore, mall, scarcityTax, harvest] <;> constructor <;> intro h <;> linarith

/-- Worst-case independent perturbations of the two L1 errors on the comparison row.
At equality the strict advantage disappears. -/
theorem control_error_margins (e : ℚ) :
    (sardexReplay.certificate.eps + e < sardexReplay.certificate.control.controlError - e ↔
       e < 27/200) ∧
    (householdReplay.certificate.eps + e < householdReplay.certificate.control.controlError - e ↔
       e < 33/218) := by
  obtain ⟨sFit, sControl, hFit, hControl, _⟩ := retrospective_controls_and_income_limit
  rw [sFit, sControl, hFit, hControl]
  constructor <;> constructor <;> intro h <;> linarith

/-! ## 4. Transfer catalog, concrete cases and kernel audit -/

private def transfer (id : String) (source target : Lean.Name) (fromNode toNode : CanonicalNode)
    (kind : TransferKind) (excludes result openQuestion regime : String) : ConstraintTransfer :=
  ⟨"XFER.W11ESH." ++ id, fromNode, toNode, source.toString, target.toString, kind,
    [excludes], result, openQuestion, regime⟩

private def escrowTransfer := transfer "ESCROW" ``GenerationState.committedReserve_eq
  ``empirical_mutual_credit_cycle_clearing_reduces_gross_leverage .r2_causalRole .r4_regulatoryTarget .prices
  "Charging the external reserve on already cleared invoice principal"
  "The saving equals the Wave 8 debt coefficient times the cancelled value."
  "External settlement rules can require a different amount of cash."
  "Fixed treasury and drift, external funding, gross-prefunded invoices"

private def deficitTransfer := transfer "DEFICIT" ``MultiGenInstitution.ledger_to_escrow_coupling
  ``cycle_clearing_cannot_eliminate_net_deficit_debtors .r4_regulatoryTarget .r5_developmentalEndpoint .forbids
  "Covering every generation of a residual net-deficit ledger with fixed external collateral at zero cadence"
  "Zero cadence exhausts any fixed reserve. One reserve covers every timely positive Jubilee cadence."
  "Service capacity and interest rates may change outside the model."
  "Positive interest on net debt exceeds feasible payment capacity"

private def squeezeTransfer := transfer "SQUEEZE" ``shared_budget_squeeze_forces_care_and_consent_collapse
  ``forced_squeeze .r4_regulatoryTarget .r8_moralObligation .forbids
  "Retaining valid consent or restoring trauma to baseline in the inhabited squeeze interval"
  "Solvency leaves insufficient care capacity under the specified threat and support constraints."
  "The score-to-resource scaling requires empirical validation."
  "Shared household cap above nine and at most ten, caregiver-limited support"

private def restoreTransfer := transfer "RESTORE" ``shared_energy_thermo_cash_care_consent_wall
  ``affordable_restoration .r4_regulatoryTarget .r7_consciousWelfare .shapes
  "Forced failure of every allocation above the calibrated restoration threshold"
  "A solvent allocation supports both an affirmative decision and restoration to baseline."
  "The allocation a family receives depends on how it distributes resources."
  "Reusable care capacity in the same household"

private def jointTransfer := transfer "JOINT" ``frechet_unreached_impaired_bounds
  ``harvest_gain_partial_identification .r2_causalRole .r6_organismicGoal .leavesOpen
  "Assigning newly correct items a share below the floor imposed by the two accuracy marginals"
  "Nested and independent answer pairs attain the two respective lower bounds."
  "The joint distribution of individual changes is unidentified."
  "A coupling of the published pre-harvest and post-harvest answer marginals"

-- The consequence mentions the record carrying this transfer. The closing audit
-- resolves its forward name and checks the imported law in its pruned proof.
private def ceilingTransfer := transfer "CEILING" ``composeBridgeTier_analogy_absorbs
  `DDF.UnifiedReality.JusticeAndInstitutions.EmpiricalSardexJubileeAndHouseholdCalibration.retrospective_bridge_warrants
  .r6_organismicGoal .r8_moralObligation .forbids
  "Promoting the unmeasured score-to-care conversion by composing it with a verified score replay"
  "Every upstream warrant composed with this conversion has analogy-only warrant."
  "The conversion from item accuracy to household resources has no measured outcome."
  "A downstream score-to-care step with analogy-only warrant"

/-- Each source is an imported theorem used directly in the pruned proof of its consequence. -/
def wave11EmpiricalSardexBudgetTransfers : List ConstraintTransfer :=
  [escrowTransfer, deficitTransfer, squeezeTransfer, restoreTransfer, jointTransfer, ceilingTransfer]

private def evaluationRecord (id label : String) (fromNode toNode : CanonicalNode)
    (evidence : CertifiedEmpiricalWitness) (links : List ConstraintTransfer) : BridgeAuditRecord where
  bridgeId := id
  label := label
  sourceNode := fromNode
  targetNode := toNode
  declaredTier := .empiricalCausalBridge
  diagnosticRubensteinError := none
  certifiedEmpirical := some evidence
  registeredForecast := none
  constraintTransfers := links

/-- Control-verified empirical replay of the eleven held-out Sardex months. -/
def sardexBridge : BridgeAuditRecord :=
  evaluationRecord "BRG.W11ESH.SARDEX" "Retrospective monthly clearing on Sardex invoices"
    .r2_causalRole .r4_regulatoryTarget sardexReplay.witness []

/-- Control-verified score replay and partial identification from harvest item marginals. -/
def householdBridge : BridgeAuditRecord :=
  evaluationRecord "BRG.W11ESH.SCORES" "Retrospective Raven to spatial-compatibility comparison"
    .r2_causalRole .r6_organismicGoal householdReplay.witness [jointTransfer]

private def structuralRecord (id label : String) (law : ConstraintTransfer) : BridgeAuditRecord where
  bridgeId := id
  label := label
  sourceNode := law.sourceNode
  targetNode := law.targetNode
  declaredTier := .sharedStructuralLaw
  diagnosticRubensteinError := none
  certifiedEmpirical := none
  registeredForecast := none
  constraintTransfers := [law]

/-- Conditional reserve saving under the external prefunding rule. -/
def escrowBridge : BridgeAuditRecord :=
  structuralRecord "BRG.W11ESH.ESCROW" "Collateral released by cycle clearing" escrowTransfer

/-- Conditional bounds on collateral for a residual debtor under the multi-generational ledger. -/
def deficitBridge : BridgeAuditRecord :=
  structuralRecord "BRG.W11ESH.DEFICIT" "Jubilee cadence and residual debt" deficitTransfer

/-- Conditional loss of consent and reset in the inhabited shared-budget interval. -/
def squeezeBridge : BridgeAuditRecord :=
  structuralRecord "BRG.W11ESH.SQUEEZE" "Household budget squeeze" squeezeTransfer

/-- Conditional existence of a restoring allocation above the shared household budget wall. -/
def restoreBridge : BridgeAuditRecord :=
  structuralRecord "BRG.W11ESH.RESTORE" "Affordable household restoration" restoreTransfer

/-- No study measured the conversion from item accuracy into care, energy or consent. -/
def householdResourceReading : BridgeAuditRecord where
  bridgeId := "BRG.W11ESH.RESOURCE"
  label := "Hypothesized conversion from relative score to effective household cap"
  sourceNode := .r6_organismicGoal
  targetNode := .r8_moralObligation
  declaredTier := .analogyOnly
  diagnosticRubensteinError := none
  certifiedEmpirical := none
  registeredForecast := none
  constraintTransfers := [ceilingTransfer]

/-- Distinguish a control-verified descriptive fit, the conditional mathematical law,
and the empirical warrant of their interpretation. No registered outcome was scored. -/
theorem retrospective_bridge_warrants :
    sardexBridge.effectiveTier = .empiricalCausalBridge ∧
    householdBridge.effectiveTier = .empiricalCausalBridge ∧
    sardexBridge.rubensteinL1Error = some (51/500) ∧
    householdBridge.rubensteinL1Error = some (374/2725) ∧
    sardexBridge.registeredForecast.isNone ∧ householdBridge.registeredForecast.isNone ∧
    sardexBridge.predictiveLikelihoodRatio = none ∧ householdBridge.predictiveLikelihoodRatio = none ∧
    householdResourceReading.effectiveTier = .analogyOnly ∧
    composeBridgeTier escrowBridge.effectiveTier sardexBridge.effectiveTier = .empiricalCausalBridge ∧
    ∀ upstream, composeBridgeTier upstream householdResourceReading.effectiveTier = .analogyOnly := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · exact (composeBridgeTier_sharedLaw_identity _).1
  · exact fun upstream => (composeBridgeTier_analogy_absorbs upstream).2

theorem transfer_catalog_exact :
    let records := [escrowBridge, deficitBridge, squeezeBridge, restoreBridge,
      sardexBridge, householdBridge, householdResourceReading]
    wave11EmpiricalSardexBudgetTransfers.length = 6 ∧
    (wave11EmpiricalSardexBudgetTransfers.map ConstraintTransfer.bridgeId).Nodup ∧
    (wave11EmpiricalSardexBudgetTransfers.all fun t => "XFER.W11ESH.".isPrefixOf t.bridgeId) = true ∧
    records.map (·.declaredTier) = [.sharedStructuralLaw, .sharedStructuralLaw, .sharedStructuralLaw,
      .sharedStructuralLaw, .empiricalCausalBridge, .empiricalCausalBridge, .analogyOnly] ∧
    records.map (·.effectiveTier) = records.map (·.declaredTier) ∧
    records.map (fun r => r.constraintTransfers.map (·.bridgeId)) =
      [["XFER.W11ESH.ESCROW"], ["XFER.W11ESH.DEFICIT"], ["XFER.W11ESH.SQUEEZE"], ["XFER.W11ESH.RESTORE"],
       [], ["XFER.W11ESH.JOINT"], ["XFER.W11ESH.CEILING"]] ∧
    records.flatMap (·.constraintTransfers) = wave11EmpiricalSardexBudgetTransfers ∧
    ∀ k : TransferKind, (wave11EmpiricalSardexBudgetTransfers.map ConstraintTransfer.kind).contains k := by
  intro records
  refine ⟨rfl, by decide +kernel, by decide +kernel, rfl, rfl, rfl, rfl, ?_⟩
  intro k
  cases k <;> decide +kernel

noncomputable section

/-- The displayed states are witnesses in normalized model units. The principal of the
second ledger is exactly the surviving liability of firm zero in the triangle. -/
def triangleEscrow : GenerationState :=
  { exampleInstitution.state 0 .expander .external 0 with debt := 1000, debt_pos := by norm_num }

def triangleInstitution : MultiGenInstitution :=
  { exampleInstitution with principal := 769, principal_gap := by norm_num [exampleInstitution] }

/-- One creditor retains its full net position on the triangle. The gross reserve
falls by 6468. The residual debtor needs unbounded collateral at zero cadence and
has a single reserve bound across all generations at the timely cadence of one. -/
theorem calibrated_triangle_witness :
    gross triangleBatch.original = 1000 ∧ gross triangleBatch.surviving = 769 ∧
    netPosition triangleBatch.original 1 = 769 ∧
    netPosition triangleBatch.surviving 1 = netPosition triangleBatch.original 1 ∧
    triangleEscrow.committedReserve - (nettedState triangleEscrow).committedReserve = 6468 ∧
    (∀ limit : ℝ, ∃ g, limit < (triangleInstitution.state 0 .expander .external g).committedReserve) ∧
    1 ≤ triangleInstitution.tMax ∧
    ∃ M : ℝ, ∀ g, (triangleInstitution.state 1 .expander .external g).committedReserve ≤ M := by
  have original : gross triangleBatch.original = 1000 := by decide +kernel
  have cancelled : gross triangleBatch.cancelled = 231 := by decide +kernel
  have clear := empirical_mutual_credit_cycle_clearing_reduces_gross_leverage triangleBatch triangleEscrow
    rfl (by rw [original]; norm_num [triangleEscrow]) (by decide +kernel)
  have owing : (∑ j, triangleBatch.surviving 0 j) = 769 := by decide +kernel
  have net : netPosition triangleBatch.original 0 = -769 := by decide +kernel
  obtain ⟨_, _, _, _, unbounded, timely, ⟨M, bounded⟩, _⟩ :=
    cycle_clearing_cannot_eliminate_net_deficit_debtors triangleBatch 0 triangleInstitution
      (by rw [owing]; norm_num [triangleInstitution])
      (by rw [net]; norm_num [triangleInstitution, exampleInstitution])
  refine ⟨original, by decide +kernel, by decide +kernel, clear.1 1, ?_, unbounded, timely,
    M, bounded 1 Nat.zero_lt_one timely⟩
  rw [clear.2.2.2.2.1, cancelled]
  norm_num

end

/-- All fields are concrete mathematical obligations or checks on named observations. -/
structure EmpiricalCalibrationResults : Prop where
  provenance : type_of% record_consistency
  nationalComparison : type_of% clearing_denominators_and_national_comparison
  clearing : type_of% (@empirical_mutual_credit_cycle_clearing_reduces_gross_leverage)
  deficit : type_of% (@cycle_clearing_cannot_eliminate_net_deficit_debtors)
  triangle : type_of% calibrated_triangle_witness
  household : type_of% empirical_scarcity_tax_drives_household_into_consent_squeeze
  affordableRestoration : type_of% (@affordable_restoration)
  forcedSqueeze : type_of% (@forced_squeeze)
  occupiedIff : type_of% occupiedAt_iff
  transitions : type_of% harvest_gain_partial_identification
  clearingMargin : type_of% clearing_sensitivity
  restorationMargin : type_of% scarcity_attenuation_frontier
  baselineCap : type_of% baseline_cap_sensitivity
  rawScoreMargin : type_of% raven_score_error_budget_frontier
  measurementMargins : type_of% score_measurement_margins
  debtOdds : type_of% debt_health_calibration
  replay : type_of% retrospective_controls_and_income_limit
  comparisonMargins : type_of% control_error_margins
  warrants : type_of% retrospective_bridge_warrants
  catalog : type_of% transfer_catalog_exact

theorem wave11_empirical_sardex_household_master : EmpiricalCalibrationResults where
  provenance := record_consistency
  nationalComparison := clearing_denominators_and_national_comparison
  clearing := @empirical_mutual_credit_cycle_clearing_reduces_gross_leverage
  deficit := @cycle_clearing_cannot_eliminate_net_deficit_debtors
  triangle := calibrated_triangle_witness
  household := empirical_scarcity_tax_drives_household_into_consent_squeeze
  affordableRestoration := @affordable_restoration
  forcedSqueeze := @forced_squeeze
  occupiedIff := occupiedAt_iff
  transitions := harvest_gain_partial_identification
  clearingMargin := clearing_sensitivity
  restorationMargin := scarcity_attenuation_frontier
  baselineCap := baseline_cap_sensitivity
  rawScoreMargin := raven_score_error_budget_frontier
  measurementMargins := score_measurement_margins
  debtOdds := debt_health_calibration
  replay := retrospective_controls_and_income_limit
  comparisonMargins := control_error_margins
  warrants := retrospective_bridge_warrants
  catalog := transfer_catalog_exact

#ddf_witness wave11_empirical_sardex_household_master :
    netPosition triangleBatch.surviving 1 = netPosition triangleBatch.original 1 ∧
    triangleEscrow.committedReserve - (nettedState triangleEscrow).committedReserve = 6468 ∧
    occupiedAt (preBudget 0 : ℝ) ∧ restoredAt 12 ∧
    composeBridgeTier householdBridge.effectiveTier householdResourceReading.effectiveTier = .analogyOnly := by
  let h := wave11_empirical_sardex_household_master
  obtain ⟨_, _, _, _, _, _, _, _, _, _, ceiling⟩ := h.warrants
  exact ⟨h.triangle.2.2.2.1, h.triangle.2.2.2.2.1, h.household.2.2.2.2.1, h.household.2.2.2.1,
    ceiling householdBridge.effectiveTier⟩

open DDF.Meta.KernelHygieneAndVacuityAudit in
#ddf_audit_frontier_module {
  label := "Empirical Sardex, Jubilee, and Household Calibration"
  master := some ``wave11_empirical_sardex_household_master
  requireMasterWitness := true
  auditNonVacuous := true
  checkAllLocalStructures := true
  transfers := AuditTransfer.ofList wave11EmpiricalSardexBudgetTransfers
  reachabilityMode := .directPruned
  bridgeIdPrefix := "XFER.W11ESH."
  requireImportedSources := true
  requireLocalTargets := true
  requireUniquePairs := true
  requireAllFourKinds := true
  expectedTransferCount := some 6
}

open Lean DDF.Meta.KernelHygieneAndVacuityAudit in
run_cmd do
  let env := (← getEnv).setExporting false
  let masterName := ``wave11_empirical_sardex_household_master
  let witnessName := ``wave11_empirical_sardex_household_master_witness_nonvacuous
  let some (.thmInfo master) := env.find? masterName | throwError "Missing master theorem"
  let some results := getStructureInfo? env ``EmpiricalCalibrationResults | throwError "Missing result fields"
  let masterUses := (pruneDeadLetsAndElims env master.value).getUsedConstants
  let mut checked : Nat := 0
  for (name, info) in env.constants.map₂.toList do
    if let .thmInfo _ := info then
      if name.getPrefix == masterName.getPrefix && !isPrivateName name && !name.isInternalDetail then
        unless name == masterName || name == witnessName || masterUses.contains name do
          throwError "The master omits {name}"
        checked := checked + 1
  unless checked == results.fieldInfo.size + 2 do
    throwError "Unexpected public theorem count {checked}, expected {results.fieldInfo.size + 2}"

end DDF.UnifiedReality.JusticeAndInstitutions.EmpiricalSardexJubileeAndHouseholdCalibration
