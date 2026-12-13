/- Discipline: Systems Theology | Elijah Faviel -/
import Mathlib.Tactic
import DDF.Sources.EmpiricalPublishedTables
import DDF.Kernel.EmpiricalCalibrationExtended
import DDF.UnifiedReality.HingesAndCalibration.EmpiricalRealDataCrossLayer
import DDF.Meta.SafeguardingFormalVerificationSuite
import DDF.UnifiedReality.MindBioAndFormation.CulpabilityTraumaAddictionGrace
import DDF.UnifiedReality.MetaphysicsAndTheology.FourPillarsAndSharedBudgetCoupling
import DDF.UnifiedReality.JusticeAndInstitutions.EmpiricalSardexJubileeAndHouseholdCalibration
import DDF.UnifiedReality.MindBioAndFormation.FlourishingSabbathHealingAndAntiBypassing
import DDF.Economics.DebtUsuryAndJubileeResetDynamics
import DDF.Economics.InequalityGiniAtkinsonAndPovertyFloors
import DDF.Reality.TypedBridgeConstitution
import DDF.Reality.CanonicalPurposeTower
import DDF.Meta.KernelHygieneAndVacuityAudit

/-!
# Disclosure-Delay Partial Identification, Safeguarding Cutoff Walls, and Two-Channel Debt Relief

This module belongs to **systems theology**, distinct from
traditional doctrinal systematization. It establishes an exact, assumption-minimal partial
identification and empirical safeguarding frontier in four parts:

1. **Part I (General Exact Manski Partial-Identification and Miscoding Breakdown Algebra):**
   Defines `PartialIDCounts` (known-yes, known-no, and unknown counts plus source and table
   locators, with zero unconstrained `Prop` fields) and exact rational `completionShare`
   (intended on valid domains `0 < c.total`, `k ≤ c.unknown`, `a ≤ c.knownYes`).
   Proves the sharp Manski interval theorem (`manski_interval_sharp`, with attainment at both
   endpoints `k = 0` and `k = c.unknown` plus strict monotonicity in `k`), the exact
   strict-majority and strict-minority characterizations (`manski_strict_majority_iff`), and
   the worst-case miscoding breakdown point (`miscoding_majority_iff`).
2. **Part II (Australian Royal Commission Final Report Vol. 5, Table N.22, `N = 6,875`):**
   Transcribes `aurcTableN22` (`knownYes = 3511` adult first disclosure, `knownNo = 2601`
   childhood first disclosure, `unknown = 763`, `knownTotal = 6112`, `total = 6875`) from
   official Vol. 5 Table N.22 (printed p. 382, PDF p. 390) and checks arithmetic consistency
   of its total (`6875`) and rounded shares (`574 / 1000`, `426 / 1000`) against
   `SRC.EMPP.AURC.DISCLOSURE.2017` (`aurc_disclosure_delay_gender_and_institution_bounds`,
   noting that rounded registry summaries alone do not uniquely pin the raw cells). Separates
   all four denominators (`4817`, `6112`, `6875`, `8013`), proves exact nearest-tenth-percent
   rounding (`574 / 1000 < 3511 / 6112 < 575 / 1000`, with non-equality `3511 / 6112 ≠ 574 / 1000`),
   certifies sharp full-series Manski bounds
   `3511 / 6875 ≤ completionShare aurcTableN22 k ≤ 4274 / 6875` with strict majority
   `1 / 2 < 3511 / 6875` across all `764` attainable completion counts `k ∈ {0, ..., 763}`,
   proves the exact recode breakdown `6875 < 2 * (3511 - a + k) ↔ a ≤ 73 + k` (survives `73`
   recodings at `k = 0`, breaks at `74`), and proves an explicit finite selection-scope boundary
   (`selected_series_does_not_force_population_extrapolation`) showing Table N.22 certifies
   the `6,875`-person inquiry series without forcing population-wide extrapolation.
3. **Part III (Safeguarding Cutoffs, Stipulated Static-99R Sensitivity Floor, and Two-Channel Debt Relief):**
   - Couples Table N.22 to `SafeguardingProtocol`, `StrengthenedSuite`, `HarmEvent.Protected`,
     `harmRedressTableFloor`, and `povertyGap`: for any post-cutoff / adult-era disclosure tick
     `cutoff < tAdult` (where `HarmEvent.disclosure` offers `h.id` at every tick including
     `tAdult`), `cutoffDesk cutoff` passes all twelve base invariants (`AllTwelve`) yet refutes
     `StrengthenedSuite` for every `step` and `deadline`. On the `6,875`-person Table N.22 series,
     any intake policy that rejects adult first disclosures excludes at least `3511 / 6875`
     (`> 51 / 100`, strictly exceeding `1 / 2`) across all `764` attainable completion counts
     `k ≤ 763`, and under `seat v ≤ floor` leaves strictly positive unrepaired `povertyGap`
     (`≥ h.injury` per excluded victim, uncancelled by arbitrary bystander surplus; paying the
     excluded prefix exactly `floor` and fully funding remaining seats at `floor + injUnit` yields
     exact cohort `povertyGap = (3511 + k) * injUnit ≥ 3511 * injUnit > (6875 / 2) * injUnit`).
   - Evaluates a **stipulated external calibration sensitivity scenario** where `O ∈ {0, 1}` is
     the observed/detected reoffense outcome and `Y ∈ {0, 1}` is the true reoffense outcome for
     the same offender and follow-up window (`Pr(O = 1 | Y = 0) = 0`, `Pr(O = 1 | Y = 1) = dChild(k)`
     under the binary Table N.22 completion model, `Pr(O = 1) = 137 / 1000` from Hanson), and
     `P`, `Q` are score laws conditional on true `Y = 1` and `Y = 0` bounded by true-outcome
     `AUC ≤ 706 / 1000` (Helmus et al.'s Static-99R upper 95% CI endpoint `[0.671, 0.706]`): for
     every randomized rule `d : Fin m → [0, 1]` on any LR-ordered `(P, Q)` and every completion
     count `k ≤ 763`, `10:1` weighted Bayes risk is at least `650377 / 1734000` **weighted loss
     units per decision** (`> 375 / 1000`), and whenever `ruleSpec Q d ≥ 4 / 5`, the rule's
     actual operating point satisfies `ruleFNR P d ≥ ruleSpec Q d - 103 / 250 ≥ 97 / 250` and
     `postClearanceRisk qk (ruleFNR P d) (ruleSpec Q d) ≥ 146179 / 921259 > 158 / 1000`, paired
     with a **synthetic** two-bin attainment witness (`AUC = 706 / 1000`, `S = 4 / 5`, `F = 97 / 250`)
     and an explicit alternative calibration (`q = 1 / 5`, `det = 685 / 1000`, reproducing
     `137 / 1000` while yielding `97 / 897 < 11 / 100`).
   - Proves sharp two-channel debt-relief separation on the **same loan** across
     `DebtUsuryAndJubileeResetDynamics` and `SharedHouseholdBudget` (reusing imported
     `resetSchedule` and a single named `HouseholdConsentFeasible` predicate: impossibility holds
     for arbitrary decision types `(Fact, Exit, Resource)`, while constructive restoration is
     exhibited on the `Unit` specialization, giving the two-sided contrast on `Unit`): finite
     payment deferral worsens the debt trap and pushes the household solvency-consent wall upward
     from `r * initial` to `r * D_def`, whereas principal write-down to `0 < cap < capacity / r`
     at `period` restores finite payoff at exact calendar tick `period + ⌈cap / s⌉₊` and opens a
     nonempty `HouseholdConsentFeasible` window of exact width `r * (D_def - cap) > 0`. Preserves
     the distinct published designs and estimands of Dobbie & Song (2020 AER, published estimation
     sample `N = 78,438` = `39,855` control + `38,583` treated, p. 996; `79,739` was the earlier
     2017 working-paper count) and Ong, Theseira & Ng (2019 PNAS, `N = 196`, primary estimand:
     variation in number of debt accounts cleared holding relief amount fixed, distinguished from
     raw pre-post change among the 196 beneficiaries), proving nonidentification from two raw means alone.
4. **Part IV (Transfer Atlas, Monomorphic Master, Constructive Witness, and Compile-Time Audit):**
   Six direct pruned `XFER.W14DDP.*` transfers across all four `TransferKind` modes,
   universe-monomorphic `wave14_disclosure_delay_partial_identification_master`, constructive
   `#ddf_witness`, and `#ddf_audit_frontier_module`.
-/

namespace DDF.UnifiedReality.JusticeAndInstitutions.DisclosureDelayPartialIdentification

open Filter Finset
open scoped BigOperators Classical NNReal
open DDF.Kernel.EmpiricalCalibrationExtended
  (pubLower pubPoint pubUpper aurc_disclosure_delay_gender_and_institution_bounds)
open DDF.Kernel.EmpiricalCalibrationFoundations (boundPoint)
open DDF.UnifiedReality.HingesAndCalibration.EmpiricalRealDataCrossLayer
  (multiUpper discreteAuc discreteTV concave_roc_tv_le_two_auc_sub_one
   concave_roc_bayes_risk_floor static99r_hanson_aurc_reinstatement_bayes_floor)
open DDF.Meta.SafeguardingFormalVerificationSuite
  (SafeguardingProtocol RestrictionRule AllTwelve StrengthenedSuite
   referenceProtocol referenceRestriction reference_satisfies_all
   reference_satisfies_strengthened)
open DDF.UnifiedReality.MindBioAndFormation.CulpabilityTraumaAddictionGrace
  (HarmEvent)
open DDF.UnifiedReality.MindBioAndFormation.CulpabilityTraumaAddictionGrace.Witness (incident)
open DDF.UnifiedReality.MetaphysicsAndTheology.FourPillarsAndSharedBudgetCoupling
  (SharedHouseholdBudget mkHouseholdDecision affirmativeResponse squeezeHouseholdEnv
   shared_energy_thermo_cash_care_consent_wall)
open DDF.UnifiedReality.JusticeAndInstitutions.EmpiricalSardexJubileeAndHouseholdCalibration
  (householdBath householdCohort householdFloor householdIncome householdLoss)
open DDF.UnifiedReality.MindBioAndFormation.FlourishingSabbathHealingAndAntiBypassing
  (harmRedressTableFloor realTableTotal)
open DDF.Economics.DebtUsuryAndJubileeResetDynamics
  (debt Feasible surplus debt_comparison debt_trap_escape_impossibility
   installment service remaining finite_payoff_iff jubileeDebt resetSchedule
   periodic_jubilee_solvency_reset)
open DDF.Economics.InequalityGiniAtkinsonAndPovertyFloors
  (povertyGap shortfall povertyGap_pos_iff)
open DDF.Physics.InformationThermodynamicsAndLife (ReservoirFlux)
open DDF.UnifiedReality.MindBioAndFormation.ThermoBioEconCoupling (ProtectedPayoff)
open DDF.CorruptionAndFormation.GenerationalTraumaAndTransmission (Environment Support)
open DDF.MindAndLanguage.PredictiveMindAndAttention (Channel Allocation)
open DDF.LawAndEthics.ContractConsentCoercionAndDuress (Decision Response ValidConsent)
open DDF.UnifiedReality.MindBioAndFormation.ImmunologyTraumaConsentSafeguarding (revisionShare)
open DDF.Reality.TypedBridgeConstitution
  (ConstraintTransfer TransferKind BridgeWarrantTier composeBridgeTier
   composeBridgeTier_analogy_absorbs composeBridgeTier_sharedLaw_identity)
open DDF.Reality.CanonicalPurposeTower (CanonicalNode)

/-! ## Part I: General Exact Manski Partial-Identification and Miscoding Breakdown Algebra -/

set_option genSizeOfSpec false in
set_option genInjectivity false in
/-- Exact three-cell count table for binary partial identification with missing outcomes:
`knownYes` verified positive cases, `knownNo` verified negative cases, and `unknown` cases
whose binary outcome is unobserved, tagged with source registry ID and table locator. -/
structure PartialIDCounts where
  knownYes : ℕ
  knownNo : ℕ
  unknown : ℕ
  sourceId : String
  tableLocator : String
  deriving Repr, Inhabited

/-- Number of observations with a recorded binary outcome (`knownYes + knownNo`). -/
def PartialIDCounts.knownTotal (c : PartialIDCounts) : ℕ :=
  c.knownYes + c.knownNo

/-- Total number of observations across all three cells (`knownYes + knownNo + unknown`). -/
def PartialIDCounts.total (c : PartialIDCounts) : ℕ :=
  c.knownYes + c.knownNo + c.unknown

/-- Exact rational completion share `(c.knownYes + k) / c.total` when `k` of the `c.unknown`
missing observations are positive. Valid domain for partial-identification interpretation:
`0 < c.total` and `k ≤ c.unknown`. -/
def completionShare (c : PartialIDCounts) (k : ℕ) : ℚ :=
  ((c.knownYes + k : ℕ) : ℚ) / (c.total : ℚ)

/-- Exact rational complement share `1 - completionShare c k`. Under the binary completion
model (`0 < c.total`, `k ≤ c.unknown`), this equals the negative-outcome share (e.g.,
childhood first-disclosure share on Table N.22) when `k` unknowns are positive. -/
def complementCompletionShare (c : PartialIDCounts) (k : ℕ) : ℚ :=
  1 - completionShare c k

/-- Exact rational completion share under adversarial miscoding sensitivity where `a` known-yes
observations are recoded from yes to no and `k` unknown observations are truly yes. Valid
domain (avoiding natural-number truncation): `0 < c.total`, `a ≤ c.knownYes`, `k ≤ c.unknown`. -/
def recodedCompletionShare (c : PartialIDCounts) (a k : ℕ) : ℚ :=
  ((c.knownYes - a + k : ℕ) : ℚ) / (c.total : ℚ)

/-- Sharp Manski lower bound `c.knownYes / c.total` (`k = 0`, all unknown observations negative;
valid domain `0 < c.total`). -/
def manskiLower (c : PartialIDCounts) : ℚ :=
  (c.knownYes : ℚ) / (c.total : ℚ)

/-- Sharp Manski upper bound `(c.knownYes + c.unknown) / c.total` (`k = c.unknown`, all unknown
observations positive; valid domain `0 < c.total`). -/
def manskiUpper (c : PartialIDCounts) : ℚ :=
  ((c.knownYes + c.unknown : ℕ) : ℚ) / (c.total : ℚ)

/-- Exact Manski partial-identification interval width `c.unknown / c.total`
(valid domain `0 < c.total`). -/
def manskiWidth (c : PartialIDCounts) : ℚ :=
  (c.unknown : ℚ) / (c.total : ℚ)

/-- **Part I.1 (`manski_interval_sharp`):**
For any nonempty partial-identification table `c` (`0 < c.total`), `completionShare c k` is
strictly increasing in `k`, lies inside `[manskiLower c, manskiUpper c] ⊆ [0, 1]` for every
admissible completion count `k ≤ c.unknown`, attains BOTH sharp endpoints at `k = 0` and
`k = c.unknown`, and has exact interval width `manskiWidth c = c.unknown / c.total`. -/
theorem manski_interval_sharp (c : PartialIDCounts) (hPos : 0 < c.total) :
    (∀ k ≤ c.unknown,
      manskiLower c ≤ completionShare c k ∧ completionShare c k ≤ manskiUpper c) ∧
    completionShare c 0 = manskiLower c ∧
    completionShare c c.unknown = manskiUpper c ∧
    manskiUpper c - manskiLower c = manskiWidth c ∧
    (0 ≤ manskiLower c ∧ manskiUpper c ≤ 1) ∧
    (∀ k₁ k₂ : ℕ, k₁ < k₂ → completionShare c k₁ < completionShare c k₂) := by
  have hTotPos : (0 : ℚ) < (c.total : ℚ) := by exact_mod_cast hPos
  have hTotNonneg : (0 : ℚ) ≤ (c.total : ℚ) := hTotPos.le
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k hk
    constructor
    · unfold manskiLower completionShare
      apply div_le_div_of_nonneg_right _ hTotNonneg
      exact_mod_cast Nat.le_add_right c.knownYes k
    · unfold completionShare manskiUpper
      apply div_le_div_of_nonneg_right _ hTotNonneg
      exact_mod_cast Nat.add_le_add_left hk c.knownYes
  · simp [completionShare, manskiLower]
  · simp [completionShare, manskiUpper]
  · unfold manskiUpper manskiLower manskiWidth
    rw [Nat.cast_add, add_div, add_sub_cancel_left]
  · constructor
    · unfold manskiLower
      exact div_nonneg (Nat.cast_nonneg _) hTotNonneg
    · unfold manskiUpper
      rw [div_le_one hTotPos]
      have hLe : c.knownYes + c.unknown ≤ c.total := by
        unfold PartialIDCounts.total
        omega
      exact_mod_cast hLe
  · intro k₁ k₂ hlt
    unfold completionShare
    apply div_lt_div_of_pos_right _ hTotPos
    have hNat : c.knownYes + k₁ < c.knownYes + k₂ := Nat.add_lt_add_left hlt c.knownYes
    exact_mod_cast hNat

/-- **Part I.2 (`manski_strict_majority_iff`):**
For any nonempty partial-identification table `c` (`0 < c.total`):
1. Strict majority holds across EVERY admissible missing-data completion count `k ≤ c.unknown`
   if and only if `c.total < 2 * c.knownYes` (the observed positives alone already exceed half
   of the full denominator);
2. Strict minority holds across EVERY admissible missing-data completion count `k ≤ c.unknown`
   if and only if `2 * (c.knownYes + c.unknown) < c.total`. -/
theorem manski_strict_majority_iff (c : PartialIDCounts) (hPos : 0 < c.total) :
    ((∀ k ≤ c.unknown, (1 / 2 : ℚ) < completionShare c k) ↔ c.total < 2 * c.knownYes) ∧
    ((∀ k ≤ c.unknown, completionShare c k < (1 / 2 : ℚ)) ↔
      2 * (c.knownYes + c.unknown) < c.total) := by
  have hTotPos : (0 : ℚ) < (c.total : ℚ) := by exact_mod_cast hPos
  obtain ⟨hBounds, hAt0, hAtU, _, _, _⟩ := manski_interval_sharp c hPos
  constructor
  · constructor
    · intro hAll
      have h0 := hAll 0 (Nat.zero_le c.unknown)
      rw [hAt0] at h0
      unfold manskiLower at h0
      rw [div_lt_div_iff₀ (by norm_num : (0 : ℚ) < 2) hTotPos] at h0
      have hq : ((c.total : ℕ) : ℚ) < ((2 * c.knownYes : ℕ) : ℚ) := by
        push_cast
        linarith
      exact_mod_cast hq
    · intro hMaj k hk
      have hLo : (1 / 2 : ℚ) < manskiLower c := by
        unfold manskiLower
        rw [div_lt_div_iff₀ (by norm_num : (0 : ℚ) < 2) hTotPos]
        have hq : ((c.total : ℕ) : ℚ) < ((2 * c.knownYes : ℕ) : ℚ) := by exact_mod_cast hMaj
        push_cast at hq
        linarith
      exact lt_of_lt_of_le hLo (hBounds k hk).1
  · constructor
    · intro hAll
      have hU := hAll c.unknown le_rfl
      rw [hAtU] at hU
      unfold manskiUpper at hU
      rw [div_lt_div_iff₀ hTotPos (by norm_num : (0 : ℚ) < 2)] at hU
      push_cast at hU
      have hq : ((2 * (c.knownYes + c.unknown) : ℕ) : ℚ) < ((c.total : ℕ) : ℚ) := by
        push_cast
        linarith
      exact_mod_cast hq
    · intro hMin k hk
      have hHi : manskiUpper c < (1 / 2 : ℚ) := by
        unfold manskiUpper
        rw [div_lt_div_iff₀ hTotPos (by norm_num : (0 : ℚ) < 2)]
        have hq : ((2 * (c.knownYes + c.unknown) : ℕ) : ℚ) < ((c.total : ℕ) : ℚ) := by
          exact_mod_cast hMin
        push_cast at hq ⊢
        linarith
      exact lt_of_le_of_lt (hBounds k hk).2 hHi

/-- **Part I.3 (`miscoding_majority_iff`):**
For any nonempty table `c` (`0 < c.total`), adversarial yes-to-no recoding count
`a ≤ c.knownYes`, and unknown-yes completion count `k ≤ c.unknown`:
1. `recodedCompletionShare c a k` equals the signed rational formula `(c.knownYes - a + k) / c.total`
   without natural-number truncation;
2. `recodedCompletionShare c a k ≤ manskiUpper c`;
3. Strict majority `(1 / 2 : ℚ) < recodedCompletionShare c a k` holds if and only if
   `c.total < 2 * (c.knownYes - a + k)`. -/
theorem miscoding_majority_iff (c : PartialIDCounts) (hPos : 0 < c.total)
    (a k : ℕ) (ha : a ≤ c.knownYes) (hk : k ≤ c.unknown) :
    recodedCompletionShare c a k = ((c.knownYes : ℚ) - (a : ℚ) + (k : ℚ)) / (c.total : ℚ) ∧
    recodedCompletionShare c a k ≤ manskiUpper c ∧
    ((1 / 2 : ℚ) < recodedCompletionShare c a k ↔ c.total < 2 * (c.knownYes - a + k)) := by
  have hTotPos : (0 : ℚ) < (c.total : ℚ) := by exact_mod_cast hPos
  refine ⟨?_, ?_, ?_⟩
  · unfold recodedCompletionShare
    rw [Nat.cast_add, Nat.cast_sub ha]
  · unfold recodedCompletionShare manskiUpper
    apply div_le_div_of_nonneg_right _ hTotPos.le
    have hLe : c.knownYes - a + k ≤ c.knownYes + c.unknown := by omega
    exact_mod_cast hLe
  · unfold recodedCompletionShare
    rw [div_lt_div_iff₀ (by norm_num : (0 : ℚ) < 2) hTotPos]
    constructor
    · intro h
      push_cast at h
      have hq : ((c.total : ℕ) : ℚ) < ((2 * (c.knownYes - a + k) : ℕ) : ℚ) := by
        push_cast
        linarith
      exact_mod_cast hq
    · intro h
      have hq : ((c.total : ℕ) : ℚ) < ((2 * (c.knownYes - a + k) : ℕ) : ℚ) := by
        exact_mod_cast h
      push_cast at hq ⊢
      linarith

/-! ## Part II: Australian Royal Commission Vol. 5 Table N.22 (`N = 6,875`) Certification -/

/-- Official three-cell transcription from Australian Royal Commission into Institutional
Responses to Child Sexual Abuse (2017), Final Report Volume 5 (Private Sessions), Table N.22,
printed p. 382 (PDF p. 390): of `6,875` private-session survivors as of 31 May 2017, `3,511`
first disclosed in adulthood, `2,601` first disclosed in childhood (`6,112` known age at first
disclosure), and `763` had unknown first-disclosure age. -/
def aurcTableN22 : PartialIDCounts where
  knownYes := 3511
  knownNo := 2601
  unknown := 763
  sourceId := "SRC.EMPP.AURC.DISCLOSURE.2017"
  tableLocator := "Australian Royal Commission Final Report (2017), Vol. 5, Table N.22, printed p. 382 (PDF p. 390)"

set_option genSizeOfSpec false in
set_option genInjectivity false in
/-- Dated administrative compilation record separating Australian Royal Commission
May 2017 snapshot shares (`4,029 / 6,875`) from final inquiry compilation totals
(`8,013` sessions involving `7,981` survivors; `58.1%` religious institutions),
preventing distinct dated compilations from being treated as endpoints of one bound.
Contains zero unconstrained `Prop` fields. -/
structure AurcDatedCompilationRecord where
  recordLabel : String
  cutoffDate : String
  sessionCount : ℕ
  survivorCount : ℕ
  religiousInstitutionCount : Option ℕ
  religiousInstitutionShare : ℚ
  delayNote : String
  deriving Repr, Inhabited

/-- Dated 31 May 2017 Australian Royal Commission compilation record (`6,875` survivors;
`4,029 / 6,875 = 58.6%` religious institutions; Vol. 5 Table N.22 counts
`3,511` adult, `2,601` child, `763` unknown, `6,112` known-age). -/
def aurcMay2017ReligiousRecord : AurcDatedCompilationRecord where
  recordLabel := "AURC_MAY2017_SNAPSHOT"
  cutoffDate := "2017-05-31"
  sessionCount := 6875
  survivorCount := 6875
  religiousInstitutionCount := some 4029
  religiousInstitutionShare := 4029 / 6875
  delayNote := "Table N.22 snapshot as of 31 May 2017 (3,511 adult, 2,601 child, 763 unknown; 6,112 known-age; 6,875 total)"

/-- Dated final December 2017 Australian Royal Commission compilation record (`8,013`
private sessions involving `7,981` survivors; `58.1%` religious institutions; separate
pre-July-2016 `4,817`-session delay subsample where later collection recorded delay
only for adult first disclosures). -/
def aurcFinalCompilationReligiousRecord : AurcDatedCompilationRecord where
  recordLabel := "AURC_FINAL_COMPILATION"
  cutoffDate := "2017-12-15"
  sessionCount := 8013
  survivorCount := 7981
  religiousInstitutionCount := none
  religiousInstitutionShare := 581 / 1000
  delayNote := "Final inquiry update (8,013 sessions involving 7,981 survivors); pre-July-2016 4,817 sessions support 23.9/25.6/20.6 yr delay means while later collection recorded delay only for adult first disclosures"

/-- **Part II.1b (`aurc_dated_religious_share_and_survivor_separation`):**
Explicitly splits the 31 May 2017 religious-institution share (`4,029 / 6,875`) and
the final compilation share (`581 / 1000`) into separate dated records rather than
endpoints of one bound, distinguishes final `8,013` sessions from `7,981` distinct
survivors, and orders all five Royal Commission denominators cleanly
(`4,817 < 6,112 < 6,875 < 7,981 < 8,013`). -/
theorem aurc_dated_religious_share_and_survivor_separation :
    aurcMay2017ReligiousRecord.cutoffDate ≠ aurcFinalCompilationReligiousRecord.cutoffDate ∧
    aurcMay2017ReligiousRecord.survivorCount = 6875 ∧
    aurcMay2017ReligiousRecord.religiousInstitutionCount = some 4029 ∧
    aurcMay2017ReligiousRecord.religiousInstitutionShare = 4029 / 6875 ∧
    aurcFinalCompilationReligiousRecord.sessionCount = 8013 ∧
    aurcFinalCompilationReligiousRecord.survivorCount = 7981 ∧
    aurcFinalCompilationReligiousRecord.survivorCount < aurcFinalCompilationReligiousRecord.sessionCount ∧
    aurcFinalCompilationReligiousRecord.religiousInstitutionShare = 581 / 1000 ∧
    aurcFinalCompilationReligiousRecord.religiousInstitutionShare ≠
      aurcMay2017ReligiousRecord.religiousInstitutionShare ∧
    (4817 : ℕ) < aurcTableN22.knownTotal ∧
    aurcTableN22.knownTotal < aurcTableN22.total ∧
    aurcTableN22.total < aurcFinalCompilationReligiousRecord.survivorCount ∧
    aurcFinalCompilationReligiousRecord.survivorCount < aurcFinalCompilationReligiousRecord.sessionCount := by
  decide +kernel

private theorem aurc_registry_points_exact :
    pubPoint "SRC.EMPP.AURC.DISCLOSURE.2017" "aurc_private_sessions_may2017_survivors_n" = 6875 ∧
    pubPoint "SRC.EMPP.AURC.DISCLOSURE.2017" "aurc_disclosure_delay_sample_n" = 4817 ∧
    pubPoint "SRC.EMPP.AURC.DISCLOSURE.2017" "aurc_private_sessions_total_n" = 8013 ∧
    pubPoint "SRC.EMPP.AURC.DISCLOSURE.2017" "aurc_disclosed_in_adulthood_share" = 574 / 1000 ∧
    pubPoint "SRC.EMPP.AURC.DISCLOSURE.2017" "aurc_disclosed_as_child_share" = 426 / 1000 := by
  decide +kernel

/-- **Part II.1 (`aurc_table_n22_registry_and_denominator_discipline`):**
Checks arithmetic consistency of the raw three-cell counts `(3511, 2601, 763)` transcribed from
official Vol. 5 Table N.22 (printed p. 382, PDF p. 390) against the rounded summary fields of
`SRC.EMPP.AURC.DISCLOSURE.2017` and `aurc_disclosure_delay_gender_and_institution_bounds`
(note: consistency with the registry's `6875` total and rounded `57.4%` / `42.6%` summary shares
does not by itself uniquely pin the raw cells, since adjacent triples such as `(3510, 2602, 763)`
also sum to `6875` and round to `57.4%`; the raw cells come directly from official Vol. 5
Table N.22, PDF p. 390):
1. Exact Table N.22 totals (`knownTotal = 6112`, `total = 6875 = aurc_private_sessions_may2017_survivors_n`);
2. Exact rounding consistency with the published known-age percentages:
   `574 / 1000 < 3511 / 6112 < 575 / 1000` with `|3511 / 6112 - 574 / 1000| < 1 / 2000`,
   `|2601 / 6112 - 426 / 1000| < 1 / 2000`, AND explicit anti-conflation `3511 / 6112 ≠ 574 / 1000`;
3. Explicit denominator discipline guarding against conflating `4817` (delay subsample),
   `6112` (known-age Table N.22 denominator), `6875` (May 2017 full series), and `8013`
   (final private-session count), including proof that mistakenly dividing `3511` by `4817`
   falsely inflates the ratio above `7 / 10`;
4. Coupling to `aurc_disclosure_delay_gender_and_institution_bounds`: every lookback window
   `W ≤ 20` years falls strictly below the reported female mean delay (`20.6` yr) and trails
   the reported overall (`23.9` yr) and male (`25.6` yr) means by at least `3.9` and `5.6` years. -/
theorem aurc_table_n22_registry_and_denominator_discipline :
    let may2017N := pubPoint "SRC.EMPP.AURC.DISCLOSURE.2017" "aurc_private_sessions_may2017_survivors_n"
    let delayN := pubPoint "SRC.EMPP.AURC.DISCLOSURE.2017" "aurc_disclosure_delay_sample_n"
    let totalN := pubPoint "SRC.EMPP.AURC.DISCLOSURE.2017" "aurc_private_sessions_total_n"
    let pubAdult := pubPoint "SRC.EMPP.AURC.DISCLOSURE.2017" "aurc_disclosed_in_adulthood_share"
    let pubChild := pubPoint "SRC.EMPP.AURC.DISCLOSURE.2017" "aurc_disclosed_as_child_share"
    let femaleDelay := pubPoint "SRC.EMPP.AURC.DISCLOSURE.2017" "aurc_female_mean_disclosure_delay_years"
    let overallDelay := pubPoint "SRC.EMPP.AURC.DISCLOSURE.2017" "aurc_mean_disclosure_delay_years"
    let maleDelay := pubPoint "SRC.EMPP.AURC.DISCLOSURE.2017" "aurc_male_mean_disclosure_delay_years"
    aurcTableN22.knownTotal = 6112 ∧
    aurcTableN22.total = 6875 ∧
    (aurcTableN22.total : ℚ) = may2017N ∧
    delayN = 4817 ∧ totalN = 8013 ∧
    pubAdult = 574 / 1000 ∧ pubChild = 426 / 1000 ∧
    (574 / 1000 : ℚ) < (aurcTableN22.knownYes : ℚ) / (aurcTableN22.knownTotal : ℚ) ∧
    (aurcTableN22.knownYes : ℚ) / (aurcTableN22.knownTotal : ℚ) < 575 / 1000 ∧
    |(aurcTableN22.knownYes : ℚ) / (aurcTableN22.knownTotal : ℚ) - pubAdult| < 1 / 2000 ∧
    |(aurcTableN22.knownNo : ℚ) / (aurcTableN22.knownTotal : ℚ) - pubChild| < 1 / 2000 ∧
    (aurcTableN22.knownYes : ℚ) / (aurcTableN22.knownTotal : ℚ) ≠ 574 / 1000 ∧
    (6875 : ℕ) ≠ 6112 ∧ (6875 : ℕ) ≠ 4817 ∧ (6112 : ℕ) ≠ 4817 ∧
    delayN < (aurcTableN22.knownTotal : ℚ) ∧
    (aurcTableN22.knownTotal : ℚ) < (aurcTableN22.total : ℚ) ∧
    (aurcTableN22.total : ℚ) < totalN ∧
    (7 / 10 : ℚ) < (aurcTableN22.knownYes : ℚ) / delayN ∧
    (∀ W : ℚ, W ≤ 20 →
      W < femaleDelay ∧ (39 / 10 : ℚ) ≤ overallDelay - W ∧ (56 / 10 : ℚ) ≤ maleDelay - W) := by
  dsimp only
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hWindow⟩ :=
    aurc_disclosure_delay_gender_and_institution_bounds
  obtain ⟨hMay, hDelay, hTot, hAdult, hChild⟩ := aurc_registry_points_exact
  refine ⟨by decide, by decide, ?_, hDelay, hTot, hAdult, hChild,
    ?_, ?_, ?_, ?_, ?_, by decide, by decide, by decide, ?_, ?_, ?_, ?_, hWindow⟩
  · rw [hMay]; norm_num [aurcTableN22, PartialIDCounts.total]
  · norm_num [aurcTableN22, PartialIDCounts.knownTotal]
  · norm_num [aurcTableN22, PartialIDCounts.knownTotal]
  · rw [hAdult]; norm_num [aurcTableN22, PartialIDCounts.knownTotal]
  · rw [hChild]; norm_num [aurcTableN22, PartialIDCounts.knownTotal]
  · norm_num [aurcTableN22, PartialIDCounts.knownTotal]
  · rw [hDelay]; norm_num [aurcTableN22, PartialIDCounts.knownTotal]
  · norm_num [aurcTableN22, PartialIDCounts.knownTotal, PartialIDCounts.total]
  · rw [hTot]; norm_num [aurcTableN22, PartialIDCounts.total]
  · rw [hDelay]; norm_num [aurcTableN22]

/-- **Part II.2 (`aurc_completion_bounds_and_strict_majority`):**
Instantiates `manski_interval_sharp` and `manski_strict_majority_iff` on `aurcTableN22`:
1. Sharp endpoints `3511 / 6875` (`k = 0`) and `4274 / 6875` (`k = 763`), width `763 / 6875`;
2. Strict majority `(1 / 2 : ℚ) < 3511 / 6875` (exact excess `147 / 13750 > 0`, and
   `51 / 100 < 3511 / 6875`) holds across ALL `764` attainable completion counts
   `k ∈ {0, ..., 763}` of the `6,875`-person private-session series with zero sampling
   assumption, even if all `763` unknown cases disclosed in childhood;
3. Strict monotonicity of `completionShare aurcTableN22` in `k`. -/
theorem aurc_completion_bounds_and_strict_majority :
    manskiLower aurcTableN22 = 3511 / 6875 ∧
    manskiUpper aurcTableN22 = 4274 / 6875 ∧
    manskiWidth aurcTableN22 = 763 / 6875 ∧
    (1 / 2 : ℚ) < 3511 / 6875 ∧
    (3511 / 6875 : ℚ) - 1 / 2 = 147 / 13750 ∧
    (∀ k ≤ 763,
      (3511 / 6875 : ℚ) ≤ completionShare aurcTableN22 k ∧
      completionShare aurcTableN22 k ≤ 4274 / 6875 ∧
      (1 / 2 : ℚ) < completionShare aurcTableN22 k) ∧
    completionShare aurcTableN22 0 = 3511 / 6875 ∧
    completionShare aurcTableN22 763 = 4274 / 6875 ∧
    (∀ k₁ k₂ : ℕ, k₁ < k₂ →
      completionShare aurcTableN22 k₁ < completionShare aurcTableN22 k₂) := by
  have hPos : 0 < aurcTableN22.total := by decide
  obtain ⟨hBounds, hAt0, hAtU, _, _, hStrictMono⟩ := manski_interval_sharp aurcTableN22 hPos
  have hMaj := (manski_strict_majority_iff aurcTableN22 hPos).1.mpr (by decide)
  have hLoEq : manskiLower aurcTableN22 = 3511 / 6875 := by
    norm_num [manskiLower, aurcTableN22, PartialIDCounts.total]
  have hHiEq : manskiUpper aurcTableN22 = 4274 / 6875 := by
    norm_num [manskiUpper, aurcTableN22, PartialIDCounts.total]
  have hWidEq : manskiWidth aurcTableN22 = 763 / 6875 := by
    norm_num [manskiWidth, aurcTableN22, PartialIDCounts.total]
  refine ⟨hLoEq, hHiEq, hWidEq, by norm_num, by norm_num, ?_,
    hAt0.trans hLoEq, hAtU.trans hHiEq, hStrictMono⟩
  intro k hk
  have hInt := hBounds k hk
  rw [hLoEq, hHiEq] at hInt
  exact ⟨hInt.1, hInt.2, hMaj k hk⟩

/-- **Part II.3 (`aurc_recode_threshold_exact`):**
Exact adversarial miscoding breakdown for Table N.22:
1. For every `a ≤ 3511` adult-to-child recodings and every attainable completion count `k ≤ 763`,
   strict majority holds iff `6875 < 2 * (3511 - a + k)` iff `a ≤ 73 + k`;
2. At worst case `k = 0`, strict majority survives `a = 73` (`3438 / 6875 > 1 / 2`) and
   breaks sharply at `a = 74` (`3437 / 6875 < 1 / 2`);
3. At best case `k = 763`, strict majority survives `a = 836` and breaks sharply at `a = 837`. -/
theorem aurc_recode_threshold_exact :
    (∀ a k : ℕ, a ≤ 3511 → k ≤ 763 →
      ((1 / 2 : ℚ) < recodedCompletionShare aurcTableN22 a k ↔
        6875 < 2 * (3511 - a + k)) ∧
      (6875 < 2 * (3511 - a + k) ↔ a ≤ 73 + k)) ∧
    (recodedCompletionShare aurcTableN22 73 0 = 3438 / 6875 ∧
      (1 / 2 : ℚ) < recodedCompletionShare aurcTableN22 73 0) ∧
    (recodedCompletionShare aurcTableN22 74 0 = 3437 / 6875 ∧
      recodedCompletionShare aurcTableN22 74 0 < 1 / 2) ∧
    ((1 / 2 : ℚ) < recodedCompletionShare aurcTableN22 836 763 ∧
      recodedCompletionShare aurcTableN22 837 763 < 1 / 2) := by
  have hPos : 0 < aurcTableN22.total := by decide
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a k ha hk
    obtain ⟨_, _, hMisc⟩ := miscoding_majority_iff aurcTableN22 hPos a k ha hk
    have hTot : aurcTableN22.total = 6875 := by decide
    have hYes : aurcTableN22.knownYes = 3511 := rfl
    rw [hTot, hYes] at hMisc
    exact ⟨hMisc, by omega⟩
  · constructor <;> norm_num [recodedCompletionShare, aurcTableN22, PartialIDCounts.total]
  · constructor <;> norm_num [recodedCompletionShare, aurcTableN22, PartialIDCounts.total]
  · constructor <;> norm_num [recodedCompletionShare, aurcTableN22, PartialIDCounts.total]

set_option genSizeOfSpec false in
set_option genInjectivity false in
/-- Finite population extension embedding an observed selected inquiry series `series`
inside a larger target population with `outOfSeriesYes` unobserved-frame adult disclosers
and `outOfSeriesNo` unobserved-frame childhood disclosers. Zero unconstrained `Prop` fields. -/
structure PopulationExtension where
  series : PartialIDCounts
  outOfSeriesYes : ℕ
  outOfSeriesNo : ℕ
  deriving Repr, Inhabited

/-- Total population size across observed series and out-of-series survivors. -/
def PopulationExtension.totalPop (E : PopulationExtension) : ℕ :=
  E.series.total + E.outOfSeriesYes + E.outOfSeriesNo

/-- Population-wide adult first-disclosure share when `k` of the series unknowns disclosed as
adults. Valid domain: `0 < E.totalPop` and `k ≤ E.series.unknown`. -/
def PopulationExtension.popCompletionShare (E : PopulationExtension) (k : ℕ) : ℚ :=
  ((E.series.knownYes + k + E.outOfSeriesYes : ℕ) : ℚ) / (E.totalPop : ℚ)

/-- **Part II.4 (`selected_series_does_not_force_population_extrapolation`):**
Explicit selection-scope boundary for Table N.22:
1. Constructs two concrete finite population extensions (`E_childPop`, `E_adultPop`) of equal
   total size `16,875` (`10,000` non-inquiry survivors added to the exact `6,875`-person Table N.22
   series) matching `aurcTableN22` verbatim, where `E_childPop` has strict population-wide
   childhood majority (`popCompletionShare < 1 / 2`) for ALL `k ≤ 763` while `E_adultPop` has
   strict population-wide adult majority (`1 / 2 < popCompletionShare`) for ALL `k ≤ 763`;
2. Consequently, NO predicate `claim : PartialIDCounts → Prop` reading only the inquiry table
   `E.series` can decide population-wide adult majority across finite extensions;
3. Coupled directly to `TypedBridgeConstitution.composeBridgeTier_analogy_absorbs` and
   `composeBridgeTier_sharedLaw_identity`: once an unconstrained out-of-sample extrapolation
   step is assigned `.analogyOnly`, composing any upstream warrant tier with it absorbs to
   `.analogyOnly`. -/
theorem selected_series_does_not_force_population_extrapolation :
    (∃ E_childPop E_adultPop : PopulationExtension,
      E_childPop.series = aurcTableN22 ∧
      E_adultPop.series = aurcTableN22 ∧
      E_childPop.totalPop = 16875 ∧
      E_adultPop.totalPop = 16875 ∧
      (∀ k ≤ 763, E_childPop.popCompletionShare k ≤ 4274 / 16875 ∧
        E_childPop.popCompletionShare k < 1 / 2) ∧
      (∀ k ≤ 763, (13511 / 16875 : ℚ) ≤ E_adultPop.popCompletionShare k ∧
        (1 / 2 : ℚ) < E_adultPop.popCompletionShare k)) ∧
    (¬ ∃ claim : PartialIDCounts → Prop, ∀ E : PopulationExtension,
      claim E.series ↔ ∀ k ≤ E.series.unknown, (1 / 2 : ℚ) < E.popCompletionShare k) ∧
    (∀ upstream : BridgeWarrantTier,
      composeBridgeTier upstream .analogyOnly = .analogyOnly ∧
      composeBridgeTier .sharedStructuralLaw upstream = upstream) := by
  let E_child : PopulationExtension :=
    { series := aurcTableN22, outOfSeriesYes := 0, outOfSeriesNo := 10000 }
  let E_adult : PopulationExtension :=
    { series := aurcTableN22, outOfSeriesYes := 10000, outOfSeriesNo := 0 }
  have hChildTot : E_child.totalPop = 16875 := by decide
  have hAdultTot : E_adult.totalPop = 16875 := by decide
  have hChildBound : ∀ k ≤ 763,
      E_child.popCompletionShare k ≤ 4274 / 16875 ∧ E_child.popCompletionShare k < 1 / 2 := by
    intro k hk
    have hLe : E_child.popCompletionShare k ≤ 4274 / 16875 := by
      unfold PopulationExtension.popCompletionShare
      rw [hChildTot]
      have hNum : E_child.series.knownYes + k + E_child.outOfSeriesYes ≤ 4274 := by
        change 3511 + k + 0 ≤ 4274
        omega
      have hq : ((E_child.series.knownYes + k + E_child.outOfSeriesYes : ℕ) : ℚ) ≤ 4274 := by
        exact_mod_cast hNum
      have hDen : (0 : ℚ) ≤ (16875 : ℚ) := by norm_num
      simpa using div_le_div_of_nonneg_right hq hDen
    exact ⟨hLe, lt_of_le_of_lt hLe (by norm_num)⟩
  have hAdultBound : ∀ k ≤ 763,
      (13511 / 16875 : ℚ) ≤ E_adult.popCompletionShare k ∧
      (1 / 2 : ℚ) < E_adult.popCompletionShare k := by
    intro k _
    have hGe : (13511 / 16875 : ℚ) ≤ E_adult.popCompletionShare k := by
      unfold PopulationExtension.popCompletionShare
      rw [hAdultTot]
      have hNum : 13511 ≤ E_adult.series.knownYes + k + E_adult.outOfSeriesYes := by
        change 13511 ≤ 3511 + k + 10000
        omega
      have hq : (13511 : ℚ) ≤ ((E_adult.series.knownYes + k + E_adult.outOfSeriesYes : ℕ) : ℚ) := by
        exact_mod_cast hNum
      have hDen : (0 : ℚ) ≤ (16875 : ℚ) := by norm_num
      simpa using div_le_div_of_nonneg_right hq hDen
    exact ⟨hGe, lt_of_lt_of_le (by norm_num) hGe⟩
  refine ⟨⟨E_child, E_adult, rfl, rfl, hChildTot, hAdultTot, hChildBound, hAdultBound⟩, ?_, ?_⟩
  · rintro ⟨claim, hClaim⟩
    have hAdultTrue : claim aurcTableN22 :=
      (hClaim E_adult).mpr (fun k hk => (hAdultBound k hk).2)
    have hChildFalse : ¬ claim aurcTableN22 := by
      intro hC
      have h0 := ((hClaim E_child).mp hC) 0 (Nat.zero_le _)
      linarith [(hChildBound 0 (Nat.zero_le _)).2]
    exact hChildFalse hAdultTrue
  · intro upstream
    exact ⟨(composeBridgeTier_analogy_absorbs upstream).2,
      (composeBridgeTier_sharedLaw_identity upstream).1⟩

/-! ## Part III: Safeguarding Cutoff Walls, Stipulated Static-99R Sensitivity Floor, and Two-Channel Debt Relief -/

/-- A tick-gated intake filter (`cutoffDesk cutoff`) behaves identically to `referenceProtocol`
for every disclosure arriving at `t ≤ cutoff`, and drops all contact and disclosures once
`cutoff < t`. -/
def cutoffDesk (cutoff : ℕ) : SafeguardingProtocol :=
  { referenceProtocol with
    engage := fun choices t => if t ≤ cutoff then choices t else ⟨∅, ∅⟩ }

/-- **Part III.1 (`child_only_cutoff_refutes_strengthened_suite`):**
Couples a post-cutoff / adult-era disclosure timing obstruction on `SafeguardingProtocol`,
`AllTwelve`, `StrengthenedSuite`, and `HarmEvent.protected_of_suite` with Table N.22's sharp
partial-identification majority:
1. `cutoffDesk cutoff` agrees identically with `referenceProtocol` on every tick `t ≤ cutoff`
   and still satisfies ALL TWELVE base safeguarding invariants (`AllTwelve (cutoffDesk cutoff)`);
2. For ANY `HarmEvent h` and any post-cutoff / adult-era disclosure tick `cutoff < tAdult`
   (note: `SafeguardingProtocol`'s `h.disclosure` offers `h.id` at every tick starting at `0`, so this is a
   post-cutoff disclosure timing obstruction fixing `cutoff < tAdult`, `step`, and `deadline`),
   `cutoffDesk cutoff` drops `h.id` at `tAdult`, violates `h.Protected`, and refutes
   `StrengthenedSuite (cutoffDesk cutoff) step deadline` for EVERY `step` and EVERY `deadline`
   (including `deadline = 0`);
3. By contrast, whenever `0 < deadline`, `referenceProtocol` with `referenceRestriction deadline`
   satisfies `StrengthenedSuite`, protects `h`, and hears `h.id` at EVERY tick `tAdult`;
4. On the `6,875`-person Table N.22 series (which classifies first disclosure as childhood vs.
   adulthood without further stratifying adult ages such as age 18), any desk or intake policy
   that rejects adult first disclosures excludes at least `3511 / 6875` (`> 51 / 100`, strictly
   exceeding `1 / 2`) across all `764` attainable completion counts `k ≤ 763` (attaining equality
   `3511 / 6875` at `k = 0`), and strictly more than `1 / 2` even after `73` worst-case recodings. -/
theorem child_only_cutoff_refutes_strengthened_suite
    (h : HarmEvent) (cutoff tAdult : ℕ) (hLate : cutoff < tAdult)
    (step : RestrictionRule) (deadline : ℕ) :
    (∀ choices t, t ≤ cutoff → (cutoffDesk cutoff).engage choices t = referenceProtocol.engage choices t) ∧
    AllTwelve (cutoffDesk cutoff) ∧
    h.id ∉ ((cutoffDesk cutoff).engage h.disclosure tAdult).disclosure ∧
    ¬ h.Protected (cutoffDesk cutoff) step deadline ∧
    ¬ StrengthenedSuite (cutoffDesk cutoff) step deadline ∧
    (0 < deadline →
      StrengthenedSuite referenceProtocol (referenceRestriction deadline) deadline ∧
      h.Protected referenceProtocol (referenceRestriction deadline) deadline ∧
      h.id ∈ (referenceProtocol.engage h.disclosure tAdult).disclosure) ∧
    (∀ k ≤ 763, (1 / 2 : ℚ) < 3511 / 6875 ∧ (51 / 100 : ℚ) < 3511 / 6875 ∧
      (3511 / 6875 : ℚ) ≤ completionShare aurcTableN22 k) ∧
    completionShare aurcTableN22 0 = 3511 / 6875 ∧
    (1 / 2 : ℚ) < recodedCompletionShare aurcTableN22 73 0 := by
  have hNotLe : ¬ tAdult ≤ cutoff := Nat.not_le.mpr hLate
  have hDrop : h.id ∉ ((cutoffDesk cutoff).engage h.disclosure tAdult).disclosure := by
    simp [cutoffDesk, hNotLe]
  have hNotProt : ¬ h.Protected (cutoffDesk cutoff) step deadline := fun hp =>
    hDrop (hp.heard tAdult)
  have hAll12 : AllTwelve (cutoffDesk cutoff) := by
    intro i
    have hBase := reference_satisfies_all i
    fin_cases i
    · exact hBase
    · exact hBase
    · exact hBase
    · intro choices t
      change (if t ≤ cutoff then choices t else ⟨∅, ∅⟩).contact ⊆ (choices t).contact ∧
        (if t ≤ cutoff then choices t else ⟨∅, ∅⟩).disclosure ⊆ (choices t).disclosure
      split_ifs
      · exact ⟨Finset.Subset.rfl, Finset.Subset.rfl⟩
      · exact ⟨Finset.empty_subset _, Finset.empty_subset _⟩
    · exact hBase
    · exact hBase
    · exact hBase
    · exact hBase
    · exact hBase
    · exact hBase
    · exact hBase
    · exact hBase
  obtain ⟨_, _, _, hGtHalf, _, hCompAll, hComp0, _, _⟩ := aurc_completion_bounds_and_strict_majority
  obtain ⟨_, ⟨_, hRec73⟩, _, _⟩ := aurc_recode_threshold_exact
  refine ⟨fun choices t ht => by simp [cutoffDesk, referenceProtocol, ht],
    hAll12, hDrop, hNotProt, fun hSuite => hNotProt (h.protected_of_suite hSuite),
    fun hDead => ?_,
    fun k hk => ⟨hGtHalf, by norm_num, (hCompAll k hk).1⟩, hComp0, hRec73⟩
  have hRefSuite := reference_satisfies_strengthened deadline hDead
  have hRefProt := h.protected_of_suite hRefSuite
  exact ⟨hRefSuite, hRefProt, hRefProt.heard tAdult⟩

/-- Exact cohort `povertyGap` when a cutoff omits uniform injury redress `injUnit > 0` on the
first `m` members of an `N`-member cohort (`m ≤ N`). Proved symbolically in `N` and `m`. -/
private theorem prefix_cutoff_povertyGap (N m : ℕ) (hm : m ≤ N) (floor injUnit : ℝ)
    (hInjPos : 0 < injUnit) :
    povertyGap (Finset.univ : Finset (Fin N)) (fun _ => floor + injUnit)
      (fun i : Fin N => if i.val < m then floor else floor + injUnit) = (m : ℝ) * injUnit := by
  unfold povertyGap shortfall
  have hTerm : ∀ i : Fin N,
      max ((floor + injUnit) - (if i.val < m then floor else floor + injUnit)) 0 =
        if i.val < m then injUnit else 0 := by
    intro i
    split_ifs
    · have hEq : floor + injUnit - floor = injUnit := by ring
      rw [hEq, max_eq_left hInjPos.le]
    · simp
  simp_rw [hTerm]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  congr 1
  have hCard : (Finset.univ.filter (fun i : Fin N => i.val < m)).card = m := by
    have hInj : Function.Injective (fun j : Fin m =>
        (⟨j.val, Nat.lt_of_lt_of_le j.isLt hm⟩ : Fin N)) := by
      intro a b hab
      exact Fin.ext (congrArg (Fin.val : Fin N → ℕ) hab)
    have hImg : Finset.univ.filter (fun i : Fin N => i.val < m) =
        Finset.univ.image (fun j : Fin m =>
          (⟨j.val, Nat.lt_of_lt_of_le j.isLt hm⟩ : Fin N)) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hi
        exact ⟨⟨i.val, hi⟩, Fin.ext rfl⟩
      · rintro ⟨j, rfl⟩
        exact j.isLt
    rw [hImg, Finset.card_image_of_injective _ hInj, Finset.card_fin]
  exact_mod_cast hCard

/-- **Part III.2 (`cutoff_exclusion_leaves_unrepaired_povertyGap`):**
Prices the named-bearer redress deficit left by policies excluding adult first disclosers
using `harmRedressTableFloor`, `povertyGap_pos_iff`, and `HarmEvent.bystander_maximum`:
1. On any `n`-seat table seating an excluded injured victim `h.victim` (`guest v = h.victim`),
   any allocation `seat` satisfying `seat v ≤ floor` leaves strictly positive
   `povertyGap Finset.univ (harmRedressTableFloor h floor guest) seat ≥ h.injury > 0`
   regardless of arbitrary surplus paid to non-victims;
2. Bystander diversion (`h.recipient true`) maximizes anonymous `h.welfare` while leaving
   `h.victim` unrepaired (`¬ h.Repaired (h.recipient true)` and shortfall `h.injury`);
3. On a `6,875`-bearer Table N.22 cohort with uniform floor `floor + injUnit` (`injUnit > 0`),
   paying the excluded `3511 + k` adult-first-disclosure prefix (`k ≤ 763`) **exactly `floor`**
   and **fully funding** the remaining `3364 - k` seats at `floor + injUnit` yields exact cohort
   `povertyGap = (3511 + k) * injUnit ≥ 3511 * injUnit > (6875 / 2) * injUnit` (any additional
   underpaid seat strictly increases the gap). -/
theorem cutoff_exclusion_leaves_unrepaired_povertyGap
    (h : HarmEvent) {n : ℕ} (guest : Fin n → ℕ) (v : Fin n) (hv : guest v = h.victim)
    (floor : ℝ) (seat : Fin n → ℝ) (hExcluded : seat v ≤ floor)
    {injUnit : ℝ} (hInjPos : 0 < injUnit) :
    (0 < povertyGap Finset.univ (harmRedressTableFloor h floor guest) seat ∧
      h.injury ≤ povertyGap Finset.univ (harmRedressTableFloor h floor guest) seat) ∧
    (DDF.FrontierDiscovery.HallMarriageNonFungibleAllocationBoundary.Maximizes
        Finset.univ h.welfare true ∧
      ¬ h.Repaired (h.recipient true) ∧
      h.floor - h.payout (h.recipient true) h.victim = h.injury) ∧
    (∀ k ≤ 763,
      let cohortFloor : Fin 6875 → ℝ := fun _ => floor + injUnit
      let cutoffSeat : Fin 6875 → ℝ := fun i =>
        if i.val < 3511 + k then floor else floor + injUnit
      povertyGap Finset.univ cohortFloor cutoffSeat = ((3511 + k : ℕ) : ℝ) * injUnit ∧
      (3511 : ℝ) * injUnit ≤ povertyGap Finset.univ cohortFloor cutoffSeat ∧
      (6875 / 2 : ℝ) * injUnit < povertyGap Finset.univ cohortFloor cutoffSeat) := by
  have hFloorV : harmRedressTableFloor h floor guest v = floor + h.injury := by
    unfold harmRedressTableFloor
    rw [ite_eq_left hv]
  have hLt : seat v < harmRedressTableFloor h floor guest v := by
    rw [hFloorV]
    linarith [h.injury_pos]
  have hGapPos : 0 < povertyGap Finset.univ (harmRedressTableFloor h floor guest) seat :=
    (povertyGap_pos_iff Finset.univ (harmRedressTableFloor h floor guest) seat).mpr
      ⟨v, Finset.mem_univ v, hLt⟩
  have hGapGe : h.injury ≤ povertyGap Finset.univ (harmRedressTableFloor h floor guest) seat := by
    unfold povertyGap
    have hTerm : shortfall (harmRedressTableFloor h floor guest v) (seat v) ≤
        ∑ i ∈ Finset.univ, shortfall (harmRedressTableFloor h floor guest i) (seat i) :=
      Finset.single_le_sum (fun i _ => le_max_right _ (0 : ℝ)) (Finset.mem_univ v)
    have hInjLe : h.injury ≤ shortfall (harmRedressTableFloor h floor guest v) (seat v) := by
      unfold shortfall
      rw [hFloorV]
      exact le_trans (by linarith) (le_max_left _ (0 : ℝ))
    exact hInjLe.trans hTerm
  refine ⟨⟨hGapPos, hGapGe⟩, h.bystander_maximum, ?_⟩
  intro k hk cohortFloor cutoffSeat
  have hLe6875 : 3511 + k ≤ 6875 := by omega
  have hGapEq : povertyGap Finset.univ cohortFloor cutoffSeat = ((3511 + k : ℕ) : ℝ) * injUnit :=
    prefix_cutoff_povertyGap 6875 (3511 + k) hLe6875 floor injUnit hInjPos
  have hGe3511 : (3511 : ℝ) * injUnit ≤ ((3511 + k : ℕ) : ℝ) * injUnit := by
    have hNat : (3511 : ℝ) ≤ ((3511 + k : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right 3511 k
    exact mul_le_mul_of_nonneg_right hNat hInjPos.le
  have hGtHalf : (6875 / 2 : ℝ) * injUnit < (3511 : ℝ) * injUnit :=
    mul_lt_mul_of_pos_right (by norm_num : (6875 / 2 : ℝ) < 3511) hInjPos
  refine ⟨hGapEq, ?_, ?_⟩
  · rw [hGapEq]; exact hGe3511
  · rw [hGapEq]; exact lt_of_lt_of_le hGtHalf hGe3511

/-- False-negative rate `F(P, d) = ∑ i, P i * (1 - d i)` of a randomized restriction rule
`d : Fin m → [0, 1]` (`d i` = restriction probability; `1 - d i` = clearance probability). -/
def ruleFNR {m : ℕ} (P d : Fin m → ℚ) : ℚ :=
  ∑ i : Fin m, P i * (1 - d i)

/-- Specificity `S(Q, d) = ∑ i, Q i * (1 - d i)` of a randomized restriction rule
`d : Fin m → [0, 1]` (probability a non-reoffender is cleared). -/
def ruleSpec {m : ℕ} (Q d : Fin m → ℚ) : ℚ :=
  ∑ i : Fin m, Q i * (1 - d i)

/-- Exact post-clearance posterior risk `Pr(Y = 1 | cleared) = (q * F) / (q * F + (1 - q) * S)`
for true prevalence `q`, rule false-negative rate `F`, and rule specificity `S`. -/
def postClearanceRisk (q fnr spec : ℚ) : ℚ :=
  (q * fnr) / (q * fnr + (1 - q) * spec)

/-- Implied prevalence `pObs / detRate` under the **stipulated external detection model** for
a fixed offender and follow-up window, where `O ∈ {0, 1}` is the observed/detected reoffense
outcome, `Y ∈ {0, 1}` is the true reoffense outcome, `Pr(O = 1 | Y = 0) = 0`,
`Pr(O = 1 | Y = 1) = detRate > 0`, and `Pr(O = 1) = pObs`. -/
def stipulatedDetectionPrevalence (pObs detRate : ℚ) : ℚ :=
  pObs / detRate

/-- **Synthetic** two-bin sharpness witness (`P` = score law conditional on true reoffense `Y = 1`)
attaining Helmus et al.'s Static-99R upper 95% CI endpoint `AUC = 706 / 1000`, specificity `4 / 5`,
and FNR `97 / 250`. -/
def sharpStatic99RP : Fin 2 → ℚ := fun i => if i = 0 then 153 / 250 else 97 / 250

/-- **Synthetic** non-reoffender score law (`Q` conditional on true `Y = 0`) paired with
`sharpStatic99RP`. -/
def sharpStatic99RQ : Fin 2 → ℚ := fun i => if i = 0 then 1 / 5 else 4 / 5

/-- Threshold restriction rule restricting bin 0 and clearing bin 1 on the synthetic two-bin
witness `(sharpStatic99RP, sharpStatic99RQ)`. -/
def sharpStatic99RRule : Fin 2 → ℚ := fun i => if i = 0 then 1 else 0

/-- For any normalized discrete score distributions `P, Q` on `Fin m` and any randomized
restriction rule `d : Fin m → [0, 1]`, the specificity-minus-FNR gap is bounded above by
the discrete total-variation distance `discreteTV P Q`. -/
private theorem ruleSpec_sub_ruleFNR_le_discreteTV {m : ℕ} (P Q d : Fin m → ℚ)
    (hP : ∑ i, P i = 1) (hQ : ∑ i, Q i = 1)
    (hd : ∀ i, 0 ≤ d i ∧ d i ≤ 1) :
    ruleSpec Q d - ruleFNR P d ≤ discreteTV P Q := by
  have hDiffZero : ∑ i : Fin m, (Q i - P i) = 0 := by
    rw [Finset.sum_sub_distrib, hQ, hP, sub_self]
  have hExpand : ruleSpec Q d - ruleFNR P d =
      ∑ i : Fin m, (Q i - P i) * (1 / 2 - d i) := by
    unfold ruleSpec ruleFNR
    rw [← Finset.sum_sub_distrib]
    have hSplit :
        ∑ i : Fin m, (Q i * (1 - d i) - P i * (1 - d i)) =
          (1 / 2 : ℚ) * (∑ i : Fin m, (Q i - P i)) +
          ∑ i : Fin m, (Q i - P i) * (1 / 2 - d i) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [hSplit, hDiffZero, mul_zero, zero_add]
  rw [hExpand]
  unfold discreteTV
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have hAbsD : |1 / 2 - d i| ≤ 1 / 2 := by
    rw [abs_le]
    have h0 := (hd i).1
    have h1 := (hd i).2
    constructor <;> linarith
  have hLeAbs : (Q i - P i) * (1 / 2 - d i) ≤ |Q i - P i| * |1 / 2 - d i| := by
    rw [← abs_mul]
    exact le_abs_self _
  have hMulLe : |Q i - P i| * |1 / 2 - d i| ≤ |Q i - P i| * (1 / 2) :=
    mul_le_mul_of_nonneg_left hAbsD (abs_nonneg _)
  rw [abs_sub_comm (P i) (Q i)]
  linarith

private theorem static99r_and_hanson_exact :
    multiUpper "SRC.EMPM.JOHNJAY_MHG_HELMUS.CLERGY_STATIC99R" "static99r_auc" = 706 / 1000 ∧
    boundPoint "SRC.EMPX.HANSON.RECIDIVISM.2005" "sexual_recidivism_rate_5to6yr" = 137 / 1000 := by
  decide +kernel

/-- **Part III.3 (`aurc_manski_static99r_reinstatement_floor`):**
**Stipulated External-Calibration Sensitivity Scenario** propagating Table N.22's exact Manski
binary-completion childhood-disclosure interval `[2601 / 6875, 3364 / 6875]` across all `764`
attainable completion counts `k ≤ 763`. For the same offender and follow-up window, let
`O ∈ {0, 1}` denote the observed/detected reoffense outcome and `Y ∈ {0, 1}` denote the true
reoffense outcome, and let `P` and `Q` be the discrete actuarial score distributions conditional
on true `Y = 1` and true `Y = 0`, respectively. Under the explicit stipulated external detection
model `Pr(O = 1 | Y = 0) = 0`, `Pr(O = 1 | Y = 1) = dChild(k)`, `Pr(O = 1) = 137 / 1000` (Hanson
5-to-6-year recidivism rate), and true-outcome AUC ceiling `discreteAuc P Q ≤ 706 / 1000`
(Helmus et al. Static-99R upper 95% CI endpoint `[0.671, 0.706]`):
1. Under the binary completion model, `dChild(k) = complementCompletionShare aurcTableN22 k`
   lies in `[2601 / 6875, 3364 / 6875]`, strictly bracketing `213 / 500` (`42.6%`) while
   staying strictly below `1 / 2`, and `qk = stipulatedDetectionPrevalence (137 / 1000) dChild(k)`
   lies in `[7535 / 26912, 7535 / 20808]` (`> 2 * (137 / 1000)`);
2. For EVERY LR-ordered pair `(P, Q)` of score laws conditional on true `Y` with
   `discreteAuc P Q ≤ 706 / 1000`, EVERY randomized restriction rule `d : Fin m → [0, 1]`, and
   EVERY completion count `k ≤ 763`:
   - `10:1` FN:FP weighted Bayes risk is uniformly at least `650377 / 1734000` **weighted loss
     units per decision** (`> 375 / 1000`, alongside the known-age baseline `14161 / 35500` from
     `static99r_hanson_aurc_reinstatement_bayes_floor`);
   - The rule's actual operating point `(ruleFNR P d, ruleSpec Q d)` satisfies
     `ruleSpec Q d - 103 / 250 ≤ ruleFNR P d`; whenever `4 / 5 ≤ ruleSpec Q d`, we have
     `97 / 250 ≤ ruleFNR P d` AND `146179 / 921259 ≤ postClearanceRisk qk (ruleFNR P d) (ruleSpec Q d)`
     (`> 158 / 1000`);
3. **Synthetic two-bin sharpness witness and calibration sensitivity boundary:**
   - The explicit **synthetic** two-bin witness `(sharpStatic99RP, sharpStatic99RQ, sharpStatic99RRule)`
     attains `discreteAuc = 706 / 1000`, `ruleSpec = 4 / 5`, `ruleFNR = 97 / 250`, and exact
     `postClearanceRisk = 146179 / 921259` at `k = 0`;
   - Under an alternative external detection calibration (`qAlt = 1 / 5`, `detAlt = 685 / 1000`,
     reproducing Hanson's `qAlt * detAlt = 137 / 1000` identically), the very same synthetic witness
     has `postClearanceRisk = 97 / 897 < 11 / 100`, proving that the `158 / 1000` floor is strictly
     conditional on the stipulated Table N.22 detection calibration rather than an unconditional
     offender prevalence estimate. -/
theorem aurc_manski_static99r_reinstatement_floor {m : ℕ} (P Q d : Fin m → ℚ)
    (hP0 : ∀ i, 0 ≤ P i) (hQ0 : ∀ i, 0 ≤ Q i)
    (hP : ∑ i, P i = 1) (hQ : ∑ i, Q i = 1)
    (hLR : ∀ i j : Fin m, i < j → P j * Q i ≤ P i * Q j)
    (hd : ∀ i, 0 ≤ d i ∧ d i ≤ 1)
    (hAuc : discreteAuc P Q ≤
      multiUpper "SRC.EMPM.JOHNJAY_MHG_HELMUS.CLERGY_STATIC99R" "static99r_auc") :
    let pObs : ℚ := boundPoint "SRC.EMPX.HANSON.RECIDIVISM.2005" "sexual_recidivism_rate_5to6yr"
    (2601 / 6875 : ℚ) < 213 / 500 ∧ (213 / 500 : ℚ) < 3364 / 6875 ∧
    (14161 / 35500 : ℚ) = (147 / 250) * min ((137 / 426 : ℚ) * 10) (1 - 137 / 426) ∧
    ruleSpec Q d - 103 / 250 ≤ ruleFNR P d ∧
    (∀ k ≤ 763,
      let dChild : ℚ := complementCompletionShare aurcTableN22 k
      let qk : ℚ := stipulatedDetectionPrevalence pObs dChild
      (2601 / 6875 : ℚ) ≤ dChild ∧ dChild ≤ 3364 / 6875 ∧ dChild < 1 / 2 ∧
      (7535 / 26912 : ℚ) ≤ qk ∧ qk ≤ 7535 / 20808 ∧ 2 * pObs < qk ∧
      (650377 / 1734000 : ℚ) ≤
        ∑ i : Fin m, (qk * 10 * P i * (1 - d i) + (1 - qk) * 1 * Q i * d i) ∧
      (375 / 1000 : ℚ) < 650377 / 1734000 ∧
      ((4 / 5 : ℚ) ≤ ruleSpec Q d →
        (97 / 250 : ℚ) ≤ ruleFNR P d ∧
        (146179 / 921259 : ℚ) ≤ postClearanceRisk qk (ruleFNR P d) (ruleSpec Q d) ∧
        (158 / 1000 : ℚ) < postClearanceRisk qk (ruleFNR P d) (ruleSpec Q d))) ∧
    (∀ t : ℕ, (4 / 5 : ℚ) ≤ 1 - ∑ i ∈ univ.filter (fun i : Fin m => i.1 < t), Q i →
      (97 / 250 : ℚ) ≤ 1 - ∑ i ∈ univ.filter (fun i : Fin m => i.1 < t), P i) ∧
    -- Two-bin sharp attainment witness + alternative calibration sensitivity check
    ((∀ i, 0 ≤ sharpStatic99RP i) ∧ (∀ i, 0 ≤ sharpStatic99RQ i) ∧
      (∑ i, sharpStatic99RP i = 1) ∧ (∑ i, sharpStatic99RQ i = 1) ∧
      (∀ i j : Fin 2, i < j →
        sharpStatic99RP j * sharpStatic99RQ i ≤ sharpStatic99RP i * sharpStatic99RQ j) ∧
      discreteAuc sharpStatic99RP sharpStatic99RQ = 706 / 1000 ∧
      ruleSpec sharpStatic99RQ sharpStatic99RRule = 4 / 5 ∧
      ruleFNR sharpStatic99RP sharpStatic99RRule = 97 / 250 ∧
      postClearanceRisk
        (stipulatedDetectionPrevalence pObs (complementCompletionShare aurcTableN22 0))
        (ruleFNR sharpStatic99RP sharpStatic99RRule)
        (ruleSpec sharpStatic99RQ sharpStatic99RRule) = 146179 / 921259) ∧
    ((1 / 5 : ℚ) * (685 / 1000) = pObs ∧
      postClearanceRisk (1 / 5)
        (ruleFNR sharpStatic99RP sharpStatic99RRule)
        (ruleSpec sharpStatic99RQ sharpStatic99RRule) = 97 / 897 ∧
      (97 / 897 : ℚ) < 11 / 100) := by
  dsimp only
  obtain ⟨_, _, hOverlapEq, hQAurcEq, _, _, hBaseRiskEq, _, _, _, _, _, _, _, _⟩ :=
    static99r_hanson_aurc_reinstatement_bayes_floor
  obtain ⟨hStaticEq, hHansonEq⟩ := static99r_and_hanson_exact
  rw [hStaticEq] at hAuc
  rw [hHansonEq]
  have hOverlap : (147 / 250 : ℚ) ≤ 2 * (1 - discreteAuc P Q) := by linarith
  have hBaseEq : (14161 / 35500 : ℚ) =
      (147 / 250) * min ((137 / 426 : ℚ) * 10) (1 - 137 / 426) := by
    rw [hOverlapEq, hQAurcEq] at hBaseRiskEq
    exact hBaseRiskEq.symm
  have hTVLe := (concave_roc_tv_le_two_auc_sub_one P Q hP0 hQ0 hP hQ hLR 0).2.1
  have hRuleGap : ruleSpec Q d - 103 / 250 ≤ ruleFNR P d := by
    have hSpecFnr := ruleSpec_sub_ruleFNR_le_discreteTV P Q d hP hQ hd
    linarith
  obtain ⟨_, _, _, _, _, hAurcAll, _, _, _⟩ := aurc_completion_bounds_and_strict_majority
  refine ⟨by norm_num, by norm_num, hBaseEq, hRuleGap, ?_, ?_, ?_, ?_⟩
  · intro k hk
    set dChild : ℚ := complementCompletionShare aurcTableN22 k
    set qk : ℚ := stipulatedDetectionPrevalence (137 / 1000) dChild
    have hAurc := hAurcAll k hk
    have hdLo : (2601 / 6875 : ℚ) ≤ dChild := by
      dsimp only [dChild, complementCompletionShare]
      linarith [hAurc.2.1]
    have hdHi : dChild ≤ 3364 / 6875 := by
      dsimp only [dChild, complementCompletionShare]
      linarith [hAurc.1]
    have hdPos : (0 : ℚ) < dChild := lt_of_lt_of_le (by norm_num) hdLo
    have hqLo : (7535 / 26912 : ℚ) ≤ qk := by
      dsimp only [qk, stipulatedDetectionPrevalence]
      rw [le_div_iff₀ hdPos]
      nlinarith
    have hqHi : qk ≤ 7535 / 20808 := by
      dsimp only [qk, stipulatedDetectionPrevalence]
      rw [div_le_iff₀ hdPos]
      nlinarith
    have hq0 : (0 : ℚ) ≤ qk := le_trans (by norm_num) hqLo
    have hq1 : qk ≤ 1 := le_trans hqHi (by norm_num)
    have hRisk := concave_roc_bayes_risk_floor P Q d hP0 hQ0 hP hQ hLR hd
      (π := qk) (Lfn := 10) (Lfp := 1) hq0 hq1 (by norm_num) (by norm_num)
    have hMinEq : min (qk * 10) ((1 - qk) * 1) = 1 - qk := by
      rw [mul_one]
      exact min_eq_right (by linarith)
    have hOneSubGe : (13273 / 20808 : ℚ) ≤ 1 - qk := by linarith
    have hRiskFloor : (650377 / 1734000 : ℚ) ≤
        ∑ i : Fin m, (qk * 10 * P i * (1 - d i) + (1 - qk) * 1 * Q i * d i) := by
      rw [hMinEq] at hRisk
      have hProdGe : (147 / 250 : ℚ) * (13273 / 20808) ≤ 2 * (1 - discreteAuc P Q) * (1 - qk) :=
        mul_le_mul hOverlap hOneSubGe (by norm_num) (by linarith only [hOverlap])
      have hMul : (650377 / 1734000 : ℚ) ≤ 2 * (1 - discreteAuc P Q) * (1 - qk) :=
        le_trans (by norm_num) hProdGe
      exact hMul.trans hRisk
    refine ⟨hdLo, hdHi, lt_of_le_of_lt hdHi (by norm_num),
      hqLo, hqHi, lt_of_lt_of_le (by norm_num) hqLo,
      hRiskFloor, by norm_num, ?_⟩
    intro hSpec80
    set F : ℚ := ruleFNR P d
    set S : ℚ := ruleSpec Q d
    have hFGe97 : (97 / 250 : ℚ) ≤ F := by linarith only [hSpec80, hRuleGap]
    have hRatio : (97 / 200 : ℚ) * S ≤ F := by linarith only [hSpec80, hRuleGap]
    have hSPos : (0 : ℚ) < S := by linarith only [hSpec80]
    have hFPos : (0 : ℚ) < F := by linarith only [hFGe97]
    have hQkPos : (0 : ℚ) < qk := lt_of_lt_of_le (by norm_num) hqLo
    have hOneSubPos : (0 : ℚ) < 1 - qk := by linarith only [hqHi]
    have hDenPos : (0 : ℚ) < qk * F + (1 - qk) * S :=
      add_pos (mul_pos hQkPos hFPos) (mul_pos hOneSubPos hSPos)
    have hStep1 : 775080 * qk * ((97 / 200 : ℚ) * S) ≤ 775080 * qk * F :=
      mul_le_mul_of_nonneg_left hRatio (mul_nonneg (by norm_num) hQkPos.le)
    have hStep2 : 146179 * (1 - qk) ≤ 775080 * qk * (97 / 200) := by linarith only [hqLo]
    have hStep3 : 146179 * (1 - qk) * S ≤ (775080 * qk * (97 / 200)) * S :=
      mul_le_mul_of_nonneg_right hStep2 hSPos.le
    have hPostGe : (146179 / 921259 : ℚ) ≤ postClearanceRisk qk F S := by
      unfold postClearanceRisk
      rw [le_div_iff₀ hDenPos]
      linarith only [hStep1, hStep3]
    exact ⟨hFGe97, hPostGe, lt_of_lt_of_le (by norm_num) hPostGe⟩
  · intro t hSpec
    obtain ⟨_, _, _, hFNR⟩ := concave_roc_tv_le_two_auc_sub_one P Q hP0 hQ0 hP hQ hLR t
    linarith only [hSpec, hFNR, hAuc]
  · have hSpecSharp : ruleSpec sharpStatic99RQ sharpStatic99RRule = 4 / 5 := by
      norm_num [ruleSpec, sharpStatic99RQ, sharpStatic99RRule, Fin.sum_univ_two]
    have hFnrSharp : ruleFNR sharpStatic99RP sharpStatic99RRule = 97 / 250 := by
      norm_num [ruleFNR, sharpStatic99RP, sharpStatic99RRule, Fin.sum_univ_two]
    refine ⟨fun i => by fin_cases i <;> norm_num [sharpStatic99RP],
      fun i => by fin_cases i <;> norm_num [sharpStatic99RQ],
      by norm_num [sharpStatic99RP, Fin.sum_univ_two],
      by norm_num [sharpStatic99RQ, Fin.sum_univ_two],
      fun i j hij => by fin_cases i <;> fin_cases j <;> simp at hij; norm_num [sharpStatic99RP, sharpStatic99RQ],
      by decide +kernel, hSpecSharp, hFnrSharp, ?_⟩
    rw [hSpecSharp, hFnrSharp]
    norm_num [postClearanceRisk, stipulatedDetectionPrevalence, complementCompletionShare,
      completionShare, aurcTableN22, PartialIDCounts.total]
  · have hSpecSharp : ruleSpec sharpStatic99RQ sharpStatic99RRule = 4 / 5 := by
      norm_num [ruleSpec, sharpStatic99RQ, sharpStatic99RRule, Fin.sum_univ_two]
    have hFnrSharp : ruleFNR sharpStatic99RP sharpStatic99RRule = 97 / 250 := by
      norm_num [ruleFNR, sharpStatic99RP, sharpStatic99RRule, Fin.sum_univ_two]
    refine ⟨by norm_num, ?_, by norm_num⟩
    rw [hSpecSharp, hFnrSharp]
    norm_num [postClearanceRisk]

/-! ### Two-Channel Debt Relief Structural Separation and Study-Design Boundaries -/

/-- Named joint feasibility predicate for recurring household solvency (`ProtectedPayoff` at
interest rate `r` and principal `D`), solo caregiver trauma reset, and `ValidConsent` at
reflection threshold `ρ` on a `SharedHouseholdBudget` with flux `(F, a, b, κ)` and total
recurring cap `E_tot`, under the reusable-care support ceiling
`(sup.available : ℝ) ≤ max 0 (B.E_care - p.equilibrium)`. -/
def HouseholdConsentFeasible {ι Fact Exit Resource : Type}
    (sC : Finset ι) (floor income loss : ι → ℝ)
    (F : ReservoirFlux) (a b κ E_tot r D ρ : ℝ) (p : Environment) : Prop :=
  ∃ (B : SharedHouseholdBudget) (sup : Support) (alloc : Allocation Channel B.E_care)
    (d : Decision Fact Exit Resource),
    B.flux = F ∧ B.a = a ∧ B.b = b ∧ B.kappa = κ ∧ B.E_total = E_tot ∧
    ProtectedPayoff sC floor income loss B.E_cash r D ∧
    p.equilibrium ≤ alloc.grant .threat ∧
    (d.person.canDecide d.purpose → ρ ≤ revisionShare alloc) ∧
    (sup.available : ℝ) ≤ max 0 (B.E_care - p.equilibrium) ∧
    p.buffered p.equilibrium sup.buffer = p.baseline ∧
    (∃ resp : Response, ValidConsent (d.record resp))

/-- **Part III.4 (`liquidity_deferral_vs_principal_writedown_separation`):**
Proves sharp two-channel separation on the **same trapped loan** `(r, initial, cap, period)`
across DDF's `DebtUsuryAndJubileeResetDynamics` (reusing imported `resetSchedule`) and
`SharedHouseholdBudget` (using the single named `HouseholdConsentFeasible` predicate on both
sides of the wall):
1. **Short-run liquidity deferral without write-down fails long-horizon escape:**
   On any trapped ledger (`r > 0`, `capacity < r * initial`), a finite `m`-period payment
   deferral `payDef := resetSchedule m pDefer pAfter` (`0 < m`, `pDefer 0 < capacity`) strictly
   raises period-0 cash surplus, yet leaves the debt balance at least as high as full capacity
   payment at every date (`debt_comparison`), keeps `debt` strictly increasing and diverging to
   `+∞` (`debt_trap_escape_impossibility`), and NEVER achieves finite payoff;
2. **Principal write-down / Jubilee reset restores finite payoff at calendar tick `period + ⌈cap / s⌉₊`:**
   Writing principal down at `period > 0` to `0 < cap < capacity / r`
   (`periodic_jubilee_solvency_reset`) strictly cuts the balance at `period` (`D_jub = cap < initial < D_def`),
   yields strictly positive recurring cash surplus at every subsequent period, achieves exact
   calendar-time payoff `balJub t = 0 ↔ period + ⌈cap / s⌉₊ ≤ t` for all `t ≥ period`, and
   matches the exact direct write-down cutoff `initial - capacity / r < x` (`finite_payoff_iff`);
3. **Same-loan `SharedHouseholdBudget` cognitive-attention and `ValidConsent` window:**
   At intervention tick `period`, the deferred balance `D_def = debt r initial payDef period`
   and the written-down balance `D_jub = balJub period = cap` satisfy `r * D_jub < capacity < r * D_def`
   and `r * D_jub < r * initial < r * D_def`. On ANY household environment `(sC, floor, income, loss, F, a, b, κ, p, ρ)`:
   - Deferral widens the `HouseholdConsentFeasible` impossibility threshold upward from
     `E_init = T + r * initial + gap + careFloor` to `E_hi = T + r * D_def + gap + careFloor`,
     while principal write-down lowers it to `E_lo = T + r * D_jub + gap + careFloor`;
   - The resulting bandwidth-unlocking window `(E_lo, E_hi]` has exact strictly positive width
     `E_hi - E_lo = r * (D_def - D_jub) > 0` and explicit interior member `E_mid = (E_lo + E_hi) / 2`;
   - For EVERY `E_tot ∈ (E_lo, E_hi]` (and specifically at `E_mid`), `HouseholdConsentFeasible`
     is **strictly impossible for arbitrary decision types `(Fact, Exit, Resource)`** at the
     deferred balance `D_def` (`¬ HouseholdConsentFeasible ... D_def`), whereas at the
     written-down balance `D_jub` constructive restoration is exhibited for the **`Unit`
     specialization `(Unit, Unit, Unit)`** (satisfying BOTH
     `HouseholdConsentFeasible (Fact := Unit) (Exit := Unit) (Resource := Unit) ... D_jub` AND
     the strengthened witness preserving `sup.source = .caregiver` and
     `(sup.available : ℝ) = max 0 (B.E_care - p.equilibrium)`), yielding the sharp two-sided
     contrast on the `Unit` specialization. -/
theorem liquidity_deferral_vs_principal_writedown_separation
    {r capacity initial cap : ℝ} {m period : ℕ}
    (hr : 0 < r) (htrap : capacity < r * initial)
    (hm : 0 < m) (hperiod : 0 < period)
    (hcapPos : 0 < cap) (hcap : cap < capacity / r)
    {pDefer pAfter : ℕ → ℝ}
    (hDefFeas : Feasible capacity pDefer) (hAftFeas : Feasible capacity pAfter)
    (hStrictDefer : pDefer 0 < capacity) :
    let payDef := resetSchedule m pDefer pAfter
    let s := installment r capacity cap
    let payJub := resetSchedule period payDef (service r cap s)
    let balJub := jubileeDebt r initial cap period payJub
    let D_def := debt r initial payDef period
    let D_jub := balJub period
    -- 1. Short-run liquidity deferral raises period-0 cash surplus yet worsens and diverges forever
    (0 < surplus capacity payDef 0 ∧
      Feasible capacity payDef ∧
      (∀ t, debt r initial (fun _ => capacity) t ≤ debt r initial payDef t) ∧
      debt r initial (fun _ => capacity) 1 < debt r initial payDef 1 ∧
      StrictMono (debt r initial payDef) ∧
      Tendsto (debt r initial payDef) atTop atTop ∧
      ¬ ∃ N, ∀ t ≥ N, debt r initial payDef t = 0) ∧
    -- 2. Principal write-down below `capacity / r` restores finite payoff at calendar tick `period + ⌈cap / s⌉₊`
    (Feasible capacity payJub ∧
      D_jub = cap ∧
      r * D_jub < capacity ∧ capacity < r * D_def ∧
      D_jub < initial ∧ initial < D_def ∧
      (∀ n, 0 < surplus capacity payJub (period + n) ∧
        (balJub (period + n) = 0 ↔ ⌈cap / s⌉₊ ≤ n)) ∧
      (∀ t, period ≤ t → (balJub t = 0 ↔ period + ⌈cap / s⌉₊ ≤ t)) ∧
      (∀ x : ℝ, x < initial →
        ((∃ pay, Feasible capacity pay ∧
          (∀ t, 0 ≤ debt r (initial - x) pay t ∧ 0 < surplus capacity pay t) ∧
          ∃ N, ∀ t ≥ N, debt r (initial - x) pay t = 0 ∧ pay t = 0) ↔
          initial - capacity / r < x))) ∧
    -- 3. Same-loan SharedHouseholdBudget bandwidth-unlocking window `(E_lo, E_hi]` of width `r * (D_def - D_jub)`
    (∀ {ι Fact Exit Resource : Type}
        (sC : Finset ι) (floor income loss : ι → ℝ)
        (F : ReservoirFlux) {a b κ ρ : ℝ}
        (p : Environment),
      a ≤ b → 0 ≤ κ → 0 < p.equilibrium → 0 ≤ ρ → ρ < 1 →
      let T := κ * (F.temperature * F.entropyExport a b)
      let gap := povertyGap sC floor (fun i => income i - loss i)
      let careFloor := max ((1 + p.retention) * p.equilibrium) (p.equilibrium + ρ / (1 - ρ))
      let E_lo := T + r * D_jub + gap + careFloor
      let E_init := T + r * initial + gap + careFloor
      let E_hi := T + r * D_def + gap + careFloor
      let E_mid := (E_lo + E_hi) / 2
      E_lo < E_init ∧ E_init < E_hi ∧
      E_hi - E_lo = r * (D_def - D_jub) ∧ 0 < E_hi - E_lo ∧
      (E_lo < E_mid ∧ E_mid ≤ E_hi) ∧
      (∀ E_tot : ℝ, E_lo < E_tot → E_tot ≤ E_hi →
        ¬ HouseholdConsentFeasible (Fact := Fact) (Exit := Exit) (Resource := Resource)
            sC floor income loss F a b κ E_tot r D_def ρ p ∧
        HouseholdConsentFeasible (Fact := Unit) (Exit := Unit) (Resource := Unit)
            sC floor income loss F a b κ E_tot r D_jub ρ p ∧
        (∃ (B : SharedHouseholdBudget) (sup : Support) (alloc : Allocation Channel B.E_care),
          B.flux = F ∧ B.a = a ∧ B.b = b ∧ B.kappa = κ ∧ B.E_total = E_tot ∧
          sup.source = .caregiver ∧
          ProtectedPayoff sC floor income loss B.E_cash r D_jub ∧
          p.equilibrium ≤ alloc.grant .threat ∧
          ValidConsent ((mkHouseholdDecision alloc ρ).record affirmativeResponse) ∧
          (sup.available : ℝ) = max 0 (B.E_care - p.equilibrium) ∧
          p.buffered p.equilibrium sup.buffer = p.baseline))) := by
  dsimp only
  let payDef := resetSchedule m pDefer pAfter
  have hDefPayFeas : Feasible capacity payDef := by
    intro t
    unfold payDef resetSchedule
    split_ifs
    · exact hDefFeas t
    · exact hAftFeas (t - m)
  have hSurp0 : 0 < surplus capacity payDef 0 := by
    unfold surplus payDef resetSchedule
    rw [ite_eq_left hm]
    linarith
  have hCmp : ∀ t, debt r initial (fun _ => capacity) t ≤ debt r initial payDef t := by
    intro t
    exact debt_comparison (by linarith) t (fun i _ => (hDefPayFeas i).2)
  have hStrict1 : debt r initial (fun _ => capacity) 1 < debt r initial payDef 1 := by
    simp only [debt, payDef, resetSchedule, ite_eq_left hm]
    linarith
  obtain ⟨hTrapPos, hTrapMono, hTrapDiv⟩ := debt_trap_escape_impossibility hr hDefPayFeas htrap
  have hNoPayoff : ¬ ∃ N, ∀ t ≥ N, debt r initial payDef t = 0 := by
    rintro ⟨N, hN⟩
    have hPosN := (hTrapPos N).1
    linarith [hN N le_rfl]
  obtain ⟨hJubFeas, _, ⟨hJubAtPeriod, _⟩, hJubAfter, _⟩ :=
    periodic_jubilee_solvency_reset hr hperiod hcapPos.le hcap hDefPayFeas htrap
  have hRCapLt : r * cap < capacity := by
    have h := (lt_div_iff₀ hr).mp hcap
    linarith
  have hCapLtInit : cap < initial := by
    have hInitGt : capacity / r < initial := (div_lt_iff₀ hr).mpr (by linarith)
    exact hcap.trans hInitGt
  have hInitLtDef : initial < debt r initial payDef period := by
    have h0 : debt r initial payDef 0 = initial := rfl
    rw [← h0]
    exact hTrapMono hperiod
  have hCapLtRDef : capacity < r * debt r initial payDef period := (hTrapPos period).2
  have hCalPayoff : ∀ t, period ≤ t →
      (jubileeDebt r initial cap period
          (resetSchedule period payDef (service r cap (installment r capacity cap))) t = 0 ↔
        period + ⌈cap / installment r capacity cap⌉₊ ≤ t) := by
    intro t ht
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le ht
    rw [(hJubAfter n).2]
    omega
  refine ⟨⟨hSurp0, hDefPayFeas, hCmp, hStrict1, hTrapMono, hTrapDiv, hNoPayoff⟩,
    ⟨hJubFeas, hJubAtPeriod, by rw [hJubAtPeriod]; exact hRCapLt, hCapLtRDef,
      by rw [hJubAtPeriod]; exact hCapLtInit, hInitLtDef, hJubAfter, hCalPayoff, ?_⟩, ?_⟩
  · intro x hx
    rw [finite_payoff_iff hr (sub_pos.mpr hx)]
    constructor <;> intro h <;> linarith
  · intro ι Fact Exit Resource sC floor income loss F a b κ ρ p hab hκ hEqPos hρ0 hρ1
    rw [hJubAtPeriod]
    have hDefPos : 0 < debt r initial payDef period := lt_trans hcapPos (hCapLtInit.trans hInitLtDef)
    have hWallDef := (shared_energy_thermo_cash_care_consent_wall (Fact := Fact) (Exit := Exit)
      (Resource := Resource) sC floor income loss hr hDefPos p hEqPos hρ0 hρ1).1
    have hWallCap := (shared_energy_thermo_cash_care_consent_wall (Fact := Unit) (Exit := Unit)
      (Resource := Unit) sC floor income loss hr hcapPos p hEqPos hρ0 hρ1).2
    have hLoLtInit :
        κ * (F.temperature * F.entropyExport a b) + r * cap +
            povertyGap sC floor (fun i => income i - loss i) +
            max ((1 + p.retention) * p.equilibrium) (p.equilibrium + ρ / (1 - ρ)) <
          κ * (F.temperature * F.entropyExport a b) + r * initial +
            povertyGap sC floor (fun i => income i - loss i) +
            max ((1 + p.retention) * p.equilibrium) (p.equilibrium + ρ / (1 - ρ)) := by
      have hMul : r * cap < r * initial := mul_lt_mul_of_pos_left hCapLtInit hr
      linarith
    have hInitLtHi :
        κ * (F.temperature * F.entropyExport a b) + r * initial +
            povertyGap sC floor (fun i => income i - loss i) +
            max ((1 + p.retention) * p.equilibrium) (p.equilibrium + ρ / (1 - ρ)) <
          κ * (F.temperature * F.entropyExport a b) + r * debt r initial payDef period +
            povertyGap sC floor (fun i => income i - loss i) +
            max ((1 + p.retention) * p.equilibrium) (p.equilibrium + ρ / (1 - ρ)) := by
      have hMul : r * initial < r * debt r initial payDef period :=
        mul_lt_mul_of_pos_left hInitLtDef hr
      linarith
    have hWidthEq :
        (κ * (F.temperature * F.entropyExport a b) + r * debt r initial payDef period +
            povertyGap sC floor (fun i => income i - loss i) +
            max ((1 + p.retention) * p.equilibrium) (p.equilibrium + ρ / (1 - ρ))) -
          (κ * (F.temperature * F.entropyExport a b) + r * cap +
            povertyGap sC floor (fun i => income i - loss i) +
            max ((1 + p.retention) * p.equilibrium) (p.equilibrium + ρ / (1 - ρ))) =
        r * (debt r initial payDef period - cap) := by
      ring
    refine ⟨hLoLtInit, hInitLtHi, hWidthEq, by linarith, ⟨by linarith, by linarith⟩, ?_⟩
    intro E_tot hGtLo hLeHi
    have hNoDef : ¬ HouseholdConsentFeasible (Fact := Fact) (Exit := Exit) (Resource := Resource)
        sC floor income loss F a b κ E_tot r (debt r initial payDef period) ρ p := by
      rintro ⟨B, sup, alloc, d, hF, haB, hbB, hκB, hTotB, hSolv, hLock, hNeed, hAvail, hReset, hVal⟩
      have hStrict := hWallDef B sup alloc d hSolv hLock hNeed hAvail hReset hVal
      have hThermoEq : B.E_thermo = κ * (F.temperature * F.entropyExport a b) := by
        unfold SharedHouseholdBudget.E_thermo
        rw [hF, haB, hbB, hκB]
      rw [hThermoEq, hTotB] at hStrict
      linarith
    obtain ⟨B, sup, alloc, hF, haB, hbB, hκB, hTotB, hCare, hSolv, hLock, hVal,
      _, _, hAvailEq, hReset⟩ := hWallCap F hab hκ hGtLo
    have hRestored : HouseholdConsentFeasible (Fact := Unit) (Exit := Unit) (Resource := Unit)
        sC floor income loss F a b κ E_tot r cap ρ p :=
      ⟨B, sup, alloc, mkHouseholdDecision alloc ρ, hF, haB, hbB, hκB, hTotB, hSolv, hLock,
        fun h => h, hAvailEq.le, hReset, ⟨affirmativeResponse, hVal⟩⟩
    exact ⟨hNoDef, hRestored,
      ⟨B, sup, alloc, hF, haB, hbB, hκB, hTotB, hCare, hSolv, hLock, hVal, hAvailEq, hReset⟩⟩

set_option genSizeOfSpec false in
set_option genInjectivity false in
/-- Explicit empirical study-design classification distinguishing randomized bundled-offer
experiments (with intensity variation for channel decomposition) from uncontrolled
within-beneficiary pre-post comparisons (with within-sample account-clearance contrasts). -/
inductive DebtStudyDesign where
  | randomizedBundledOfferAndIntensityVariation
  | prePostBeneficiaryWithAccountContrast
  deriving DecidableEq, Repr, Inhabited

set_option genSizeOfSpec false in
set_option genInjectivity false in
/-- Explicit causal-estimand classification separating bundled-offer ITT and
assumption-dependent intensity component separation from raw pre-post beneficiary change
and quasi-experimental within-sample account-clearance contrasts. -/
inductive DebtCausalEstimand where
  | bundleOfferITT
  | intensityComponentSeparation
  | rawPrePostChange
  | adjustedAccountClearanceContrast
  deriving DecidableEq, Repr, Inhabited

set_option genSizeOfSpec false in
set_option genInjectivity false in
/-- Verified study-design metadata record for empirical debt-relief literature.
Separates intervention mechanism (and whether it differs from a pure principal
haircut) from study-specific identification assumptions (conditional exchangeability,
overlap/discretion, and exact endpoint denominators). Contains zero unconstrained
`Prop` fields. -/
structure DebtReliefStudyRecord where
  citation : String
  design : DebtStudyDesign
  primaryEstimand : DebtCausalEstimand
  secondaryEstimand : DebtCausalEstimand
  sampleSize : ℕ
  controlGroupN : ℕ
  treatedGroupN : ℕ
  eligibleOrTotalBeneficiariesN : ℕ
  consistentSubsampleN : Option ℕ
  hasRandomizedControl : Bool
  interventionMechanism : String
  principalHaircutInterpretationDistinct : Bool
  conditionalExchangeabilityAndIdentification : String
  overlapAndDiscretionNote : String
  endpointDenominatorNote : String
  deriving Repr, Inhabited

/-- Dobbie, W. & Song, J. (2020), "Targeted Debt Relief and the Origins of Financial Distress:
Experimental Evidence from Distressed Credit Card Borrowers", *American Economic Review* 110(4),
984-1018, DOI:10.1257/aer.20171541. Published AER estimation sample (p. 996): `N = 78,438`
assigned borrowers (`39,855` control + `38,583` treated; `79,739` was the earlier 2017
working-paper count). The experiment varied bundled credit-card offers involving interest
write-downs and minimum-payment reductions (`bundleOfferITT`), which require a separate
interpretation from the model's pure principal haircut; separating immediate payment reductions
from long-run write-downs relies on treatment-intensity variation plus exclusion, linearity,
and conditional-ignorability assumptions (`intensityComponentSeparation`). -/
def dobbieSong2020 : DebtReliefStudyRecord where
  citation := "Dobbie, W. & Song, J. (2020), AER 110(4), 984-1018, p. 996, DOI:10.1257/aer.20171541"
  design := .randomizedBundledOfferAndIntensityVariation
  primaryEstimand := .bundleOfferITT
  secondaryEstimand := .intensityComponentSeparation
  sampleSize := 78438
  controlGroupN := 39855
  treatedGroupN := 38583
  eligibleOrTotalBeneficiariesN := 78438
  consistentSubsampleN := none
  hasRandomizedControl := true
  interventionMechanism := "Bundled credit-card offers varying interest write-downs and minimum payments (distinct from pure principal haircut)"
  principalHaircutInterpretationDistinct := true
  conditionalExchangeabilityAndIdentification := "Randomization identifies bundled-offer ITT; separating payment vs. interest-writedown channels requires treatment-intensity exclusion, linearity, and conditional ignorability"
  overlapAndDiscretionNote := "Randomized offer eligibility across 39,855 control and 38,583 treated borrowers; channel decomposition relies on cross-arm intensity overlap"
  endpointDenominatorNote := "N = 78,438 assigned distressed credit-card borrowers (39,855 control + 38,583 treated)"

/-- Ong, Q., Theseira, W. & Ng, I. Y. H. (2019), "Reducing debt improves psychological
functioning and changes decision-making in the poor", *PNAS* 116(15), 7244-7249, PMID:30910964.
Within-beneficiary study of `196` studied out of `656` eligible charitable debt-relief
beneficiaries in Singapore (`149` consistent responders for present-bias choice tasks)
without a randomized untreated control arm. Account clearance conditional on relief amount
was subject to social-worker discretion (`adjustedAccountClearanceContrast`), requiring
study-specific conditional exchangeability and overlap assumptions beyond the raw pre-post
change (`rawPrePostChange`). -/
def ongTheseiraNg2019 : DebtReliefStudyRecord where
  citation := "Ong, Q., Theseira, W. & Ng, I. Y. H. (2019), PNAS 116(15), 7244-7249, PMID:30910964"
  design := .prePostBeneficiaryWithAccountContrast
  primaryEstimand := .adjustedAccountClearanceContrast
  secondaryEstimand := .rawPrePostChange
  sampleSize := 196
  controlGroupN := 0
  treatedGroupN := 196
  eligibleOrTotalBeneficiariesN := 656
  consistentSubsampleN := some 149
  hasRandomizedControl := false
  interventionMechanism := "Charitable one-off debt relief clearing debt accounts with social-worker discretion over account selection"
  principalHaircutInterpretationDistinct := true
  conditionalExchangeabilityAndIdentification := "No randomized untreated control arm; account-clearance contrast conditional on relief amount requires conditional exchangeability given social-worker selection criteria"
  overlapAndDiscretionNote := "Account clearance conditional on total relief amount was subject to social-worker discretion; covariate overlap across cleared-account counts is observational"
  endpointDenominatorNote := "196 studied of 656 eligible beneficiaries; 149 consistent responders for present-bias tasks"

set_option genSizeOfSpec false in
set_option genInjectivity false in
/-- Counterfactual pre-post data-generating world with baseline mean `preMean`, unobserved
secular trend / regression-to-the-mean `secularDrift`, and true treatment effect `causalEffect`. -/
structure PrePostWorld where
  preMean : ℚ
  secularDrift : ℚ
  causalEffect : ℚ
  deriving Repr, Inhabited

/-- Observed post-relief mean (`preMean + secularDrift + causalEffect`). -/
def PrePostWorld.observedPost (w : PrePostWorld) : ℚ :=
  w.preMean + w.secularDrift + w.causalEffect

/-- Observed pre-post difference (`observedPost - preMean = secularDrift + causalEffect`). -/
def PrePostWorld.observedChange (w : PrePostWorld) : ℚ :=
  w.observedPost - w.preMean

/-- **Part III.5 (`debt_relief_design_and_estimand_boundary`):**
Explicitly preserves the distinct published empirical designs and estimands of Dobbie & Song
(2020 AER, `N = 78,438` = `39,855` control + `38,583` treated) and Ong, Theseira & Ng
(2019 PNAS, `N = 196`), and proves nonidentification from **two raw pre-post means alone**:
1. Certifies exact published sample partitions, exact intended design and primary/secondary
   estimand constructors (not merely inequality), randomized control status, and the explicit
   dependence of Dobbie & Song's channel separation on treatment-intensity assumptions;
2. For EVERY baseline `pre` and strictly positive observed pre-post gain `Δ > 0`, constructs
   three counterfactual `PrePostWorld`s (`wPos`, `wNull`, `wNeg`) producing the EXACT SAME
   observed raw mean pair `(pre, pre + Δ)` (`observedChange = Δ`) while realizing exact true
   causal effects `wPos.causalEffect = Δ > 0`, `wNull.causalEffect = 0`, and
   `wNeg.causalEffect = -Δ < 0`;
3. Consequently, NO classifier `claim : ℚ × ℚ → Prop` reading only two raw means
   `(w.preMean, w.observedPost)` can identify `0 < w.causalEffect` (distinct from additional
   within-sample quasi-experimental designs such as Ong et al.'s account-clearance contrasts),
   and once an uncontrolled raw pre-post jump is assigned `.analogyOnly` for causal ITT
   attribution, composing any upstream tier with it absorbs to `.analogyOnly`. -/
theorem debt_relief_design_and_estimand_boundary :
    (dobbieSong2020.sampleSize = 78438 ∧
      dobbieSong2020.controlGroupN = 39855 ∧
      dobbieSong2020.treatedGroupN = 38583 ∧
      dobbieSong2020.controlGroupN + dobbieSong2020.treatedGroupN = dobbieSong2020.sampleSize ∧
      dobbieSong2020.design = .randomizedBundledOfferAndIntensityVariation ∧
      dobbieSong2020.primaryEstimand = .bundleOfferITT ∧
      dobbieSong2020.secondaryEstimand = .intensityComponentSeparation ∧
      dobbieSong2020.hasRandomizedControl = true ∧
      dobbieSong2020.principalHaircutInterpretationDistinct = true ∧
      ongTheseiraNg2019.sampleSize = 196 ∧
      ongTheseiraNg2019.eligibleOrTotalBeneficiariesN = 656 ∧
      ongTheseiraNg2019.sampleSize < ongTheseiraNg2019.eligibleOrTotalBeneficiariesN ∧
      ongTheseiraNg2019.consistentSubsampleN = some 149 ∧
      ongTheseiraNg2019.controlGroupN = 0 ∧
      ongTheseiraNg2019.treatedGroupN = 196 ∧
      ongTheseiraNg2019.controlGroupN + ongTheseiraNg2019.treatedGroupN = ongTheseiraNg2019.sampleSize ∧
      ongTheseiraNg2019.design = .prePostBeneficiaryWithAccountContrast ∧
      ongTheseiraNg2019.primaryEstimand = .adjustedAccountClearanceContrast ∧
      ongTheseiraNg2019.secondaryEstimand = .rawPrePostChange ∧
      ongTheseiraNg2019.hasRandomizedControl = false ∧
      ongTheseiraNg2019.conditionalExchangeabilityAndIdentification ≠ "" ∧
      ongTheseiraNg2019.overlapAndDiscretionNote ≠ "" ∧
      ongTheseiraNg2019.endpointDenominatorNote ≠ "" ∧
      dobbieSong2020.design ≠ ongTheseiraNg2019.design ∧
      dobbieSong2020.primaryEstimand ≠ ongTheseiraNg2019.primaryEstimand ∧
      dobbieSong2020.secondaryEstimand ≠ ongTheseiraNg2019.secondaryEstimand) ∧
    (∀ pre Δ : ℚ, 0 < Δ →
      ∃ wPos wNull wNeg : PrePostWorld,
        wPos.preMean = pre ∧ wNull.preMean = pre ∧ wNeg.preMean = pre ∧
        wPos.observedPost = pre + Δ ∧ wNull.observedPost = pre + Δ ∧ wNeg.observedPost = pre + Δ ∧
        wPos.observedChange = Δ ∧ wNull.observedChange = Δ ∧ wNeg.observedChange = Δ ∧
        wPos.causalEffect = Δ ∧ 0 < wPos.causalEffect ∧
        wNull.causalEffect = 0 ∧
        wNeg.causalEffect = -Δ ∧ wNeg.causalEffect < 0) ∧
    (¬ ∃ claim : ℚ × ℚ → Prop, ∀ w : PrePostWorld,
      claim (w.preMean, w.observedPost) ↔ 0 < w.causalEffect) ∧
    (∀ upstream : BridgeWarrantTier,
      composeBridgeTier upstream .analogyOnly = .analogyOnly ∧
      composeBridgeTier upstream .sharedStructuralLaw = upstream) := by
  refine ⟨by decide +kernel, ?_, ?_, ?_⟩
  · intro pre Δ hΔ
    refine ⟨⟨pre, 0, Δ⟩, ⟨pre, Δ, 0⟩, ⟨pre, 2 * Δ, -Δ⟩,
      rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, rfl, hΔ, rfl, rfl, by linarith⟩
    all_goals simp only [PrePostWorld.observedChange, PrePostWorld.observedPost]; ring
  · rintro ⟨claim, hClaim⟩
    let wPos : PrePostWorld := ⟨0, 0, 1⟩
    let wNull : PrePostWorld := ⟨0, 1, 0⟩
    have hEqObs : (wPos.preMean, wPos.observedPost) = (wNull.preMean, wNull.observedPost) := by
      simp [wPos, wNull, PrePostWorld.observedPost]
    have hTrue : claim (wPos.preMean, wPos.observedPost) :=
      (hClaim wPos).mpr (by norm_num [wPos])
    rw [hEqObs] at hTrue
    have hZeroPos : (0 : ℚ) < 0 := (hClaim wNull).mp hTrue
    exact lt_irrefl 0 hZeroPos
  · intro upstream
    exact ⟨(composeBridgeTier_analogy_absorbs upstream).2,
      (composeBridgeTier_sharedLaw_identity upstream).2⟩

/-! ## Part IV: Transfer Atlas (`XFER.W14DDP.*`), Master Theorem, Witness, and Audit -/

/-- Six direct pruned cross-layer transfers covering all four `TransferKind` modes
(`.forbids`, `.prices`, `.shapes`, `.leavesOpen`) with distinct local targets and
imported `DDF.*` source theorems directly invoked in each target's pruned proof body. -/
def wave14DisclosureDelayTransfers : List ConstraintTransfer :=
  [ ConstraintTransfer.mkPrefixed "XFER.W14DDP." "AURC_DENOM_WINDOW"
      .r2_causalRole .r8_moralObligation
      ``DDF.Kernel.EmpiricalCalibrationExtended.aurc_disclosure_delay_gender_and_institution_bounds
      ``aurc_table_n22_registry_and_denominator_discipline
      .shapes
      [ "conflating the 4,817 delay subsample with the 6,112 known-age or 6,875 full-series denominators"
      , "treating rounded 57.4% as an exact rational count ratio" ]
      "Raw cells (3511, 2601, 763) come from official Vol. 5 Table N.22 (printed p. 382, PDF p. 390) and are checked for arithmetic consistency against SRC.EMPP.AURC.DISCLOSURE.2017's 6875 total and rounded 57.4%/42.6% summaries (which do not uniquely pin raw cells); <= 20-year windows are compared against reported mean delays (23.9, 25.6, 20.6 yr)."
      "Population-wide disclosure rates outside the 6,875-person private-session series."
      "Australian Royal Commission Final Report Vol. 4 and Vol. 5 Table N.22 (printed p. 382, PDF p. 390)."
  , ConstraintTransfer.mkPrefixed "XFER.W14DDP." "CUTOFF_FORBIDS_SUITE"
      .r6_organismicGoal .r8_moralObligation
      ``DDF.UnifiedReality.MindBioAndFormation.CulpabilityTraumaAddictionGrace.HarmEvent.protected_of_suite
      ``child_only_cutoff_refutes_strengthened_suite
      .forbids
      [ "tick-gated intake cutoffs (cutoff < tAdult) satisfying StrengthenedSuite"
      , "policies rejecting adult first disclosures covering a strict majority of Table N.22" ]
      "Post-cutoff / adult-era disclosure timing obstruction fixing cutoff < tAdult, step, and deadline: cutoffDesk cutoff passes AllTwelve yet drops h.id at tAdult (refuting StrengthenedSuite for every step and deadline); any policy rejecting adult first disclosures excludes >= 3511/6875 (> 51/100, > 1/2) of Table N.22 across all k <= 763."
      "Jurisdictional evidence preservation and non-cutoff procedural safeguards."
      "Post-cutoff / adult-era disclosure timing (cutoff < tAdult) under StrengthenedSuite and policies rejecting adult first disclosures on Table N.22."
  , ConstraintTransfer.mkPrefixed "XFER.W14DDP." "REDRESS_POVERTYGAP"
      .r4_regulatoryTarget .r8_moralObligation
      ``DDF.Economics.InequalityGiniAtkinsonAndPovertyFloors.povertyGap_pos_iff
      ``cutoff_exclusion_leaves_unrepaired_povertyGap
      .prices
      [ "zero-povertyGap redress tables when an excluded victim receives seat v <= floor"
      , "cancelling a named victim's shortfall via arbitrary surplus paid to bystanders" ]
      "Under seat v <= floor, excluded named victims retain povertyGap >= h.injury > 0 uncancelled by arbitrary bystander surplus; on the 6,875-seat Table N.22 cohort with uniform floor + injUnit, paying the excluded 3511 + k prefix exactly floor and fully funding remaining seats gives exact povertyGap = (3511 + k) * injUnit >= 3511 * injUnit > (6875 / 2) * injUnit (additional underpaid seats strictly increase the gap)."
      "Heterogeneous monetary valuation of non-economic injury and institutional funding schedules."
      "Harm-bound redress table floors (harmRedressTableFloor) with seat v <= floor, and Table N.22 cohort with excluded prefix paid floor and remaining seats funded at floor + injUnit."
  , ConstraintTransfer.mkPrefixed "XFER.W14DDP." "MANSKI_STATIC99R_FLOOR"
      .informationalQuantumSubstrate .r8_moralObligation
      ``DDF.UnifiedReality.HingesAndCalibration.EmpiricalRealDataCrossLayer.concave_roc_bayes_risk_floor
      ``aurc_manski_static99r_reinstatement_floor
      .prices
      [ "10:1 weighted Bayes risk below 650377/1734000 weighted loss units per decision under the stipulated Table N.22 detection law and true-outcome AUC <= 706/1000"
      , "post-clearance risk below 146179/921259 (> 158/1000) for any rule with ruleSpec Q d >= 4/5 under that stipulated calibration" ]
      "Stipulating for the same offender and follow-up window (O observed, Y true, P/Q score laws conditional on true Y) Pr(O=1|Y=0)=0, Pr(O=1|Y=1)=dChild(k) in [2601/6875, 3364/6875], Pr(O=1)=137/1000, and true-outcome AUC <= 706/1000 forces >= 650377/1734000 weighted loss units per decision and postClearanceRisk qk (ruleFNR P d) (ruleSpec Q d) >= 146179/921259 whenever ruleSpec Q d >= 4/5 (attained at synthetic 2-bin witness; 97/897 under q=1/5, det=685/1000)."
      "True offender detection law and external recidivism prevalence outside this stipulated sensitivity calibration."
      "Likelihood-ratio-ordered finite actuarial score laws (P, Q) conditional on true Y, bounded by Helmus Static-99R upper 95% CI (706/1000) under stipulated detection calibration."
  , ConstraintTransfer.mkPrefixed "XFER.W14DDP." "DEBT_CHANNEL_SEPARATION"
      .r4_regulatoryTarget .r7_consciousWelfare
      ``DDF.Economics.DebtUsuryAndJubileeResetDynamics.debt_trap_escape_impossibility
      ``liquidity_deferral_vs_principal_writedown_separation
      .forbids
      [ "escaping a supercritical debt trap (capacity < r * initial) through finite liquidity deferral alone"
      , "HouseholdConsentFeasible (arbitrary decision types) at the deferred same-loan balance D_def inside (E_lo, E_hi]" ]
      "On the same trapped loan, deferral diverges forever and blocks HouseholdConsentFeasible for arbitrary decision types up to r*D_def; principal write-down to 0 < cap < capacity/r pays off at calendar tick period + ceil(cap/s) and exhibits HouseholdConsentFeasible restoration on the Unit specialization across (E_lo, E_hi] of width r*(D_def - cap) (giving the two-sided contrast on Unit)."
      "Household-specific behavioral responses and labor-supply elasticities beyond the balance sheet."
      "Same-loan discrete compound debt dynamics coupled to conserved SharedHouseholdBudget ceilings."
  , ConstraintTransfer.mkPrefixed "XFER.W14DDP." "SELECTION_SCOPE"
      .r2_causalRole .r8_moralObligation
      ``DDF.Reality.TypedBridgeConstitution.composeBridgeTier_analogy_absorbs
      ``selected_series_does_not_force_population_extrapolation
      .leavesOpen
      [ "unmodeled extrapolation from the 6,875-person private-session series to all abuse survivors" ]
      "Identical-size finite population extensions matching Table N.22 yield opposite population-wide majorities; once an unconstrained out-of-sample extrapolation is assigned analogyOnly, composing any upstream warrant with it absorbs to analogyOnly."
      "Probability-sampled population prevalence and non-inquiry survivor disclosure distributions."
      "Finite population extensions of selected statutory inquiry counts under typed bridge algebra." ]

/-- Certifies that `wave14DisclosureDelayTransfers` has 6 duplicate-free `XFER.W14DDP.*`
transfers spanning all four `TransferKind` modes. -/
theorem wave14DisclosureDelayTransfers_catalog_ok :
    ConstraintTransfer.CatalogOk "XFER.W14DDP." 6 wave14DisclosureDelayTransfers :=
  ConstraintTransfer.catalogOk_of_bool (by decide +kernel)

/-- **Master Theorem (`wave14_disclosure_delay_partial_identification_master`):**
Universe-monomorphic (`levelParams = []`) capstone theorem unifying every public result of
this module: general sharp Manski partial identification and miscoding breakdown, exact
Australian Royal Commission Vol. 5 Table N.22 (`N = 6,875`, printed p. 382, PDF p. 390)
certification with denominator discipline and selection-scope honesty, safeguarding cutoff
refutation and unrepaired `povertyGap` pricing, stipulated Manski-uniform Static-99R
sensitivity floors with sharp attainment and calibration sensitivity boundary, same-loan
two-channel debt-relief separation on `DebtUsuryAndJubileeResetDynamics` and
`SharedHouseholdBudget`, Dobbie & Song (2020 AER, `N = 78,438`) vs. Ong, Theseira & Ng
(2019 PNAS, `N = 196`) design/estimand boundaries, and the verified 6-transfer
`XFER.W14DDP.*` catalog. -/
theorem wave14_disclosure_delay_partial_identification_master :
    type_of% manski_interval_sharp ∧
    type_of% manski_strict_majority_iff ∧
    type_of% miscoding_majority_iff ∧
    type_of% aurc_table_n22_registry_and_denominator_discipline ∧
    type_of% aurc_dated_religious_share_and_survivor_separation ∧
    type_of% aurc_completion_bounds_and_strict_majority ∧
    type_of% aurc_recode_threshold_exact ∧
    type_of% selected_series_does_not_force_population_extrapolation ∧
    type_of% child_only_cutoff_refutes_strengthened_suite ∧
    type_of% cutoff_exclusion_leaves_unrepaired_povertyGap ∧
    type_of% (@aurc_manski_static99r_reinstatement_floor) ∧
    type_of% (@liquidity_deferral_vs_principal_writedown_separation) ∧
    type_of% debt_relief_design_and_estimand_boundary ∧
    type_of% wave14DisclosureDelayTransfers_catalog_ok ∧
    type_of% (@DebtStudyDesign.ofNat_ctorIdx) ∧
    type_of% (@DebtCausalEstimand.ofNat_ctorIdx) :=
  ⟨manski_interval_sharp,
   manski_strict_majority_iff,
   miscoding_majority_iff,
   aurc_table_n22_registry_and_denominator_discipline,
   aurc_dated_religious_share_and_survivor_separation,
   aurc_completion_bounds_and_strict_majority,
   aurc_recode_threshold_exact,
   selected_series_does_not_force_population_extrapolation,
   child_only_cutoff_refutes_strengthened_suite,
   cutoff_exclusion_leaves_unrepaired_povertyGap,
   @aurc_manski_static99r_reinstatement_floor,
   @liquidity_deferral_vs_principal_writedown_separation,
   debt_relief_design_and_estimand_boundary,
   wave14DisclosureDelayTransfers_catalog_ok,
   @DebtStudyDesign.ofNat_ctorIdx,
   @DebtCausalEstimand.ofNat_ctorIdx⟩

-- Constructive non-vacuous witness exercising
-- `wave14_disclosure_delay_partial_identification_master` across concrete Table N.22 sharp
-- Manski endpoints, the 73 vs 74 recoding knife-edge, the two opposite-majority 16,875-person
-- population extensions, concrete cutoff refutation and unrepaired `povertyGap` on `incident`,
-- the synthetic 2-bin Static-99R attainment witness (`AUC = 706/1000`, `S = 4/5`, `F = 97/250`,
-- `postClearanceRisk = 146179/921259`) plus calibration sensitivity (`97/897 < 11/100`),
-- concrete same-loan debt-trap deferral vs. Jubilee calendar payoff at tick `2 + 5 = 7` and
-- shared-budget household consent restoration at midpoint `E_tot = 10` (`D_def = 6` vs. `D_jub = 2`),
-- Dobbie & Song (2020 AER, `N = 78,438`) vs. Ong et al. (`N = 196`), and the 6-transfer catalog.
#ddf_witness wave14_disclosure_delay_partial_identification_master :
    (aurcTableN22.knownTotal = 6112 ∧ aurcTableN22.total = 6875 ∧
      manskiLower aurcTableN22 = 3511 / 6875 ∧
      manskiUpper aurcTableN22 = 4274 / 6875 ∧
      (1 / 2 : ℚ) < completionShare aurcTableN22 0 ∧
      (1 / 2 : ℚ) < recodedCompletionShare aurcTableN22 73 0 ∧
      recodedCompletionShare aurcTableN22 74 0 < 1 / 2) ∧
    (∃ E_child E_adult : PopulationExtension,
      E_child.series = aurcTableN22 ∧ E_adult.series = aurcTableN22 ∧
      E_child.popCompletionShare 763 < 1 / 2 ∧
      (1 / 2 : ℚ) < E_adult.popCompletionShare 0) ∧
    (AllTwelve (cutoffDesk 17) ∧
      ¬ StrengthenedSuite (cutoffDesk 17) (referenceRestriction 5) 5 ∧
      0 < povertyGap Finset.univ
        (harmRedressTableFloor incident 10 (fun i : Fin 2 => if i = 0 then incident.victim else 0))
        (fun _ => 10)) ∧
    (discreteAuc sharpStatic99RP sharpStatic99RQ = 706 / 1000 ∧
      ruleSpec sharpStatic99RQ sharpStatic99RRule = 4 / 5 ∧
      ruleFNR sharpStatic99RP sharpStatic99RRule = 97 / 250 ∧
      (146179 / 921259 : ℚ) ≤
        postClearanceRisk
          (stipulatedDetectionPrevalence (137 / 1000) (complementCompletionShare aurcTableN22 0))
          (ruleFNR sharpStatic99RP sharpStatic99RRule)
          (ruleSpec sharpStatic99RQ sharpStatic99RRule) ∧
      postClearanceRisk (1 / 5)
        (ruleFNR sharpStatic99RP sharpStatic99RRule)
        (ruleSpec sharpStatic99RQ sharpStatic99RRule) = 97 / 897) ∧
    (0 < surplus 10 (resetSchedule 2 (fun _ => 0) (fun _ => 10)) 0 ∧
      Tendsto (debt (1 / 10) 120 (resetSchedule 2 (fun _ => 0) (fun _ => 10))) atTop atTop ∧
      jubileeDebt (1 / 10) 120 20 2
        (resetSchedule 2 (resetSchedule 2 (fun _ => 0) (fun _ => 10))
          (service (1 / 10) 20 (installment (1 / 10) 10 20))) 7 = 0 ∧
      ¬ HouseholdConsentFeasible (Fact := Unit) (Exit := Unit) (Resource := Unit)
          householdCohort householdFloor householdIncome householdLoss householdBath
          0 1 1 10 (1 / 2) 6 (1 / 2) squeezeHouseholdEnv ∧
      HouseholdConsentFeasible (Fact := Unit) (Exit := Unit) (Resource := Unit)
          householdCohort householdFloor householdIncome householdLoss householdBath
          0 1 1 10 (1 / 2) 2 (1 / 2) squeezeHouseholdEnv) ∧
    (dobbieSong2020.sampleSize = 78438 ∧ ongTheseiraNg2019.sampleSize = 196 ∧
      dobbieSong2020.design = .randomizedBundledOfferAndIntensityVariation ∧
      ongTheseiraNg2019.design = .prePostBeneficiaryWithAccountContrast ∧
      wave14DisclosureDelayTransfers.length = 6) := by
  obtain ⟨_, _, _, hDenom, _, hBounds, hRec, hSel, hCut, hGap, hStatic, hDebt, hDesign, hCat, _, _⟩ :=
    wave14_disclosure_delay_partial_identification_master
  obtain ⟨hKnownTot, hTot6875, _⟩ := hDenom
  obtain ⟨hLoEq, hHiEq, _, _, _, hCompAll, _, _, _⟩ := hBounds
  obtain ⟨_, ⟨_, hRec73⟩, ⟨_, hRec74⟩, _⟩ := hRec
  obtain ⟨E_c, E_a, hEcS, hEaS, _, _, hEcB, hEaB⟩ := hSel.1
  obtain ⟨_, hCutAll12, _, _, hCutNoSuite, _, _, _, _⟩ :=
    hCut incident 17 24 (by decide) (referenceRestriction 5) 5
  obtain ⟨⟨hGapPos, _⟩, _, _⟩ := hGap incident
    (fun i : Fin 2 => if i = 0 then incident.victim else 0)
    0 rfl 10 (fun _ => 10) le_rfl (by norm_num : (0 : ℝ) < 1)
  have hAucSharp : discreteAuc sharpStatic99RP sharpStatic99RQ ≤
      multiUpper "SRC.EMPM.JOHNJAY_MHG_HELMUS.CLERGY_STATIC99R" "static99r_auc" := by
    have hStaticVal :
        multiUpper "SRC.EMPM.JOHNJAY_MHG_HELMUS.CLERGY_STATIC99R" "static99r_auc" = 706 / 1000 := by
      decide +kernel
    rw [hStaticVal]
    have hAucEq : discreteAuc sharpStatic99RP sharpStatic99RQ = 706 / 1000 := by decide +kernel
    rw [hAucEq]
  obtain ⟨_, _, _, _, hStaticAll, _, hSharpWit, hAltCal⟩ :=
    hStatic sharpStatic99RP sharpStatic99RQ sharpStatic99RRule
      (fun i => by fin_cases i <;> norm_num [sharpStatic99RP])
      (fun i => by fin_cases i <;> norm_num [sharpStatic99RQ])
      (by decide +kernel)
      (by decide +kernel)
      (fun i j hij => by
        fin_cases i <;> fin_cases j <;> simp at hij; norm_num [sharpStatic99RP, sharpStatic99RQ])
      (fun i => by fin_cases i <;> norm_num [sharpStatic99RRule])
      hAucSharp
  obtain ⟨_, _, _, _, _, hAucEq, hSpecEq, hFnrEq, _⟩ := hSharpWit
  obtain ⟨_, _, _, _, _, _, _, _, hPostRule⟩ := hStaticAll 0 (Nat.zero_le 763)
  have hHansonEq :
      boundPoint "SRC.EMPX.HANSON.RECIDIVISM.2005" "sexual_recidivism_rate_5to6yr" = 137 / 1000 := by
    decide +kernel
  rw [hHansonEq] at hPostRule
  obtain ⟨_, hPostGe, _⟩ := hPostRule (by rw [hSpecEq])
  obtain ⟨_, hAltRiskEq, _⟩ := hAltCal
  -- Debt witness 1: Jubilee calendar payoff at tick `2 + 5 = 7` (r = 1/10, cap = 20, s = 4)
  obtain ⟨⟨hSurp0, _, _, _, _, hDiv10, _⟩, ⟨_, _, _, _, _, _, _, hCal7, _⟩, _⟩ :=
    hDebt (r := 1 / 10) (capacity := 10) (initial := 120) (cap := 20)
      (m := 2) (period := 2) (by norm_num) (by norm_num) (by decide) (by decide)
      (by norm_num) (by norm_num)
      (pDefer := fun _ => 0) (pAfter := fun _ => 10)
      (fun _ => ⟨le_rfl, by norm_num⟩) (fun _ => ⟨by norm_num, le_rfl⟩) (by norm_num)
  have hPayoffAt7 : jubileeDebt (1 / 10) 120 20 2
      (resetSchedule 2 (resetSchedule 2 (fun _ => 0) (fun _ => 10))
        (service (1 / 10) 20 (installment (1 / 10) 10 20))) 7 = 0 := by
    rw [hCal7 7 (by decide)]
    have hCeil : ⌈(20 : ℝ) / installment (1 / 10) 10 20⌉₊ = 5 := by
      have hDiv : (20 : ℝ) / installment (1 / 10) 10 20 = 5 := by
        unfold installment; norm_num
      rw [hDiv]
      norm_num
    omega
  -- Debt witness 2: Same-loan shared-budget household consent wall at midpoint `E_tot = 10` (`D_def = 6` vs. `D_jub = 2`)
  obtain ⟨_, ⟨_, hJub2Eq, _, _, _, _, _, _, _⟩, hWinWave11⟩ :=
    hDebt (r := 1 / 2) (capacity := 3 / 2) (initial := 4) (cap := 2)
      (m := 1) (period := 1) (by norm_num) (by norm_num) (by decide) (by decide)
      (by norm_num) (by norm_num)
      (pDefer := fun _ => 0) (pAfter := fun _ => 3 / 2)
      (fun _ => ⟨le_rfl, by norm_num⟩) (fun _ => ⟨by norm_num, le_rfl⟩) (by norm_num)
  have hDdef6 : debt (1 / 2) 4 (resetSchedule 1 (fun _ => 0) (fun _ => 3 / 2)) 1 = 6 := by
    norm_num [debt, resetSchedule]
  have hBathExp : householdBath.temperature * householdBath.entropyExport 0 1 = 2 := by
    unfold householdBath ReservoirFlux.unitBath ReservoirFlux.entropyExport
    simp [intervalIntegral.integral_const]
  have hGap3 : povertyGap householdCohort householdFloor
      (fun i => householdIncome i - householdLoss i) = 3 := by
    unfold povertyGap shortfall householdCohort householdFloor householdIncome householdLoss
    norm_num
  have hEq2 : squeezeHouseholdEnv.equilibrium = 2 := by
    unfold squeezeHouseholdEnv Environment.equilibrium
    norm_num
  have hRetHalf : squeezeHouseholdEnv.retention = 1 / 2 := rfl
  have hCare3 : max ((1 + squeezeHouseholdEnv.retention) * squeezeHouseholdEnv.equilibrium)
      (squeezeHouseholdEnv.equilibrium + (1 / 2 : ℝ) / (1 - 1 / 2)) = 3 := by
    rw [hEq2, hRetHalf]; norm_num
  obtain ⟨_, _, _, _, _, hAtE⟩ := hWinWave11 (Fact := Unit) (Exit := Unit) (Resource := Unit)
    householdCohort householdFloor householdIncome householdLoss householdBath
    (a := 0) (b := 1) (κ := 1) (ρ := 1 / 2) squeezeHouseholdEnv
    (by norm_num) (by norm_num) (by rw [hEq2]; norm_num) (by norm_num) (by norm_num)
  obtain ⟨hNo6, hYes2, _⟩ := hAtE 10
    (by rw [hJub2Eq, hBathExp, hGap3, hCare3]; norm_num)
    (by rw [hDdef6, hBathExp, hGap3, hCare3]; norm_num)
  rw [hDdef6] at hNo6
  rw [hJub2Eq] at hYes2
  obtain ⟨_, _, hComp0Maj⟩ := hCompAll 0 (Nat.zero_le 763)
  obtain ⟨hDS78438, _, _, _, hDSDes, _, _, _, _, hOng196, _, _, _, _, _, _, hOngDes, _⟩ := hDesign.1
  exact ⟨⟨hKnownTot, hTot6875, hLoEq, hHiEq, hComp0Maj, hRec73, hRec74⟩,
    ⟨E_c, E_a, hEcS, hEaS, (hEcB 763 le_rfl).2, (hEaB 0 (Nat.zero_le 763)).2⟩,
    ⟨hCutAll12, hCutNoSuite, hGapPos⟩,
    ⟨hAucEq, hSpecEq, hFnrEq, hPostGe, hAltRiskEq⟩,
    ⟨hSurp0, hDiv10, hPayoffAt7, hNo6, hYes2⟩,
    ⟨hDS78438, hOng196, hDSDes, hOngDes, hCat.2.1⟩⟩

end DDF.UnifiedReality.JusticeAndInstitutions.DisclosureDelayPartialIdentification

open DDF.Meta.KernelHygieneAndVacuityAudit
  DDF.UnifiedReality.JusticeAndInstitutions.DisclosureDelayPartialIdentification in
#ddf_audit_frontier_module
  ({ label := "Disclosure-Delay Partial Identification and Two-Channel Debt Relief"
     master := some ``wave14_disclosure_delay_partial_identification_master
     requireMasterWitness := true
     requireMasterCoversPublic := true
     masterCoverExempt := []
     nonVacuousExempt := []
     bridgeIdPrefix := "XFER.W14DDP."
     expectedTransferCount := some 6
     requireAllFourKinds := true
     requireUniqueTargets := true
     reachabilityMode := .directPruned
     auditNonVacuous := true
     auditPrivateTheorems := true
     checkAllLocalStructures := true
     extraCouplings :=
       [ (``DDF.Meta.SafeguardingFormalVerificationSuite.reference_satisfies_strengthened,
          ``child_only_cutoff_refutes_strengthened_suite)
       , (``DDF.Meta.SafeguardingFormalVerificationSuite.reference_satisfies_all,
          ``child_only_cutoff_refutes_strengthened_suite)
       , (``DDF.UnifiedReality.MindBioAndFormation.CulpabilityTraumaAddictionGrace.HarmEvent.bystander_maximum,
          ``cutoff_exclusion_leaves_unrepaired_povertyGap)
       , (``DDF.UnifiedReality.HingesAndCalibration.EmpiricalRealDataCrossLayer.concave_roc_tv_le_two_auc_sub_one,
          ``aurc_manski_static99r_reinstatement_floor)
       , (``DDF.UnifiedReality.HingesAndCalibration.EmpiricalRealDataCrossLayer.static99r_hanson_aurc_reinstatement_bayes_floor,
          ``aurc_manski_static99r_reinstatement_floor)
       , (``DDF.Economics.DebtUsuryAndJubileeResetDynamics.debt_comparison,
          ``liquidity_deferral_vs_principal_writedown_separation)
       , (``DDF.Economics.DebtUsuryAndJubileeResetDynamics.periodic_jubilee_solvency_reset,
          ``liquidity_deferral_vs_principal_writedown_separation)
       , (``DDF.Economics.DebtUsuryAndJubileeResetDynamics.finite_payoff_iff,
          ``liquidity_deferral_vs_principal_writedown_separation)
       , (``DDF.UnifiedReality.MetaphysicsAndTheology.FourPillarsAndSharedBudgetCoupling.shared_energy_thermo_cash_care_consent_wall,
          ``liquidity_deferral_vs_principal_writedown_separation)
       , (``DDF.Reality.TypedBridgeConstitution.composeBridgeTier_sharedLaw_identity,
          ``selected_series_does_not_force_population_extrapolation)
       , (``DDF.Reality.TypedBridgeConstitution.composeBridgeTier_analogy_absorbs,
          ``debt_relief_design_and_estimand_boundary)
       , (``DDF.Reality.TypedBridgeConstitution.composeBridgeTier_sharedLaw_identity,
          ``debt_relief_design_and_estimand_boundary)
       , (``DDF.Reality.TypedBridgeConstitution.ConstraintTransfer.catalogOk_of_bool,
          ``wave14DisclosureDelayTransfers_catalog_ok) ] } : ModuleAuditConfig).withTransfers
    wave14DisclosureDelayTransfers
