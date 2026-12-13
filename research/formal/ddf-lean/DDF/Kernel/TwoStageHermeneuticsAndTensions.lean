import DDF.Kernel.PhilologySchema
import DDF.Kernel.PhilologyLattice
import DDF.Kernel.PhilologyHardTextsAndQumran
import DDF.Kernel.PhilologyChristologyAndGround
import DDF.Kernel.LogicEngine
import DDF.Reality.InverseDivinitySolver
import DDF.Reality.SupernaturalInterfacesAndBudget
import Mathlib.Tactic

/-!
# Two-Stage One-Reality Hermeneutics, Computed Outcomes, and Anti-Double-Counting

This module formalizes how ancient textual interpretation interacts with normative
ethics, empirical evidence, and metaphysics without letting theological desires
override grammar or letting historical retrodiction masquerade as a prospective
prediction.

## Why Stage 1 and Stage 2 Are Strictly Separated
- **Stage 1 (Original-language philology):** Evaluates grammar, morphology,
  ancient idiom, and manuscript attestation strictly inside isolated
  `Philology*.lean` dossier modules. Those Stage 1 modules are kept isolated in
  the Lean import DAG from Hinges, Rivals, Theology, Reality, and
  `InverseDivinitySolver`, so philosophical conclusions cannot leak backward into
  linguistic admissibility.
- **Stage 2 (Normative and metaphysical evaluation):** Operates ONLY within the
  highest Stage 1 tier that a passage actually earns. Whole-reality coherence can
  break ties among equally admissible readings, but it can NEVER promote a
  grammatically weaker or unreviewed reading over a stronger Stage 1 reading.

## Core Safeguards Verified in This File
1. **Live Dossier Authorization (`authorizeReading`):** Candidate readings are
   looked up directly against a real Stage 1 `PhilologicalDossier` oracle rather
   than trusting a caller-supplied status flag. An unknown or undossiered reading
   stays `.unreviewed` and can never produce `.alignedWithinTier`.
2. **Zero Split-Conflict Cherry-Picking (`computeHermeneuticOutcome`):**
   Inspects only top-tier Stage 1 authorized readings (`linguisticallyAdmissible`
   or `linguisticallyConstrained`):
   - If none are authorized, returns `.philologicallyBlocked`.
   - If ALL top-tier readings conflict with a reality constraint, returns
     `.inTension`.
   - If top-tier readings split (at least one conflicts and at least one does
     not), returns `.openUnderdetermined` rather than silently hiding the
     conflict behind `.alignedWithinTier`.
   - Only when ALL top-tier readings are non-conflicting (with a unique highest
     coherence score) does it return `.alignedWithinTier`.
3. **Anti-Cherry-Picking Mixture Bound (`max_reading_ge_mixture`):** Proves that
   any pre-weighted mixture over admissible readings is bounded above by the
   highest individual reading score (`∑ w_i * s_i ≤ M`).
4. **Live Hard-Text Tension Wiring (`PHIL.HTQ.013..015`, `PHIL.CG.011`):**
   - `Deut 20:16-18` (`PHIL.HTQ.013`), `1 Sam 15:2-3` (`PHIL.HTQ.014`), and
     `Num 31:15-18` (`PHIL.HTQ.015`) are authorized live from Stage 1 dossiers
     against Normative Postulate `N`, computing `computedOutcome = .inTension`
     directly (`0` blocked, `provisionalEditorialTension = false`) with all three
     symmetric revision paths kept open.
   - `Mark 13:32` is authorized live from `PHIL.CG.011` (separate from
     `PHIL.CG.015` for `Matt 24:36`'s textual variant) and targets
     `unqualifiedSameRespectOmniscience` (not common-root purpose), likewise
     computing `computedOutcome = .inTension`.
5. **Lineage-Contamination-Safe Prospective Accounting (`SignAndHistoricalRecord`):**
   Disqualifies an entire `lineageKey` if ANY record sharing that lineage was
   used to formulate the model, includes discovery evidence, or is non-prospective.
   Cleanly separates:
   - Retrodictive historical records (`REC.HIS.PAUL_GOSPELS`, `REC.HIS.EPIDAURUS`,
     ineligible for prospective confirmation),
   - Completed prospective trials (`countDistinctEligibleLineages = 1`:
     `REC.PRO.BENSON2006` STEP intercessory prayer trial with null/adverse
     result),
   - Verified retrospective external-cohort decision-rule benchmarks
     (`countRetrospectiveExternalBenchmarks = 1`:
     `REC.RETRO.UCI_HEART_KPER041` held-out `n = 617` clinical triage
     mechanism replay under `ddf-kper041-frozen-v1`, strictly retrospective
     and mechanism-level rather than a prospective trial or supernatural sign test),
   - Supernatural marked-sign forecasts (`frozenDdfForecastTestCount "ddf-v1-frozen" = 0`:
     zero demonstrated prospective supernatural sign tests of a frozen DDF
     forecast today).
-/

namespace DDF.Kernel.TwoStageHermeneutics

open DDF.Kernel
open DDF.Reality.CanonicalPurposeTower
open DDF.Reality.SilhouetteIdentifiability
open DDF.Reality.InverseDivinitySolver
open DDF.Reality.SupernaturalInterfacesAndBudget
open scoped BigOperators

/-! ## 1. Lexicographic Two-Stage Hermeneutics & Computed Outcomes -/

/-- Numeric rank ordering the four Stage 1 philological tiers from weakest (`0`)
to strongest (`3`). Ranks `0` (`linguisticallyRuledOut`) and `1` (`unreviewed`)
are unauthorized; ranks `2` (`linguisticallyConstrained`) and `3`
(`linguisticallyAdmissible`) are Stage 1 authorized. -/
def philologyTierRank : PhilologicalStatus → Nat
  | .linguisticallyRuledOut => 0
  | .unreviewed => 1
  | .linguisticallyConstrained => 2
  | .linguisticallyAdmissible => 3

/-- One candidate interpretation of a passage carrying both its Stage 1
philological standing and its Stage 2 reality-coherence assessment. -/
structure CandidateReadingEval where
  /-- Identifier of the Stage 1 philology dossier that authorized this reading,
  or `none` if no matching dossier exists. -/
  dossierId? : Option String
  /-- Registry reading ID evaluated against the dossier oracle. -/
  readingId : String
  /-- Stage 1 linguistic status returned by the philology dossier oracle. -/
  stage1Status : PhilologicalStatus
  /-- Stage 2 whole-reality coherence score (used only to break ties among
  readings inside the same authorized Stage 1 tier). -/
  wholeRealityCoherence : Int
  /-- True when this reading directly collides with the passage's normative,
  empirical, or metaphysical constraint target. -/
  conflictsWithRealityConstraint : Bool
  deriving DecidableEq, Repr, Inhabited

/-- Authorize a candidate reading strictly from a verified Stage 1 dossier
catalog (`dossiers`), enforcing:
1. Non-empty `dossierId`, `readingId`, and matching dossier lookup (else `.unreviewed`),
2. Irrevocable `standardPhilologyDossiers` veto floor (`isStandardRuledOutFast`)
   AND catalog-wide veto (`isRuledOutReading dossiers`): appending or selecting
   a custom passing dossier can NEVER convert a standard-vetoed reading (such as
   `PHIL.PLW.006` Luke 17 unconditional-trust) into an authorized reading,
3. Strict global reading-registry membership (`isRegisteredReadingId`):
   unregistered IDs (such as `"R.GA.NONEXISTENT"`) stay `.unreviewed`,
4. Live `PhilologyLattice.dossierOracle` lookup on the matching dossier(s). -/
def authorizeReading (dossiers : List PhilologicalDossier) (dossierId readingId : String)
    (coherence : Int) (conflicts : Bool) : CandidateReadingEval :=
  let matchingDossiers := dossiers.filter fun d => d.dossierId == dossierId
  let status :=
    if dossierId == "" || readingId == "" || matchingDossiers.isEmpty then
      .unreviewed
    else if isStandardRuledOutFast readingId || PhilologyLattice.isRuledOutReading dossiers readingId then
      .linguisticallyRuledOut
    else if !isRegisteredReadingId readingId then
      .unreviewed
    else
      PhilologyLattice.dossierOracle matchingDossiers readingId
  { dossierId? := if matchingDossiers.isEmpty then none else some dossierId
    readingId := readingId
    stage1Status := status
    wholeRealityCoherence := coherence
    conflictsWithRealityConstraint := conflicts }

/-- Lexicographic preference relation between two candidate readings:
1. A higher Stage 1 philology tier (`philologyTierRank`) ALWAYS wins, regardless
   of how high a lower-tier reading's metaphysical coherence score is.
2. Within the same authorized tier (`rank >= 2`), higher `wholeRealityCoherence`
   breaks the tie.
3. Unauthorized readings (`rank < 2`, i.e., `.unreviewed` or
   `.linguisticallyRuledOut`) can never win on coherence. -/
def lexicographicPrefer (r₁ r₂ : CandidateReadingEval) : Bool :=
  let t₁ := philologyTierRank r₁.stage1Status
  let t₂ := philologyTierRank r₂.stage1Status
  if t₁ > t₂ then true
  else if t₁ < t₂ then false
  else decide (2 ≤ t₁ ∧ r₁.wholeRealityCoherence > r₂.wholeRealityCoherence)

/-- Stage 1 priority theorem: no Stage 2 metaphysical coherence score can ever
cause a weaker linguistic tier to outrank a stronger linguistic tier. -/
theorem metaphysics_cannot_override_stronger_philology
    (r₁ r₂ : CandidateReadingEval)
    (hStronger : philologyTierRank r₁.stage1Status > philologyTierRank r₂.stage1Status) :
    lexicographicPrefer r₁ r₂ = true ∧ lexicographicPrefer r₂ r₁ = false := by
  unfold lexicographicPrefer
  have hNotGt : ¬ (philologyTierRank r₂.stage1Status > philologyTierRank r₁.stage1Status) := by omega
  simp [hStronger, hNotGt]

/-- Within-tier guidance theorem: when two readings are both
`.linguisticallyAdmissible`, whole-reality coherence cleanly selects the more
coherent reading. -/
theorem within_same_tier_whole_reality_guides
    (r₁ r₂ : CandidateReadingEval)
    (h1 : r₁.stage1Status = .linguisticallyAdmissible)
    (h2 : r₂.stage1Status = .linguisticallyAdmissible)
    (hBetter : r₁.wholeRealityCoherence > r₂.wholeRealityCoherence) :
    lexicographicPrefer r₁ r₂ = true ∧ lexicographicPrefer r₂ r₁ = false := by
  unfold lexicographicPrefer
  simp [h1, h2, philologyTierRank, hBetter, not_lt_of_gt hBetter]

/-- Unreviewed non-promotion theorem: two `.unreviewed` readings never beat one
another on Stage 2 coherence, blocking backdoor promotion of undossiered texts. -/
theorem unreviewed_never_promoted_by_coherence
    (r₁ r₂ : CandidateReadingEval)
    (h1 : r₁.stage1Status = .unreviewed)
    (h2 : r₂.stage1Status = .unreviewed) :
    lexicographicPrefer r₁ r₂ = false := by
  unfold lexicographicPrefer
  simp [h1, h2, philologyTierRank]

/-- Final computed verdict of the two-stage hermeneutic gate for a passage. -/
inductive HermeneuticOutcome where
  /-- Every top-tier Stage 1 authorized reading is non-conflicting and one
  reading uniquely maximizes Stage 2 whole-reality coherence. -/
  | alignedWithinTier
  /-- Either top-tier Stage 1 authorized readings split between conflicting and
  non-conflicting interpretations, or multiple non-conflicting readings tie for
  top coherence. Never silently downgraded into `.alignedWithinTier`. -/
  | openUnderdetermined
  /-- Every top-tier Stage 1 authorized reading collides with the target reality
  constraint, requiring explicit tension tracking and symmetric revision paths. -/
  | inTension
  /-- Zero candidate readings are Stage 1 authorized (all are `.unreviewed` or
  `.linguisticallyRuledOut`), so Stage 2 evaluation is blocked until philology
  review is complete. -/
  | philologicallyBlocked
  deriving DecidableEq, Repr, Inhabited

/-- Pure Stage 2 algebraic combinator computing `HermeneuticOutcome` directly
from pre-authorized `CandidateReadingEval` records without cherry-picking
across split top-tier conflicts (for live Stage 1 dossier re-authorization
against `standardPhilologyDossiers`, use `computeRegisteredHermeneuticOutcome`
or `TensionRecord.computedOutcome`):
1. Keep only Stage 1 authorized readings (`linguisticallyAdmissible` or
   `linguisticallyConstrained`). If none exist, return `.philologicallyBlocked`.
2. Find the highest Stage 1 tier present (`topRank`).
3. Inspect ONLY readings at `topRank`:
   - If ALL top-tier readings conflict with reality, return `.inTension`.
   - If top-tier readings split (both conflicting and non-conflicting readings
     exist at the exact same highest Stage 1 tier), return `.openUnderdetermined`
     rather than silently overriding a top-tier conflict as `.alignedWithinTier`.
   - If ALL top-tier readings are non-conflicting, return `.alignedWithinTier`
     when there is a unique highest-coherence winner, else `.openUnderdetermined`. -/
def computeHermeneuticOutcome (cands : List CandidateReadingEval) : HermeneuticOutcome :=
  let auth := cands.filter fun r => decide (2 ≤ philologyTierRank r.stage1Status)
  match auth with
  | [] => .philologicallyBlocked
  | _ =>
    let topRank := auth.foldl (fun acc r => max acc (philologyTierRank r.stage1Status)) 0
    let topCands := auth.filter fun r => philologyTierRank r.stage1Status == topRank
    let conflicting := topCands.filter fun r => r.conflictsWithRealityConstraint
    let nonConflicting := topCands.filter fun r => !r.conflictsWithRealityConstraint
    match nonConflicting with
    | [] => .inTension
    | r :: rs =>
      if !conflicting.isEmpty then
        .openUnderdetermined
      else
        let bestCoh := (r :: rs).foldl (fun acc x => max acc x.wholeRealityCoherence) r.wholeRealityCoherence
        let winners := (r :: rs).filter fun x => x.wholeRealityCoherence == bestCoh
        if winners.length == 1 then .alignedWithinTier else .openUnderdetermined

/-- Re-authorize a candidate reading strictly against a verified Stage 1 dossier
catalog (`dossiers`), ignoring any caller-supplied `stage1Status` field:
- If `r.dossierId? = none`, forces `stage1Status := .unreviewed` (no dossier,
  no Stage 1 authorization).
- If `r.dossierId? = some did`, re-runs `authorizeReading dossiers did
  r.readingId r.wholeRealityCoherence r.conflictsWithRealityConstraint`,
  enforcing `isRegisteredReadingId`, the irrevocable `standardPhilologyDossiers`
  veto floor (`!isStandardRuledOutFast`), catalog-wide veto
  (`!isRuledOutReading`), AND an actual matching passing dossier verdict in
  `dossiers`. -/
def reauthorizeCandidate (dossiers : List PhilologicalDossier)
    (r : CandidateReadingEval) : CandidateReadingEval :=
  match r.dossierId? with
  | none => { r with stage1Status := .unreviewed }
  | some did =>
    authorizeReading dossiers did r.readingId
      r.wholeRealityCoherence r.conflictsWithRealityConstraint

/-- Hardened Stage 2 hermeneutic evaluator: re-authorizes every candidate
reading live against `dossiers` (defaulting to `standardPhilologyDossiers`)
via `reauthorizeCandidate` before delegating to `computeHermeneuticOutcome`.
Never trusts a caller-supplied `stage1Status := .linguisticallyAdmissible`:
unregistered IDs, standard-vetoed readings (such as `PHIL.PLW.006` Luke 17),
and dossier-less or undossiered registered readings all fail closed to
`.philologicallyBlocked`. -/
def computeRegisteredHermeneuticOutcome (cands : List CandidateReadingEval)
    (dossiers : List PhilologicalDossier := standardPhilologyDossiers) :
    HermeneuticOutcome :=
  computeHermeneuticOutcome (cands.map (reauthorizeCandidate dossiers))

private theorem authorizeReading_tier_lt_two_of_veto
    (dossiers : List PhilologicalDossier) (dossierId readingId : String)
    (coh : Int) (conf : Bool) (hVeto : isStandardRuledOutFast readingId = true) :
    philologyTierRank (authorizeReading dossiers dossierId readingId coh conf).stage1Status < 2 := by
  unfold authorizeReading
  dsimp only
  split_ifs <;> simp [philologyTierRank, hVeto] at *

private theorem authorizeReading_tier_lt_two_of_unregistered
    (dossiers : List PhilologicalDossier) (dossierId readingId : String)
    (coh : Int) (conf : Bool) (hUnreg : isRegisteredReadingId readingId = false) :
    philologyTierRank (authorizeReading dossiers dossierId readingId coh conf).stage1Status < 2 := by
  unfold authorizeReading
  dsimp only
  split_ifs <;> simp [philologyTierRank, hUnreg] at *

/-- Irrevocable standard-veto theorem for Stage 2: no caller-supplied dossier
catalog (including appending a passing custom dossier alongside `PHIL.PLW.006`)
can ever authorize a reading ruled out by `standardPhilologyDossiers`; both
`computeHermeneuticOutcome [authorizeReading ...]` and
`computeRegisteredHermeneuticOutcome` stay strictly `.philologicallyBlocked`. -/
theorem standard_veto_never_overridden_in_stage2
    (dossiers : List PhilologicalDossier) (dossierId readingId : String)
    (coh : Int) (conf : Bool) (hVeto : isStandardRuledOutFast readingId = true) :
    philologyTierRank (authorizeReading dossiers dossierId readingId coh conf).stage1Status < 2 ∧
    computeHermeneuticOutcome [authorizeReading dossiers dossierId readingId coh conf] =
      .philologicallyBlocked ∧
    computeRegisteredHermeneuticOutcome
      [⟨some dossierId, readingId, .linguisticallyAdmissible, coh, conf⟩] =
      .philologicallyBlocked := by
  have hRank := authorizeReading_tier_lt_two_of_veto dossiers dossierId readingId coh conf hVeto
  have hRankStd := authorizeReading_tier_lt_two_of_veto standardPhilologyDossiers dossierId readingId coh conf hVeto
  have hNotGe : ¬ (2 ≤ philologyTierRank (authorizeReading dossiers dossierId readingId coh conf).stage1Status) :=
    Nat.not_le.mpr hRank
  have hNotGeStd : ¬ (2 ≤ philologyTierRank (authorizeReading standardPhilologyDossiers dossierId readingId coh conf).stage1Status) :=
    Nat.not_le.mpr hRankStd
  refine ⟨hRank, ?_, ?_⟩
  · unfold computeHermeneuticOutcome
    simp [hNotGe]
  · unfold computeRegisteredHermeneuticOutcome reauthorizeCandidate computeHermeneuticOutcome
    simp [hNotGeStd]

/-- Strict registration theorem for Stage 2: an unregistered reading ID
(`isRegisteredReadingId readingId = false`, such as `"R.GA.NONEXISTENT"`) can
never be promoted past `.unreviewed` by any custom dossier, and stays strictly
`.philologicallyBlocked` under both `authorizeReading` + `computeHermeneuticOutcome`
and `computeRegisteredHermeneuticOutcome`. -/
theorem unregistered_reading_never_aligned_in_stage2
    (dossiers : List PhilologicalDossier) (dossierId readingId : String)
    (coh : Int) (conf : Bool) (hUnreg : isRegisteredReadingId readingId = false) :
    philologyTierRank (authorizeReading dossiers dossierId readingId coh conf).stage1Status < 2 ∧
    computeHermeneuticOutcome [authorizeReading dossiers dossierId readingId coh conf] =
      .philologicallyBlocked ∧
    computeRegisteredHermeneuticOutcome
      [⟨some dossierId, readingId, .linguisticallyAdmissible, coh, conf⟩] =
      .philologicallyBlocked := by
  have hRank := authorizeReading_tier_lt_two_of_unregistered dossiers dossierId readingId coh conf hUnreg
  have hRankStd := authorizeReading_tier_lt_two_of_unregistered standardPhilologyDossiers dossierId readingId coh conf hUnreg
  have hNotGe : ¬ (2 ≤ philologyTierRank (authorizeReading dossiers dossierId readingId coh conf).stage1Status) :=
    Nat.not_le.mpr hRank
  have hNotGeStd : ¬ (2 ≤ philologyTierRank (authorizeReading standardPhilologyDossiers dossierId readingId coh conf).stage1Status) :=
    Nat.not_le.mpr hRankStd
  refine ⟨hRank, ?_, ?_⟩
  · unfold computeHermeneuticOutcome
    simp [hNotGe]
  · unfold computeRegisteredHermeneuticOutcome reauthorizeCandidate computeHermeneuticOutcome
    simp [hNotGeStd]

/-- Dossier-less candidate guard: even a globally registered reading marked
`.linguisticallyAdmissible` by the caller with `dossierId? = none` fails closed
to `.philologicallyBlocked` under `computeRegisteredHermeneuticOutcome` for
every dossier catalog `dossiers`. -/
theorem dossierless_candidate_never_aligned_in_stage2
    (dossiers : List PhilologicalDossier) (readingId : String)
    (st : PhilologicalStatus) (coh : Int) (conf : Bool) :
    computeRegisteredHermeneuticOutcome
      [⟨none, readingId, st, coh, conf⟩] dossiers = .philologicallyBlocked := by
  unfold computeRegisteredHermeneuticOutcome reauthorizeCandidate computeHermeneuticOutcome
  simp [philologyTierRank]

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 65536 in
/-- Astra v2 Item 2 Regression Theorem:
1. Appending a valid custom dossier (passing `philologyDossiersValid`) for
   `"R.GA.LUKE17.3-4.UNCONDITIONAL_TRUST_RESTORATION_MISREADING"` while keeping
   `PHIL.PLW.006` in `standardPhilologyDossiers` yields `.linguisticallyRuledOut`
   and `.philologicallyBlocked` (NEVER `.alignedWithinTier`).
2. Authorizing unregistered `"R.GA.NONEXISTENT"` against a passing custom
   dossier yields `.unreviewed` and `.philologicallyBlocked` (NEVER
   `.alignedWithinTier`). -/
theorem astra_v2_stage2_veto_and_registry_regression :
    let luke17Misread := "R.GA.LUKE17.3-4.UNCONDITIONAL_TRUST_RESTORATION_MISREADING"
    let customLuke17 : PhilologicalDossier :=
      { dossierId := "PHIL.TEST.CUSTOM_LUKE17"
        hingeOrDomain := "Safeguarding"
        title := "Adversarial Luke 17 override fixture"
        sourceIds := ["SRC.NT.LUKE.17.1-4"]
        language := .greek
        originalPhrase := "epitimao / metanoeo"
        transliteration := "epitimao / metanoeo"
        morphologicalAndSyntacticAnalysis := "Adversarial appended dossier fixture."
        secondTempleAndManuscriptEvidence := "NA28 fixture."
        readingVerdicts :=
          [ { readingId? := some luke17Misread
              readingLabel := "Attempted override of PHIL.PLW.006 veto"
              status := .linguisticallyAdmissible
              grammaticalReason := "Adversarial Stage 2 override test" } ]
        frictionResolutionSummary := "Adversarial override test."
        formalWitnessTheorem := ``standard_veto_never_overridden_in_stage2 }
    let customUnreg : PhilologicalDossier :=
      { dossierId := "PHIL.TEST.UNREGISTERED"
        hingeOrDomain := "Fixture"
        title := "Unregistered reading fixture"
        sourceIds := ["SRC.NT.LUKE.17.1-4"]
        language := .greek
        originalPhrase := "fixture"
        transliteration := "fixture"
        morphologicalAndSyntacticAnalysis := "Unregistered ID fixture."
        secondTempleAndManuscriptEvidence := "Fixture."
        readingVerdicts :=
          [ { readingId? := some "R.GA.NONEXISTENT"
              readingLabel := "Unregistered test reading"
              status := .linguisticallyAdmissible
              grammaticalReason := "Unregistered Stage 2 test" } ]
        frictionResolutionSummary := "Unregistered fixture."
        formalWitnessTheorem := ``unregistered_reading_never_aligned_in_stage2 }
    let authLuke := authorizeReading (standardPhilologyDossiers ++ [customLuke17])
      "PHIL.TEST.CUSTOM_LUKE17" luke17Misread 10 false
    let authUnreg := authorizeReading [customUnreg]
      "PHIL.TEST.UNREGISTERED" "R.GA.NONEXISTENT" 10 false
    philologyDossiersValid DDF.Sources.allDeepSources DDF.Sources.allReadings [customLuke17] = true ∧
    isStandardRuledOutFast luke17Misread = true ∧
    isRegisteredReadingId "R.GA.NONEXISTENT" = false ∧
    authLuke.stage1Status = .linguisticallyRuledOut ∧
    computeHermeneuticOutcome [authLuke] = .philologicallyBlocked ∧
    computeRegisteredHermeneuticOutcome
      [⟨some "PHIL.TEST.CUSTOM_LUKE17", luke17Misread, .linguisticallyAdmissible, 10, false⟩] =
      .philologicallyBlocked ∧
    authUnreg.stage1Status = .unreviewed ∧
    computeHermeneuticOutcome [authUnreg] = .philologicallyBlocked ∧
    computeRegisteredHermeneuticOutcome
      [⟨some "PHIL.TEST.UNREGISTERED", "R.GA.NONEXISTENT", .linguisticallyAdmissible, 10, false⟩] =
      .philologicallyBlocked := by
  dsimp only
  repeat' apply And.intro
  all_goals decide +kernel

/-- Missing-dossier guard: attempting to authorize a reading against a dossier
catalog that lacks `dossierId` always yields `.unreviewed`, and passing it to
`computeHermeneuticOutcome` always yields `.philologicallyBlocked`. -/
theorem missing_dossier_never_aligned (dossiers : List PhilologicalDossier)
    (dossierId readingId : String) (coh : Int) (conf : Bool)
    (hAbsent : (dossiers.filter fun d => d.dossierId == dossierId).isEmpty = true) :
    (authorizeReading dossiers dossierId readingId coh conf).stage1Status = .unreviewed ∧
    computeHermeneuticOutcome [authorizeReading dossiers dossierId readingId coh conf] =
      .philologicallyBlocked := by
  have hStat : (authorizeReading dossiers dossierId readingId coh conf).stage1Status = .unreviewed := by
    simp [authorizeReading, hAbsent]
  refine ⟨hStat, ?_⟩
  simp [computeHermeneuticOutcome, hStat, philologyTierRank]

/-- End-to-end mutation verification of `computeHermeneuticOutcome`:
1. A lone admissible conflicting literal reading produces `.inTension`.
2. Adding an unreviewed or lower-tier constrained non-conflicting alternative
   keeps `.inTension` because Stage 1 protects the stronger tier.
3. Adding an equally `.linguisticallyAdmissible` non-conflicting reading (even
   with coherence `-100` vs `+50`) shifts `.inTension` to `.openUnderdetermined`
   rather than `.alignedWithinTier`, preventing split-conflict cherry-picking.
4. When ALL top-tier admissible readings are non-conflicting with a unique
   highest coherence, returns `.alignedWithinTier`.
5. Only unreviewed readings yield `.philologicallyBlocked`. -/
theorem computed_outcome_responds_to_admissible_alternatives :
    let literalConflict : CandidateReadingEval :=
      ⟨some "PHIL.HTQ.004", "R.LIT", .linguisticallyAdmissible, 50, true⟩
    let unreviewedAlt : CandidateReadingEval :=
      ⟨none, "R.UNREV", .unreviewed, 100, false⟩
    let constrainedAlt : CandidateReadingEval :=
      ⟨some "PHIL.HTQ.004", "R.CONSTR", .linguisticallyConstrained, 100, false⟩
    let admissibleLowCohAlt : CandidateReadingEval :=
      ⟨some "PHIL.HTQ.004", "R.HYPER", .linguisticallyAdmissible, -100, false⟩
    let cleanWinner : CandidateReadingEval :=
      ⟨some "PHIL.TEST", "R.CLEAN", .linguisticallyAdmissible, 10, false⟩
    computeHermeneuticOutcome [literalConflict] = .inTension ∧
    computeHermeneuticOutcome [literalConflict, unreviewedAlt] = .inTension ∧
    computeHermeneuticOutcome [literalConflict, constrainedAlt] = .inTension ∧
    computeHermeneuticOutcome [literalConflict, admissibleLowCohAlt] = .openUnderdetermined ∧
    computeHermeneuticOutcome [cleanWinner] = .alignedWithinTier ∧
    computeHermeneuticOutcome [unreviewedAlt] = .philologicallyBlocked := by
  decide

/-- Anti-cherry-picking mixture bound (`max_reading_ge_mixture`): scoring a
pre-weighted finite probability mixture `w : FinDist ι` over admissible readings
can never exceed an upper bound `M` on the individual reading scores `score i`.
Mixing readings can therefore never fabricate extra support beyond the best
individual reading. -/
theorem max_reading_ge_mixture {ι : Type} [Fintype ι] [DecidableEq ι]
    (w : FinDist ι) (score : ι → Rat) (M : Rat) (hLe : ∀ i, score i ≤ M) :
    (∑ i : ι, w.prob i * score i) ≤ M := by
  calc (∑ i : ι, w.prob i * score i)
      ≤ ∑ i : ι, w.prob i * M := by
          apply Finset.sum_le_sum
          intro i _
          exact mul_le_mul_of_nonneg_left (hLe i) (w.nonneg i)
    _ = (∑ i : ι, w.prob i) * M := by rw [Finset.sum_mul]
    _ = 1 * M := by rw [w.sum_one]
    _ = M := one_mul M

/-! ## 2. Computed Hard-Text Tension Records With Accurate Dossier Links -/

/-- The three symmetric revision options kept explicitly open whenever a passage
computes `.inTension` against a normative, empirical, or metaphysical constraint.
No hard text is allowed to close off any of these three paths by fiat. -/
inductive SymmetricRevisionPath where
  /-- Reopen the linguistic reading only if genuine new Stage 1 philological or
  manuscript evidence warrants a different grammatical tier. -/
  | reviseReadingOnNewPhilology
  /-- Revise the normative, empirical, or metaphysical reality model if the
  textual claim proves better warranted than the conflicting model premise. -/
  | reviseRealityModel
  /-- Acknowledge candidly that the human/ancient text asserts a moral,
  historical, or factual falsehood rather than distorting grammar to rescue it. -/
  | acknowledgeTextAssertsFalsehood
  deriving DecidableEq, Repr, Inhabited

/-- Canonical list containing all three symmetric revision paths, required on
every record in `hardTextTensionCatalog`. -/
def allThreeSymmetricRevisionPaths : List SymmetricRevisionPath :=
  [ .reviseReadingOnNewPhilology
  , .reviseRealityModel
  , .acknowledgeTextAssertsFalsehood
  ]

/-- Explicit typed conflict target separating normative standing `N`, empirical
reality `E`, and classical same-respect omniscience dogma so `Mark 13:32` is
assigned to its actual doctrinal target rather than blamed on common-root
purpose. -/
inductive TensionTarget where
  /-- Normative Postulate N: non-fungible individual standing forbidding
  killing or trading away innocent bearers. -/
  | normativeStandingN
  /-- Empirical Reality Constraint E: observed natural or historical facts. -/
  | empiricalRealityE
  /-- Classical unqualified same-respect omniscience premise (colliding with
  the Son's stated ignorance of the day and hour in `Mark 13:32`). -/
  | unqualifiedSameRespectOmniscience
  deriving DecidableEq, Repr, Inhabited

/-- Human-readable label for each `TensionTarget` used in reports and tables. -/
def TensionTarget.label : TensionTarget → String
  | .normativeStandingN => "Normative Postulate N (Non-Fungible Individual Standing)"
  | .empiricalRealityE => "Empirical Reality Constraint E"
  | .unqualifiedSameRespectOmniscience => "Classical Unqualified Same-Respect Omniscience Premise"

/-- Hard-text tension record whose Stage 1/2 `computedOutcome` is derived live
from `candidateReadings` via `computeHermeneuticOutcome` (never hand-asserted).
Also carries an explicit `provisionalEditorialTension` flag so any undossiered
passage would display `.philologicallyBlocked` alongside `provisional = true`. -/
structure TensionRecord where
  /-- Unique tension catalog identifier (for example `"TEN.OT.DEUT20"`). -/
  tensionId : String
  /-- Biblical citation and any relevant cross-dossier note. -/
  passageRef : String
  /-- Plain-English description of the strongest Stage 1 linguistic reading. -/
  strongestReading : String
  /-- Stage 1 philology status of the strongest reading. -/
  stage1Status : PhilologicalStatus
  /-- Stage 1 dossier backing this tension record (`PHIL.HTQ.013..015` or `PHIL.CG.011`). -/
  relatedDossierId? : Option String
  /-- Exact constraint (`N`, `E`, or unqualified omniscience) with which the
  passage collides. -/
  conflictTarget : TensionTarget
  /-- Candidate readings authorized live through `authorizeReading`. -/
  candidateReadings : List CandidateReadingEval
  /-- True only for provisional entries awaiting a dedicated Stage 1 dossier;
  currently `false` for all 4 hard-text records. -/
  provisionalEditorialTension : Bool
  /-- Explicit list of symmetric revision paths left open on this tension. -/
  revisionPaths : List SymmetricRevisionPath
  /-- Concise plain-English explanation of the linguistic evidence and conflict. -/
  plainExplanation : String
  deriving DecidableEq, Repr, Inhabited

/-- Computed Stage 1/2 hermeneutic verdict derived from `candidateReadings` by
live Stage 1 re-authorization against `standardPhilologyDossiers` via
`computeRegisteredHermeneuticOutcome`. Never trusts a caller-supplied
`stage1Status := .linguisticallyAdmissible` without global reading registration,
absence of any standard philological veto, and a matching passing dossier in
`standardPhilologyDossiers`. -/
def TensionRecord.computedOutcome (t : TensionRecord) : HermeneuticOutcome :=
  computeRegisteredHermeneuticOutcome t.candidateReadings standardPhilologyDossiers

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 65536 in
/-- Astra v3 Item 3 Regression Theorem: neither `computeRegisteredHermeneuticOutcome`
nor `TensionRecord.computedOutcome` ever trusts a caller-supplied
`.linguisticallyAdmissible` flag:
1. A `TensionRecord` carrying unregistered `"R.GA.NONEXISTENT"` marked
   `.linguisticallyAdmissible` fails closed to `.philologicallyBlocked`.
2. A `TensionRecord` carrying standard-vetoed Luke 17
   (`"R.GA.LUKE17.3-4.UNCONDITIONAL_TRUST_RESTORATION_MISREADING"`) marked
   `.linguisticallyAdmissible` fails closed to `.philologicallyBlocked`.
3. A globally registered, non-vetoed candidate (`"R.ER.ROM5.UNIVERSAL_SYMMETRY"`)
   marked `.linguisticallyAdmissible` with no dossier (`dossierId? = none`), an
   absent dossier ID (`"PHIL.FAKE.MISSING"`), or an unrelated dossier ID
   (`"PHIL.CG.011"`) fails closed to `.philologicallyBlocked` under BOTH
   `computeRegisteredHermeneuticOutcome` and `TensionRecord.computedOutcome`. -/
theorem astra_v3_stage2_forged_status_rejected :
    let luke17Misread := "R.GA.LUKE17.3-4.UNCONDITIONAL_TRUST_RESTORATION_MISREADING"
    let registeredCand := "R.ER.ROM5.UNIVERSAL_SYMMETRY"
    let mkTension (c : CandidateReadingEval) : TensionRecord :=
      { (default : TensionRecord) with candidateReadings := [c] }
    let forgedUnreg : CandidateReadingEval :=
      ⟨none, "R.GA.NONEXISTENT", .linguisticallyAdmissible, 10, false⟩
    let forgedLukeNone : CandidateReadingEval :=
      ⟨none, luke17Misread, .linguisticallyAdmissible, 10, false⟩
    let forgedLukeRealDossier : CandidateReadingEval :=
      ⟨some "PHIL.PLW.006", luke17Misread, .linguisticallyAdmissible, 10, false⟩
    let forgedRegNoDossier : CandidateReadingEval :=
      ⟨none, registeredCand, .linguisticallyAdmissible, 10, false⟩
    let forgedRegFakeDossier : CandidateReadingEval :=
      ⟨some "PHIL.FAKE.MISSING", registeredCand, .linguisticallyAdmissible, 10, false⟩
    let forgedRegWrongDossier : CandidateReadingEval :=
      ⟨some "PHIL.CG.011", registeredCand, .linguisticallyAdmissible, 10, false⟩
    isRegisteredReadingId registeredCand = true ∧
    isStandardRuledOutFast registeredCand = false ∧
    (mkTension forgedUnreg).computedOutcome = .philologicallyBlocked ∧
    (mkTension forgedLukeNone).computedOutcome = .philologicallyBlocked ∧
    (mkTension forgedLukeRealDossier).computedOutcome = .philologicallyBlocked ∧
    computeRegisteredHermeneuticOutcome [forgedRegNoDossier] = .philologicallyBlocked ∧
    (mkTension forgedRegNoDossier).computedOutcome = .philologicallyBlocked ∧
    computeRegisteredHermeneuticOutcome [forgedRegFakeDossier] = .philologicallyBlocked ∧
    (mkTension forgedRegFakeDossier).computedOutcome = .philologicallyBlocked ∧
    computeRegisteredHermeneuticOutcome [forgedRegWrongDossier] = .philologicallyBlocked ∧
    (mkTension forgedRegWrongDossier).computedOutcome = .philologicallyBlocked := by
  dsimp only
  repeat' apply And.intro
  all_goals decide +kernel

/-- Hard-text tension catalog wired live through `authorizeReading` against
`philologyHardTextsAndQumranDossiers` and `philologyChristologyGroundDossiers`:
- `Deut 20:16-18` (`PHIL.HTQ.013`), `1 Sam 15:2-3` (`PHIL.HTQ.014`), and
  `Num 31:15-18` (`PHIL.HTQ.015`) all compute `computedOutcome = .inTension`
  directly from their dedicated Stage 1 dossiers against Normative Postulate `N`
  (`0` `philologicallyBlocked`, `provisionalEditorialTension = false`). In
  `1 Sam 15:2-3`, the plain-sense reading (`linguisticallyAdmissible`) outranks
  ANE warfare hyperbole (`linguisticallyConstrained`), exercising Stage 1
  lexicographic priority live.
- `Mark 13:32` is wired live to `PHIL.CG.011` (while `PHIL.CG.015` separately
  covers `Matt 24:36`'s distinct textual-variant question): both Stage 1
  non-ruled-out readings (`R.SYN.MARK.13.32.AGENT`, `linguisticallyAdmissible`,
  and `R.SYN.MARK.13.32.KENOSIS`, `linguisticallyConstrained`) collide with
  `unqualifiedSameRespectOmniscience` while the "merely withholds disclosure"
  escape (`R.PHIL.CG011.R1`) is `linguisticallyRuledOut`, computing
  `computedOutcome = .inTension`. -/
def hardTextTensionCatalog : List TensionRecord :=
  [ { tensionId := "TEN.OT.DEUT20"
      passageRef := "Deut 20:16-18"
      strongestReading := "Direct Hebrew herem command against Canaanite cities (PHIL.HTQ.013)"
      stage1Status := .linguisticallyAdmissible
      relatedDossierId? := some "PHIL.HTQ.013"
      conflictTarget := .normativeStandingN
      candidateReadings :=
        [ authorizeReading philologyHardTextsAndQumranDossiers "PHIL.HTQ.013"
            "R.SE1.DEUT.20.10-20.HEREM_AND_FORCED_LABOR_CRISIS" 0 true
        ]
      provisionalEditorialTension := false
      revisionPaths := allThreeSymmetricRevisionPaths
      plainExplanation := "Backed by dedicated Stage 1 dossier PHIL.HTQ.013: plain Hebrew command lo tehayyeh kol neshamah (Deut 20:16-18) and tributary forced labor (v. 11) collide directly with non-fungible individual standing (N); orchard protection in vv. 19-20 does not override vv. 16-18, yielding computedOutcome = inTension with all three symmetric revision paths open." }
  , { tensionId := "TEN.OT.1SAM15"
      passageRef := "1 Sam 15:2-3"
      strongestReading := "Explicit command to strike Amalek including infants and nursing children (PHIL.HTQ.014)"
      stage1Status := .linguisticallyAdmissible
      relatedDossierId? := some "PHIL.HTQ.014"
      conflictTarget := .normativeStandingN
      candidateReadings :=
        [ authorizeReading philologyHardTextsAndQumranDossiers "PHIL.HTQ.014"
            "R.SE2.1SAM.15.1-23.INFANT_KILLING_ETHICAL_CONFLICT" 0 true
        , authorizeReading philologyHardTextsAndQumranDossiers "PHIL.HTQ.014"
            "R.SE2.1SAM.15.1-23.AMALEK_HYPERBOLIC_WARFARE" 10 false
        ]
      provisionalEditorialTension := false
      revisionPaths := allThreeSymmetricRevisionPaths
      plainExplanation := "Backed by dedicated Stage 1 dossier PHIL.HTQ.014: plain imperative syntax explicitly enumerating infants and nursing children (linguisticallyAdmissible) outranks ANE warfare hyperbole (linguisticallyConstrained) by Stage 1 lexicographic priority, yielding computedOutcome = inTension against N with all three symmetric revision paths open." }
  , { tensionId := "TEN.OT.NUM31"
      passageRef := "Num 31:15-18"
      strongestReading := "Post-battle execution of male children and captive-taking in Midianite war narrative (PHIL.HTQ.015)"
      stage1Status := .linguisticallyAdmissible
      relatedDossierId? := some "PHIL.HTQ.015"
      conflictTarget := .normativeStandingN
      candidateReadings :=
        [ authorizeReading philologyHardTextsAndQumranDossiers "PHIL.HTQ.015"
            "R.SE1.NUM.31.7-18.PLAIN_WAR_ATROCITY" 0 true
        , authorizeReading philologyHardTextsAndQumranDossiers "PHIL.HTQ.015"
            "R.SE1.NUM.31.7-18.NON_NORMATIVE_CRITICAL_READING" 5 true
        ]
      provisionalEditorialTension := false
      revisionPaths := allThreeSymmetricRevisionPaths
      plainExplanation := "Backed by dedicated Stage 1 dossier PHIL.HTQ.015: both plain-text war-atrocity and non-normative critical readings recognize direct collision between vv. 15-18 and non-fungible bearer floor (N), yielding computedOutcome = inTension with all three symmetric revision paths open." }
  , { tensionId := "TEN.NT.MARK13"
      passageRef := "Mark 13:32 (note: Matt 24:36 is separately dossiered in PHIL.CG.015)"
      strongestReading := "Plain denial that the Son knows the day or hour (PHIL.CG.011)"
      stage1Status := .linguisticallyAdmissible
      relatedDossierId? := some "PHIL.CG.011"
      conflictTarget := .unqualifiedSameRespectOmniscience
      candidateReadings :=
        [ authorizeReading philologyChristologyGroundDossiers "PHIL.CG.011"
            "R.SYN.MARK.13.32.AGENT" 0 true
        , authorizeReading philologyChristologyGroundDossiers "PHIL.CG.011"
            "R.SYN.MARK.13.32.KENOSIS" 0 true
        , authorizeReading philologyChristologyGroundDossiers "PHIL.CG.011"
            "R.PHIL.CG011.R1" 10 false
        ]
      provisionalEditorialTension := false
      revisionPaths := allThreeSymmetricRevisionPaths
      plainExplanation := "Backed by PHIL.CG.011 (with PHIL.CG.015 covering Matthew 24:36's separate textual variant): both Stage 1 non-ruled-out readings (R.SYN.MARK.13.32.AGENT, linguisticallyAdmissible, and R.SYN.MARK.13.32.KENOSIS, linguisticallyConstrained) deny unqualified same-respect omniscience while the 'merely withholds disclosure' escape is linguisticallyRuledOut, yielding computedOutcome = inTension against unqualifiedSameRespectOmniscience (not common-root purpose)." }
  ]

set_option maxRecDepth 65536 in
/-- Certifies that all 4 hard-text records keep all three symmetric revision
paths open, all 4 compute `computedOutcome = .inTension` live from Stage 1
dossiers, and `0` are blocked or provisional. -/
theorem hardTextTensionCatalog_preserves_symmetric_revisions :
    hardTextTensionCatalog.length = 4 ∧
    (hardTextTensionCatalog.all fun t => t.revisionPaths == allThreeSymmetricRevisionPaths) = true ∧
    (hardTextTensionCatalog.countP fun t => t.computedOutcome == .inTension) = 4 ∧
    (hardTextTensionCatalog.countP fun t =>
      t.computedOutcome == .philologicallyBlocked || t.provisionalEditorialTension) = 0 := by
  decide +kernel

set_option maxRecDepth 65536 in
/-- Certifies that `Mark 13:32` (`TEN.NT.MARK13`) is backed by `PHIL.CG.011`,
computes `.inTension`, and targets `unqualifiedSameRespectOmniscience` rather
than common-root purpose (`r_commonRootPurpose`). -/
theorem commonRoot_alone_creates_no_mark13_omniscience_conflict :
    (hardTextTensionCatalog.filter fun t => t.tensionId == "TEN.NT.MARK13").all
      (fun t =>
        t.conflictTarget == .unqualifiedSameRespectOmniscience &&
        t.relatedDossierId? == some "PHIL.CG.011" &&
        t.computedOutcome == .inTension) = true := by
  decide +kernel

/-! ## 3. Lineage-Contamination-Safe Retrodictive vs. Prospective Ledger -/

/-- How an empirical or historical record was acquired relative to model
construction, separating historical retrodiction from genuinely prospective
pre-registered tests. -/
inductive EvidenceAcquisitionMode where
  /-- Historical event or inscription observed prior to model formulation;
  can inform retrodictive/Bayesian historical analysis but never counts as a
  prospective confirmation. -/
  | retrodictiveHistoricalRecord
  /-- Frozen decision-rule evaluation replayed on held-out archived external
  cohorts (verified against raw record hashes, but retrospective rather than a
  new prospective clinical trial). -/
  | retrospectiveExternalCohortBenchmark
  /-- Pre-registered empirical trial with predictions fixed before new
  prospective outcome collection; eligible only when frozen, observed, and uncontaminated. -/
  | prospectivePreRegisteredTrial
  /-- Source text used to inspire or formulate hypotheses rather than test them. -/
  | hypothesisFormulatingText
  deriving DecidableEq, Repr, Inhabited

/-- Record in the historical and prospective evidence ledger, keyed by forecast
version, freeze status, outcome observation, and independent evidence lineage
(`lineageKey`) so neither pending registers nor duplicate or partially
contaminated lineages can inflate prospective confirmation counts. -/
structure SignAndHistoricalRecord where
  /-- Unique record identifier (for example `"REC.PRO.BENSON2006"`). -/
  recordId : String
  /-- Independent dataset or study lineage identifier; any contamination on one
  row sharing a `lineageKey` disqualifies every row on that lineage. -/
  lineageKey : String
  /-- Version tag of the frozen forecast tested by this record (separates
  `"trial-2006-pre"`, `"ddf-kper041-frozen-v1"`, and `"ddf-v1-frozen"`). -/
  forecastVersion : String
  /-- Plain-English description of the study, dataset, or historical archive. -/
  label : String
  /-- Whether this record is retrodictive, prospective, or hypothesis-formulating. -/
  mode : EvidenceAcquisitionMode
  /-- True if this record was used while constructing or tuning the model. -/
  usedToFormulateModel : Bool
  /-- True if discovery/training evidence is mixed into the evaluated sample. -/
  discoveryEvidenceIncluded : Bool
  /-- True if the protocol evaluates null or rival baseline arms honestly. -/
  includesNullOrRivalArms : Bool
  /-- True if predictions/decision rules were cryptographically or formally
  frozen prior to inspecting test outcomes. -/
  forecastFrozen : Bool
  /-- True once test outcomes have actually been observed and scored. -/
  outcomeObserved : Bool
  deriving DecidableEq, Repr, Inhabited

/-- Strict row-level prospective-trial eligibility check: requires prospective
mode, zero model-formulation reuse, zero discovery-sample contamination, null or
rival baseline arms, a frozen forecast, and observed outcomes. -/
def eligibleForProspectiveConfirmation (r : SignAndHistoricalRecord) : Bool :=
  (r.mode == .prospectivePreRegisteredTrial) &&
  (!r.usedToFormulateModel) &&
  (!r.discoveryEvidenceIncluded) &&
  r.includesNullOrRivalArms &&
  r.forecastFrozen &&
  r.outcomeObserved

/-- Strict frozen-forecast version check: requires row-level prospective
eligibility AND an exact match on `targetVersion` so a clinical mechanism
benchmark (`"ddf-kper041-frozen-v1"`) or external prayer study (`"trial-2006-pre"`)
can never be counted as a supernatural DDF sign test (`"ddf-v1-frozen"`). -/
def eligibleForFrozenDdfForecast (targetVersion : String) (r : SignAndHistoricalRecord) : Bool :=
  eligibleForProspectiveConfirmation r && (r.forecastVersion == targetVersion)

/-- Deduplicate string lineage keys cleanly. -/
def dedupStrings : List String → List String
  | [] => []
  | x :: xs => if xs.contains x then dedupStrings xs else x :: dedupStrings xs

/-- Collect every `lineageKey` contaminated by ANY model-formulation, discovery,
or non-prospective row anywhere in `rs`. Disqualifying whole lineages before
deduplicating prevents hiding discovery reuse behind a clean duplicate row. -/
def contaminatedLineages (rs : List SignAndHistoricalRecord) : List String :=
  (rs.filter fun r =>
    r.usedToFormulateModel || r.discoveryEvidenceIncluded ||
    r.mode != .prospectivePreRegisteredTrial).map SignAndHistoricalRecord.lineageKey

/-- Count distinct completed prospective-study lineages in `rs` after disqualifying
every lineage that has ANY contaminated row anywhere in `rs`. -/
def countDistinctEligibleLineages (rs : List SignAndHistoricalRecord) : Nat :=
  let bad := contaminatedLineages rs
  let elig := rs.filter fun r =>
    eligibleForProspectiveConfirmation r && !(bad.contains r.lineageKey)
  (dedupStrings (elig.map SignAndHistoricalRecord.lineageKey)).length

/-- Count distinct completed prospective tests matching a specific frozen
forecast version (`"ddf-kper041-frozen-v1"` = `1` clinical mechanism benchmark;
`"ddf-v1-frozen"` = `0` supernatural sign tests). -/
def frozenDdfForecastTestCount (targetVersion : String) (rs : List SignAndHistoricalRecord) : Nat :=
  let bad := contaminatedLineages rs
  let elig := rs.filter fun r =>
    eligibleForFrozenDdfForecast targetVersion r && !(bad.contains r.lineageKey)
  (dedupStrings (elig.map SignAndHistoricalRecord.lineageKey)).length

/-- Retrodictive historical records and hypothesis-formulating texts can never
pass the prospective confirmation filter. -/
theorem retrodictive_never_counts_as_prospective (r : SignAndHistoricalRecord)
    (hRetro : r.mode = .retrodictiveHistoricalRecord ∨ r.mode = .hypothesisFormulatingText) :
    eligibleForProspectiveConfirmation r = false := by
  rcases hRetro with h | h <;> simp [eligibleForProspectiveConfirmation, h]

/-- Any record used to formulate the model is strictly excluded from prospective
confirmation, preventing retrodictive double-counting. -/
theorem model_formulating_record_never_double_counted (r : SignAndHistoricalRecord)
    (hUsed : r.usedToFormulateModel = true) :
    eligibleForProspectiveConfirmation r = false := by
  simp [eligibleForProspectiveConfirmation, hUsed]

/-- Any pending register whose forecast is not yet frozen or whose outcomes have
not yet been observed cannot count as a prospective confirmation. -/
theorem unfrozen_or_unobserved_never_counts (r : SignAndHistoricalRecord)
    (hPending : r.forecastFrozen = false ∨ r.outcomeObserved = false) :
    eligibleForProspectiveConfirmation r = false := by
  rcases hPending with h | h <;> simp [eligibleForProspectiveConfirmation, h]

/-- Two eligible records sharing the same `lineageKey` count as exactly `1`
independent lineage rather than inflating the confirmation count to `2`. -/
theorem duplicate_lineage_cannot_double_count (r₁ r₂ : SignAndHistoricalRecord)
    (hSame : r₁.lineageKey = r₂.lineageKey)
    (hElig₁ : eligibleForProspectiveConfirmation r₁ = true)
    (hElig₂ : eligibleForProspectiveConfirmation r₂ = true) :
    countDistinctEligibleLineages [r₁, r₂] = 1 := by
  have hClean₁ : (r₁.usedToFormulateModel || r₁.discoveryEvidenceIncluded ||
      r₁.mode != .prospectivePreRegisteredTrial) = false := by
    simp [eligibleForProspectiveConfirmation] at hElig₁
    rcases hElig₁ with ⟨⟨⟨⟨⟨hm, hu⟩, hd⟩, _⟩, _⟩, _⟩
    simp [hm, hu, hd]
  have hClean₂ : (r₂.usedToFormulateModel || r₂.discoveryEvidenceIncluded ||
      r₂.mode != .prospectivePreRegisteredTrial) = false := by
    simp [eligibleForProspectiveConfirmation] at hElig₂
    rcases hElig₂ with ⟨⟨⟨⟨⟨hm, hu⟩, hd⟩, _⟩, _⟩, _⟩
    simp [hm, hu, hd]
  unfold countDistinctEligibleLineages contaminatedLineages
  simp [hClean₁, hClean₂, hElig₁, hElig₂, hSame, dedupStrings]

/-- Lineage-contamination guard: if ANY row sharing a `lineageKey` was used in
model formulation (`usedToFormulateModel = true`), even appending a clean-looking
second row with the same `lineageKey` yields eligible count `0`. -/
theorem contaminated_lineage_blocks_clean_duplicate (rBad rClean : SignAndHistoricalRecord)
    (hSame : rBad.lineageKey = rClean.lineageKey)
    (hUsed : rBad.usedToFormulateModel = true) :
    countDistinctEligibleLineages [rBad, rClean] = 0 := by
  unfold countDistinctEligibleLineages contaminatedLineages
  simp [hUsed, hSame, eligibleForProspectiveConfirmation, dedupStrings]

/-- Collect every `lineageKey` contaminated for retrospective external-cohort
benchmarks: any lineage containing a row used to formulate the model, including
discovery evidence, or classified as a retrodictive historical record or
hypothesis-formulating text. -/
def retrospectiveContaminatedLineages (rs : List SignAndHistoricalRecord) : List String :=
  (rs.filter fun r =>
    r.usedToFormulateModel || r.discoveryEvidenceIncluded ||
    r.mode == .retrodictiveHistoricalRecord || r.mode == .hypothesisFormulatingText).map
      SignAndHistoricalRecord.lineageKey

/-- Count distinct verified retrospective external-cohort decision-rule benchmarks
(separated cleanly from true prospective trials so archived cohort replays never
inflate prospective trial counts, while enforcing whole-lineage contamination
exclusion via `retrospectiveContaminatedLineages`). -/
def countRetrospectiveExternalBenchmarks (rs : List SignAndHistoricalRecord) : Nat :=
  let bad := retrospectiveContaminatedLineages rs
  let elig := rs.filter fun r =>
    (r.mode == .retrospectiveExternalCohortBenchmark) &&
    (!r.usedToFormulateModel) &&
    (!r.discoveryEvidenceIncluded) &&
    r.includesNullOrRivalArms &&
    r.forecastFrozen &&
    r.outcomeObserved &&
    !(bad.contains r.lineageKey)
  (dedupStrings (elig.map SignAndHistoricalRecord.lineageKey)).length

/-- Whole-lineage contamination guard for retrospective external-cohort benchmarks:
if ANY row sharing a `lineageKey` was used to formulate the model
(`usedToFormulateModel = true`), appending a clean-looking retrospective
benchmark row with the same `lineageKey` still yields count `0`. -/
theorem retrospective_contaminated_lineage_blocks_clean_duplicate
    (rBad rClean : SignAndHistoricalRecord)
    (hSame : rBad.lineageKey = rClean.lineageKey)
    (hUsed : rBad.usedToFormulateModel = true) :
    countRetrospectiveExternalBenchmarks [rBad, rClean] = 0 := by
  unfold countRetrospectiveExternalBenchmarks retrospectiveContaminatedLineages
  simp [hUsed, hSame, dedupStrings]

/-- Honest 5-record historical, retrospective-benchmark, and prospective ledger
keeping four distinct evidence buckets strictly separated:
1. **Retrodictive historical records (ineligible for prospective counts):**
   - `REC.HIS.PAUL_GOSPELS`: early Christian resurrection testimony (used in
     formulation, `eligible = false`).
   - `REC.HIS.EPIDAURUS`: Epidaurus Asclepius healing inscriptions (historical
     baseline, `eligible = false`).
2. **Verified retrospective external-cohort decision-rule benchmark (`countRetrospectiveExternalBenchmarks = 1`):**
   - `REC.RETRO.UCI_HEART_KPER041`: frozen `K.PER.041` clinical triage replay
     on 3 archived external UCI hospitals (`n = 617`, prereg SHA-256 `a1ed2a80`:
     Hungary `294`, Switzerland `123`, VA Long Beach `200`). Recomputing the
     exact raw cells under `loss = referrals + 10 * missed` shows: referring
     everyone achieves the unique deterministic minimum (`617/617`), Cleveland
     logistic baseline achieves `717/617`, concurrent (`S or B`) achieves
     `1,473/617`, biomarker-only achieves `1,488/617`, symptom-only achieves
     `3,567/617`, and Hungary reverses the pooled combined-vs-biomarker order
     (`357` vs `411`). Strictly retrospective decision-rule evaluation, NOT a
     prospective clinical trial.
3. **Completed prospective trials (`countDistinctEligibleLineages = 1`):**
   - `REC.PRO.BENSON2006`: Benson et al. 2006 STEP 3-arm intercessory prayer
     trial (`trial-2006-pre`, null/adverse result; eligible lineage #1).
4. **Supernatural marked-sign forecast register (`"ddf-v1-frozen"` count = `0`):**
   - `REC.PRO.FUTURE_SIGN`: unfrozen, unobserved placeholder (`forecastFrozen =
     false`, `outcomeObserved = false`, `eligible = false`), keeping frozen
     supernatural sign tests honestly at `0`. -/
def signAndHistoricalLedger : List SignAndHistoricalRecord :=
  [ ⟨"REC.HIS.PAUL_GOSPELS", "LIN.RES.1COR15", "retro-v0",
      "Early Christian resurrection testimony (1 Cor 15; Gospels)",
      .retrodictiveHistoricalRecord, true, true, false, false, true⟩
  , ⟨"REC.HIS.EPIDAURUS", "LIN.EPI.ASCLEPIUS", "retro-v0",
      "Epidaurus Asclepius healing inscriptions (historical baseline)",
      .retrodictiveHistoricalRecord, false, true, true, false, true⟩
  , ⟨"REC.PRO.BENSON2006", "LIN.STEP.2006", "trial-2006-pre",
      "Benson et al. 2006 STEP intercessory prayer trial (all 3 arms, null/adverse result)",
      .prospectivePreRegisteredTrial, false, false, true, true, true⟩
  , ⟨"REC.RETRO.UCI_HEART_KPER041", "LIN.UCI.HEART.KPER041", "ddf-kper041-frozen-v1",
      "Verified retrospective K.PER.041 decision-rule replay on 3 external UCI hospitals (n=617, prereg sha256=a1ed2a80): under frozen 10:1 miss loss, refer-all is unique deterministic optimum (617/617), Cleveland logistic baseline is 717/617, concurrent S-or-B is 1473/617, biomarker-only is 1488/617, symptom-only is 3567/617, with Hungary site reversal (357 vs 411)",
      .retrospectiveExternalCohortBenchmark, false, false, true, true, true⟩
  , ⟨"REC.PRO.FUTURE_SIGN", "LIN.SIGN.FUTURE", "unfrozen-draft",
      "Pre-registered prospective marked-sign register (pending frozen forecasts & prospective outcomes)",
      .prospectivePreRegisteredTrial, false, false, true, false, false⟩
  ]

/-! ## 4. Scripture as Hypothesis Starting Point (Zero Prior Bonus) -/

/-- Structured mapping showing how a primary biblical theme is extracted as a
testable hypothesis starting point on the canonical reality tower while carrying
zero automatic prior weight (`provenancePriorBonus = 0`) and leaving root-subject
personhood explicitly parameterized (`rootSubjectAssumption = .openUnsettled`). -/
structure ScriptureMetaphysicalMapping where
  /-- Unique mapping identifier (for example `"SMB.LOGOS.INTELLIGIBILITY"`). -/
  mappingId : String
  /-- Primary scriptural and patristic citations motivating the hypothesis. -/
  passages : String
  /-- Plain-English summary of the candidate rule extracted for testing. -/
  extractedRule : String
  /-- Target node on the canonical reality tower where this rule is tested. -/
  targetCanonicalNode : CanonicalNode
  /-- Whether personal root-subject status is left open (`.openUnsettled`) or fixed. -/
  rootSubjectAssumption : RootSubjectStatus
  /-- True when the passage served as a hypothesis-discovery starting point. -/
  usedAsDiscoveryStartingPoint : Bool
  /-- Automatic prior bonus granted merely for scriptural provenance (enforced to `0`). -/
  provenancePriorBonus : Rat
  /-- Hermeneutic outcome status (`alignedWithinTier`, `openUnderdetermined`, or `inTension`). -/
  outcome : HermeneuticOutcome
  deriving DecidableEq, Repr, Inhabited

/-- Four structured starting-point hypotheses extracted from primary texts
with accurate citations, zero automatic prior weight, explicit open personhood
flags, and candid marking of the warfare `herem` hard-text tension. -/
def scriptureToRealityMetaphysicalMap : List ScriptureMetaphysicalMapping :=
  [ { mappingId := "SMB.LOGOS.INTELLIGIBILITY"
      passages := "John 1:1-3; 1 Cor 8:6; Col 1:15-17 (Basil, On the Holy Spirit 16.37-38)"
      extractedRule := "Candidate directional starting point: reality's coherent limits take shape through the Logos from an oriented Source, actualized as one unified action; foundational personhood stays parameterized (openUnsettled) and carries zero automatic prior bonus."
      targetCanonicalNode := .layer0Ground
      rootSubjectAssumption := .openUnsettled
      usedAsDiscoveryStartingPoint := true
      provenancePriorBonus := 0
      outcome := .openUnderdetermined }
  , { mappingId := "SMB.NONFUNGIBLE.BEARER"
      passages := "Gen 1:26-28; Luke 15:4-7"
      extractedRule := "Candidate normative starting point (Normative Postulate N): each particular bearer carries non-fungible standing that cannot be traded away for an aggregate total (shared with secular Kantian dignity, not uniquely Scriptural)."
      targetCanonicalNode := .r8_moralObligation
      rootSubjectAssumption := .openUnsettled
      usedAsDiscoveryStartingPoint := true
      provenancePriorBonus := 0
      outcome := .alignedWithinTier }
  , { mappingId := "SMB.NONCOERCIVE.DISCLOSURE"
      passages := "Deut 30:19; Rev 3:20"
      extractedRule := "Candidate relational starting point: disclosure and assent remain non-coercive, tested openly against persistent non-resistant nonbelief and rival impersonal orders."
      targetCanonicalNode := .r9_ultimateTelos
      rootSubjectAssumption := .openUnsettled
      usedAsDiscoveryStartingPoint := true
      provenancePriorBonus := 0
      outcome := .openUnderdetermined }
  , { mappingId := "SMB.HARD_TEXT.HEREM_TENSION"
      passages := "Deut 20:16-18 (PHIL.HTQ.013); 1 Sam 15:2-3 (PHIL.HTQ.014); Num 31:15-18 (PHIL.HTQ.015)"
      extractedRule := "Plain warfare herem commands collide directly with non-fungible individual standing (N); dedicated Stage 1 dossiers (PHIL.HTQ.013..015) are now complete and compute inTension directly with all three symmetric revision paths open."
      targetCanonicalNode := .r8_moralObligation
      rootSubjectAssumption := .openUnsettled
      usedAsDiscoveryStartingPoint := false
      provenancePriorBonus := 0
      outcome := .inTension }
  ]

/-- Master verification theorem certifying every two-stage hermeneutic and
prospective-accounting invariant in one bundle:
- Stage 1 lexicographic priority over Stage 2 coherence,
- Non-promotion of `.unreviewed` readings,
- Anti-cherry-picking finite mixture bound (`max_reading_ge_mixture`),
- All 4 hard-text records (`PHIL.HTQ.013..015` and `PHIL.CG.011`) computing
  `.inTension` live with `0` blocked and `0` provisional entries,
- `Mark 13:32` targeting `unqualifiedSameRespectOmniscience` via `PHIL.CG.011`,
- Whole-lineage contamination defense,
- Exact ledger counts: `1` completed prospective trial lineage (`Benson 2006`
  null prayer trial), `1` verified retrospective external-cohort decision-rule
  benchmark (`UCI Heart n=617` `K.PER.041` under `"ddf-kper041-frozen-v1"`),
  `0` frozen supernatural DDF sign tests (`"ddf-v1-frozen"`), and `0` eligible
  retrodictive or unfrozen rows,
- Zero provenance prior bonus and `.openUnsettled` root-subject status across
  all 4 scriptural starting-point mappings. -/
theorem twoStageHermeneutics_master_verified :
    (∀ r₁ r₂, philologyTierRank r₁.stage1Status > philologyTierRank r₂.stage1Status →
      lexicographicPrefer r₁ r₂ = true ∧ lexicographicPrefer r₂ r₁ = false) ∧
    (∀ r₁ r₂, r₁.stage1Status = .unreviewed → r₂.stage1Status = .unreviewed →
      lexicographicPrefer r₁ r₂ = false) ∧
    (∀ (w : FinDist Bool) (score : Bool → Rat) (M : Rat),
      (∀ i, score i ≤ M) → (∑ i : Bool, w.prob i * score i) ≤ M) ∧
    (hardTextTensionCatalog.length = 4 ∧
     (hardTextTensionCatalog.countP fun t => t.computedOutcome == .inTension) = 4 ∧
     (hardTextTensionCatalog.countP fun t =>
       t.computedOutcome == .philologicallyBlocked || t.provisionalEditorialTension) = 0) ∧
    ((hardTextTensionCatalog.filter fun t => t.tensionId == "TEN.NT.MARK13").all
      (fun t =>
        t.conflictTarget == .unqualifiedSameRespectOmniscience &&
        t.relatedDossierId? == some "PHIL.CG.011" &&
        t.computedOutcome == .inTension) = true) ∧
    (∀ rBad rClean, rBad.lineageKey = rClean.lineageKey → rBad.usedToFormulateModel = true →
      countDistinctEligibleLineages [rBad, rClean] = 0) ∧
    countDistinctEligibleLineages signAndHistoricalLedger = 1 ∧
    countRetrospectiveExternalBenchmarks signAndHistoricalLedger = 1 ∧
    frozenDdfForecastTestCount "ddf-v1-frozen" signAndHistoricalLedger = 0 ∧
    (signAndHistoricalLedger.filter (fun r => r.recordId == "REC.PRO.FUTURE_SIGN")).all
      (fun r => !eligibleForProspectiveConfirmation r) = true ∧
    (signAndHistoricalLedger.filter (fun r => r.mode == .retrodictiveHistoricalRecord)).all
      (fun r => !eligibleForProspectiveConfirmation r) = true ∧
    scriptureToRealityMetaphysicalMap.length = 4 ∧
    scriptureToRealityMetaphysicalMap.all
      (fun m => m.provenancePriorBonus == 0 && m.rootSubjectAssumption == .openUnsettled) = true :=
  ⟨metaphysics_cannot_override_stronger_philology,
   unreviewed_never_promoted_by_coherence,
   fun w s M h => max_reading_ge_mixture w s M h,
   ⟨hardTextTensionCatalog_preserves_symmetric_revisions.1,
    hardTextTensionCatalog_preserves_symmetric_revisions.2.2.1,
    hardTextTensionCatalog_preserves_symmetric_revisions.2.2.2⟩,
   commonRoot_alone_creates_no_mark13_omniscience_conflict,
   contaminated_lineage_blocks_clean_duplicate,
   by decide,
   by decide,
   by decide,
   by decide,
   by decide,
   by decide,
   by decide⟩

end DDF.Kernel.TwoStageHermeneutics
