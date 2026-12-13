import Lean.Data.Name
import DDF.Sources.Schema

/-!
# Stage 1 Original-Language Philological Tightening Schema

Defines the data structures for **Stage 1 original-language review**, the
mandatory first gate that every ancient-text or historical reading must pass
before it may enter a Stage 2 philosophical Hinge or worldview profile.

## Why Stage 1 is Isolated from Theology and Hinges

In the DDF two-stage architecture, philological review asks only what an ancient
text can linguistically bear (Hebrew, Aramaic, Koine Greek, Latin, Arabic,
Second-Temple usage, syntax, morphology, and manuscript witnesses). To prevent
circular "conclusion-driven translation", Stage 1 `Philology*.lean` dossier
modules are isolated in the Lean import graph from `Hinges`, `Rivals`,
`Theology`, and `Reality` modules: downstream theological or worldview
preferences cannot back-propagate into Stage 1 linguistic verdicts.

## The Four `PhilologicalStatus` Tiers

1. `linguisticallyRuledOut`: incompatible with verified grammar, morphology,
   lexical distribution, or critical manuscript text; blocked from entering
   admissible Stage 2 profiles.
2. `linguisticallyConstrained`: sustainable only under a minority textual
   variant, contested punctuation, or heavy auxiliary premise; remains open for
   Stage 2 comparison with its linguistic cost explicitly flagged.
3. `linguisticallyAdmissible`: genuinely sustained by the original text and
   freely eligible to feed open formal Hinges.
4. `unreviewed`: fail-closed default for any reading absent from the supplied
   philology dossiers, ensuring an unexamined text reading is never silently
   promoted to `linguisticallyAdmissible`.
-/

namespace DDF.Kernel

open DDF.Sources

/-! ## Philological Status Tiers -/

/-- Epistemic and grammatical admissibility tier of a candidate textual reading
after Stage 1 primary-language morphological, syntactic, and manuscript review.
`unreviewed` enforces fail-closed behavior so readings omitted from the dossier
registry are never silently treated as reviewed and admissible. -/
inductive PhilologicalStatus where
  /-- Excluded by verified original-language grammar, lexical semantics, addressee scope, or manuscript evidence. -/
  | linguisticallyRuledOut
  /-- Linguistically possible only under a minority textual variant, disputed punctuation, or heavy auxiliary assumption; remains open in Stage 2. -/
  | linguisticallyConstrained
  /-- Solidly supported by primary-language grammar, lexical usage, and manuscript witnesses; open to feed Stage 2 Hinges. -/
  | linguisticallyAdmissible
  /-- Absent from the supplied Stage 1 dossiers; fails the reviewed-and-admissible profile certification gate until formally audited. -/
  | unreviewed
  deriving DecidableEq, Repr, Inhabited

/-- Human-readable label for a `PhilologicalStatus`, emitted in rendered dossier
tables and profile audit summaries. -/
def PhilologicalStatus.label : PhilologicalStatus → String
  | .linguisticallyRuledOut => "Linguistically Ruled Out"
  | .linguisticallyConstrained => "Linguistically Constrained"
  | .linguisticallyAdmissible => "Linguistically Admissible"
  | .unreviewed => "Unreviewed / Not Assessed"

/-! ## Dossier Records -/

/-- Stage 1 verdict for one candidate interpretive reading of an ancient source.
When `readingId? = some rid`, the verdict binds directly to a registered
`ReadingOption` in `DDF.Sources.allReadings`; when `readingId? = none`, it
documents a common external misreading not registered as an engine input. -/
structure PhilologicalReadingVerdict where
  /-- Optional registered `ReadingOption.readingId` in `DDF.Sources.allReadings` (`none` for external misreadings). -/
  readingId? : Option String
  /-- Short human-readable label summarizing the candidate reading under review. -/
  readingLabel : String
  /-- Stage 1 linguistic tier assigned to this reading. -/
  status : PhilologicalStatus
  /-- Concrete grammatical, lexical, contextual, or manuscript justification for `status`. -/
  grammaticalReason : String
  deriving DecidableEq, Repr, Inhabited

/-- Deep primary-language dossier auditing an interpretive crux on purely
linguistic, historical, and textual-critical grounds prior to Stage 2 modeling. -/
structure PhilologicalDossier where
  /-- Globally unique dossier identifier (e.g., `PHIL.CG.001`, `PHIL.PLW.004`). -/
  dossierId : String
  /-- Downstream Hinge or reality domain where the audited crux becomes relevant in Stage 2. -/
  hingeOrDomain : String
  /-- Concise human-readable title naming the passage and linguistic crux. -/
  title : String
  /-- Registered `SourceRecord.id` entries in `DDF.Sources` analyzed by this dossier (must be non-empty). -/
  sourceIds : List String
  /-- Primary original language of the audited phrase (`hebrew`, `aramaic`, `greek`, etc.). -/
  language : OriginalLanguage
  /-- Key original-script phrase or clause on which the interpretive crux turns. -/
  originalPhrase : String
  /-- Standardized transliteration of `originalPhrase`. -/
  transliteration : String
  /-- Detailed morphological, syntactic, and lexical-semantic breakdown of the phrase. -/
  morphologicalAndSyntacticAnalysis : String
  /-- Second-Temple parallels, comparative usage, and critical manuscript witness survey. -/
  secondTempleAndManuscriptEvidence : String
  /-- Per-reading verdicts classifying rival interpretations (`linguisticallyAdmissible`, `linguisticallyConstrained`, or `linguisticallyRuledOut`). -/
  readingVerdicts : List PhilologicalReadingVerdict
  /-- Plain-language summary showing which apparent tensions dissolve on linguistic grounds and which genuine rivals pass to Stage 2. -/
  frictionResolutionSummary : String
  /-- Lean theorem witnessing the corresponding formal distinction or boundary in the kernel. -/
  formalWitnessTheorem : Lean.Name
  deriving DecidableEq, Repr, Inhabited

/-! ## Dossier Aggregation and Integrity Checks -/

/-- Count the total number of individual `PhilologicalReadingVerdict` entries
carrying status `st` across a list of dossiers. -/
def countPhilologyStatus (dossiers : List PhilologicalDossier) (st : PhilologicalStatus) : Nat :=
  dossiers.foldl (init := 0) fun acc d =>
    acc + (d.readingVerdicts.filter fun v => v.status == st).length

/-- Executable integrity check verifying that:
1. Every dossier has a unique, non-empty `dossierId`.
2. Every dossier cites at least one source (`!d.sourceIds.isEmpty`) and records
   at least one reading verdict (`!d.readingVerdicts.isEmpty`).
3. Every cited `sourceId` resolves to a registered record in `sources`.
4. Every verdict with `readingId? = some rid` resolves to a registered reading
   in `readings`. -/
def philologyDossiersValid (sources : List SourceRecord) (readings : List ReadingOption)
    (dossiers : List PhilologicalDossier) : Bool :=
  let srcIds := sources.map SourceRecord.id
  let readIds := readings.map ReadingOption.readingId
  listNoDups (dossiers.map PhilologicalDossier.dossierId) &&
  dossiers.all fun d =>
    !d.dossierId.isEmpty &&
    !d.sourceIds.isEmpty &&
    !d.readingVerdicts.isEmpty &&
    d.sourceIds.all (fun sid => srcIds.contains sid) &&
    d.readingVerdicts.all (fun v =>
      match v.readingId? with
      | none => true
      | some rid => readIds.contains rid)

end DDF.Kernel
