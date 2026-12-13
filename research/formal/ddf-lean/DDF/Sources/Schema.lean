import Mathlib.Data.Rat.Defs

/-!
# Primary Source and Interpretive Reading Schema

Standalone schema defining every input record type that enters the DDF formal
kernel. Every piece of evidence is structured explicitly so readers and
reviewers can distinguish raw data from interpretive modeling choices:

1. **Deep Tier-1 Primary Sources** (`SourceKind.isDeepTier1 = true`):
   - `ScriptureAnchor`: canonical biblical passages in their original
     languages (`Hebrew`, `Aramaic`, `Greek`) with lexical items,
     transliterations, morphology, textual witnesses, genre, and addressee
     scope.
   - `EmpiricalAnchor`: scientific and clinical studies carrying exact,
     kernel-checked ordered `RationalInterval` bounds (avoiding floating-point
     rounding drift).
   - `HistoricalAnchor`: historical, patristic, archaeological, and comparative
     witnesses with date ranges, original-language excerpts, and transmission
     notes.
   - `PremiseAnchor`: explicit non-textual philosophical, logical, or
     probabilistic modeling premises, tagged with their formal role and
     contestability note.

2. **Repository Reference Archive** (`SourceKind.isDeepTier1 = false`):
   - `ArchiveAnchor` (tagged as `archiveScripture` or `archiveLiterature`):
     normalized bibliographic citations and canonical scripture cross-pointers.
   - **Why Deep Tier-1 is strictly separated from the Archive:** archive entries
     record citation provenance across the wider bibliography, whereas only
     Deep Tier-1 anchors supply primary-language text, checked quantitative
     intervals, historical excerpts, or formal premises. Separating them at
     the type level guarantees that raw bibliographic citations are never
     conflated with deeply modeled primary evidence.

3. **Interpretive Reading Bridges (`ReadingOption`)**:
   - Raw sources rarely speak with a single uncontested formal translation.
     `ReadingOption` separates the underlying `SourceRecord` (`sourceId`) from
     each candidate interpretation (`readingId`), so rival readings of the same
     passage or dataset remain side by side, explicitly named, and auditable.
   - Reading IDs follow a deterministic prefix family convention matching their
     source registry (for example `R.OT.*`, `R.OTTH.*`, `R.OTWP.*`, `R.GA.*`,
     `R.SYN.*`, `R.JA.*`, `R.ER.*`, `R.PAUL.*`, `R.CR.*`, `R.CC.*`,
     `R.SE1.*` through `R.SE8.*`, `R.HIS.*`, `R.HISX.*`, `R.HISC.*`,
     `R.EMP.*`, `R.EMPX.*`, `R.EMPP.*`, `R.EMPH.*`, `R.EMPM.*`,
     `R.PREM.*`, `R.PREMX.*`, and `R.PHIL.*`).
-/

namespace DDF.Sources

/-! ## Source Categories and Languages -/

/-- High-level category of a source record entering or archived by the formal kernel.
Deep Tier-1 categories (`scripture`, `empirical`, `historical`, `formalPremise`)
carry original-language texts, quantitative bounds, historical witnesses, or
explicit formal premises. Archive categories (`archiveScripture`,
`archiveLiterature`) are tracked separately so bibliography citations are never
conflated with deeply modeled primary anchors. -/
inductive SourceKind where
  /-- Deep Tier-1 canonical biblical passage with original-language text and lexical/witness data. -/
  | scripture
  /-- Deep Tier-1 scientific, clinical, or statistical study with typed rational bounds. -/
  | empirical
  /-- Deep Tier-1 historical, patristic, epigraphic, or comparative primary witness. -/
  | historical
  /-- Deep Tier-1 explicit philosophical, logical, or probabilistic modeling premise. -/
  | formalPremise
  /-- Separate archive entry indexing a canonical Scripture citation without deep lexical markup. -/
  | archiveScripture
  /-- Separate archive entry indexing a secondary or reference literature citation. -/
  | archiveLiterature
  deriving DecidableEq, Repr, Inhabited

/-- Human-readable label for a `SourceKind`, used in rendered JSON/Markdown inventories. -/
def SourceKind.label : SourceKind → String
  | .scripture => "Scripture"
  | .empirical => "Empirical"
  | .historical => "Historical"
  | .formalPremise => "FormalPremise"
  | .archiveScripture => "ArchiveScripture"
  | .archiveLiterature => "ArchiveLiterature"

/-- Returns `true` for Deep Tier-1 primary sources (`scripture`, `empirical`,
`historical`, `formalPremise`) and `false` for Repository Reference Archive
records (`archiveScripture`, `archiveLiterature`). -/
def SourceKind.isDeepTier1 : SourceKind → Bool
  | .scripture | .empirical | .historical | .formalPremise => true
  | .archiveScripture | .archiveLiterature => false

/-- Original language of a primary textual anchor, historical witness, or formal specification. -/
inductive OriginalLanguage where
  /-- Biblical or Second-Temple Hebrew. -/
  | hebrew
  /-- Biblical, Targumic, or Qumran Aramaic. -/
  | aramaic
  /-- Septuagint, Koine New Testament, Second-Temple, or classical Greek. -/
  | greek
  /-- Patristic, classical, or medieval Latin. -/
  | latin
  /-- Classical philosophical or historical Arabic. -/
  | arabic
  /-- Early Christian or ancient Near Eastern Syriac. -/
  | syriac
  /-- Ancient Egyptian Christian Coptic. -/
  | coptic
  /-- Ancient Mesopotamian Akkadian (e.g., Old Babylonian and Neo-Assyrian legal and treaty corpora). -/
  | akkadian
  /-- Ancient Anatolian Hittite (e.g., Late Bronze Age suzerain-vassal treaties). -/
  | hittite
  /-- Modern English primary source or philosophical work. -/
  | english
  /-- Symbolic mathematical or logical specification (no natural-language original). -/
  | formal
  deriving DecidableEq, Repr, Inhabited

/-- Human-readable display name for an `OriginalLanguage`. -/
def OriginalLanguage.label : OriginalLanguage → String
  | .hebrew => "Hebrew"
  | .aramaic => "Aramaic"
  | .greek => "Greek"
  | .latin => "Latin"
  | .arabic => "Arabic"
  | .syriac => "Syriac"
  | .coptic => "Coptic"
  | .akkadian => "Akkadian"
  | .hittite => "Hittite"
  | .english => "English"
  | .formal => "Formal"

/-! ## Lexical, Textual-Critical, and Quantitative Building Blocks -/

/-- A key lexical item extracted from an original-language passage so
morphological and semantic-range claims can be audited directly. -/
structure LexicalTerm where
  /-- Dictionary lemma or inflected form in the original script (e.g., Hebrew or Greek). -/
  headword : String
  /-- Standardized Latin-script transliteration of `headword`. -/
  transliteration : String
  /-- Grammatical parsing (part of speech, stem/tense, voice, mood, person, number, case). -/
  morphology : String
  /-- Documented lexical glosses across the word's attested semantic range. -/
  glossRange : List String
  deriving DecidableEq, Repr, Inhabited

/-- Textual-criticism witness or manuscript apparatus summary for an ancient source. -/
structure TextualWitness where
  /-- Critical edition, papyrus, codex, scroll, or inscription identifier (e.g., WLC, SBLGNT, P66, 1QIsa^a). -/
  editionOrManuscript : String
  /-- Summary of any textual variant affecting the passage or reading. -/
  variantNote : String
  /-- Qualitative assessment of textual stability across extant witnesses. -/
  stability : String
  deriving DecidableEq, Repr, Inhabited

/-- Exact rational quantity with lower and upper bounds plus an optional point estimate.
Using Lean's exact `Rat` instead of floating-point numbers guarantees reproducible,
rounding-free verification. Order validity (`lower <= upper`, and if `point = some p`
then `lower <= p <= upper`) is checked by `RationalInterval.isValid`. -/
structure RationalInterval where
  /-- Lower bound of the reported confidence interval, uncertainty band, or parameter range. -/
  lower : Rat
  /-- Optional central point estimate (mean, median, odds ratio, or published value), if reported. -/
  point : Option Rat
  /-- Upper bound of the reported confidence interval, uncertainty band, or parameter range. -/
  upper : Rat
  /-- Measurement unit or scale label (e.g., `"percent"`, `"Myr"`, `"ratio"`, or empty for dimensionless quantities). -/
  unit : String
  deriving DecidableEq, Repr, Inhabited

/-- Executable order check verifying `lower <= upper` and, whenever a central
`point` estimate is present, `lower <= point <= upper`. -/
def RationalInterval.isValid (iv : RationalInterval) : Bool :=
  decide (iv.lower ≤ iv.upper) &&
    match iv.point with
    | none => true
    | some p => decide (iv.lower ≤ p ∧ p ≤ iv.upper)

/-! ## Typed Source Payloads and Wrapper Record -/

/-- Deep Tier-1 canonical Scripture anchor capturing original-language text,
key vocabulary, manuscript apparatus, literary genre, and addressee scope. -/
structure ScriptureAnchor where
  /-- Canon division (`"OT"` or `"NT"`). -/
  testament : String
  /-- Canonical book name (e.g., `"Exodus"`, `"John"`). -/
  bookName : String
  /-- Passage reference within the book (e.g., `"3:14"`, `"1:1-18"`). -/
  passage : String
  /-- Original composition language of the passage (`hebrew`, `aramaic`, or `greek`). -/
  language : OriginalLanguage
  /-- Primary-language text excerpt from the critical edition. -/
  originalText : String
  /-- Standardized transliteration of `originalText`. -/
  transliteration : String
  /-- Key lexical items on which grammatical or interpretive distinctions turn. -/
  keyTerms : List LexicalTerm
  /-- Textual-critical witnesses and variant stability notes for the passage. -/
  witnesses : List TextualWitness
  /-- Literary genre (e.g., covenant law, wisdom dialogue, narrative, epistle, apocalyptic). -/
  genre : String
  /-- Historical or literary audience scope (crucial for distinguishing universal norms from situational directives). -/
  addresseeScope : String
  deriving DecidableEq, Repr, Inhabited

/-- Deep Tier-1 scientific, clinical, archaeological, or statistical empirical anchor
carrying exact, kernel-checked rational measurement intervals. -/
structure EmpiricalAnchor where
  /-- Full bibliographic citation (author, year, title, journal/report). -/
  citation : String
  /-- Persistent identifier such as DOI, PMID, ISBN, or official inquiry report code. -/
  identifier : String
  /-- Empirical methodology (e.g., meta-analysis, longitudinal cohort, RCT, paleontological survey). -/
  studyDesign : String
  /-- Sample size, taxonomic scope, geographic coverage, or time span of the dataset. -/
  sampleOrScope : String
  /-- Named quantitative measurements paired with exact `RationalInterval` bounds checked by `allIntervalsValid`. -/
  quantitativeBounds : List (String × RationalInterval)
  deriving DecidableEq, Repr, Inhabited

/-- Deep Tier-1 historical, patristic, epigraphic, or comparative primary witness anchor. -/
structure HistoricalAnchor where
  /-- Author, work, inscription, council, or manuscript witness name. -/
  witness : String
  /-- Scholarly dating range for composition or inscription. -/
  dateRange : String
  /-- Original language of the witness text. -/
  language : OriginalLanguage
  /-- Primary-language excerpt of the relevant testimony. -/
  originalExcerpt : String
  /-- Standardized transliteration of `originalExcerpt`. -/
  transliteration : String
  /-- Manuscript lineage, redactional cautions, and historical transmission notes. -/
  transmissionNotes : String
  deriving DecidableEq, Repr, Inhabited

/-- Deep Tier-1 explicit non-textual philosophical, logical, or probabilistic modeling premise.
Surfacing formal premises as first-class records ensures no modeling assumption
is smuggled in silently under the guise of raw text or empirical data. -/
structure PremiseAnchor where
  /-- Conceptual domain or governing Hinge in which the premise operates. -/
  domain : String
  /-- Structural function of the premise (e.g., hypothesis, decision rule, prior bound, rival steelman). -/
  formalRole : String
  /-- Precise mathematical or logical formulation of the premise. -/
  mathematicalStatement : String
  /-- Explicit disclosure of why a rival framework might reject or modify this premise. -/
  contestabilityNote : String
  deriving DecidableEq, Repr, Inhabited

/-- Bibliographic or canonical reference entry in the separate Repository Reference Archive.
Archive records track citation provenance across the broader corpus without
masquerading as deep lexical anchors or calibrated quantitative datasets. -/
structure ArchiveAnchor where
  /-- Archive shelf category (e.g., applied sciences, humanities, OT/NT reference, natural science). -/
  category : String
  /-- Normalized bibliographic citation or canonical reference string. -/
  citation : String
  /-- External identifier (DOI, canonical ref code, or catalog key) when available. -/
  identifier : String
  /-- Brief provenance or scope note explaining how the reference relates to the corpus. -/
  notes : String
  deriving DecidableEq, Repr, Inhabited

/-- Tagged union of all six supported Deep Tier-1 and Repository Reference Archive payloads. -/
inductive SourcePayload where
  /-- Payload wrapping a Deep Tier-1 `ScriptureAnchor`. -/
  | scripture (anchor : ScriptureAnchor)
  /-- Payload wrapping a Deep Tier-1 `EmpiricalAnchor`. -/
  | empirical (anchor : EmpiricalAnchor)
  /-- Payload wrapping a Deep Tier-1 `HistoricalAnchor`. -/
  | historical (anchor : HistoricalAnchor)
  /-- Payload wrapping a Deep Tier-1 `PremiseAnchor`. -/
  | premise (anchor : PremiseAnchor)
  /-- Payload wrapping a Reference Archive Scripture citation (`ArchiveAnchor`). -/
  | archiveScripture (anchor : ArchiveAnchor)
  /-- Payload wrapping a Reference Archive literature citation (`ArchiveAnchor`). -/
  | archiveLiterature (anchor : ArchiveAnchor)
  deriving DecidableEq, Repr

instance : Inhabited SourcePayload :=
  ⟨.premise default⟩

/-- Extract the coarse `SourceKind` tag from a `SourcePayload`. -/
def SourcePayload.kind : SourcePayload → SourceKind
  | .scripture _ => .scripture
  | .empirical _ => .empirical
  | .historical _ => .historical
  | .premise _ => .formalPremise
  | .archiveScripture _ => .archiveScripture
  | .archiveLiterature _ => .archiveLiterature

/-- A canonical primary source or archive reference entry registered in the
standalone DDF Kernel. Every record has a globally unique string `id` verified
at compile time in `DDF.Sources`. -/
structure SourceRecord where
  /-- Globally unique structured identifier (e.g., `SRC.OT.*`, `SRC.NT.*`, `SRC.EMP.*`, `SRC.HIS.*`, `SRC.PREM.*`, or `SRC.ARC.*`). -/
  id : String
  /-- Concise human-readable title of the passage, study, witness, premise, or citation. -/
  title : String
  /-- Typed payload carrying the underlying Deep Tier-1 data or Archive citation metadata. -/
  payload : SourcePayload
  deriving DecidableEq, Repr, Inhabited

/-- Return the `SourceKind` of a `SourceRecord`. -/
def SourceRecord.kind (s : SourceRecord) : SourceKind := s.payload.kind

/-- True iff `s` belongs to the Deep Tier-1 primary source layer rather than the Archive. -/
def SourceRecord.isDeepTier1 (s : SourceRecord) : Bool := s.kind.isDeepTier1

/-- True iff `s` is an empirical source carrying at least one typed `RationalInterval`. -/
def SourceRecord.hasQuantitativeBounds (s : SourceRecord) : Bool :=
  match s.payload with
  | .empirical a => !a.quantitativeBounds.isEmpty
  | _ => false

/-- True iff every quantitative interval carried by `s` satisfies `RationalInterval.isValid`
(vacuously `true` for non-empirical records). -/
def SourceRecord.intervalsValid (s : SourceRecord) : Bool :=
  match s.payload with
  | .empirical a => a.quantitativeBounds.all (fun (_, iv) => iv.isValid)
  | _ => true

/-! ## Interpretive Reading Options -/

/-- Explicit interpretive bridge mapping a raw `SourceRecord` to one candidate
formal proposition or parameter setting. Multiple rival `ReadingOption` records
commonly share the same `sourceId` so interpretive disagreements stay explicit,
first-class, and individually toggleable in worldview profiles. -/
structure ReadingOption where
  /-- Globally unique prefixed reading identifier (e.g., `R.OT.*`, `R.GA.*`, `R.ER.*`, `R.HIS.*`, `R.EMP.*`, `R.PREM.*`, `R.PHIL.*`). -/
  readingId : String
  /-- Identifier of the registered `SourceRecord` this reading interprets (verified against `DDF.Sources`). -/
  sourceId : String
  /-- Concise human-readable name for this candidate reading. -/
  label : String
  /-- Grammatical, historical, methodological, or mathematical grounds cited in favor of this reading. -/
  originalBasis : String
  /-- Tag naming the downstream formal parameter, hinge side, or model family affected by this reading. -/
  formalParameterTag : String
  /-- `true` when serious scholarly or philosophical rivals dispute this reading; `false` when broadly uncontested. -/
  isContested : Bool
  deriving DecidableEq, Repr, Inhabited

/-! ## Registry Validation and Formatting Helpers -/

/-- Quadratic boolean duplicate-freedom check used for small-to-medium finite registries.
(Very large registries use linear sorted checks in `DDF.Sources.FastCheck` and
O(1) prefix buckets in `DDF.Sources`.) -/
def listNoDups [BEq α] : List α → Bool
  | [] => true
  | x :: xs => !xs.contains x && listNoDups xs

/-- Check that every `SourceRecord` in a list has a non-empty, unique `id`. -/
def sourceIdsValid (sources : List SourceRecord) : Bool :=
  sources.all (fun s => !s.id.isEmpty) &&
    listNoDups (sources.map SourceRecord.id)

/-- Check that every `ReadingOption` has a unique non-empty `readingId` and that
its `sourceId` resolves to an entry present in `sources`. -/
def readingsValid (sources : List SourceRecord) (readings : List ReadingOption) : Bool :=
  let srcIds := sources.map SourceRecord.id
  readings.all (fun r => !r.readingId.isEmpty && srcIds.contains r.sourceId) &&
    listNoDups (readings.map ReadingOption.readingId)

/-- Check that every empirical `RationalInterval` in a source list satisfies its order bounds. -/
def allIntervalsValid (sources : List SourceRecord) : Bool :=
  sources.all SourceRecord.intervalsValid

/-- Format an exact rational number concisely as an integer when `den == 1`, or as `num/den`. -/
def formatRat (q : Rat) : String :=
  if q.den == 1 then
    toString q.num
  else
    s!"{q.num}/{q.den}"

/-- Render a `RationalInterval` into clean human-readable text for JSON/Markdown reports. -/
def RationalInterval.render (iv : RationalInterval) : String :=
  let unitSuffix := if iv.unit.isEmpty then "" else s!" {iv.unit}"
  match iv.point with
  | some p => s!"{formatRat p}{unitSuffix} (interval [{formatRat iv.lower}, {formatRat iv.upper}]{unitSuffix})"
  | none => s!"[{formatRat iv.lower}, {formatRat iv.upper}]{unitSuffix}"

/-! ## Unified Empirical Bound Lookup Engine -/

/-- Typed coordinate identifying a quantitative measurement bound inside a
registered empirical `SourceRecord`. -/
structure SourceBoundRef where
  /-- Globally unique `SourceRecord.id` (for example `"SRC.EMP.PLANCK.2018"`). -/
  sourceId : String
  /-- Measurement key inside `EmpiricalAnchor.quantitativeBounds`. -/
  boundLabel : String
  deriving DecidableEq, Repr, Inhabited

/-- Unified lookup retrieving a registered `RationalInterval` by
`(srcId, lbl)` from any `List SourceRecord`. -/
def lookupBoundIn (sources : List SourceRecord) (srcId lbl : String) :
    Option RationalInterval :=
  match sources.find? (fun s => s.id == srcId) with
  | some src =>
    match src.payload with
    | .empirical e => (e.quantitativeBounds.find? (fun p => p.1 == lbl)).map Prod.snd
    | _ => none
  | none => none

/-- Look up a `SourceBoundRef` inside `sources`. -/
def SourceBoundRef.lookupIn (ref : SourceBoundRef) (sources : List SourceRecord) :
    Option RationalInterval :=
  lookupBoundIn sources ref.sourceId ref.boundLabel

/-- Trace any successful `lookupBoundIn` hit back to the concrete empirical
`SourceRecord` inside `sources` and the matching `(lbl, iv)` entry in its
`quantitativeBounds`. -/
theorem lookupBoundIn_mem {sources : List SourceRecord} {srcId lbl : String}
    {iv : RationalInterval} (h : lookupBoundIn sources srcId lbl = some iv) :
    ∃ src ∈ sources, ∃ e,
      src.id = srcId ∧ src.payload = .empirical e ∧ (lbl, iv) ∈ e.quantitativeBounds := by
  cases hSrc : sources.find? (fun s => s.id == srcId) with
  | none => simp [lookupBoundIn, hSrc] at h
  | some src =>
    have hMem := List.mem_of_find?_eq_some hSrc
    have hId : src.id = srcId :=
      beq_iff_eq.mp (List.find?_some (p := fun s : SourceRecord => s.id == srcId) hSrc)
    cases hPayload : src.payload with
    | empirical e =>
      simp only [lookupBoundIn, hSrc, hPayload, Option.map_eq_some_iff] at h
      obtain ⟨⟨key, value⟩, hBound, rfl⟩ := h
      have hKey : key = lbl :=
        beq_iff_eq.mp (List.find?_some (p := fun p : String × RationalInterval => p.1 == lbl) hBound)
      refine ⟨src, hMem, e, hId, hPayload, ?_⟩
      simpa only [hKey] using List.mem_of_find?_eq_some hBound
    | _ => simp [lookupBoundIn, hSrc, hPayload] at h

end DDF.Sources
